package clight2cminor

import (
	"fmt"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/ir"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

const differentialSeed = 958021

func TestLowerDifferential(t *testing.T) {
	workspace, err := filepath.Abs(filepath.Join("..", "..", "..", "..", "..", ".."))
	if err != nil {
		t.Fatal(err)
	}
	build := exec.Command("lake", "build", "internal.passes.clight2cminor.lean.Bridge", "test.spec_eval.Imp")
	build.Dir = workspace
	if output, err := build.CombinedOutput(); err != nil {
		t.Fatalf("build Lean differential dependencies: %v\n%s", err, output)
	}

	var suite strings.Builder
	suite.WriteString(leanSuite)
	for start := 0; start < 1000; start += 10 {
		suite.WriteString("\n#eval do\n")
		for i := start; i < start+10; i++ {
			seed := int64(differentialSeed + i)
			source, argument := randomProgram(rand.New(rand.NewSource(seed)))
			target := Lower(source)
			fmt.Fprintf(&suite, "  check %d %s %s [%d]\n", seed, clightProgram(source), cminorProgram(target), argument)
		}
	}
	path := filepath.Join(t.TempDir(), "Differential.lean")
	if err := os.WriteFile(path, []byte(suite.String()), 0600); err != nil {
		t.Fatal(err)
	}
	check := exec.Command("lake", "env", "lean", "-DwarningAsError=true", path)
	check.Dir = workspace
	if output, err := check.CombinedOutput(); err != nil {
		t.Fatalf("1,000 differential cases starting at seed %d: %v\n%s", differentialSeed, err, output)
	}
	t.Logf("1,000 programs agreed in Go and Lean and returned the same word in Clight and Cminor (first seed %d)", differentialSeed)
}

const leanSuite = `import internal.passes.clight2cminor.lean.Bridge
import test.spec_eval.Imp

deriving instance BEq for Imp.Binop, Imp.Expr, Cminor.Stmt, Cminor.Function, Cminor.Program

set_option maxHeartbeats 0
set_option maxRecDepth 4096

def check (seed : Nat) (source : Clight.Program) (goTarget : Cminor.Program)
    (args : List Core.Word) : IO Unit := do
  let some leanTarget := ClightToCminor.lower source
    | throw (IO.userError s!"seed {seed}: no Lean target")
  unless goTarget == leanTarget do
    throw (IO.userError s!"seed {seed}: Go and Lean disagree on the lowered AST")
  let sourceResult := Clight.SpecEval.eval source args 1000
  let targetResult := Cminor.SpecEval.eval goTarget args 1000
  match sourceResult, targetResult with
  | .returned s, .returned t =>
    unless s == t do
      throw (IO.userError s!"seed {seed}: Clight returned {s}, Cminor returned {t}")
  | _, _ =>
    throw (IO.userError s!"seed {seed}: Clight {repr sourceResult}, Cminor {repr targetResult}")
`

func list[T any](items ...T) lean.List[T] {
	result := lean.Nil[T]()
	for i := len(items) - 1; i >= 0; i-- {
		result = lean.Cons(items[i], result)
	}
	return result
}

func id(value uint64) ir.ID {
	var bytes []byte
	for value != 0 {
		bytes = append(bytes, byte(value))
		value >>= 8
	}
	return ir.ID(bytes)
}

func showID(value ir.ID) string {
	var result uint64
	for i := len(value) - 1; i >= 0; i-- {
		result = result<<8 | uint64(value[i])
	}
	return strconv.FormatUint(result, 10)
}

func lit(n uint64) ir.Expr        { return ir.NewExprExprInt(ir.ExprInt{Word: n}) }
func variable(name ir.ID) ir.Expr { return ir.NewExprExprVar(ir.ExprVar{Name: name}) }
func addr(base ir.ID) ir.Expr     { return ir.NewExprExprAddr(ir.ExprAddr{Base: base}) }
func offset(base, displacement ir.Expr) ir.Expr {
	return ir.NewExprExprOffset(ir.ExprOffset{Base: base, Displacement: displacement})
}
func load(address ir.Expr) ir.Expr {
	return ir.NewExprExprLoad(ir.ExprLoad{Address: address})
}
func bin(op ir.Binop, l, r ir.Expr) ir.Expr {
	return ir.NewExprExprBin(ir.ExprBin{Op: op, Left: l, Right: r})
}
func ret(value ir.Expr) ir.Stmt {
	return ir.NewStmtStmtReturn(ir.StmtReturn{Value: value})
}
func assign(dst ir.ID, value ir.Expr) ir.Stmt {
	return ir.NewStmtStmtAssign(ir.StmtAssign{Dst: dst, Value: value})
}
func store(address, value ir.Expr) ir.Stmt {
	return ir.NewStmtStmtStore(ir.StmtStore{Address: address, Value: value})
}
func seq(first ir.Stmt, rest ...ir.Stmt) ir.Stmt {
	result := first
	for _, stmt := range rest {
		result = ir.NewStmtStmtSeq(ir.StmtSeq{First: result, Second: stmt})
	}
	return result
}
func ite(condition ir.Expr, yes, no ir.Stmt) ir.Stmt {
	return ir.NewStmtStmtIf(ir.StmtIf{Condition: condition, Yes: yes, No: no})
}
func while(condition ir.Expr, body ir.Stmt) ir.Stmt {
	return ir.NewStmtStmtWhile(ir.StmtWhile{Condition: condition, Body: body})
}
func call(dst, fn ir.ID, args ...ir.Expr) ir.Stmt {
	return ir.NewStmtStmtCall(ir.StmtCall{Dst: dst, Func: fn, Args: list(args...)})
}

func randomExpr(r *rand.Rand, depth int, variableID ir.ID) ir.Expr {
	if depth == 0 {
		if r.Intn(2) == 0 {
			return variable(variableID)
		}
		return lit(r.Uint64())
	}
	op := ir.Binop(r.Intn(int(ir.LeU) + 1))
	left := randomExpr(r, depth-1, variableID)
	switch op {
	case ir.DivS, ir.DivU, ir.RemS, ir.RemU:
		return bin(op, left, lit(uint64(r.Intn(10)+1)))
	default:
		return bin(op, left, randomExpr(r, depth-1, variableID))
	}
}

func randomCallee(r *rand.Rand, self ir.ID) ir.Function {
	ptr, count, result, private := id(40), id(41), id(42), id(43)
	cell := offset(addr(private), lit(uint64(r.Intn(9))))
	// Read back the caller cell after the recursion. Each callee also retains
	// a fresh private cell across the call.
	base := seq(store(variable(ptr), randomExpr(r, 2, count)), ret(load(variable(ptr))))
	recurse := seq(
		store(cell, randomExpr(r, 1, count)),
		call(result, self, variable(ptr), bin(ir.Sub, variable(count), lit(1))),
		ret(bin(ir.Add, variable(result), load(cell))),
	)
	return ir.Function{
		Params: list(ptr, count), Locals: list(result),
		Objects: list(ir.Object{Name: private, Bytes: 16}),
		Body:    ite(variable(count), recurse, base),
	}
}

func randomLoop(r *rand.Rand, counter, accumulator ir.ID) ir.Stmt {
	breakStmt := ir.NewStmtStmtBreak(ir.StmtBreak{})
	skip := ir.Stmt{}
	body := seq(
		assign(counter, bin(ir.Sub, variable(counter), lit(1))),
		ite(bin(ir.Eq, variable(counter), lit(uint64(r.Intn(4)))), breakStmt, skip),
		assign(accumulator, randomExpr(r, r.Intn(3), accumulator)),
	)
	if r.Intn(2) == 0 {
		nested := while(lit(1), seq(assign(accumulator, randomExpr(r, 1, accumulator)), breakStmt,
			assign(accumulator, lit(0))))
		body = seq(nested, body)
	}
	return seq(assign(counter, lit(uint64(r.Intn(5)))), while(variable(counter), body))
}

func randomProgram(r *rand.Rand) (ir.Program, uint64) {
	entry, callee := r.Intn(2), 0
	callee = 1 - entry
	base := r.Uint64() &^ uint64(0xff)
	input, accumulator, counter, result := id(base+251), id(base+252), id(base+253), id(base+254)
	first := ir.Object{Name: id(base + 255), Bytes: uint64(16 + r.Intn(8))}
	second := ir.Object{Name: id(base + 1), Bytes: uint64(16 + r.Intn(8))}
	firstCell := offset(addr(first.Name), lit(uint64(r.Intn(9))))
	secondCell := offset(offset(addr(second.Name), lit(8)), lit(0-uint64(r.Intn(9))))
	body := seq(
		assign(accumulator, randomExpr(r, 2, input)),
		randomLoop(r, counter, accumulator),
		store(firstCell, variable(accumulator)),
		store(secondCell, randomExpr(r, 2, accumulator)),
		call(result, id(uint64(callee)), secondCell, lit(uint64(r.Intn(4)))),
		ret(bin(ir.Add, load(firstCell), bin(ir.Sub, variable(result), load(secondCell)))),
	)
	objects := list(first, second)
	if r.Intn(2) == 0 {
		objects = list(second, first)
	}
	main := ir.Function{Params: list(input), Locals: list(accumulator, counter, result), Objects: objects, Body: body}
	functions := [2]ir.Function{}
	functions[entry], functions[callee] = main, randomCallee(r, id(uint64(callee)))
	return ir.Program{Functions: list(functions[:]...), Entry: id(uint64(entry))}, r.Uint64()
}

var binopNames = [...]string{
	"add", "sub", "mul", "divS", "divU", "remS", "remU",
	"eq", "ne", "ltS", "ltU", "leS", "leU",
}

func node(name string, args ...string) string {
	return "(." + name + " " + strings.Join(args, " ") + ")"
}

func showWord(n uint64) string { return strconv.FormatUint(n, 10) }

func showList[T any](items lean.List[T], show func(T) string) string {
	shown := lean.FoldList(items, []string(nil), func(item T, rest []string) []string {
		return append(rest, show(item))
	})
	return "[" + strings.Join(shown, ", ") + "]"
}

func clightExpr(e ir.Expr) string {
	switch e := e.Case().(type) {
	case ir.ExprInt:
		return node("int", showWord(e.Word))
	case ir.ExprVar:
		return node("var", showID(e.Name))
	case ir.ExprAddr:
		return node("addr", showID(e.Base))
	case ir.ExprOffset:
		return node("offset", clightExpr(e.Base), clightExpr(e.Displacement))
	case ir.ExprLoad:
		return node("load", clightExpr(e.Address))
	case ir.ExprBin:
		return node("bin", "."+binopNames[e.Op], clightExpr(e.Left), clightExpr(e.Right))
	}
	panic(fmt.Sprintf("unexpected expression %T", e.Case()))
}

func clightStmt(s ir.Stmt) string {
	switch s := s.Case().(type) {
	case ir.StmtSkip:
		return ".skip"
	case ir.StmtAssign:
		return node("assign", showID(s.Dst), clightExpr(s.Value))
	case ir.StmtStore:
		return node("store", clightExpr(s.Address), clightExpr(s.Value))
	case ir.StmtSeq:
		return node("seq", clightStmt(s.First), clightStmt(s.Second))
	case ir.StmtIf:
		return node("ite", clightExpr(s.Condition), clightStmt(s.Yes), clightStmt(s.No))
	case ir.StmtWhile:
		return node("while", clightExpr(s.Condition), clightStmt(s.Body))
	case ir.StmtBreak:
		return ".break"
	case ir.StmtCall:
		return node("call", showID(s.Dst), showID(s.Func), showList(s.Args, clightExpr))
	case ir.StmtReturn:
		return node("ret", clightExpr(s.Value))
	}
	panic(fmt.Sprintf("unexpected statement %T", s.Case()))
}

func clightProgram(p ir.Program) string {
	functions := showList(p.Functions, func(f ir.Function) string {
		frame := showList(f.Objects, func(object ir.Object) string {
			return fmt.Sprintf("(%s, %d)", showID(object.Name), object.Bytes)
		})
		return fmt.Sprintf("⟨%s, %s, %s, %s⟩",
			showList(f.Params, showID), showList(f.Locals, showID), frame, clightStmt(f.Body))
	})
	return fmt.Sprintf("⟨%s, %s⟩", functions, showID(p.Entry))
}

func cminorExpr(e ir.TargetExpr) string {
	switch e := e.Case().(type) {
	case ir.TargetExprInt:
		return node("int", showWord(e.Word))
	case ir.TargetExprVar:
		return node("var", showID(e.Name))
	case ir.TargetExprAddr:
		return node("addr", showWord(e.Offset))
	case ir.TargetExprOffset:
		return node("offset", cminorExpr(e.Base), cminorExpr(e.Displacement))
	case ir.TargetExprLoad:
		return node("load", cminorExpr(e.Address))
	case ir.TargetExprBin:
		return node("bin", "."+binopNames[e.Op], cminorExpr(e.Left), cminorExpr(e.Right))
	}
	panic(fmt.Sprintf("unexpected expression %T", e.Case()))
}

func cminorStmt(s ir.TargetStmt) string {
	switch s := s.Case().(type) {
	case ir.TargetStmtSkip:
		return ".skip"
	case ir.TargetStmtAssign:
		return node("assign", showID(s.Dst), cminorExpr(s.Value))
	case ir.TargetStmtStore:
		return node("store", cminorExpr(s.Address), cminorExpr(s.Value))
	case ir.TargetStmtSeq:
		return node("seq", cminorStmt(s.First), cminorStmt(s.Second))
	case ir.TargetStmtIf:
		return node("ite", cminorExpr(s.Condition), cminorStmt(s.Yes), cminorStmt(s.No))
	case ir.TargetStmtBlock:
		return node("block", cminorStmt(s.Body))
	case ir.TargetStmtLoop:
		return node("loop", cminorStmt(s.Body))
	case ir.TargetStmtExit:
		return node("exit", showWord(s.Depth))
	case ir.TargetStmtCall:
		return node("call", showID(s.Dst), showID(s.Func), showList(s.Args, cminorExpr))
	case ir.TargetStmtReturn:
		return node("ret", cminorExpr(s.Value))
	}
	panic(fmt.Sprintf("unexpected statement %T", s.Case()))
}

func cminorProgram(p ir.TargetProgram) string {
	functions := showList(p.Functions, func(f ir.TargetFunction) string {
		frame := showWord(f.StackSize)
		return fmt.Sprintf("⟨%s, %s, %s, %s⟩",
			showList(f.Params, showID), showList(f.Locals, showID), frame, cminorStmt(f.Body))
	})
	return fmt.Sprintf("⟨%s, %s⟩", functions, showID(p.Entry))
}
