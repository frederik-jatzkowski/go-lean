package cminor2wasm

import (
	"github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/ir"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

type localLayout struct {
	Names lean.OrderedMap[ir.ID, uint64]
	Next  uint64
	Types lean.List[Type]
}

func addLocal(name ir.ID, loc localLayout) localLayout {
	return localLayout{Names: loc.Names.Insert(name, loc.Next), Next: loc.Next + 1, Types: lean.Cons(I64, loc.Types)}
}

type context struct {
	Locals    lean.OrderedMap[ir.ID, uint64]
	Labels    lean.List[bool]
	StackBase uint64
	Functions lean.OrderedMap[ir.ID, signature]
}

func withLabel(ctx context, isBlock bool) context {
	return context{
		Locals: ctx.Locals, Labels: lean.Cons(isBlock, ctx.Labels), StackBase: ctx.StackBase,
		Functions: ctx.Functions,
	}
}

type targetLabel struct {
	Remaining, Depth uint64
}

func scanLabel(isBlock bool, label targetLabel) lean.FoldControl[targetLabel] {
	if isBlock && label.Remaining == 0 {
		return lean.FoldControl[targetLabel]{State: label, Stop: true}
	}
	if isBlock {
		return lean.FoldControl[targetLabel]{
			State: targetLabel{Remaining: label.Remaining - 1, Depth: label.Depth + 1}, Stop: false,
		}
	}
	return lean.FoldControl[targetLabel]{
		State: targetLabel{Remaining: label.Remaining, Depth: label.Depth + 1}, Stop: false,
	}
}

func emitExit(depth uint64, labels lean.List[bool]) Code {
	label := lean.FoldListUntil(labels, targetLabel{Remaining: depth, Depth: 0}, scanLabel)
	if label.Stop {
		return instruction(Branch, label.State.Depth)
	}
	return instruction(Unreachable, 0)
}

func variable(name ir.ID, ctx context, op Opcode) Code {
	index := ctx.Locals.Find(name)
	if index.IsSome() {
		return instruction(op, index.UnwrapOr(0))
	}
	return instruction(Unreachable, 0)
}

func emitBinary(op ir.Binop) Code {
	if op >= ir.Eq && op <= ir.LeU {
		return seq(binary(I64, op), instruction(Extend, 0))
	}
	if op <= ir.RemU {
		return binary(I64, op)
	}
	return instruction(Unreachable, 0)
}

// Pointer arithmetic uses the same i64 representation as scalar locals and
// arguments. Only a dereference wraps the computed address to Wasm i32.
//
//golean:termination:by sizeOf expr
func emitExpr(expr ir.TargetExpr, ctx context) Code {
	switch e := expr.Case().(type) {
	case ir.TargetExprInt:
		return typed(Const, I64, e.Word)
	case ir.TargetExprVar:
		return variable(e.Name, ctx, LocalGet)
	case ir.TargetExprAddr:
		return seq4(instruction(LocalGet, ctx.StackBase), instruction(Extend, 0),
			typed(Const, I64, e.Offset), binary(I64, ir.Add))
	case ir.TargetExprOffset:
		return seq3(emitExpr(e.Base, ctx), emitExpr(e.Displacement, ctx), binary(I64, ir.Add))
	case ir.TargetExprLoad:
		return seq3(emitExpr(e.Address, ctx), instruction(Wrap, 0), typed(Load, I64, 0))
	case ir.TargetExprBin:
		return seq3(emitExpr(e.Left, ctx), emitExpr(e.Right, ctx), emitBinary(e.Op))
	}
	return Code{}
}

type arguments struct {
	Context context
	Code    Code
	Count   uint64
}

func emitArgument(expr ir.TargetExpr, args arguments) arguments {
	return arguments{Context: args.Context, Code: seq(args.Code, emitExpr(expr, args.Context)), Count: args.Count + 1}
}

type signature struct {
	Index, Params uint64
}

func emitCall(s ir.TargetStmtCall, ctx context) Code {
	sig := ctx.Functions.Find(s.Func)
	if !sig.IsSome() {
		return instruction(Unreachable, 0)
	}
	found := sig.UnwrapOr(signature{Index: 0, Params: 0})
	args := lean.FoldList(s.Args, arguments{Context: ctx, Code: Code{}, Count: 0}, emitArgument)
	if args.Count != found.Params {
		return instruction(Unreachable, 0)
	}
	return seq3(args.Code, instruction(Call, found.Index), variable(s.Dst, ctx, LocalSet))
}

//golean:termination:by sizeOf stmt
func emitStmt(stmt ir.TargetStmt, ctx context) Code {
	switch s := stmt.Case().(type) {
	case ir.TargetStmtSkip:
		return Code{}
	case ir.TargetStmtAssign:
		return seq(emitExpr(s.Value, ctx), variable(s.Dst, ctx, LocalSet))
	case ir.TargetStmtStore:
		return seq4(emitExpr(s.Address, ctx), instruction(Wrap, 0), emitExpr(s.Value, ctx), typed(Store, I64, 0))
	case ir.TargetStmtSeq:
		return seq(emitStmt(s.First, ctx), emitStmt(s.Second, ctx))
	case ir.TargetStmtIf:
		nested := withLabel(ctx, false)
		return seq3(emitExpr(s.Condition, ctx), typed(Eqz, I64, 0),
			branch(emitStmt(s.No, nested), emitStmt(s.Yes, nested)))
	case ir.TargetStmtBlock:
		return block(emitStmt(s.Body, withLabel(ctx, true)))
	case ir.TargetStmtLoop:
		return loop(seq(emitStmt(s.Body, withLabel(ctx, false)), instruction(Branch, 0)))
	case ir.TargetStmtExit:
		return emitExit(s.Depth, ctx.Labels)
	case ir.TargetStmtCall:
		return emitCall(s, ctx)
	case ir.TargetStmtReturn:
		return seq4(emitExpr(s.Value, ctx), instruction(LocalGet, ctx.StackBase),
			instruction(GlobalSet, 0), instruction(Return, 0))
	}
	return Code{}
}
