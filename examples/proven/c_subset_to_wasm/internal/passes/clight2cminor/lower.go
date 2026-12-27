// Package clight2cminor lowers Clight object addresses and loop control.
//
//golean:verify:import internal.passes.clight2cminor.lean.Spec
//golean:verify:import internal.ir.Termination
package clight2cminor

import (
	"github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/ir"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

type frameLayout struct {
	Offsets lean.OrderedMap[ir.ID, uint64]
	Size    uint64
}

// The source allocates objects in declaration order. Preserve the first
// binding even for duplicate names, which the source rejects on entry.
func placeObject(object ir.Object, frame frameLayout) frameLayout {
	offsets := frame.Offsets
	if offsets.Contains(object.Name) {
		return frameLayout{Offsets: offsets, Size: frame.Size + object.Bytes}
	}
	return frameLayout{Offsets: offsets.Insert(object.Name, frame.Size), Size: frame.Size + object.Bytes}
}

//golean:termination:by sizeOf expr
func lowerExpr(expr ir.Expr, layout frameLayout) ir.TargetExpr {
	switch e := expr.Case().(type) {
	case ir.ExprInt:
		return ir.NewTargetExprTargetExprInt(ir.TargetExprInt{Word: e.Word})
	case ir.ExprVar:
		return ir.NewTargetExprTargetExprVar(ir.TargetExprVar{Name: e.Name})
	case ir.ExprAddr:
		// Missing addresses can appear in dead code. An executed source
		// lookup must resolve for the invocation to be safe.
		return ir.NewTargetExprTargetExprAddr(ir.TargetExprAddr{Offset: layout.Offsets.Find(e.Base).UnwrapOr(0)})
	case ir.ExprOffset:
		return ir.NewTargetExprTargetExprOffset(ir.TargetExprOffset{
			Base: lowerExpr(e.Base, layout), Displacement: lowerExpr(e.Displacement, layout),
		})
	case ir.ExprLoad:
		return ir.NewTargetExprTargetExprLoad(ir.TargetExprLoad{Address: lowerExpr(e.Address, layout)})
	case ir.ExprBin:
		return ir.NewTargetExprTargetExprBin(ir.TargetExprBin{
			Op: e.Op, Left: lowerExpr(e.Left, layout), Right: lowerExpr(e.Right, layout),
		})
	}
	return ir.TargetExpr{}
}

type arguments struct {
	Layout   frameLayout
	Reversed lean.List[ir.TargetExpr]
}

func lowerArgument(expr ir.Expr, args arguments) arguments {
	return arguments{Layout: args.Layout, Reversed: lean.Cons(lowerExpr(expr, args.Layout), args.Reversed)}
}

func prependArgument(expr ir.TargetExpr, rest lean.List[ir.TargetExpr]) lean.List[ir.TargetExpr] {
	return lean.Cons(expr, rest)
}

func lowerArguments(args lean.List[ir.Expr], layout frameLayout) lean.List[ir.TargetExpr] {
	lowered := lean.FoldList(args, arguments{Layout: layout, Reversed: lean.Nil[ir.TargetExpr]()}, lowerArgument)
	return lean.FoldList(lowered.Reversed, lean.Nil[ir.TargetExpr](), prependArgument)
}

// A lowered while introduces exactly one exit scope. Neither sequences
// nor conditionals introduce a scope, so a break targets depth zero.
func lowerBreak() ir.TargetStmt {
	return ir.NewTargetStmtTargetStmtExit(ir.TargetStmtExit{Depth: 0})
}

func lowerWhile(condition ir.TargetExpr, body ir.TargetStmt) ir.TargetStmt {
	branch := ir.NewTargetStmtTargetStmtIf(ir.TargetStmtIf{Condition: condition, Yes: body, No: lowerBreak()})
	loop := ir.NewTargetStmtTargetStmtLoop(ir.TargetStmtLoop{Body: branch})
	return ir.NewTargetStmtTargetStmtBlock(ir.TargetStmtBlock{Body: loop})
}

//golean:termination:by sizeOf stmt
func lowerStmt(stmt ir.Stmt, layout frameLayout) ir.TargetStmt {
	switch s := stmt.Case().(type) {
	case ir.StmtSkip:
		return ir.CminorSkip()
	case ir.StmtAssign:
		return ir.NewTargetStmtTargetStmtAssign(ir.TargetStmtAssign{Dst: s.Dst, Value: lowerExpr(s.Value, layout)})
	case ir.StmtStore:
		return ir.NewTargetStmtTargetStmtStore(ir.TargetStmtStore{Address: lowerExpr(s.Address, layout), Value: lowerExpr(s.Value, layout)})
	case ir.StmtSeq:
		return ir.NewTargetStmtTargetStmtSeq(ir.TargetStmtSeq{First: lowerStmt(s.First, layout), Second: lowerStmt(s.Second, layout)})
	case ir.StmtIf:
		return ir.NewTargetStmtTargetStmtIf(ir.TargetStmtIf{
			Condition: lowerExpr(s.Condition, layout), Yes: lowerStmt(s.Yes, layout), No: lowerStmt(s.No, layout),
		})
	case ir.StmtWhile:
		return lowerWhile(lowerExpr(s.Condition, layout), lowerStmt(s.Body, layout))
	case ir.StmtBreak:
		return lowerBreak()
	case ir.StmtCall:
		return ir.NewTargetStmtTargetStmtCall(ir.TargetStmtCall{Dst: s.Dst, Func: s.Func, Args: lowerArguments(s.Args, layout)})
	case ir.StmtReturn:
		return ir.NewTargetStmtTargetStmtReturn(ir.TargetStmtReturn{Value: lowerExpr(s.Value, layout)})
	}
	return ir.TargetStmt{}
}

func lowerFunction(function ir.Function, rest lean.List[ir.TargetFunction]) lean.List[ir.TargetFunction] {
	frame := lean.FoldList(function.Objects, frameLayout{Offsets: lean.OrderedMap[ir.ID, uint64]{}, Size: 0}, placeObject)
	result := ir.TargetFunction{
		Params: function.Params, Locals: function.Locals,
		StackSize: frame.Size, Body: lowerStmt(function.Body, frame),
	}
	return lean.Cons(result, rest)
}

func prependFunction(function ir.TargetFunction, rest lean.List[ir.TargetFunction]) lean.List[ir.TargetFunction] {
	return lean.Cons(function, rest)
}

// Lower translates the program's object references and structured loops.
// Frames in reachable functions must fit in a uint64 byte count.
//
//golean:export
func Lower(program ir.Program) ir.TargetProgram {
	reversed := lean.FoldList(program.Functions, lean.Nil[ir.TargetFunction](), lowerFunction)
	return ir.TargetProgram{
		Functions: lean.FoldList(reversed, lean.Nil[ir.TargetFunction](), prependFunction),
		Entry:     program.Entry,
	}
}
