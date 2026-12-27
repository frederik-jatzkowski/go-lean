package cminor2wasm

import (
	"github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/ir"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

const (
	cursor      uint64 = 0
	limit       uint64 = 1
	lane        uint64 = 2
	wordAddress uint64 = 3
	wordValue   uint64 = 4
)

func local(index uint64) Code {
	return instruction(LocalGet, index)
}

func constant(value uint64) Code {
	return typed(Const, I32, value)
}

func laneIs(value uint64) Code {
	return seq3(local(lane), constant(value), binary(I32, ir.Eq))
}

// Replace just the selected byte of an aligned 32-bit word. This handles
// frames of any byte size without writing into a neighboring activation,
// using only the load/store widths admitted by the frozen Wasm fragment.
func clearLane(factor uint64) Code {
	extract := seq4(local(wordValue), constant(factor), binary(I32, ir.DivU), constant(256))
	mask := seq4(extract, binary(I32, ir.RemU), constant(factor), binary(I32, ir.Mul))
	return seq4(seq(local(wordAddress), local(wordValue)), mask, binary(I32, ir.Sub), typed(Store, I32, 0))
}

func clearByte() Code {
	remainder := seq4(local(cursor), constant(4), binary(I32, ir.RemU), instruction(LocalTee, lane))
	align := seq4(local(cursor), remainder, binary(I32, ir.Sub), instruction(LocalTee, wordAddress))
	read := seq3(align, typed(Load, I32, 0), instruction(LocalSet, wordValue))
	clear := seq(laneIs(0), branch(clearLane(1),
		seq(laneIs(1), branch(clearLane(256),
			seq(laneIs(2), branch(clearLane(65536), clearLane(16777216)))))))
	return seq(read, clear)
}

// clearFrame is function zero, with i32 parameters [start, end).
func clearFrame() Function {
	done := seq4(local(cursor), local(limit), binary(I32, ir.Eq), instruction(BranchIf, 1))
	advance := seq4(local(cursor), constant(1), binary(I32, ir.Add), instruction(LocalSet, cursor))
	return Function{
		Params: lean.Cons(I32, lean.Cons(I32, lean.Nil[Type]())),
		Locals: lean.Cons(I32, lean.Cons(I32, lean.Cons(I32, lean.Nil[Type]()))),
		Result: lean.None[Type](),
		Body:   block(loop(seq4(done, clearByte(), advance, instruction(Branch, 0)))),
	}
}
