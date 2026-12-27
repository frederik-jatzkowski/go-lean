// Package cminor2wasm emits a structured Wasm module from Cminor.
//
//golean:verify:import internal.passes.cminor2wasm.lean.Spec
//golean:verify:import internal.ir.Termination
//golean:generate:enum Code { Empty default, Sequence, Block, Loop, If, Instruction }
package cminor2wasm

import (
	"github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/ir"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

type Empty struct{}
type Sequence struct{ First, Second Code }
type Block struct{ Body Code }
type Loop struct{ Body Code }
type If struct{ Yes, No Code }

type Type uint8

const (
	I32 Type = iota
	I64
)

type Opcode uint8

const (
	Unreachable Opcode = iota
	Const
	Binary
	Eqz
	Wrap
	Extend
	LocalGet
	LocalSet
	LocalTee
	GlobalGet
	GlobalSet
	Load
	Store
	Branch
	BranchIf
	Call
	Return
)

type Instruction struct {
	Op    Opcode
	Type  Type
	Binop ir.Binop
	Arg   uint64
}

func instruction(op Opcode, arg uint64) Code {
	return NewCodeInstruction(Instruction{Op: op, Type: I32, Binop: ir.Add, Arg: arg})
}

func typed(op Opcode, ty Type, arg uint64) Code {
	return NewCodeInstruction(Instruction{Op: op, Type: ty, Binop: ir.Add, Arg: arg})
}

func binary(ty Type, op ir.Binop) Code {
	return NewCodeInstruction(Instruction{Op: Binary, Type: ty, Binop: op, Arg: 0})
}

func seq(first, second Code) Code {
	return NewCodeSequence(Sequence{First: first, Second: second})
}

func seq3(a, b, c Code) Code {
	return seq(a, seq(b, c))
}

func seq4(a, b, c, d Code) Code {
	return seq(a, seq3(b, c, d))
}

func block(body Code) Code {
	return NewCodeBlock(Block{Body: body})
}

func loop(body Code) Code {
	return NewCodeLoop(Loop{Body: body})
}

func branch(yes, no Code) Code {
	return NewCodeIf(If{Yes: yes, No: no})
}

type Function struct {
	Params, Locals lean.List[Type]
	Result         lean.Option[Type]
	Body           Code
}

// Program has one zero-initialized memory, one mutable i32 stack pointer at
// global index zero, and one named function export.
type Program struct {
	Functions                lean.List[Function]
	ExportName               string
	ExportIndex, MemoryPages uint64
}
