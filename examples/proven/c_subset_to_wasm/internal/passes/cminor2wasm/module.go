package cminor2wasm

import (
	"github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/ir"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

const maxStackBudget uint64 = 4294967295
const pageSize uint64 = 65536

type pageAllocation struct {
	Budget, Capacity, Pages uint64
}

func pageStep(_ uint, s pageAllocation) lean.FoldControl[pageAllocation] {
	if s.Capacity >= s.Budget {
		return lean.FoldControl[pageAllocation]{State: s, Stop: true}
	}
	return lean.FoldControl[pageAllocation]{
		State: pageAllocation{Budget: s.Budget, Capacity: s.Capacity + pageSize, Pages: s.Pages + 1},
		Stop:  false,
	}
}

func pages(budget uint64) uint64 {
	result := lean.FoldNUntil(65536, pageAllocation{Budget: budget, Capacity: 0, Pages: 0}, pageStep)
	return result.State.Pages
}

func growFrame(stackBase, stackSize, budget uint64) Code {
	end := seq4(instruction(GlobalGet, 0), instruction(Extend, 0),
		typed(Const, I64, stackSize), binary(I64, ir.Add))
	guard := seq4(end, typed(Const, I64, budget), binary(I64, ir.LeU),
		branch(Code{}, instruction(Unreachable, 0)))
	// The i32 end is staged in the global before the zeroing helper runs.
	// Keep the incoming pointer in its own local throughout the activation.
	setEnd := seq3(end, instruction(Wrap, 0), instruction(GlobalSet, 0))
	clear := seq3(instruction(LocalGet, stackBase), instruction(GlobalGet, 0), instruction(Call, 0))
	return seq4(seq(instruction(GlobalGet, 0), instruction(LocalSet, stackBase)), guard, setEnd, clear)
}

func emitFunction(f ir.TargetFunction, functions lean.OrderedMap[ir.ID, signature], budget uint64) Function {
	params := lean.FoldList(f.Params, localLayout{Names: lean.OrderedMap[ir.ID, uint64]{}, Next: 0, Types: lean.List[Type]{}}, addLocal)
	locals := lean.FoldList(f.Locals,
		localLayout{Names: params.Names, Next: params.Next, Types: lean.List[Type]{}}, addLocal)
	// All source locals have the same type. The extra i32 preserves the
	// activation base independently of nested calls through the same global.
	localTypes := lean.FoldList(locals.Types, lean.Cons(I32, lean.Nil[Type]()), prependType)
	if f.StackSize > budget {
		return Function{Params: params.Types, Locals: localTypes,
			Result: lean.Some(I64), Body: instruction(Unreachable, 0)}
	}
	ctx := context{Locals: locals.Names, Labels: lean.List[bool]{}, StackBase: locals.Next, Functions: functions}
	return Function{
		Params: params.Types, Locals: localTypes, Result: lean.Some(I64),
		Body: seq3(growFrame(locals.Next, f.StackSize, budget), emitStmt(f.Body, ctx), instruction(Unreachable, 0)),
	}
}

func prependType(ty Type, rest lean.List[Type]) lean.List[Type] {
	return lean.Cons(ty, rest)
}

type functionIndex struct {
	IDs       lean.Array[ir.ID]
	Next      uint
	WasmIndex uint64
	Functions lean.OrderedMap[ir.ID, signature]
}

func countID(_ ir.ID, count uint64) uint64 {
	return count + 1
}

func indexFunction(f ir.TargetFunction, index functionIndex) functionIndex {
	id := index.IDs.Get(index.Next).UnwrapOr("")
	sig := signature{Index: index.WasmIndex, Params: lean.FoldList(f.Params, 0, countID)}
	return functionIndex{IDs: index.IDs, Next: index.Next + 1, WasmIndex: index.WasmIndex + 1, Functions: index.Functions.Insert(id, sig)}
}

type compiledFunctions struct {
	Functions lean.OrderedMap[ir.ID, signature]
	Budget    uint64
	Reversed  lean.List[Function]
}

func compileFunction(f ir.TargetFunction, s compiledFunctions) compiledFunctions {
	compiled := emitFunction(f, s.Functions, s.Budget)
	return compiledFunctions{Functions: s.Functions, Budget: s.Budget, Reversed: lean.Cons(compiled, s.Reversed)}
}

func prependFunction(f Function, rest lean.List[Function]) lean.List[Function] {
	return lean.Cons(f, rest)
}

// Lower emits the named source entry. The IDs array contains the canonical
// positional byte strings for the source functions, in declaration order.
//
//golean:export
func Lower(p ir.TargetProgram, ids lean.Array[ir.ID], budget uint64, name string) lean.Option[Program] {
	if budget > maxStackBudget {
		return lean.None[Program]()
	}
	index := lean.FoldList(p.Functions, functionIndex{IDs: ids, Next: 0, WasmIndex: 1, Functions: lean.OrderedMap[ir.ID, signature]{}}, indexFunction)
	if ids.Size() != index.Next {
		return lean.None[Program]()
	}
	entry := index.Functions.Find(p.Entry)
	if !entry.IsSome() {
		return lean.None[Program]()
	}
	compiled := lean.FoldList(p.Functions, compiledFunctions{
		Functions: index.Functions, Budget: budget, Reversed: lean.List[Function]{},
	}, compileFunction)
	functions := lean.FoldList(compiled.Reversed, lean.List[Function]{}, prependFunction)
	return lean.Some(Program{
		Functions: lean.Cons(clearFrame(), functions), ExportName: name,
		ExportIndex: entry.UnwrapOr(signature{Index: 0, Params: 0}).Index, MemoryPages: pages(budget),
	})
}
