package e2e

import (
	"bytes"
	"testing"

	"github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/ir"
	"github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/ir/adapter"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

func TestUnalignedFrameClearing(t *testing.T) {
	address := func(offset uint64) ir.TargetExpr {
		return ir.NewTargetExprTargetExprAddr(ir.TargetExprAddr{Offset: offset})
	}
	load := func(offset uint64) ir.TargetExpr {
		return ir.NewTargetExprTargetExprLoad(ir.TargetExprLoad{Address: address(offset)})
	}
	ret := func(value ir.TargetExpr) ir.TargetStmt {
		return ir.NewTargetStmtTargetStmtReturn(ir.TargetStmtReturn{Value: value})
	}
	seq := func(first, second ir.TargetStmt) ir.TargetStmt {
		return ir.NewTargetStmtTargetStmtSeq(ir.TargetStmtSeq{First: first, Second: second})
	}
	const word uint64 = 0xffeeddccbbaa9988
	store := ir.NewTargetStmtTargetStmtStore(ir.TargetStmtStore{
		Address: address(1),
		Value:   ir.NewTargetExprTargetExprInt(ir.TargetExprInt{Word: word}),
	})
	call := ir.NewTargetStmtTargetStmtCall(ir.TargetStmtCall{Dst: "result", Func: adapter.PositionalID(1)})
	sum := ir.NewTargetExprTargetExprBin(ir.TargetExprBin{
		Op: ir.Add, Left: load(1), Right: ir.NewTargetExprTargetExprVar(ir.TargetExprVar{Name: "result"}),
	})
	caller := ir.TargetFunction{Locals: lean.Cons(ir.ID("result"), lean.Nil[ir.ID]()),
		StackSize: 9, Body: seq(store, seq(call, ret(sum)))}
	callee := ir.TargetFunction{StackSize: 8, Body: ret(load(0))}
	module := instantiate(t, ir.TargetProgram{
		Functions: lean.Cons(caller, lean.Cons(callee, lean.Nil[ir.TargetFunction]())),
		Entry:     adapter.PositionalID(0),
	}, 17, "unaligned-frame")
	memory := module.Memory()
	// The callee's 8-byte frame straddles three aligned words. The byte
	// immediately after the live frames must survive the clearing operation.
	if !memory.Write(9, bytes.Repeat([]byte{0xab}, 9)) {
		t.Fatal("seed Wasm memory")
	}
	results, err := module.ExportedFunction("unaligned-frame").Call(t.Context())
	if err != nil || len(results) != 1 || results[0] != word {
		t.Fatalf("caller word plus cleared callee word: %v, %v, want [%x]", results, err, word)
	}
	found, ok := memory.Read(9, 9)
	want := []byte{0, 0, 0, 0, 0, 0, 0, 0, 0xab}
	if !ok || !bytes.Equal(found, want) {
		t.Fatalf("unaligned frame bytes %x, want %x", found, want)
	}
}
