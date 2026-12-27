package adapter

import (
	"github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/ir"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

// FunctionIDs supplies the canonical positional ID of each source function.
func FunctionIDs(p ir.TargetProgram) lean.Array[ir.ID] {
	return lean.FoldList(p.Functions, lean.Array[ir.ID]{}, func(_ ir.TargetFunction, ids lean.Array[ir.ID]) lean.Array[ir.ID] {
		return ids.Push(PositionalID(uint64(ids.Size())))
	})
}
