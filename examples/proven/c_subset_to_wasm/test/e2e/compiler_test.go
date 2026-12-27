package e2e

import (
	"os"
	"path/filepath"
	"testing"

	"github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/backend"
	"github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/frontend"
	"github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/ir"
	"github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/ir/adapter"
	"github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/clight2cminor"
	"github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/cminor2wasm"
	"github.com/tetratelabs/wazero"
	"github.com/tetratelabs/wazero/api"
)

func instantiate(t *testing.T, cminor ir.TargetProgram, budget uint64, export string) api.Module {
	t.Helper()
	compiled := cminor2wasm.Lower(cminor, adapter.FunctionIDs(cminor), budget, export)
	if !compiled.IsSome() {
		t.Fatal("Cminor lowering failed")
	}
	binary, err := backend.Encode(compiled.UnwrapOr(cminor2wasm.Program{}))
	if err != nil {
		t.Fatalf("encode Wasm: %v", err)
	}
	ctx := t.Context()
	rt := wazero.NewRuntime(ctx)
	t.Cleanup(func() {
		if err := rt.Close(ctx); err != nil {
			t.Errorf("close Wasm runtime: %v", err)
		}
	})
	module, err := rt.Instantiate(ctx, binary)
	if err != nil {
		t.Fatalf("instantiate Wasm module: %v", err)
	}
	return module
}

func TestNativeC(t *testing.T) {
	tests := []struct {
		name, entry, export string
		budget              uint64
		inputs              []int64
	}{
		{"fibonacci", "fib", "recursive-fibonacci", 80, []int64{10, 10, 1, 0, 10, 2, 8}},
		{"binary_search", "search", "search_i64", 56, []int64{-9, -2, 0, 3, 11, 35, 72, -10, 2, 73}},
		{"matrix", "matrix", "矩陣", 96, []int64{-3, 0, 2, 8}},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			source, err := os.ReadFile(filepath.Join("testdata", test.name+".c"))
			if err != nil {
				t.Fatal(err)
			}
			clight, err := frontend.Parse(string(source), test.entry)
			if err != nil {
				t.Fatalf("parse C: %v", err)
			}
			module := instantiate(t, clight2cminor.Lower(clight), test.budget, test.export)
			entry := module.ExportedFunction(test.export)
			if entry == nil {
				t.Fatalf("missing function export %q", test.export)
			}
			expected := nativeOracle(t, string(source), test.entry, test.inputs)
			var results []int64
			for i, input := range test.inputs {
				got, err := entry.Call(t.Context(), uint64(input))
				if err != nil {
					t.Fatalf("%s(%d) failed on call %d: %v", test.entry, input, i+1, err)
				}
				if len(got) != 1 || int64(got[0]) != expected[i] {
					t.Fatalf("%s(%d) returned %v, native C returned %d", test.entry, input, got, expected[i])
				}
				if test.name == "fibonacci" {
					if input == 10 && got[0] != 55 {
						t.Fatalf("fib(10) returned %d, want 55", got[0])
					}
					base, ok := module.Memory().ReadUint64Le(0)
					if !ok || base != uint64(input) {
						t.Fatalf("fib(%d) did not reuse frame at byte zero, found %d", input, base)
					}
				}
				results = append(results, int64(got[0]))
			}
			t.Logf("%s%v = %v in native C and wazero", test.entry, test.inputs, results)
		})
	}
}
