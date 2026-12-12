package gocompcert_test

import (
	"context"
	"testing"

	"github.com/tetratelabs/wazero"
)

func TestWazeroSmoke(t *testing.T) {
	ctx := t.Context()
	runtime := wazero.NewRuntime(ctx)
	t.Cleanup(func() {
		if err := runtime.Close(context.WithoutCancel(ctx)); err != nil {
			t.Errorf("close runtime: %v", err)
		}
	})

	// (module (func (export "answer") (result i64) i64.const 42))
	wasm := []byte{
		0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, // magic and version
		0x01, 0x05, 0x01, 0x60, 0x00, 0x01, 0x7e, // type
		0x03, 0x02, 0x01, 0x00, // function
		0x07, 0x0a, 0x01, 0x06, 'a', 'n', 's', 'w', 'e', 'r', 0x00, 0x00, // export
		0x0a, 0x06, 0x01, 0x04, 0x00, 0x42, 0x2a, 0x0b, // code
	}
	module, err := runtime.Instantiate(ctx, wasm)
	if err != nil {
		t.Fatalf("instantiate Wasm module: %v", err)
	}
	answer := module.ExportedFunction("answer")
	if answer == nil {
		t.Fatal("Wasm module does not export answer")
	}
	results, err := answer.Call(ctx)
	if err != nil {
		t.Fatalf("call answer: %v", err)
	}
	if len(results) != 1 || results[0] != 42 {
		t.Fatalf("answer returned %v, want [42]", results)
	}
}
