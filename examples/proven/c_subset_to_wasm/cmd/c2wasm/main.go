package main

import (
	"context"
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strconv"
	"strings"

	"github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/backend"
	"github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/frontend"
	"github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/ir/adapter"
	"github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/clight2cminor"
	"github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/cminor2wasm"
	"github.com/tetratelabs/wazero"
)

func main() {
	if err := execute(context.Background(), os.Args[1:], os.Stdout, os.Stderr); err != nil {
		if err == flag.ErrHelp {
			return
		}
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}

func execute(ctx context.Context, args []string, output, diagnostics io.Writer) error {
	flags := flag.NewFlagSet("c2wasm", flag.ContinueOnError)
	flags.SetOutput(diagnostics)
	flags.Usage = func() {
		fmt.Fprintln(diagnostics, "Usage: c2wasm [options] input.c")
		flags.PrintDefaults()
	}
	destination := flags.String("o", "", "output .wasm file (defaults to input with .wasm extension)")
	entry := flags.String("entry", "main", "C function to compile as the entry point")
	export := flags.String("export", "", "Wasm export name (defaults to the entry name)")
	budget := flags.Uint64("stack", 65536, "shadow stack budget in bytes")
	run := flags.Bool("run", false, "invoke the compiled export with wazero")
	var inputs []uint64
	flags.Func("arg", "signed decimal i64 argument (repeat in parameter order)", func(value string) error {
		n, err := strconv.ParseInt(value, 10, 64)
		if err == nil {
			inputs = append(inputs, uint64(n))
		}
		return err
	})
	// Accept the usual compiler invocation with the input before its options.
	if len(args) > 1 && !strings.HasPrefix(args[0], "-") {
		args = append(append([]string(nil), args[1:]...), args[0])
	}
	if err := flags.Parse(args); err != nil {
		return err
	}
	if flags.NArg() != 1 {
		flags.Usage()
		return fmt.Errorf("expected exactly one input .c file")
	}
	if len(inputs) > 0 && !*run {
		return fmt.Errorf("-arg requires -run")
	}
	input := flags.Arg(0)
	if *export == "" {
		*export = *entry
	}
	if *destination == "" {
		*destination = strings.TrimSuffix(input, filepath.Ext(input)) + ".wasm"
	}
	if sameFile(input, *destination) {
		return fmt.Errorf("output must differ from the input file")
	}
	module, err := compile(input, *entry, *export, *budget)
	if err != nil {
		return err
	}
	if err := os.WriteFile(*destination, module, 0666); err != nil {
		return fmt.Errorf("write Wasm: %w", err)
	}
	if *run {
		return invoke(ctx, module, *export, inputs, output)
	}
	return nil
}

func sameFile(input, output string) bool {
	left, leftErr := os.Stat(input)
	right, rightErr := os.Stat(output)
	return leftErr == nil && rightErr == nil && os.SameFile(left, right)
}

func compile(path, entry, export string, budget uint64) ([]byte, error) {
	if budget >= 1<<32 {
		return nil, fmt.Errorf("shadow stack budget must be below 2^32 bytes")
	}
	source, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	clight, err := frontend.Parse(string(source), entry)
	if err != nil {
		return nil, fmt.Errorf("parse %s: %w", path, err)
	}
	cminor := clight2cminor.Lower(clight)
	wasm := cminor2wasm.Lower(cminor, adapter.FunctionIDs(cminor), budget, export)
	if !wasm.IsSome() {
		return nil, fmt.Errorf("could not lower entry %q to Wasm", entry)
	}
	return backend.Encode(wasm.UnwrapOr(cminor2wasm.Program{}))
}

func invoke(ctx context.Context, binary []byte, export string, args []uint64, output io.Writer) error {
	runtime := wazero.NewRuntime(ctx)
	defer runtime.Close(context.WithoutCancel(ctx))
	module, err := runtime.Instantiate(ctx, binary)
	if err != nil {
		return fmt.Errorf("instantiate Wasm: %w", err)
	}
	entry := module.ExportedFunction(export)
	if entry == nil {
		return fmt.Errorf("Wasm export %q is missing", export)
	}
	result, err := entry.Call(ctx, args...)
	if err != nil {
		return fmt.Errorf("call Wasm export %q: %w", export, err)
	}
	if len(result) != 1 {
		return fmt.Errorf("Wasm export %q returned %d results, expected one", export, len(result))
	}
	_, err = fmt.Fprintln(output, int64(result[0]))
	return err
}
