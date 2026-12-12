# C subset to WebAssembly

This example compiles a small, integer-only C subset through Clight and Cminor to WebAssembly. It supports `long long` arithmetic, local arrays and pointers, loops, and direct calls including recursion. The CLI writes a Wasm binary and can invoke a named export with wazero.

Both lowering passes are written in Go. Lean checks forward simulations for the generated models and composes them in [`MainTheorem.end_to_end_correct`](test/lean_composition/MainTheorem.lean). For safe source executions within the live stack budget and with representable Wasm indices, the modeled export preserves 64-bit results and divergence. The C parser, binary encoder, and wazero runtime are exercised by end-to-end comparisons with native C.

The example has its own Go module, pinned go-lean dependency, and Lake workspace. Run its setup from a go-lean checkout when you want to build it.

## Try it out

Install Go 1.26 or later and put Elan and Lake on your PATH. From the root of a go-lean checkout, run one of these blocks. The first run downloads the pinned dependencies and Lean toolchain as needed.

**POSIX shell**

```sh
cd examples/proven/c_subset_to_wasm
export GOWORK=off
go tool go-lean setup
go tool go-lean generate ./...
go tool go-lean transpile ./...
lake build
go run ./cmd/c2wasm -entry fib -run -arg 10 -o fib.wasm test/e2e/testdata/fibonacci.c
```

**PowerShell**

```powershell
Set-Location examples/proven/c_subset_to_wasm
$env:GOWORK = 'off'
go tool go-lean setup
go tool go-lean generate ./...
go tool go-lean transpile ./...
lake build
go run ./cmd/c2wasm -entry fib -run -arg 10 -o fib.wasm test/e2e/testdata/fibonacci.c
```

The final command writes `fib.wasm` and prints `55`. To emit the binary without running it, omit `-run` and `-arg 10`.

For the full differential suite, run `go test -count=1 ./...` from the example directory after setup. The native comparisons require a C compiler such as GCC, Clang, or MSVC.
