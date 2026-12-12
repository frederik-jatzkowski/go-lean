# C subset to WebAssembly

Compile a recursive C function to WebAssembly, call it by name, and check a Lean proof for the two compiler passes that produce it. This example is a partial port of CompCert’s intermediate-language pipeline, written in Go and targeted at integer-only Wasm.

## What you can compile

Start with Fibonacci using only scalar locals. The recursive calls are assigned to variables because this C subset supports calls as whole initializers and assignment right-hand sides.

```c
long long fib(long long n) {
    if (n <= 1) {
        return n;
    }
    long long first = fib(n - 1);
    long long second = fib(n - 2);
    return first + second;
}
```

The [Fibonacci fixture](test/e2e/testdata/fibonacci.c) adds an address-taken local to exercise stack memory. Reading `*keep` after a recursive call checks that the caller can still access its saved value. Both versions return `55` for `fib(10)`.

```c
long long fib(long long n) {
    long long saved = n;
    long long *keep = &saved;
    if (n <= 1) {
        return *keep;
    }
    long long second = fib(n - 2);
    long long first = fib(*keep - 1);
    return first + second + (*keep - n);
}
```

Fixed-size local arrays and loops are also supported. This function returns `42` and can be saved as `sum.c` for the same CLI.

```c
long long main(void) {
    long long values[3];
    values[0] = 10;
    values[1] = 12;
    values[2] = 20;
    long long i = 0;
    long long total = 0;
    while (i < 3) {
        total = total + values[i];
        i = i + 1;
    }
    return total;
}
```

## How it relates to CompCert

CompCert uses Clight to separate expression evaluation from side effects, then passes through Csharpminor on its way to Cminor, where stack allocation is explicit. The upstream compiler continues through more intermediate languages to native assembly. [CompCert pass documentation](https://compcert.org/doc/)

This example reimplements simplified, integer-only versions of Clight and Cminor. Its first pass combines the structured control and stack-layout work into one lowering. Its second pass targets Wasm directly from Cminor.

We chose this subset to keep the arithmetic model small while exercising the parts of lowering that need careful proofs. A single 64-bit integer type maps directly to Wasm `i64` and avoids mixed-width C conversions. Loops and recursion still require correct branch targets and call frames, and pointers to locals and arrays require the compiler to preserve memory accesses when it packs those objects into Wasm linear memory.

| Pass | What it does |
| --- | --- |
| Clight → Cminor | Packs address-taken locals and arrays into stack frames and lowers `while` and `break` to blocks, loops, and exits. |
| Cminor → Wasm | Maps scalars to Wasm locals and addressable objects to linear memory. It resolves branch depths, clears new stack frames, and restores the stack pointer on return. |

## What Lean checks

go-lean generates Lean models from the two Go lowering passes. The proofs show how each source step is matched by the target, and [`MainTheorem.end_to_end_correct`](test/lean_composition/MainTheorem.lean) composes them through invocation of a named Wasm export. For safe source executions within the live stack budget and with representable Wasm indices, the modeled export preserves 64-bit results and divergence.

The proof starts at modeled Clight and ends at modeled Wasm. End-to-end tests exercise the C parser, binary encoder, and wazero by comparing Fibonacci, binary search, and matrix multiplication with native C.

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

To run the scalar Fibonacci version, save it as `fib.c` and substitute `fib.c` for the fixture path in the final command.

To run the array example, save it as `sum.c` in the example directory and run `go run ./cmd/c2wasm -run sum.c`. The CLI uses `main` by default, writes `sum.wasm`, and prints `42`.

For the full differential suite, run `go test -count=1 ./...` from the example directory after setup. The native comparisons require a C compiler such as GCC, Clang, or MSVC.
