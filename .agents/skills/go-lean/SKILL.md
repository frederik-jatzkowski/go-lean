---
name: go-lean
description: Write and verify strict Go models with go-lean, use curated Lean-like values, and prove package laws over generated Lean definitions.
---

# Verify a Go package

Use Go 1.27.1 or later and install Elan. Run commands from the Go module root. In a consuming module, install the tool and initialize its workspace:

```sh
go get -tool github.com/frederik-jatzkowski/go-lean/cmd/go-lean@latest
go tool go-lean setup
go tool go-lean doctor
go tool go-lean transpile ./pkg
go tool go-lean verify ./pkg
```

In the go-lean repository, use `go run ./cmd/go-lean` in place of `go tool go-lean`. The pinned toolchain is Lean 4.36.0. Use `.`, `./pkg`, `./pkg/...`, or `./...` for package selection. A selected package outside the managed Lake source directories needs a `lean_lib` with a local `srcDir` and a managed roots block. Keep manually maintained roots outside the block.

# Write the modeled Go

Put pure, total decision logic in a separate Go package from I/O and other runtime behavior. A function or method with `//golean:verify` or `//golean:export`, or a package-level verification law, makes the entire package modeled. All active production files and unused declarations must conform. Tests and build-excluded files stay outside the check. Call model definitions directly and keep runtime adapters for operations such as I/O and representation conversion. Every modeled Go function has one unnamed result and a statically resolved call graph. Use named value structs with fully keyed literals, explicit immutable local initializers, `if`, early returns, scalar comparisons, Boolean operators, and integer addition or subtraction. Use integer constants or typed parameters for inputs. Fixed-width Go arithmetic wraps in Lean, and `int` and `uint` follow the Go target architecture. Strings model raw bytes in lexicographic order, and `+` concatenates them.

A modeled package supports boolean, integer, and string scalars, value structs, generated enums, and curated types. Pointers, raw slices and maps, interfaces, function values, reassignment, raw Go loops, recursion without a termination measure, switches outside generated enum dispatch, and user-defined generics are outside the subset. Package variables and `init` functions are also unsupported. Use ordinary Go packages for code that needs these features. Use a curated fold when the complete bounded traversal belongs in the model.

Direct calls to user-defined methods on supported concrete value receivers are modeled as functions with the receiver first. This includes `value.Method(args)` and `Type.Method(value, args)`. Refer to the generated method as `«Type$Method»` in Lean laws. Pointer receivers, implicit dereferences, promoted methods, and stored method values are outside the subset. Methods follow the same directive and single-result rules as functions. Name ordinary functions in dependency contracts.

Use the Go package `github.com/frederik-jatzkowski/go-lean/pkg/lean` for values with Lean counterparts:

| Go | Lean |
| --- | --- |
| `Array[T]`, `ByteArray` | `Array`, `ByteArray` |
| `OrderedMap[K,V]`, `OrderedSet[K]` | `Std.TreeMap`, `Std.TreeSet` |
| `Option[T]`, `List[T]` | `Option`, `List`. `Option.Get()` falls back to the modeled Go zero value |
| `Box[T]` | `Option`, with the modeled Go zero value as the fallback for `Get()` |
| `BitVec` | A width at most 64 paired with a `BitVec` of that width |

Empty curated Go literals have empty Lean models. Updates preserve prior versions. Access outside the bounds yields `None`, and out-of-bounds writes preserve the input. Byte extraction uses clamped half-open bounds. `ListFromSlice`, `ArrayFromSlice`, and `ByteArrayFromBytes` copy a raw Go slice at the boundary. Pass its result into a modeled function. Ordinary Go code reads results with `ToSlice()` on lists, arrays and ordered sets, `ToMap()` on ordered maps, and `ToBytes()` on byte arrays. Modeled code cannot call these. When transferring a Lean statement about arbitrary collection sizes to Go, restrict inputs and intermediates to lengths representable by a Go `int`. Bit indexes count from the least significant bit, and a width above 64 yields `None`.

## Model iteration with folds

| Go helper | Named step signature |
| --- | --- |
| `lean.FoldN(n, initial, step)` | `func(uint, S) S` |
| `lean.FoldNUntil(n, initial, step)` | `func(uint, S) lean.FoldControl[S]` |
| `lean.FoldList(items, initial, step)` | `func(T, S) S` |
| `lean.FoldListUntil(items, initial, step)` | `func(T, S) lean.FoldControl[S]` |

A counted fold visits indices in `[0,n)` in order with a `uint` index. A list fold visits the head first and runs in linear time. An early-stop step returns `lean.FoldControl[S]{State: next, Stop: stop}`. The helper returns the stopping step's state and flag, including when it stops on the last visit. Exhaustion returns the final state with a false flag. Empty inputs return the initial state with no step calls.

Pass a directly named, non-generic function. Put extra inputs in an immutable state record. Closures, method values, and stored callbacks are unsupported. The step participates in the same export and recursion checks as direct calls. A modeled function can call several folds, and a named step can call another fold. A step of `FoldList` or `FoldListUntil` can also call back into the function that folds, see [Traverse recursive types](#traverse-recursive-types).

For arrays and byte arrays, fold over `Size()` and read with `Get(index)`. For a bounded state machine, use `FoldNUntil` with explicit fuel. Extract a pure step from an ordinary Go driver, move reassigned locals into its result state, and call the modeled fold driver from the runtime entry point. Keep I/O and raw representation conversions at the boundary.

Lean unfolds `«fold».count` and `«fold».countUntil` by recursion on a natural count. With zero fuel they return the seed, and a successor first applies the step then recurs with the next index unless the step stopped. `«fold».list` is a left fold with the step arguments flipped. `«fold».listUntil` has empty and cons equations with the same stop rule. `FoldControl[S]` is modeled as `S × Bool`, with `State` and `Stop` as the two projections. Use these equations to induct on the remaining count or list.

## Model generated enums

Declare `//golean:generate:enum Expr { Lit default, Add }` in a package doc comment. Define the payload types in the package and run `go tool go-lean generate` with the package selector before building. Construct variants with `NewExprLit` and `NewExprAdd`, and use an exhaustive type switch on `expr.Case().(type)`. An empty literal or zero-initialized enum selects the default constructor with its Go-zero payload. Lean uses an inductive type directly. Recursive payload records may have direct enum fields or `lean.Box` fields. In a recursive group, with or without an enum, a direct `lean.List`, `lean.Array`, `lean.Option`, `lean.FoldControl`, or `lean.Result` field may also take a named member of the group as a type argument. Keep the default’s zero construction finite.

## Traverse recursive types

Use direct `lean.Box[Record]` fields to define a self-recursive record. Construct a populated box with `lean.NewBox(value)` and an empty box with `lean.Box[Record]{}`. Guard child reads with `IsSome()` before recursing on `Get()`. An empty box returns the Go zero value from `Get()`.

Add `//golean:termination:by sizeOf node` to a directly recursive function with a boxed record parameter named `node`. The measure is a Lean `Nat` expression scoped to the Go entry parameters. For example, use `n.toNat` for an unsigned countdown guarded against underflow. Verification checks that each recursive call decreases the measure. The generated function retains its ordinary modeled result type and exposes its `.eq_def` unfolding equation. In a modeled package, the function is translated even when no other function calls it.

Functions of one package can be mutually recursive if each has a termination directive. Every call within the group must decrease the measure. Guard `Get()` or `UnwrapOr` on a `lean.Option` with `IsSome()`, as with a box. For a list, fold with a step that calls back into the traversal, and use `2 * sizeOf input` for the traversal and `2 * sizeOf item + 1` for a step that passes its item on unchanged. This also works for types from another package and needs no handwritten size lemmas. In proofs, rewrite the generated `«fold».listIn` and `«fold».listUntilIn` with `listIn_eq` and `listUntilIn_eq` to get the ordinary folds.

# Select functions and state laws

Use directives in function or package doc comments with the exact `//golean:` prefix.

| Directive | Purpose |
| --- | --- |
| `//golean:export` | Make the package modeled and permit concrete calls to the annotated function or method from other packages. |
| `//golean:verify name : proposition` | Declare a Lean proposition with a name unique within the package. On a function, method, or package, make the package modeled. Continue it on consecutive `//golean:verify+` lines. |
| `//golean:verify:import Lean.Module` | In a package doc comment, import a Lean module into the generated model and law file. Use one dot-separated module name per directive. |
| `//golean:opaque` | Give Lean the type of a function but hide its body, which can then use any Go. Also permits calls from other packages. |
| `//golean:assume name : proposition` | State a law about an opaque function, using its unqualified Go name. Continue it with `//golean:assume+`. |

Use an opaque function for Go outside the subset, such as `strconv`, loops, maps, or I/O. Its signature must still be modelable. Functions, variables, and types that only opaque functions use are not modeled and need no directive. `opaque` can't be combined with `export`, `verify`, or `termination:by`. Modeled functions and fold steps can call it at any depth.

```go
//golean:opaque
//golean:assume preservesInput : ∀ x : Int64, Mirror x = x
func Mirror(x int64) int64 { /* any Go */ }
```

An assumed law becomes a proposition in `GoLean.«<import path>».Assumptions`, not an axiom. A law that needs it names it as a condition:

```go
//golean:verify matchesInput : GoLean.«example.com/project/worker».Assumptions.preservesInput →
//golean:verify+   ∀ x : Int64, MatchesInput x = true
func MatchesInput(x int64) bool { return worker.Mirror(x) == x }
```

Nothing checks that the Go function satisfies its assumed laws. Keep them narrow, and state separately why the runtime behavior meets them. Use `//golean:verify:import` for Lean modules referenced only in proposition text. See [assumed_worker](../../../examples/proven/assumed_worker/assumed_worker.go).

Concrete cross-package calls use the dependency's generated model. Export each called function and import the dependency's verification module from a handwritten proof to reuse its `Checked` theorems. See [clamp_import](../../../examples/proven/clamp_import/clamp_import_proofs.lean).

Package laws can use any generated definition, including unmarked operations, named records, constants, and abbreviations for supported scalar types and aliases. Imported specifications must load independently of the model that uses them and its proof and verification modules. Put handwritten specification roots outside the managed Lake block.

# Discharge proof obligations

Generation puts the model and formal laws in `<package>.lean`. Packages with laws also get separate proof and verification modules. Edit only the handwritten `<package>_proofs.lean` companion. Generation creates it on the first run and preserves it thereafter. Use the namespace `GoLean.«full/go/import/path».Proofs` and one theorem `theorem lawName : Laws.lawName` per obligation. State laws independently of the implementation wherever possible. Verification checks theorem types and axiom dependencies. Replace every scaffold `sorry` with a proof.

For a state machine, prove that the generated step preserves an invariant, then induct on histories from the initial state. Put observations such as accepting a move or reaching a goal in the law. The [grid game proof](../../../examples/proven/grid_game/grid_game_proofs.lean) covers all finite move histories in bounded and wrapping modes. Run verification again after changing a Go implementation or a proof.

# Best Practices

State the feature's requirements directly in `//golean:verify` directives by default. Use clear propositions about which inputs are valid, which outcomes are required, and what must be rejected. Include observable details such as diagnostic precedence when the requirements call for them.

Use an independent Lean specification module when the set of propositions is too broad to read comfortably in Go comments, for example when several laws share a grammar, an execution relation, or a substantial set of domain rules. Define that vocabulary and those rules in Lean, and use them in the Go-declared laws that connect the generated model to the requirements.

Avoid writing a reference implementation as the specification, especially a Lean copy of the Go control flow, intermediate data structures, or pass layout. Agreement with a second implementation is insufficient unless you also prove that it satisfies the rules. An executable definition belongs in the specification when its equations directly express the requirements, such as evaluating an expression by its syntax or scoring a strike by the next two deliveries.

Keep implementation-shaped invariants and representations in the proof companion or in a separate refinement module. Use an intermediate model only when it simplifies a specific proof, and prove the connection from that model to the domain rules. If a helper replays generated behavior, pass the generated step as an argument so the specification can load independently.

In [bowling](../../../examples/proven/bowling/README.md), the scoring rules express strike and spare bonuses in terms of later deliveries. The package law checks acceptance decisions and final scores over every finite history from the initial state.
