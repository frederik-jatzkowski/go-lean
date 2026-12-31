# Supported Go

A function or method with `//golean:export` or `//golean:verify` makes its package modeled. A package-level `//golean:verify` law or `//golean:generate:enum` directive also makes the package modeled. go-lean checks all active production Go files in each modeled package it generates, including unused private declarations. Test files and files excluded by the current Go build configuration are outside that check. Keep ordinary Go code in a separate package.

Use immutable local initializers, fully keyed value literals, conditionals, early returns, and one unnamed result per function or method. Package variables and `init` functions are unsupported.

## Types and operations

| Go | Lean and behavior |
| --- | --- |
| Booleans and comparisons | Lean Boolean values. Laws can state propositions about their results. |
| Fixed-width integers | Signed or unsigned Lean machine integers. Addition and subtraction wrap at the modeled width. |
| `int`, `uint` | Machine integers at the Go target's width. |
| Strings | Byte sequences with lexicographic comparison. `+` concatenates them and becomes `++` in Lean. |
| Named value structs | Lean records with fields such as `value.«field:Name»`. |
| Generated enums | Lean inductives with one constructor per declared payload type. |
| `lean.Array[T]`, `lean.ByteArray` | `Array` and `ByteArray`. Out-of-bounds reads return `None`, and out-of-bounds updates preserve the input. |
| `lean.List[T]`, `lean.Option[T]` | `List` and `Option`. Reading an empty option with `Get()` returns the modeled Go zero value. |
| `lean.Result[T, E]` | `Except E T`. Use `lean.Ok[T, E](value)` and `lean.Err[T, E](failure)` to construct results. `IsOk()` and `IsErr()` inspect the branch, and `Value()` and `Error()` return `lean.Option` payloads. The Go zero value succeeds with the zero value of `T`. |
| `lean.OrderedMap[K,V]`, `lean.OrderedSet[K]` | `Std.TreeMap` and `Std.TreeSet`. |
| `lean.Box[T]` | `Option`. Reading an empty box with `Get()` returns the modeled Go zero value. |
| `lean.BitVec` | A width paired with a bit vector of that width. Widths above 64 yield `None`. Index zero is the least significant bit. |

All updates share memory with earlier values. Operations on `lean.OrderedMap` and `lean.OrderedSet` take logarithmic time. `Get`, `Set`, `Push`, and `Pop` of arrays hardly depend on the size. `Extract` copies the extracted bytes.

Empty curated collection literals model empty collections. Updates preserve earlier values. Byte extraction clamps half-open bounds. Use `lean.ListFromSlice`, `lean.ArrayFromSlice`, or `lean.ByteArrayFromBytes` to copy a Go slice at the boundary, for example in an opaque function. In the other direction, ordinary Go code can read collections with `ToSlice()` on lists, arrays and ordered sets, `ToMap()` on ordered maps, and `ToBytes()` on byte arrays. Modeled code cannot call these methods. When applying a Lean statement over arbitrary collection sizes to Go, account for the lengths representable by Go's `int`.

Package constants use Go’s compile-time values. Lean emits a named definition for each named constant, using the declared Go type or the default type for an untyped constant. The value must fit that type on the current Go target. Supported named scalar types and type aliases become Lean abbreviations.

Conversions between values with the same supported underlying scalar type, such as `uint(id)` for `type ObjectID uint`, translate to the operand itself.

## Generated enums

Declare the enum in a package doc comment and define its payload types in the same Go package.

```go
//golean:generate:enum Expr { Lit default, Add }
package model

type Lit struct { Value byte }
type Add struct { Left, Right Expr }

func Arity(expr Expr) byte {
    switch expr.Case().(type) {
    case Lit:
        return 0
    case Add:
        return 2
    }
    return 0
}
```

Run `go tool go-lean generate ./pkg` before building, then commit `lean.gen.go` with the package source. Run generation again after changing the variants. Keep the enum directives and payload type names available in each build configuration that shares the generated file. Construct values with `NewExprLit`, `NewExprAdd`, or `Expr{}`. The Go zero value selects the variant marked `default` with a zero-valued payload. Lean models it directly as `Expr.Lit (Lit.mk 0)`.

A type switch on `expr.Case()` must list every payload type in its own clause. Use `switch value := expr.Case().(type)` to bind the payload inside each clause. Go requires a trailing return when the switch is the final statement. The generated backing fields are private to `lean.gen.go` in modeled code.

A recursive group can contain enum types and records. Members refer to each other through direct fields or through an outermost field of type `lean.Box`, `lean.List`, `lean.Array`, `lean.Option`, `lean.FoldControl`, or `lean.Result` that takes a member as a type argument. Either argument of `lean.Result` can reference such a member. For example, a statement enum can have a loop payload with a `Body lean.List[Stmt]` field, and a record `Tree` can have a field `Children lean.List[Tree]`. Recursive references through deeper wrappers or ordered collections are unsupported. Go itself rejects records that contain themselves without indirection, which includes `lean.Option`.

The default must have a finite zero value. A recursive list starts empty. A zero `Add` in the example above would itself need two zero `Expr` values, so `Add` cannot be the default.

## Calls and traversal

Direct calls resolve statically. Concrete value-receiver calls and method expressions translate with the receiver first. A modeled invocation of `board.stoneAt(point)` calls `«Board$stoneAt»` in Lean. For concrete calls across packages, mark the callee with `//golean:export`.

| Helper | Step signature | Visits |
| --- | --- | --- |
| `lean.FoldN(n, seed, step)` | `func(uint, S) S` | Indices from zero through `n-1` |
| `lean.FoldNUntil(n, seed, step)` | `func(uint, S) lean.FoldControl[S]` | The same indices until the step stops |
| `lean.FoldList(items, seed, step)` | `func(T, S) S` | List items from the head |
| `lean.FoldListUntil(items, seed, step)` | `func(T, S) lean.FoldControl[S]` | List items from the head until the step stops |

Pass a directly named non-generic function. Empty traversals make no step calls. The early-stop result carries the stopping step's state and flag, including a stop on the last visit. Exhaustion returns the final state with a false flag. Lean models the state and flag as `S × Bool`. The generated count equations recurse on the remaining count, and the list equations unfold on empty and cons cases.

Functions of one package can call themselves and each other. Give every function in such a group a Lean `Nat` measure in scope of its entry parameters. Each call within the group must decrease the measure, from the caller's to the callee's. Lean checks these goals with size facts about recursive fields, which also hold for types declared in another package:

| Recursive call on | Requirement |
| --- | --- |
| A field that holds a member of the group, or a list, array or option of it | None |
| `x.Get()` of a `lean.Box` or `lean.Option`, `x.UnwrapOr(fallback)` of a `lean.Option` | Guarded by `x.IsSome()` |
| An item in the step of `FoldList` or `FoldListUntil` | The step has its own measure |
| An unsigned countdown | Guarded against underflow |

A fold step that passes its item on unchanged needs a larger measure than the function it calls. Doubling the size leaves room for it. See [writing modeled Go](writing-go.md).

The generated Lean fold for such a step is `«fold».listIn` or `«fold».listUntilIn`. It hands the step a proof that the item is in the list. The lemmas `listIn_eq` and `listUntilIn_eq` turn it into the ordinary fold. Steps of `FoldN` and `FoldNUntil` receive no such proof.

## Patterns outside the subset

Raw slices and maps, pointers, interfaces, function values, reassignments, raw Go loops, switches outside generated enum dispatch, user-defined generics, and recursion without a termination measure are outside the modeled subset. Receiver support covers concrete value methods. Pointer receivers, implicit dereferences, promoted methods, and stored method values are outside that support.

When translation reports a Go location, adapt that declaration to the subset or move it to an ordinary Go package. Choose which values should cross the package boundary. The [grid game](../examples/proven/grid_game/README.md) shows a runtime driver calling a modeled step, and the [compiler](../examples/proven/stack_machine_compiler/README.md) shows raw bytes converted at the boundary.
