# Roadmap

go-lean currently checks laws over generated Lean models. A long-term goal is a semantics-preservation theorem relating supported Go executions to those models, including target integer widths and explicit assumptions about inputs and dependencies.

Broader coverage would require models and validation for additional Go operations. Each extension should cover a reusable class of programs and specify what a Lean theorem says about their Go executions. For an overview of the current scope, see [Supported Go](supported-go.md).

External APIs are another area for exploration. Today a project can use a checked concrete dependency or declare a contract on a call it controls whose signature uses modeled types. A mechanism for external library models would need a way to state and justify the connection to the actual API. [Dependency contracts](verification.md#use-dependencies-in-a-proof)

## Dependency contracts on modeled types

An abstract dependency can use any modeled parameter or result type, including a parser with the signature `Parse(lean.ByteArray) lean.Result[Program, CompileError]`. The caller imports the generated modules for the AST and error types. The parser can run as ordinary Go in an assume-only package, and applying the checked caller law to a Go execution depends on the parser satisfying its contract.

## Termination across package boundaries

A package can switch on and construct an enum generated in a dependency. Structural recursion on a child extracted from an imported enum can still fail with `go-lean could not prove that the recursive call decreases its termination measure`. The generator emits the field-size lemmas in the dependency, but their `local grind_pattern` registrations are unavailable in the consuming module. The generated termination tactic can also omit the `grind` fallback for an imported enum.

Make the termination tactic use the generated field-size lemmas for imported constructors and payloads. Cover this with a two-package regression where one package defines a recursive AST enum and the other verifies a `sizeOf`-based traversal that recurses on its children. The current workaround is to import a Lean module with `[simp]` corollaries of the generated field-size lemmas for the affected projections.

## Stable generation for shared dependencies

Verifying two different consumers of the same modeled package can reorder the declarations in that package’s generated Lean module. In the C-to-Wasm example, alternating `go run ./cmd/go-lean verify ./examples/proven/c_subset_to_wasm/internal/passes/clight2cminor` and `go run ./cmd/go-lean verify ./examples/proven/c_subset_to_wasm/internal/passes/cminor2wasm` changes the emitted `internal/ir/ir.lean` even though its Go source stays the same. Repeating either selector alone is stable. Make dependency emission independent of the selected consumer and test byte-for-byte output across both verification orders.

## Byte-oriented scalar conversions

Modeled strings support bytewise comparison. Indexing a string as `s[i]` reports `unsupported expression *ast.IndexExpr`. The Wasm pass in the C-to-Wasm example uses an adapter to supply positional function identifiers and a modeled map to resolve them. A reusable extension could expose byte indexing and construction with Lean equations for the existing string model. Also support integer conversions between widths, such as `uint64(index)` for a `uint` index, with equations for widening and truncation at the Go target’s widths. The current translator reports `expected a direct call to a supported function` for that cast.
