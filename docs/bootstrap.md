# Bootstrapping go-lean

GoLean verifies models of the frontend and Lean IR builder that the CLI uses to translate Go. The loader uses Go's parser and type checker, and the renderer writes Lean source.

## Follow a translation

1. The loader records the Go syntax tree with physical source spans and resolves object and type references into fact tables. An unsupported syntax node still retains its children. [Source loading](../internal/load) and [loaded Go schema](../internal/core/frontend/loadedgo/spec.go)
2. The opt-in frontend selects whole modeled packages and runs syntax, declaration, and dependency checks. [Frontend pipeline](../internal/core/frontend/spec.go)
3. Filtering lowers checked packages to `filteredgo.Program`. The translation pipeline normalizes this IR and constructs a structured Lean model. [Filtered Go](../internal/core/middle/filteredgo/spec.go) and [translation pipeline](../internal/core/translate/spec.go)

When the loader encounters an unmapped AST kind, it records a source-located unsupported syntax finding and retains the children exposed by Go's AST walker. New features expressed with existing node kinds still need validation of their new fields or type facts.

## Regenerate and verify

The main module requires Go 1.27.1. Specs use the `gosetta` build tag and live alongside their owning packages. The Taskfile runs the entry points under `tools/gosettagen` in dependency order and regenerates compiler outputs in place.

```sh
go tool task gosetta
lake build CoreIR
```

In a clean checkout, `go tool task gosetta:check` regenerates the compiler and checks the resulting files for drift.

Use these commands to maintain dependencies and test the enabled specs.

```sh
go mod tidy
go tool task gosetta:test
```

The `CoreIR` build includes the Gosetta traversal and the GoLean models and proofs. The semantic model proves that rejection publishes no checked packages and that a complete, successful analysis can lower to supported Go. [Frontend proofs](../internal/core/frontend/filter/model/filtermodel_proofs.lean)

## Navigate from diagnostics

GoLean prints diagnostics as `absolute-path:line:column: message`. GoLand can link this format to the source file with the External Tools output filter `$FILE_PATH$:$LINE$:$COLUMN$.*`. Related locations, such as a callee declaration, are printed on their own lines. [GoLand output filters](https://www.jetbrains.com/help/go/settings-tools-external-tools.html#advanced-options)
