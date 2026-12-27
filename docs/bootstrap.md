# Bootstrapping go-lean

GoLean uses a Gosetta pipeline to translate attributed Go syntax into structured Lean models. The loader uses Go's parser and type checker, and the renderer writes Lean source.

## Follow a translation

1. The loader records concrete Go syntax nodes with source spans, resolved types and binding identities. A program-level object table supplies declaration metadata. An unsupported syntax node still retains its children. [Source loading](../internal/load) and [loaded Go schema](../internal/core/frontend/loadedgo/spec.go)
2. The Gosetta frontend selects whole modeled packages and runs syntax, declaration, and dependency checks. [Frontend pipeline](../internal/core/frontend/spec.go)
3. Filtering lowers checked packages to `filteredgo.Program`. The translation pipeline normalizes this IR and constructs a structured Lean model. [Filtered Go](../internal/core/middle/filteredgo/spec.go) and [translation pipeline](../internal/core/translate/spec.go)

When the loader encounters an unmapped AST kind, it records a source-located unsupported syntax finding and retains the children exposed by Go's AST walker. New features expressed with existing node kinds still need validation of their new fields or type facts.

## Regenerate and verify

The main module requires Go 1.27.1. Specs use the `gosetta` build tag and live alongside their owning packages. The Taskfile runs the entry points under `tools/gosettagen` in dependency order and regenerates compiler outputs in place. Each enum schema is followed by the independently buildable enum generator, and Gosetta preserves those generated enum implementations. Gosetta places its managed Lean roots according to the most specific library source directory.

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

The `CoreIR` build includes generated IRs, stages, pipelines, concrete models for syntax checking, filtering and normalization, and abstract models for the remaining stages. The checked laws cover local syntax validation and object lookup. [Syntax proofs](../internal/core/frontend/syntaxcheck/model/syntaxcheckmodel_proofs.lean) and [filtering proofs](../internal/core/frontend/filtering/model/filteringmodel_proofs.lean)

## Navigate from diagnostics

GoLean prints diagnostics as `absolute-path:line:column: message`. GoLand can link this format to the source file with the External Tools output filter `$FILE_PATH$:$LINE$:$COLUMN$.*`. [GoLand output filters](https://www.jetbrains.com/help/go/settings-tools-external-tools.html#advanced-options)
