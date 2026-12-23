# Bootstrapping go-lean

GoLean verifies models of the frontend and Lean IR builder that the CLI uses to translate Go. The loader uses Go's parser and type checker, and the renderer writes Lean source.

## Follow a translation

1. The loader records the Go syntax tree with physical source spans and resolves object and type references into fact tables. An unsupported syntax node still retains its children. [Source loading](../internal/load) and [loaded Go schema](../internal/core/frontend/loadedgo/spec.go)
2. Gosetta's collecting validation walks the tree. The modeled semantic analysis also checks declarations, types, and dependencies. A rejected declaration rolls back its partial state so checking can continue with the next declaration. [Collecting spec](../internal/core/frontend/supportcheck/spec.go) and [semantic analysis](../internal/core/frontend/filter/model/program_check.go)
3. The frontend lowers successful input to `supportedgo.Program`. It carries checked declarations, expressions, types, and emission metadata. The Lean IR builder reads it directly. [Supported Go](../internal/core/frontend/supportedgo/model.go) and [Lean IR construction](../internal/core/ir/program.go)

The loader names only AST types available in Go 1.26. If built with a newer Go toolchain that parses a new node kind, the default mapping records a source-located unsupported-syntax finding and retains the children exposed by Go's AST walker. New features expressed with existing node kinds still need validation of their new fields or type facts.

## Regenerate and verify

Ordinary GoLean builds use the checked-in generated files. The specs live alongside their owning packages. The regeneration script enables them in a temporary module running Go 1.27.1, while the main module stays on Go 1.26. To regenerate or check for drift, use:

```sh
python tools/gosetta/generate.py
python tools/gosetta/generate.py --check
lake build CoreIR
```

The `CoreIR` build includes the Gosetta traversal and the GoLean models and proofs. The semantic model proves that rejection publishes no checked packages and that a complete, successful analysis can lower to supported Go. [Frontend proofs](../internal/core/frontend/filter/model/filtermodel_proofs.lean)

## Navigate from diagnostics

GoLean prints diagnostics as `absolute-path:line:column: message`. GoLand can link this format to the source file with the External Tools output filter `$FILE_PATH$:$LINE$:$COLUMN$.*`. Related locations, such as a callee declaration, are printed on their own lines. [GoLand output filters](https://www.jetbrains.com/help/go/settings-tools-external-tools.html#advanced-options)
