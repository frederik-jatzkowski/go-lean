# CLI and directive reference

Run from the Go module root. In a checkout of go-lean, replace `go tool go-lean` with `go run ./cmd/go-lean`.

| Command | Result |
| --- | --- |
| `go tool go-lean setup` | Initialize the Lean workspace, preserving existing configuration. |
| `go tool go-lean doctor` | Check workspace and toolchain prerequisites. |
| `go tool go-lean generate ./pkg` | Generate the selected packages’ Go enum declarations in `lean.gen.go`. |
| `go tool go-lean transpile ./pkg` | Generate the selected package's Lean files and modeled dependencies. |
| `go tool go-lean transpile ./...` | Generate across the module and reconcile managed artifacts. |
| `go tool go-lean verify ./pkg` | Generate and check the selected package. |
| `go tool go-lean verify` | Generate and check the workspace. |

Package selectors include `.`, `./pkg`, `./pkg/...`, and `./...`. See [Writing and checking proofs](verification.md) for Lake configuration and troubleshooting.

## Go directives

Use the exact `//golean:` prefix in Go doc comments.

| Directive | Purpose |
| --- | --- |
| `//golean:generate:enum Expr { Lit default, Add }` | Define an enum from package-local payload types and make the package modeled. Put it in a package doc comment. |
| `//golean:export` | Make the package modeled and allow concrete calls to the annotated function or method from another modeled Go package. |
| `//golean:verify name : proposition` | Declare a package-unique law and make the package modeled. Attach it to a function, method, or package doc comment. |
| `//golean:verify+ continuation` | Continue a law on consecutive lines. |
| `//golean:verify:import Lean.Module` | Import one Lean module from a package doc comment. |
| `//golean:assume name : proposition` | Declare a law about a dependency function with modeled parameter and result types. Use its unqualified Go name in the law. |
| `//golean:assume+ continuation` | Continue a dependency law on consecutive lines. |
| `//golean:abstract alias.Function` | Replace an explicitly named direct call from a verified root with a contract parameter. A local function can use an unqualified name. The generated caller imports the modules for named types in the contract signature. |
| `//golean:termination:by measure` | Supply a Lean `Nat` measure over the entry parameters of a recursive function. Every function in a mutually recursive group needs one. |

## Lean files

| File | Contents |
| --- | --- |
| `<stem>.lean` | Generated model and `Laws` propositions. |
| `<stem>_proofs.lean` | Handwritten proofs, initially scaffolded by generation. |
| `<stem>_verify.lean` | Generated theorem checks and `Checked` exports. |
