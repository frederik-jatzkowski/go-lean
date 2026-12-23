# Contributing

## How you can contribute

go-lean is an early prototype and does not currently accept pull requests. Please open a [GitHub issue](https://github.com/frederik-jatzkowski/go-lean/issues) to report a potential soundness issue or translation bug, or to share feedback on the developer experience.

## Build and check the repository

Run the commands on this page from the repository root. The `go` directive in [go.mod](go.mod) sets the minimum Go version. [lean-toolchain](lean-toolchain) selects the default Lean version. With Elan on your PATH, run `lake --version` to confirm the selected version.

The repository pins Go Task as a Go tool. Repository setup uses Go 1.27.1 and the Gosetta tool pinned in `tools/gosetta/go.mod` to install the agent skill under `.agents/skills/gosetta`.

Use `go run ./cmd/go-lean transpile --gosetta ./examples/proven/...` or
`go run ./cmd/go-lean verify --gosetta ./examples/proven/...` to exercise the
parallel translator. Both translators write the standard Lean module paths.
Files named `legacy_*.lean` are comparison snapshots outside the Lake roots.

The opt-in frontend selects whole marked packages and follows imports to
marked packages in the same Go module. It runs syntax, declaration, and
dependency checks on the selected packages before constructing filtered Go.
The loader supplies resolved Go syntax and types. The default route uses the
legacy checker.

Syntax checking and filtering have generated Lean models. Package selection,
declaration checking, dependency checking, and the composed frontend use
generated Go drivers with runtime callbacks.

The generated translation pipeline runs normalization and then the whole-program
Lean lowering. The lowering uses a Gosetta `Compute` rule with Go callbacks for
declaration scheduling and building the Lean AST. Its driver and the enclosing
pipeline are generated for Go. Normalization and the IR schemas also have Lean
models.

```sh
go tool task setup
go tool task build
go tool task generate
go tool task check
```

`build` builds the CLI. `generate` regenerates Lean modules from marked Go sources. `check` runs Go tests, vet, and the default Lake build. See [Taskfile.yml](Taskfile.yml) for individual tasks.

To generate and check directly:

```sh
go run ./cmd/go-lean transpile ./...
go test ./...
go vet ./...
lake build
```

## Preview the documentation site

With Python 3.12 available, install the docs dependency and run MkDocs from the repository root. These commands work in a virtual environment.

```sh
python -m pip install -r requirements-docs.txt
python -m mkdocs serve --watch README.md --watch CONTRIBUTING.md --watch LICENSE --watch examples/proven
```

MkDocs prints the local preview URL. It builds the homepage from the root README and reads the guides under `docs/` and the walkthroughs from each example's README. Run `python -m mkdocs build --strict` to check the production build.

### Enable GitHub Pages deployment

Set the Pages source to **GitHub Actions** in the repository settings. For a private repository, confirm **Private** site visibility is available before enabling Pages and select it before enabling deployment. Once publishing is authorized, set the repository Actions variable `DEPLOY_DOCS_PAGES` to `true`. The next push to `main` deploys the site after a strict build.

## Reproduce the toolchain checks

Run these commands with Go 1.26.0 and again with Go 1.27.1. Use a separate clean checkout for each run, put the selected Go binary first on PATH, and use the same target architecture for both runs.

```sh
export GOTOOLCHAIN=local
go version
go tool task build
go tool task generate
go test ./...
go vet ./...
git diff --exit-code -- '*.lean' lakefile.toml
```

Run the proof build and integration tests in a separate clean checkout for each Lean version. Set `ELAN_TOOLCHAIN` for the entire shell session because the integration tests invoke Lake themselves. Repeat the commands with `leanprover/lean4:v4.35.0` after checking 4.36.0.

```sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
lake --version
lake build
go test -count=1 -v ./cmd/go-lean ./internal/transpile
```

In PowerShell, replace the two `export` commands with `$env:GOTOOLCHAIN = 'local'` and `$env:ELAN_TOOLCHAIN = 'leanprover/lean4:v4.36.0'`.

## Verify the current examples

From the repository root with Elan on PATH, verify one package or select all current examples:

```sh
go run ./cmd/go-lean verify ./examples/proven/clamp_import
go run ./cmd/go-lean verify ./examples/proven/...
```

The [example walkthroughs](README.md#examples) show the Go entry points, laws, proof arguments, and individual check commands.

## Run the playable examples

```sh
go run ./examples/proven/grid_game/cmd/grid-game
go run ./examples/proven/grid_game/cmd/grid-game -wrap
go run ./examples/proven/nine_mens_morris/cmd/morris
```
