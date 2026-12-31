package frontend

import (
	"testing"

	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

func TestPipelineStopsAtSyntaxFailure(t *testing.T) {
	loop := loadedgo.NewNodeForStmt(loadedgo.ForStmt{Span: lean.Some(build.SourceSpan{Path: "model.go", Line: 1, Column: 1})})
	source := loadedgo.Program{
		Packages: lean.Cons(loadedgo.Package{Path: "example.test/model", Selected: true, Modeled: true, Files: lean.Cons(loadedgo.NewNodeFile(loadedgo.File{Decls: lean.Cons(loop, lean.Nil[loadedgo.Node]())}), lean.Nil[loadedgo.Node]())}, lean.Nil[loadedgo.Package]()),
	}
	result := Run(build.Settings{}, source)
	if result.Value().IsSome() {
		t.Fatal("invalid source produced a pipeline result")
	}
	code := lean.FoldList(result.Error().UnwrapOr(build.Diagnostics{}), "", func(d build.Diagnostic, _ string) string {
		return d.Code
	})
	if code != "raw_loop" {
		t.Fatalf("got diagnostic %q, want raw_loop from syntaxcheck", code)
	}
}
