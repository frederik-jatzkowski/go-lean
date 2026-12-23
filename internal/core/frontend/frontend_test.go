package frontend

import (
	"testing"

	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/filter/model"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

func TestRunUsesGeneratedTree(t *testing.T) {
	const path = "example.test/model"
	pos := build.SourceSpan{Path: "model.go", Line: 3, Column: 5}
	loop := loadedgo.NewNodeForStmt(loadedgo.ForStmt{Span: pos})

	ident := loadedgo.NewNodeIdent(loadedgo.Ident{Span: pos, Name: "Counter", Object: 1, Definition: true})
	spec := loadedgo.NewNodeValueSpec(loadedgo.ValueSpec{Names: lean.Cons(ident, lean.Nil[loadedgo.Node]())})
	decl := loadedgo.NewNodeGenDecl(loadedgo.GenDecl{Tok: "var", Specs: lean.Cons(spec, lean.Nil[loadedgo.Node]())})
	function := loadedgo.NewNodeFuncDecl(loadedgo.FuncDecl{Span: pos, Object: 2, HasBody: true, ResultCount: 1,
		Body: loadedgo.NewNodeBlockStmt(loadedgo.BlockStmt{List: lean.Cons(loop, lean.Nil[loadedgo.Node]())})})
	file := loadedgo.NewNodeFile(loadedgo.File{Decls: lean.Cons(decl, lean.Cons(function, lean.Nil[loadedgo.Node]()))})
	source := loadedgo.Program{
		Packages: lean.Cons(loadedgo.Package{
			Path: path, Modeled: true, Selected: true, WordBits: 64,
			Files: lean.Cons(file, lean.Nil[loadedgo.Node]()),
		}, lean.Nil[loadedgo.Package]()),
		Objects: lean.Cons(loadedgo.Object{Identity: 1, Kind: "variable", Name: "Counter"}, lean.Cons(loadedgo.Object{Identity: 2, Kind: "function", Name: "Read"}, lean.Nil[loadedgo.Object]())),
	}

	result := RunLegacy(source)
	if !result.Complete || result.SyntaxFindings.IsEmpty() || result.Program.IsSome() || result.SemanticFailures.Size() == 0 {
		t.Fatalf("unexpected frontend result: %+v", result)
	}
	failure := result.SemanticFailures.Get(0).UnwrapOr(filtermodel.CheckFailure{}).Diagnostic
	if failure.Code != filtermodel.UnsupportedPackageVariable || failure.Pos != "model.go:3:5" {
		t.Fatalf("unexpected semantic diagnostic: %+v", failure)
	}
}

func TestPipelineStopsAtSyntaxFailure(t *testing.T) {
	loop := loadedgo.NewNodeForStmt(loadedgo.ForStmt{Span: build.SourceSpan{Path: "model.go", Line: 1, Column: 1}})
	source := loadedgo.Program{
		Packages: lean.Cons(loadedgo.Package{Files: lean.Cons(loop, lean.Nil[loadedgo.Node]())}, lean.Nil[loadedgo.Package]()),
	}
	result := Run(build.Settings{}, source)
	if result.Value().IsSome() {
		t.Fatal("invalid source produced a pipeline result")
	}
	code := lean.FoldList(result.Error().UnwrapOr(build.Diagnostics{}), "", func(d build.Diagnostic, _ string) string {
		return d.Code
	})
	if code != "raw_loop" {
		t.Fatalf("got diagnostic %q, want raw_loop from supportcheck", code)
	}
}
