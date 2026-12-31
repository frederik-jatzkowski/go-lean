package main

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/syntaxcheck"
	"strings"
	"testing"

	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

func TestDiagnosticSourceLocations(t *testing.T) {
	for _, path := range []string{`C:\work area\project\source.go`, "/work area/project/source.go"} {
		makeFinding := func(line, column uint, message string) build.Diagnostic {
			span := build.SourceSpan{Path: path, Line: line, Column: column}
			return build.NewDiagnostic("syntaxcheck", "test", message, lean.Some(span))
		}
		later := makeFinding(10, 2, "later")
		earlier := makeFinding(2, 10, "earlier")
		findings := lean.Cons(later, lean.Cons(earlier, lean.Cons(earlier, build.Diagnostics{})))
		err := reportSubset(findings)
		if err == nil {
			t.Fatal("expected diagnostics")
		}
		expected := []string{path + ":2:10: earlier", path + ":10:2: later"}
		if err.Error() != strings.Join(expected, "\n") {
			t.Fatalf("unexpected diagnostics for %q:\n%s", path, err)
		}
	}
}

func TestUnknownSyntaxCollectsDescendantFindings(t *testing.T) {
	span := lean.Some(build.SourceSpan{Path: "/work/source.go", Line: 2, Column: 1})
	child := loadedgo.NewNodeForStmt(loadedgo.ForStmt{Span: span})
	children := lean.Cons(child, lean.List[loadedgo.Node]{})
	unknown := loadedgo.MakeUnsupportedSyntax(span, "*ast.FutureNode", children)
	input := loadedgo.Program{Packages: lean.Cons(loadedgo.Package{Files: lean.Cons(unknown, lean.Nil[loadedgo.Node]())}, lean.Nil[loadedgo.Package]())}
	result := syntaxcheck.Run(input)
	findings := result.Error().UnwrapOr(build.Diagnostics{})
	if result.IsOk() {
		t.Fatal("unrecognized syntax passed validation")
	}
	message := reportSubset(findings)
	if message == nil || !strings.Contains(message.Error(), "/work/source.go:2:1: unsupported Go syntax node *ast.FutureNode") ||
		!strings.Contains(message.Error(), build.RawLoopMessage) {
		t.Fatalf("expected findings for the node and its child, got %v", message)
	}
}
