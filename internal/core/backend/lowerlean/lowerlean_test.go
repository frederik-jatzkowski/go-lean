package lowerlean

import (
	"strings"
	"testing"

	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	fg "github.com/frederik-jatzkowski/go-lean/internal/core/middle/filteredgo"
	"github.com/frederik-jatzkowski/go-lean/internal/core/middle/normalize"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

func TestFunctionWithoutReturn(t *testing.T) {
	fn := fg.NewDeclarationFunction(fg.Function{
		Span:   lean.Some(build.SourceSpan{Path: "model.go", Line: 3, Column: 1}),
		Symbol: fg.MakeSymbol("example.test/model", "Value", ""),
		Result: fg.MakeBoolType(),
	})
	program := fg.MakeProgram(lean.Cons(fg.Package{
		Path: "example.test/model", Name: "model", WordBits: 64,
		Declarations: lean.Cons(fn, lean.Nil[fg.Declaration]()),
	}, lean.Nil[fg.Package]()))
	normalized := normalize.Run(program)
	if normalized.IsErr() {
		t.Fatal(normalized.Error())
	}
	result := Run(normalized.Value().Get())
	if result.Value().IsSome() {
		t.Fatal("expected lowering to reject a function without a return")
	}
	diagnostics := lean.FoldList(result.Error().UnwrapOr(build.Diagnostics{}), []build.Diagnostic{}, func(d build.Diagnostic, out []build.Diagnostic) []build.Diagnostic {
		return append(out, d)
	})
	if len(diagnostics) != 1 || diagnostics[0].Stage != "lowerlean" || !strings.Contains(diagnostics[0].Message, "model.go:3:1") {
		t.Fatalf("unexpected diagnostics: %+v", diagnostics)
	}
}
