//go:build gosetta

package loadedgo

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	"github.com/frederik-jatzkowski/gosetta/pkg/gosetta"
)

func Spec() *gosetta.IRSpec {
	f := gosetta.IR().Factory(build.Types())
	program, node := f.Sort("Program"), f.Sort("Node")
	return f.Spec(program,
		f.Record(program, f.ListField("Files", node)),
		f.Enum(node,
			f.Variant("Missing"),
			f.Variant("Syntax", f.Field[build.SourceSpan]("Span"), f.Field[SyntaxFacts]("Facts"), f.Field[string]("Kind"), f.ListField("Children", node)),
			f.Variant("Function", f.Field[build.SourceSpan]("Span"), f.Field[SyntaxFacts]("Facts"),
				f.Field[SignatureFacts]("Signature"), f.ListField("Children", node)),
			f.Variant("Loop", f.Field[build.SourceSpan]("Span"), f.Field[SyntaxFacts]("Facts"), f.ListField("Children", node)),
			f.Variant("If", f.Field[build.SourceSpan]("Span"), f.Field[SyntaxFacts]("Facts"), f.Field[bool]("HasInitializer"), f.ListField("Children", node)),
			f.Variant("UnsupportedSyntax", f.Field[build.SourceSpan]("Span"), f.Field[SyntaxFacts]("Facts"), f.Field[string]("Kind"), f.ListField("Children", node)),
			f.Variant("UnsupportedStatement", f.Field[build.SourceSpan]("Span"), f.Field[SyntaxFacts]("Facts"), f.Field[string]("Kind"), f.ListField("Children", node)),
			f.Variant("Assignment", f.Field[build.SourceSpan]("Span"), f.Field[SyntaxFacts]("Facts"), f.Field[bool]("Short"), f.Field[bool]("Individual"), f.ListField("Children", node)),
		),
	)
}
