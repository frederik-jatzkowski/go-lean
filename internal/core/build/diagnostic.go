package build

import "github.com/frederik-jatzkowski/go-lean/pkg/lean"

type Settings struct{}

type SourceSpan struct {
	Path         string
	Start, End   uint
	Line, Column uint
}

type Diagnostic struct {
	Stage, Code, Message string
	Span                 lean.Option[SourceSpan]
}

type Diagnostics = lean.List[Diagnostic]

//golean:export
func NewDiagnostic(stage, code, message string, span lean.Option[SourceSpan]) Diagnostic {
	return Diagnostic{Stage: stage, Code: code, Message: message, Span: span}
}

const RawLoopMessage = "raw loops are unsupported in modeled Go; use lean.FoldN, lean.FoldNUntil, lean.FoldList, or lean.FoldListUntil"
const ShortDeclarationMessage = "only immutable short declarations with explicit values are supported"

const IfInitializerMessage = "if initializers are unsupported"

const InvalidSignatureMessage = "expected a concrete, non-variadic function with one result"
const InvalidReceiverMessage = "expected a concrete value receiver"
const NamedResultMessage = "named results are unsupported"
