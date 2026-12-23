package supportcheckmodel

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

//golean:export
func CheckLoop(node loadedgo.Loop) lean.Result[bool, build.Diagnostics] {
	return reject("raw_loop", build.RawLoopMessage, node.Span)
}

//golean:export
func CheckAssignment(node loadedgo.Assignment) lean.Result[bool, build.Diagnostics] {
	if node.Short && node.Individual {
		return lean.Ok[bool, build.Diagnostics](true)
	}
	return reject("invalid_short_declaration", build.ShortDeclarationMessage, node.Span)
}

//golean:export
func CheckIf(node loadedgo.If) lean.Result[bool, build.Diagnostics] {
	if !node.HasInitializer {
		return lean.Ok[bool, build.Diagnostics](true)
	}
	return reject("if_initializer", build.IfInitializerMessage, node.Span)
}

//golean:export
func CheckUnsupportedStatement(node loadedgo.UnsupportedStatement) lean.Result[bool, build.Diagnostics] {
	return reject("unsupported_statement", node.Kind, node.Span)
}

//golean:export
func CheckSignature(node loadedgo.Function) lean.Result[bool, build.Diagnostics] {
	signature := node.Signature
	if signature.Generic || signature.Variadic || !signature.HasBody || signature.Results != 1 {
		return reject("invalid_signature", build.InvalidSignatureMessage, node.Span)
	}
	return lean.Ok[bool, build.Diagnostics](true)
}

//golean:export
func CheckReceiver(node loadedgo.Function) lean.Result[bool, build.Diagnostics] {
	if node.Signature.HasReceiver && !node.Signature.ValueReceiver {
		return reject("invalid_receiver", build.InvalidReceiverMessage, node.Span)
	}
	return lean.Ok[bool, build.Diagnostics](true)
}

//golean:export
func CheckResult(node loadedgo.Function) lean.Result[bool, build.Diagnostics] {
	if node.Signature.NamedResult {
		return reject("named_result", build.NamedResultMessage, node.Span)
	}
	return lean.Ok[bool, build.Diagnostics](true)
}

//golean:export
func CheckUnsupportedSyntax(node loadedgo.UnsupportedSyntax) lean.Result[bool, build.Diagnostics] {
	return reject("unsupported_syntax", node.Kind, node.Span)
}

func reject(code string, message string, span build.SourceSpan) lean.Result[bool, build.Diagnostics] {
	issue := build.NewDiagnostic("supportcheck", code, message, lean.Some(span))
	return lean.Err[bool](lean.Cons(issue, build.Diagnostics{}))
}
