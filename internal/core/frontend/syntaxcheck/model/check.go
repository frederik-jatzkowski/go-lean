package syntaxcheckmodel

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

//golean:verify rawLoopsRejected : ∀ node, ∃ diagnostics, CheckLoop node = .error diagnostics
//golean:export
func CheckLoop(node loadedgo.ForStmt) lean.Result[bool, build.Diagnostics] {
	return reject("raw_loop", build.RawLoopMessage, node.Span)
}

//golean:export
func CheckAssignment(node loadedgo.AssignStmt) lean.Result[bool, build.Diagnostics] {
	if node.Short && node.Individual {
		return lean.Ok[bool, build.Diagnostics](true)
	}
	return reject("invalid_short_declaration", build.ShortDeclarationMessage, node.Span)
}

//golean:export
func CheckIf(node loadedgo.IfStmt) lean.Result[bool, build.Diagnostics] {
	if !node.HasInitializer {
		return lean.Ok[bool, build.Diagnostics](true)
	}
	return reject("if_initializer", build.IfInitializerMessage, node.Span)
}

//golean:verify genericSignaturesRejected : ∀ node, node.«field:Generic» = true → ∃ diagnostics, CheckSignature node = .error diagnostics
//golean:export
func CheckSignature(node loadedgo.FuncDecl) lean.Result[bool, build.Diagnostics] {
	if node.Generic || node.Variadic || !node.HasBody || node.ResultCount != 1 {
		return reject("invalid_signature", build.InvalidSignatureMessage, node.Span)
	}
	return lean.Ok[bool, build.Diagnostics](true)
}

//golean:verify valueReceiverRequired : ∀ node result, CheckReceiver node = .ok result → node.«field:HasReceiver» = true → node.«field:ValueReceiver» = true
//golean:export
func CheckReceiver(node loadedgo.FuncDecl) lean.Result[bool, build.Diagnostics] {
	if node.HasReceiver && !node.ValueReceiver {
		return reject("invalid_receiver", build.InvalidReceiverMessage, node.Span)
	}
	return lean.Ok[bool, build.Diagnostics](true)
}

//golean:verify unnamedResultRequired : ∀ node result, CheckResult node = .ok result → node.«field:NamedResult» = false
//golean:export
func CheckResult(node loadedgo.FuncDecl) lean.Result[bool, build.Diagnostics] {
	if node.NamedResult {
		return reject("named_result", build.NamedResultMessage, node.Span)
	}
	return lean.Ok[bool, build.Diagnostics](true)
}

//golean:export
func CheckUnsupportedSyntax(node loadedgo.UnsupportedSyntax) lean.Result[bool, build.Diagnostics] {
	return reject("unsupported_syntax", node.Kind, node.Span)
}

func reject(code string, message string, span lean.Option[build.SourceSpan]) lean.Result[bool, build.Diagnostics] {
	issue := build.NewDiagnostic("syntaxcheck", code, message, span)
	return lean.Err[bool](lean.Cons(issue, build.Diagnostics{}))
}

//golean:export
func CheckBranchStmt(node loadedgo.BranchStmt) lean.Result[bool, build.Diagnostics] {
	return reject("unsupported_statement", "*ast.BranchStmt", node.Span)
}

//golean:export
func CheckDeferStmt(node loadedgo.DeferStmt) lean.Result[bool, build.Diagnostics] {
	return reject("unsupported_statement", "*ast.DeferStmt", node.Span)
}

//golean:export
func CheckEmptyStmt(node loadedgo.EmptyStmt) lean.Result[bool, build.Diagnostics] {
	return reject("unsupported_statement", "*ast.EmptyStmt", node.Span)
}

//golean:export
func CheckGoStmt(node loadedgo.GoStmt) lean.Result[bool, build.Diagnostics] {
	return reject("unsupported_statement", "*ast.GoStmt", node.Span)
}

//golean:export
func CheckIncDecStmt(node loadedgo.IncDecStmt) lean.Result[bool, build.Diagnostics] {
	return reject("unsupported_statement", "*ast.IncDecStmt", node.Span)
}

//golean:export
func CheckLabeledStmt(node loadedgo.LabeledStmt) lean.Result[bool, build.Diagnostics] {
	return reject("unsupported_statement", "*ast.LabeledStmt", node.Span)
}

//golean:export
func CheckSelectStmt(node loadedgo.SelectStmt) lean.Result[bool, build.Diagnostics] {
	return reject("unsupported_statement", "*ast.SelectStmt", node.Span)
}

//golean:export
func CheckSendStmt(node loadedgo.SendStmt) lean.Result[bool, build.Diagnostics] {
	return reject("unsupported_statement", "*ast.SendStmt", node.Span)
}

//golean:export
func CheckSwitchStmt(node loadedgo.SwitchStmt) lean.Result[bool, build.Diagnostics] {
	return reject("unsupported_statement", "*ast.SwitchStmt", node.Span)
}

//golean:verify rawRangeLoopsRejected : ∀ node, ∃ diagnostics, CheckRange node = .error diagnostics
//golean:export
func CheckRange(node loadedgo.RangeStmt) lean.Result[bool, build.Diagnostics] {
	return reject("raw_loop", build.RawLoopMessage, node.Span)
}

//golean:export
func CheckBadDecl(node loadedgo.BadDecl) lean.Result[bool, build.Diagnostics] {
	return reject("unsupported_syntax", "*ast.BadDecl", node.Span)
}

//golean:export
func CheckBadExpr(node loadedgo.BadExpr) lean.Result[bool, build.Diagnostics] {
	return reject("unsupported_syntax", "*ast.BadExpr", node.Span)
}

//golean:export
func CheckBadStmt(node loadedgo.BadStmt) lean.Result[bool, build.Diagnostics] {
	return reject("unsupported_syntax", "*ast.BadStmt", node.Span)
}

//golean:export
func CheckFuncLit(node loadedgo.FuncLit) lean.Result[bool, build.Diagnostics] {
	return reject("unsupported_expression", "*ast.FuncLit", node.Span)
}

//golean:export
func CheckSliceExpr(node loadedgo.SliceExpr) lean.Result[bool, build.Diagnostics] {
	return reject("unsupported_expression", "*ast.SliceExpr", node.Span)
}

//golean:export
func CheckCommClause(node loadedgo.CommClause) lean.Result[bool, build.Diagnostics] {
	return reject("unsupported_statement", "*ast.CommClause", node.Span)
}
