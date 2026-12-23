package filteringmodel

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	lg "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

// Context and source-field arguments consume these metadata sorts directly.
func MetadataObject(_ Context, _ lg.Object) lean.Result[bool, build.Diagnostics] {
	return lean.Ok[bool, build.Diagnostics](true)
}
func MetadataFunctionMetadata(_ Context, _ lg.FunctionMetadata) lean.Result[bool, build.Diagnostics] {
	return lean.Ok[bool, build.Diagnostics](true)
}
func MetadataProposition(_ Context, _ lg.Proposition) lean.Result[bool, build.Diagnostics] {
	return lean.Ok[bool, build.Diagnostics](true)
}
func MetadataAbstractCallee(_ Context, _ lg.AbstractCallee) lean.Result[bool, build.Diagnostics] {
	return lean.Ok[bool, build.Diagnostics](true)
}
func MetadataText(_ Context, _ lg.Text) lean.Result[bool, build.Diagnostics] {
	return lean.Ok[bool, build.Diagnostics](true)
}
func MetadataIdentity(_ Context, _ lg.Identity) lean.Result[bool, build.Diagnostics] {
	return lean.Ok[bool, build.Diagnostics](true)
}
func MetadataConstant(_ Context, _ lg.Constant) lean.Result[bool, build.Diagnostics] {
	return lean.Ok[bool, build.Diagnostics](true)
}
func MetadataSelection(_ Context, _ lg.Selection) lean.Result[bool, build.Diagnostics] {
	return lean.Ok[bool, build.Diagnostics](true)
}
func SkipMissing(_ Context, _ lg.Missing) lean.Result[Node, build.Diagnostics] {
	return accepted(Empty())
}
func SkipComment(_ Context, _ lg.Comment) lean.Result[Node, build.Diagnostics] {
	return accepted(Empty())
}
func SkipCommentGroup(_ Context, _ lg.CommentGroup) lean.Result[Node, build.Diagnostics] {
	return accepted(Empty())
}
func SkipField(_ Context, _ lg.Field) lean.Result[Node, build.Diagnostics] { return accepted(Empty()) }
func SkipFieldList(_ Context, _ lg.FieldList) lean.Result[Node, build.Diagnostics] {
	return accepted(Empty())
}
func RejectBadExpr(_ Context, _ lg.BadExpr) lean.Result[Node, build.Diagnostics] {
	return lean.Err[Node](failure("unexpected BadExpr in checked tree"))
}
func SkipEllipsis(_ Context, _ lg.Ellipsis) lean.Result[Node, build.Diagnostics] {
	return accepted(Empty())
}
func RejectFuncLit(_ Context, _ lg.FuncLit) lean.Result[Node, build.Diagnostics] {
	return lean.Err[Node](failure("unexpected FuncLit in checked tree"))
}
func RejectSliceExpr(_ Context, _ lg.SliceExpr) lean.Result[Node, build.Diagnostics] {
	return lean.Err[Node](failure("unexpected SliceExpr in checked tree"))
}
func SkipStarExpr(_ Context, _ lg.StarExpr) lean.Result[Node, build.Diagnostics] {
	return accepted(Empty())
}
func SkipArrayType(_ Context, _ lg.ArrayType) lean.Result[Node, build.Diagnostics] {
	return accepted(Empty())
}
func SkipStructType(_ Context, _ lg.StructType) lean.Result[Node, build.Diagnostics] {
	return accepted(Empty())
}
func SkipFuncType(_ Context, _ lg.FuncType) lean.Result[Node, build.Diagnostics] {
	return accepted(Empty())
}
func SkipInterfaceType(_ Context, _ lg.InterfaceType) lean.Result[Node, build.Diagnostics] {
	return accepted(Empty())
}
func SkipMapType(_ Context, _ lg.MapType) lean.Result[Node, build.Diagnostics] {
	return accepted(Empty())
}
func SkipChanType(_ Context, _ lg.ChanType) lean.Result[Node, build.Diagnostics] {
	return accepted(Empty())
}
func RejectBadStmt(_ Context, _ lg.BadStmt) lean.Result[Node, build.Diagnostics] {
	return lean.Err[Node](failure("unexpected BadStmt in checked tree"))
}
func RejectEmptyStmt(_ Context, _ lg.EmptyStmt) lean.Result[Node, build.Diagnostics] {
	return lean.Err[Node](failure("unexpected EmptyStmt in checked tree"))
}
func RejectLabeledStmt(_ Context, _ lg.LabeledStmt) lean.Result[Node, build.Diagnostics] {
	return lean.Err[Node](failure("unexpected LabeledStmt in checked tree"))
}
func RejectSendStmt(_ Context, _ lg.SendStmt) lean.Result[Node, build.Diagnostics] {
	return lean.Err[Node](failure("unexpected SendStmt in checked tree"))
}
func RejectIncDecStmt(_ Context, _ lg.IncDecStmt) lean.Result[Node, build.Diagnostics] {
	return lean.Err[Node](failure("unexpected IncDecStmt in checked tree"))
}
func RejectGoStmt(_ Context, _ lg.GoStmt) lean.Result[Node, build.Diagnostics] {
	return lean.Err[Node](failure("unexpected GoStmt in checked tree"))
}
func RejectDeferStmt(_ Context, _ lg.DeferStmt) lean.Result[Node, build.Diagnostics] {
	return lean.Err[Node](failure("unexpected DeferStmt in checked tree"))
}
func RejectBranchStmt(_ Context, _ lg.BranchStmt) lean.Result[Node, build.Diagnostics] {
	return lean.Err[Node](failure("unexpected BranchStmt in checked tree"))
}
func RejectSwitchStmt(_ Context, _ lg.SwitchStmt) lean.Result[Node, build.Diagnostics] {
	return lean.Err[Node](failure("unexpected SwitchStmt in checked tree"))
}
func RejectCommClause(_ Context, _ lg.CommClause) lean.Result[Node, build.Diagnostics] {
	return lean.Err[Node](failure("unexpected CommClause in checked tree"))
}
func RejectSelectStmt(_ Context, _ lg.SelectStmt) lean.Result[Node, build.Diagnostics] {
	return lean.Err[Node](failure("unexpected SelectStmt in checked tree"))
}
func RejectForStmt(_ Context, _ lg.ForStmt) lean.Result[Node, build.Diagnostics] {
	return lean.Err[Node](failure("unexpected ForStmt in checked tree"))
}
func RejectRangeStmt(_ Context, _ lg.RangeStmt) lean.Result[Node, build.Diagnostics] {
	return lean.Err[Node](failure("unexpected RangeStmt in checked tree"))
}
func SkipImportSpec(_ Context, _ lg.ImportSpec) lean.Result[Node, build.Diagnostics] {
	return accepted(Empty())
}
func RejectBadDecl(_ Context, _ lg.BadDecl) lean.Result[Node, build.Diagnostics] {
	return lean.Err[Node](failure("unexpected BadDecl in checked tree"))
}
func SkipDirective(_ Context, _ lg.Directive) lean.Result[Node, build.Diagnostics] {
	return accepted(Empty())
}
func RejectUnsupportedSyntax(_ Context, _ lg.UnsupportedSyntax) lean.Result[Node, build.Diagnostics] {
	return lean.Err[Node](failure("unexpected UnsupportedSyntax in checked tree"))
}
