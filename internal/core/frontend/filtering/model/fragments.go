//golean:generate:enum Fragment { Node default }
//golean:generate:enum TypeFragment { TypePart default }
package filteringmodel

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	lg "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	tg "github.com/frederik-jatzkowski/go-lean/internal/core/middle/filteredgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

func nodeFragment(f Fragment) Node {
	switch n := f.Case().(type) {
	case Node:
		return n
	}
	return Empty()
}

func typeFragment(f TypeFragment) TypePart {
	switch t := f.Case().(type) {
	case TypePart:
		return t
	}
	return emptyType()
}

func nodeListStep(f Fragment, xs lean.List[Node]) lean.List[Node] {
	return lean.Cons(nodeFragment(f), xs)
}
func typeListStep(f TypeFragment, xs lean.List[TypePart]) lean.List[TypePart] {
	return lean.Cons(typeFragment(f), xs)
}
func nodeList(xs lean.List[Fragment]) lean.List[Node] {
	return lean.FoldList(lean.FoldList(xs, lean.List[Node]{}, nodeListStep), lean.List[Node]{}, reverseNodes)
}
func typeList(xs lean.List[TypeFragment]) lean.List[TypePart] {
	return lean.FoldList(lean.FoldList(xs, lean.List[TypePart]{}, typeListStep), lean.List[TypePart]{}, reverseType)
}
func liftNode(result lean.Result[Node, build.Diagnostics]) lean.Result[Fragment, build.Diagnostics] {
	if !result.IsOk() {
		return lean.Err[Fragment](result.Error().UnwrapOr(build.Diagnostics{}))
	}
	return lean.Ok[Fragment, build.Diagnostics](NewFragmentNode(result.Value().UnwrapOr(Empty())))
}
func liftType(result lean.Result[TypePart, build.Diagnostics]) lean.Result[TypeFragment, build.Diagnostics] {
	if !result.IsOk() {
		return lean.Err[TypeFragment](result.Error().UnwrapOr(build.Diagnostics{}))
	}
	return lean.Ok[TypeFragment, build.Diagnostics](NewTypeFragmentTypePart(result.Value().UnwrapOr(emptyType())))
}

func LowerBind(unused0 Context, names lean.List[Fragment], values lean.List[Fragment]) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(Bind(unused0, nodeList(names), nodeList(values)))
}
func LowerKeyed(unused0 Context, key Fragment, value Fragment) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(Keyed(unused0, nodeFragment(key), nodeFragment(value)))
}
func LowerComposite(unused0 Context, t TypeFragment, values lean.List[Fragment]) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(Composite(unused0, typeFragment(t), nodeList(values)))
}
func LowerArm(c Context, types lean.List[Fragment], binding uint, body lean.List[Fragment]) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(Arm(c, nodeList(types), binding, nodeList(body)))
}
func LowerMatch(unused0 Context, value Fragment, body Fragment) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(Match(unused0, nodeFragment(value), nodeFragment(body)))
}
func LowerCall(c Context, t TypeFragment, constant lg.Constant, target Fragment, nodes lean.List[Fragment]) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(Call(c, typeFragment(t), constant, nodeFragment(target), nodeList(nodes)))
}
func LowerPackage(unused0 Context, path string, name string, width int, files lean.List[Fragment], propositions lean.List[lg.Proposition], imports lean.List[lg.Text], modelImports lean.List[lg.Text]) lean.Result[tg.Package, build.Diagnostics] {
	return Package(unused0, path, name, width, nodeList(files), propositions, imports, modelImports)
}
func LowerFunction(c Context, span lean.Option[build.SourceSpan], id uint, signature TypeFragment, receiver bool, contracts lean.List[TypeFragment], body Fragment) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(Function(c, span, id, typeFragment(signature), receiver, typeList(contracts), nodeFragment(body)))
}
func LowerDeclareType(c Context, name Fragment) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(DeclareType(c, nodeFragment(name)))
}
func LowerValue(c Context, names lean.List[Fragment], values lean.List[Fragment]) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(Value(c, nodeList(names), nodeList(values)))
}
func LowerLiteral(unused0 Context, t TypeFragment, value lg.Constant) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(Literal(unused0, typeFragment(t), value))
}
func LowerIdentifier(c Context, id uint, name string, t TypeFragment, isType bool) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(Identifier(c, id, name, typeFragment(t), isType))
}
func LowerSelect(c Context, id uint, t TypeFragment, kind lg.Selection, base Fragment, isType bool, constant lg.Constant) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(Select(c, id, typeFragment(t), kind, nodeFragment(base), isType, constant))
}
func LowerBinary(unused0 Context, op string, t TypeFragment, constant lg.Constant, l Fragment, r Fragment) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(Binary(unused0, op, typeFragment(t), constant, nodeFragment(l), nodeFragment(r)))
}
func LowerUnary(unused0 Context, op string, t TypeFragment, constant lg.Constant, value Fragment) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(Unary(unused0, op, typeFragment(t), constant, nodeFragment(value)))
}
func LowerReturn(unused0 Context, values lean.List[Fragment]) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(Return(unused0, nodeList(values)))
}
func LowerIf(unused0 Context, condition Fragment, yes Fragment, no Fragment) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(If(unused0, nodeFragment(condition), nodeFragment(yes), nodeFragment(no)))
}
func LowerGroup(unused0 Context, nodes lean.List[Fragment]) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(Group(unused0, nodeList(nodes)))
}
func LowerEmptyType(unused0 Context, unused1 lg.MissingType) lean.Result[TypeFragment, build.Diagnostics] {
	return liftType(EmptyType(unused0, unused1))
}
func LowerCycleType(unused0 Context, unused1 lg.RecursiveType) lean.Result[TypeFragment, build.Diagnostics] {
	return liftType(CycleType(unused0, unused1))
}
func LowerUnionType(unused0 Context, unused1 lg.UnionTerm) lean.Result[TypeFragment, build.Diagnostics] {
	return liftType(UnionType(unused0, unused1))
}
func LowerMember(unused0 Context, id uint, name string, value TypeFragment) lean.Result[TypeFragment, build.Diagnostics] {
	return liftType(Member(unused0, id, name, typeFragment(value)))
}
func LowerType(c Context, kind string, basic string, id uint, underlying TypeFragment, args lean.List[TypeFragment], receiver TypeFragment, fields lean.List[TypeFragment], params lean.List[TypeFragment], results lean.List[TypeFragment]) lean.Result[TypeFragment, build.Diagnostics] {
	return liftType(Type(c, kind, basic, id, typeFragment(underlying), typeList(args), typeFragment(receiver), typeList(fields), typeList(params), typeList(results)))
}
func LowerSkipMissing(unused0 Context, unused1 lg.Missing) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(SkipMissing(unused0, unused1))
}
func LowerSkipComment(unused0 Context, unused1 lg.Comment) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(SkipComment(unused0, unused1))
}
func LowerSkipCommentGroup(unused0 Context, unused1 lg.CommentGroup) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(SkipCommentGroup(unused0, unused1))
}
func LowerSkipField(unused0 Context, unused1 lg.Field) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(SkipField(unused0, unused1))
}
func LowerSkipFieldList(unused0 Context, unused1 lg.FieldList) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(SkipFieldList(unused0, unused1))
}
func LowerRejectBadExpr(unused0 Context, unused1 lg.BadExpr) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(RejectBadExpr(unused0, unused1))
}
func LowerSkipEllipsis(unused0 Context, unused1 lg.Ellipsis) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(SkipEllipsis(unused0, unused1))
}
func LowerRejectFuncLit(unused0 Context, unused1 lg.FuncLit) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(RejectFuncLit(unused0, unused1))
}
func LowerRejectSliceExpr(unused0 Context, unused1 lg.SliceExpr) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(RejectSliceExpr(unused0, unused1))
}
func LowerSkipStarExpr(unused0 Context, unused1 lg.StarExpr) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(SkipStarExpr(unused0, unused1))
}
func LowerSkipArrayType(unused0 Context, unused1 lg.ArrayType) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(SkipArrayType(unused0, unused1))
}
func LowerSkipStructType(unused0 Context, unused1 lg.StructType) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(SkipStructType(unused0, unused1))
}
func LowerSkipFuncType(unused0 Context, unused1 lg.FuncType) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(SkipFuncType(unused0, unused1))
}
func LowerSkipInterfaceType(unused0 Context, unused1 lg.InterfaceType) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(SkipInterfaceType(unused0, unused1))
}
func LowerSkipMapType(unused0 Context, unused1 lg.MapType) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(SkipMapType(unused0, unused1))
}
func LowerSkipChanType(unused0 Context, unused1 lg.ChanType) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(SkipChanType(unused0, unused1))
}
func LowerRejectBadStmt(unused0 Context, unused1 lg.BadStmt) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(RejectBadStmt(unused0, unused1))
}
func LowerRejectEmptyStmt(unused0 Context, unused1 lg.EmptyStmt) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(RejectEmptyStmt(unused0, unused1))
}
func LowerRejectLabeledStmt(unused0 Context, unused1 lg.LabeledStmt) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(RejectLabeledStmt(unused0, unused1))
}
func LowerRejectSendStmt(unused0 Context, unused1 lg.SendStmt) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(RejectSendStmt(unused0, unused1))
}
func LowerRejectIncDecStmt(unused0 Context, unused1 lg.IncDecStmt) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(RejectIncDecStmt(unused0, unused1))
}
func LowerRejectGoStmt(unused0 Context, unused1 lg.GoStmt) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(RejectGoStmt(unused0, unused1))
}
func LowerRejectDeferStmt(unused0 Context, unused1 lg.DeferStmt) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(RejectDeferStmt(unused0, unused1))
}
func LowerRejectBranchStmt(unused0 Context, unused1 lg.BranchStmt) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(RejectBranchStmt(unused0, unused1))
}
func LowerRejectSwitchStmt(unused0 Context, unused1 lg.SwitchStmt) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(RejectSwitchStmt(unused0, unused1))
}
func LowerRejectCommClause(unused0 Context, unused1 lg.CommClause) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(RejectCommClause(unused0, unused1))
}
func LowerRejectSelectStmt(unused0 Context, unused1 lg.SelectStmt) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(RejectSelectStmt(unused0, unused1))
}
func LowerRejectForStmt(unused0 Context, unused1 lg.ForStmt) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(RejectForStmt(unused0, unused1))
}
func LowerRejectRangeStmt(unused0 Context, unused1 lg.RangeStmt) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(RejectRangeStmt(unused0, unused1))
}
func LowerSkipImportSpec(unused0 Context, unused1 lg.ImportSpec) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(SkipImportSpec(unused0, unused1))
}
func LowerRejectBadDecl(unused0 Context, unused1 lg.BadDecl) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(RejectBadDecl(unused0, unused1))
}
func LowerSkipDirective(unused0 Context, unused1 lg.Directive) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(SkipDirective(unused0, unused1))
}
func LowerRejectUnsupportedSyntax(unused0 Context, unused1 lg.UnsupportedSyntax) lean.Result[Fragment, build.Diagnostics] {
	return liftNode(RejectUnsupportedSyntax(unused0, unused1))
}
