package sourcefacts

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	lg "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

func Span(node lg.Node) lean.Option[build.SourceSpan] {
	if n, ok := node.Case().(interface {
		UseSpan() lean.Option[build.SourceSpan]
	}); ok {
		return n.UseSpan()
	}
	return lean.None[build.SourceSpan]()
}

func TypeOf(node lg.Node) lg.GoType {
	if n, ok := node.Case().(interface{ UseType() lg.GoType }); ok {
		return n.UseType()
	}
	return lg.GoType{}
}

func Unalias(typ lg.GoType) lg.GoType {
	for {
		t, ok := typ.Case().(lg.ResolvedType)
		if !ok || t.Kind != "alias" {
			return typ
		}
		typ = t.Underlying
	}
}

func Basic(typ lg.GoType) string {
	for {
		t, ok := typ.Case().(lg.ResolvedType)
		if !ok {
			return ""
		}
		if t.Kind == "basic" {
			return t.Basic
		}
		if t.Kind != "named" && t.Kind != "alias" {
			return ""
		}
		typ = t.Underlying
	}
}

func HasReceiver(t lg.ResolvedType) bool {
	_, ok := t.Receiver.Case().(lg.TypeMember)
	return ok
}

func EnumSwitchCall(node lg.Node) (lg.CallExpr, bool) {
	_, call, ok := EnumSwitchParts(node)
	return call, ok
}

func EnumSwitchParts(node lg.Node) (lean.Option[build.SourceSpan], lg.CallExpr, bool) {
	var expression lg.Node
	switch n := node.Case().(type) {
	case lg.ExprStmt:
		expression = n.Operand
	case lg.AssignStmt:
		args := Items(n.Rhs)
		if len(args) != 1 {
			return lean.None[build.SourceSpan](), lg.CallExpr{}, false
		}
		expression = args[0]
	}
	assertion, ok := expression.Case().(lg.TypeAssertExpr)
	if !ok {
		return lean.None[build.SourceSpan](), lg.CallExpr{}, false
	}
	call, ok := assertion.Operand.Case().(lg.CallExpr)
	return assertion.Span, call, ok
}

func (index Index) ConcreteCallTarget(call lg.CallExpr) uint {
	id := Callee(call.Fun)
	object := index.Objects[id]
	if object.Package == CuratedPackage {
		switch object.Name {
		case "FoldN", "FoldNUntil", "FoldList", "FoldListUntil":
			if args := Items(call.Args); len(args) == 3 {
				return Callee(args[2])
			}
		}
		return 0
	}
	if object.Kind != "function" || object.EnumConstructorOwner != 0 || object.EnumCase != 0 {
		return 0
	}
	return id
}
