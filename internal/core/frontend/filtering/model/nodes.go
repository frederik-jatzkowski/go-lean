package filteringmodel

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	lg "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	tg "github.com/frederik-jatzkowski/go-lean/internal/core/middle/filteredgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

type Node struct {
	Expr      tg.Expr
	Type      TypePart
	Object    uint
	Name      string
	Selection lg.Selection
	Stmts     lean.List[tg.Statement]
	Decls     lean.List[tg.Declaration]
	Values    lean.List[tg.Expr]
	Missing   bool
	IsType    bool
}

func Empty() Node {
	return Node{Missing: true, Expr: tg.Expr{}, Type: emptyType(), Object: 0, Name: "", Selection: lg.MakeSelection(0, lg.GoType{}, 0, false), Stmts: lean.List[tg.Statement]{}, Decls: lean.List[tg.Declaration]{}, Values: lean.List[tg.Expr]{}, IsType: false}
}

func expression(e tg.Expr) Node {
	return Node{Expr: e, Type: emptyType(), Object: 0, Name: "", Selection: lg.MakeSelection(0, lg.GoType{}, 0, false), Stmts: lean.List[tg.Statement]{}, Decls: lean.List[tg.Declaration]{}, Values: lean.List[tg.Expr]{}, Missing: false, IsType: false}
}

func statement(s tg.Statement) Node {
	return Node{Expr: tg.Expr{}, Type: emptyType(), Object: 0, Name: "", Selection: lg.MakeSelection(0, lg.GoType{}, 0, false), Stmts: lean.Cons(s, lean.List[tg.Statement]{}), Decls: lean.List[tg.Declaration]{}, Values: lean.List[tg.Expr]{}, Missing: false, IsType: false}
}

func declaration(d tg.Declaration) Node {
	return Node{Expr: tg.Expr{}, Type: emptyType(), Object: 0, Name: "", Selection: lg.MakeSelection(0, lg.GoType{}, 0, false), Stmts: lean.List[tg.Statement]{}, Decls: lean.Cons(d, lean.List[tg.Declaration]{}), Values: lean.List[tg.Expr]{}, Missing: false, IsType: false}
}

func accepted(n Node) lean.Result[Node, build.Diagnostics] {
	return lean.Ok[Node, build.Diagnostics](n)
}

func binder(id uint, name string) tg.Binder {
	if id == 0 || name == "_" || name == "" {
		return tg.MakeDiscard()
	}
	return tg.MakeLocalBinder(id, name)
}

func unsigned(t TypePart) bool {
	return t.Basic == "uint" || t.Basic == "uint8" || t.Basic == "uint16" || t.Basic == "uint32" || t.Basic == "uint64"
}

func stringType(t TypePart) bool { return t.Basic == "string" || t.Basic == "untyped string" }

func pickLiteral(t TypePart, value lg.Constant) tg.Expr {
	if !value.Present {
		return tg.MakeZero(t.Value)
	}
	if value.Integer {
		if unsigned(t) || !value.FitsSigned {
			return tg.MakeUnsignedLiteral(t.Value, value.Unsigned)
		}
		return tg.MakeSignedLiteral(t.Value, value.Signed)
	}
	if stringType(t) {
		return tg.MakeStringLiteral(value.Value)
	}
	return tg.MakeBooleanLiteral(value.Value == "true")
}

func Literal(_ Context, t TypePart, value lg.Constant) lean.Result[Node, build.Diagnostics] {
	return accepted(expression(pickLiteral(t, value)))
}

func Identifier(c Context, id uint, name string, t TypePart, isType bool) lean.Result[Node, build.Diagnostics] {
	o := object(c, id)
	return accepted(Node{Expr: reference(c, o, id, t), Type: t, Object: id, Name: name, Selection: lg.MakeSelection(0, lg.GoType{}, 0, false), Stmts: lean.List[tg.Statement]{}, Decls: lean.List[tg.Declaration]{}, Values: lean.List[tg.Expr]{}, Missing: false, IsType: isType})
}

func reference(c Context, o lg.Object, id uint, t TypePart) tg.Expr {
	if o.Kind == "constant" {
		if !c.Packages.Contains(o.Package) {
			return pickLiteral(t, o.Value)
		}
		switch typ := o.Type.Case().(type) {
		case lg.MissingType:
			return pickLiteral(t, o.Value)
		case lg.RecursiveType:
			return tg.MakeConstantRef(t.Value, tg.MakeSymbol(o.Package, o.Name, ""))
		case lg.ResolvedType:
			if typ.Basic == "untyped int" || typ.Basic == "untyped rune" || typ.Basic == "untyped bool" || typ.Basic == "untyped string" {
				return pickLiteral(t, o.Value)
			}
		case lg.TypeMember:
			return tg.MakeConstantRef(t.Value, tg.MakeSymbol(o.Package, o.Name, ""))
		case lg.UnionTerm:
			return tg.MakeConstantRef(t.Value, tg.MakeSymbol(o.Package, o.Name, ""))
		}
		return tg.MakeConstantRef(t.Value, tg.MakeSymbol(o.Package, o.Name, ""))
	}
	return tg.MakeLocalRef(t.Value, id)
}

func Select(c Context, id uint, t TypePart, kind lg.Selection, base Node, isType bool, constant lg.Constant) lean.Result[Node, build.Diagnostics] {
	o := object(c, id)
	return accepted(Node{Expr: selectorExpr(c, o, id, t, kind, base, constant), Type: t, Object: id, Name: o.Name, Selection: kind, Stmts: lean.List[tg.Statement]{}, Decls: lean.List[tg.Declaration]{}, Values: lean.Cons(base.Expr, lean.List[tg.Expr]{}), Missing: false, IsType: isType})
}

func selectorExpr(c Context, o lg.Object, id uint, t TypePart, selection lg.Selection, base Node, value lg.Constant) tg.Expr {
	if selection.Kind == 1 {
		return tg.MakeReadField(t.Value, base.Expr, o.Name)
	}
	if value.Present && o.Kind != "constant" {
		return pickLiteral(t, value)
	}
	return reference(c, o, id, t)
}

func Binary(_ Context, op string, t TypePart, constant lg.Constant, l Node, r Node) lean.Result[Node, build.Diagnostics] {
	if constant.Present {
		return accepted(expression(pickLiteral(t, constant)))
	}
	if op == "+" {
		return accepted(expression(tg.MakeAdd(t.Value, l.Expr, r.Expr)))
	}
	if op == "-" {
		return accepted(expression(tg.MakeSubtract(t.Value, l.Expr, r.Expr)))
	}
	if op == "==" {
		return accepted(expression(tg.MakeEqual(l.Expr, r.Expr)))
	}
	if op == "!=" {
		return accepted(expression(tg.MakeNotEqual(l.Expr, r.Expr)))
	}
	if op == "<" {
		return accepted(expression(tg.MakeLess(l.Expr, r.Expr)))
	}
	if op == "<=" {
		return accepted(expression(tg.MakeLessEqual(l.Expr, r.Expr)))
	}
	if op == ">" {
		return accepted(expression(tg.MakeGreater(l.Expr, r.Expr)))
	}
	if op == ">=" {
		return accepted(expression(tg.MakeGreaterEqual(l.Expr, r.Expr)))
	}
	if op == "&&" {
		return accepted(expression(tg.MakeAnd(l.Expr, r.Expr)))
	}
	if op == "||" {
		return accepted(expression(tg.MakeOr(l.Expr, r.Expr)))
	}
	return lean.Err[Node](failure("unsupported binary operator in checked tree"))
}

func Unary(_ Context, op string, t TypePart, constant lg.Constant, value Node) lean.Result[Node, build.Diagnostics] {
	if constant.Present {
		return accepted(expression(pickLiteral(t, constant)))
	}
	if op == "!" {
		return accepted(expression(tg.MakeNot(value.Expr)))
	}
	return lean.Err[Node](failure("unsupported unary operator in checked tree"))
}

func Return(_ Context, values lean.List[Node]) lean.Result[Node, build.Diagnostics] {
	return accepted(statement(tg.MakeReturn(first(values).Expr)))
}

func firstStep(n Node, _ Node) lean.FoldControl[Node] {
	return lean.FoldControl[Node]{State: n, Stop: true}
}
func first(values lean.List[Node]) Node { return lean.FoldListUntil(values, Empty(), firstStep).State }

func If(_ Context, condition Node, yes Node, no Node) lean.Result[Node, build.Diagnostics] {
	return accepted(statement(tg.MakeIf(condition.Expr, yes.Stmts, no.Stmts)))
}

func appendStmt(s tg.Statement, xs lean.List[tg.Statement]) lean.List[tg.Statement] {
	return lean.Cons(s, xs)
}
func appendDecl(d tg.Declaration, xs lean.List[tg.Declaration]) lean.List[tg.Declaration] {
	return lean.Cons(d, xs)
}

func reverseNodes(n Node, xs lean.List[Node]) lean.List[Node] { return lean.Cons(n, xs) }
func joinStmt(n Node, xs lean.List[tg.Statement]) lean.List[tg.Statement] {
	return lean.FoldList(lean.FoldList(n.Stmts, lean.List[tg.Statement]{}, appendStmt), xs, appendStmt)
}
func joinDecl(n Node, xs lean.List[tg.Declaration]) lean.List[tg.Declaration] {
	return lean.FoldList(lean.FoldList(n.Decls, lean.List[tg.Declaration]{}, appendDecl), xs, appendDecl)
}

func Group(_ Context, nodes lean.List[Node]) lean.Result[Node, build.Diagnostics] {
	reversed := lean.FoldList(nodes, lean.List[Node]{}, reverseNodes)
	return accepted(Node{Expr: tg.Expr{}, Type: emptyType(), Object: 0, Name: "", Selection: lg.MakeSelection(0, lg.GoType{}, 0, false), Stmts: lean.FoldList(reversed, lean.List[tg.Statement]{}, joinStmt), Decls: lean.FoldList(reversed, lean.List[tg.Declaration]{}, joinDecl), Values: lean.List[tg.Expr]{}, Missing: false, IsType: false})
}
