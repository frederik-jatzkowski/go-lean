package filteringmodel

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	lg "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	tg "github.com/frederik-jatzkowski/go-lean/internal/core/middle/filteredgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

func reverseLaw(p lg.Proposition, values lean.List[lg.Proposition]) lean.List[lg.Proposition] {
	return lean.Cons(p, values)
}
func convertLaw(p lg.Proposition, values lean.List[tg.Proposition]) lean.List[tg.Proposition] {
	return lean.Cons(tg.MakeProposition(p.Name, p.Lean), values)
}
func laws(xs lean.List[lg.Proposition]) lean.List[tg.Proposition] {
	return lean.FoldList(lean.FoldList(xs, lean.List[lg.Proposition]{}, reverseLaw), lean.List[tg.Proposition]{}, convertLaw)
}
func reverseText(p lg.Text, values lean.List[lg.Text]) lean.List[lg.Text] {
	return lean.Cons(p, values)
}
func convertText(p lg.Text, values lean.List[tg.Text]) lean.List[tg.Text] {
	return lean.Cons(tg.MakeText(p.Value), values)
}

func Package(_ Context, path string, name string, width int, files lean.List[Node], propositions lean.List[lg.Proposition], imports lean.List[lg.Text], modelImports lean.List[lg.Text]) lean.Result[tg.Package, build.Diagnostics] {
	declarations := lean.FoldList(lean.FoldList(files, lean.List[Node]{}, reverseNodes), lean.List[tg.Declaration]{}, joinDecl)
	leanImports := lean.FoldList(lean.FoldList(imports, lean.List[lg.Text]{}, reverseText), lean.List[tg.Text]{}, convertText)
	return lean.Ok[tg.Package, build.Diagnostics](tg.MakePackage(path, name, width, lean.FoldList(lean.FoldList(modelImports, lean.List[lg.Text]{}, reverseText), lean.List[tg.Text]{}, convertText), leanImports, declarations, laws(propositions)))
}

func Function(c Context, span lean.Option[build.SourceSpan], id uint, signature TypePart, receiver bool, body Node) lean.Result[Node, build.Diagnostics] {
	f := object(c, id).Function
	if f.Opaque {
		return accepted(opaqueFunction(c, span, id, signature, receiver, laws(f.Assumptions)))
	}
	if receiver {
		return accepted(declaration(tg.MakeValueMethod(span, methodSymbol(c, id), signature.Receiver, signature.Parameters, signature.Result, body.Stmts, f.Export, f.Termination, laws(f.Laws))))
	}
	return accepted(declaration(tg.MakeFunction(span, symbol(c, id), signature.Parameters, signature.Result, body.Stmts, f.Export, f.Termination, laws(f.Laws))))
}

func opaqueFunction(c Context, span lean.Option[build.SourceSpan], id uint, signature TypePart, receiver bool, assumptions lean.List[tg.Proposition]) Node {
	if receiver {
		return declaration(tg.MakeOpaqueFunction(span, methodSymbol(c, id), lean.Cons(signature.Receiver, signature.Parameters), signature.Result, assumptions))
	}
	return declaration(tg.MakeOpaqueFunction(span, symbol(c, id), signature.Parameters, signature.Result, assumptions))
}

type variantsState struct {
	Context Context
	Values  lean.List[tg.Variant]
}

func reverseID(id lg.Identity, ids lean.List[lg.Identity]) lean.List[lg.Identity] {
	return lean.Cons(id, ids)
}
func enumVariant(id lg.Identity, state variantsState) variantsState {
	s := symbol(state.Context, id.Value)
	return variantsState{Context: state.Context, Values: lean.Cons(tg.MakeVariant(s.Name, tg.MakeNamedType(s)), state.Values)}
}

func DeclareType(c Context, name Node) lean.Result[Node, build.Diagnostics] {
	o := object(c, name.Object)
	s := symbol(c, name.Object)
	if o.HasEnum {
		state := lean.FoldList(lean.FoldList(o.EnumPayloads, lean.List[lg.Identity]{}, reverseID), variantsState{Context: c, Values: lean.List[tg.Variant]{}}, enumVariant)
		return accepted(declaration(tg.MakeEnum(s, state.Values, tg.MakeVariantRef(s, o.EnumDefault))))
	}
	if name.Type.Name == "alias" {
		return accepted(declaration(tg.MakeAlias(s, name.Type.Result)))
	}
	if name.Type.Name == "struct" {
		return accepted(declaration(tg.MakeRecord(s, name.Type.Fields)))
	}
	return accepted(declaration(tg.MakeScalarDefinition(s, name.Type.Result)))
}

type constantsState struct {
	Context Context
	Values  lean.List[tg.Declaration]
}

func constantValue(value lg.Constant, t TypePart) tg.ScalarValue {
	if value.Integer {
		if unsigned(t) || !value.FitsSigned {
			return tg.MakeUnsignedValue(value.Unsigned)
		}
		return tg.MakeSignedValue(value.Signed)
	}
	if stringType(t) {
		return tg.MakeStringValue(value.Value)
	}
	return tg.MakeBoolValue(value.Value == "true")
}

func declareConstant(n Node, state constantsState) constantsState {
	o := object(state.Context, n.Object)
	s := symbol(state.Context, n.Object)
	value := tg.MakeConstant(s, constantValue(o.Value, n.Type), n.Type.Value)
	return constantsState{Context: state.Context, Values: lean.Cons(value, state.Values)}
}

func Value(c Context, names lean.List[Node], values lean.List[Node]) lean.Result[Node, build.Diagnostics] {
	if !c.Top {
		return Bind(c, names, values)
	}
	state := lean.FoldList(lean.FoldList(names, lean.List[Node]{}, reverseNodes), constantsState{Context: c, Values: lean.List[tg.Declaration]{}}, declareConstant)
	return accepted(Node{Expr: tg.Expr{}, Type: emptyType(), Object: 0, Name: "", Selection: lg.MakeSelection(0, lg.GoType{}, 0, false), Stmts: lean.List[tg.Statement]{}, Decls: state.Values, Values: lean.List[tg.Expr]{}, Missing: false, IsType: false})
}
