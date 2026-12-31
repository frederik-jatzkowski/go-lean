package normalizemodel

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	cg "github.com/frederik-jatzkowski/go-lean/internal/core/middle/corego"
	fg "github.com/frederik-jatzkowski/go-lean/internal/core/middle/filteredgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

type Context struct{}

//golean:export
func Initialize(_ fg.Program) Context {
	return Context{}
}

// prepend attaches the suffix to a single lowered statement.
func prepend(body cg.Term, next cg.Term) cg.Term {
	switch term := body.Case().(type) {
	case cg.Continue:
		return next
	case cg.Returned:
		return body
	case cg.Let:
		return cg.MakeLet(term.Initializers, next)
	case cg.Branch:
		return cg.MakeBranch(term.Condition, term.Then, term.Else, next)
	case cg.Match:
		return cg.MakeMatch(term.Value, term.Arms, next)
	case cg.Arm:
		return body
	case cg.EndArms:
		return body
	}
	return body
}

func reverse(term cg.Term, all lean.List[cg.Term]) lean.List[cg.Term] {
	return lean.Cons(term, all)
}

func sequence(body lean.List[cg.Term]) cg.Term {
	return lean.FoldList(lean.FoldList(body, lean.List[cg.Term]{}, reverse), cg.MakeContinue(), prepend)
}

func chainArm(arm cg.Term, next cg.Term) cg.Term {
	switch term := arm.Case().(type) {
	case cg.Continue:
		return next
	case cg.Returned:
		return next
	case cg.Let:
		return next
	case cg.Branch:
		return next
	case cg.Match:
		return next
	case cg.EndArms:
		return next
	case cg.Arm:
		return cg.MakeArm(term.Variant, term.Payload, term.Body, next)
	}
	return next
}

//golean:export
func Bind(_ Context, values lean.List[cg.BindingInitializer]) lean.Result[cg.Term, build.Diagnostics] {
	return lean.Ok[cg.Term, build.Diagnostics](cg.MakeLet(values, cg.MakeContinue()))
}

//golean:export
func If(_ Context, condition cg.Expr, thenBody lean.List[cg.Term], elseBody lean.List[cg.Term]) lean.Result[cg.Term, build.Diagnostics] {
	return lean.Ok[cg.Term, build.Diagnostics](cg.MakeBranch(condition, sequence(thenBody), sequence(elseBody), cg.MakeContinue()))
}

//golean:export
func Match(_ Context, value cg.Expr, arms lean.List[cg.Term]) lean.Result[cg.Term, build.Diagnostics] {
	chain := lean.FoldList(lean.FoldList(arms, lean.List[cg.Term]{}, reverse), cg.MakeEndArms(), chainArm)
	return lean.Ok[cg.Term, build.Diagnostics](cg.MakeMatch(value, chain, cg.MakeContinue()))
}

//golean:export
func Arm(_ Context, variant cg.VariantRef, payload cg.Binder, body lean.List[cg.Term]) lean.Result[cg.Term, build.Diagnostics] {
	return lean.Ok[cg.Term, build.Diagnostics](cg.MakeArm(variant, payload, sequence(body), cg.MakeEndArms()))
}

//golean:export
func Function(_ Context, span lean.Option[build.SourceSpan], symbol cg.Symbol, params lean.List[cg.Parameter], result cg.Type, exported bool, termination string, contracts lean.List[cg.Contract], laws lean.List[cg.Proposition], body lean.List[cg.Term]) lean.Result[cg.Declaration, build.Diagnostics] {
	return lean.Ok[cg.Declaration, build.Diagnostics](cg.MakeFunction(span, symbol, params, result, sequence(body), exported, termination, contracts, laws))
}

//golean:export
func Method(c Context, span lean.Option[build.SourceSpan], symbol cg.Symbol, receiver cg.Parameter, params lean.List[cg.Parameter], result cg.Type, exported bool, termination string, contracts lean.List[cg.Contract], laws lean.List[cg.Proposition], body lean.List[cg.Term]) lean.Result[cg.Declaration, build.Diagnostics] {
	return Function(c, span, symbol, lean.Cons(receiver, params), result, exported, termination, contracts, laws, body)
}

//golean:export
func CallMethod(_ Context, typ cg.Type, method cg.Symbol, receiver cg.Expr, args lean.List[cg.Expr]) lean.Result[cg.Expr, build.Diagnostics] {
	return lean.Ok[cg.Expr, build.Diagnostics](cg.MakeCallFunction(typ, method, lean.Cons(receiver, args)))
}

//golean:export
func Text(_ Context, v fg.Text) lean.Result[cg.Text, build.Diagnostics] {
	return lean.Ok[cg.Text, build.Diagnostics](cg.MakeText(v.Value))
}

//golean:export
func Symbol(_ Context, v fg.Symbol) lean.Result[cg.Symbol, build.Diagnostics] {
	return lean.Ok[cg.Symbol, build.Diagnostics](cg.MakeSymbol(v.Package, v.Name, v.Receiver))
}

//golean:export
func Proposition(_ Context, v fg.Proposition) lean.Result[cg.Proposition, build.Diagnostics] {
	return lean.Ok[cg.Proposition, build.Diagnostics](cg.MakeProposition(v.Name, v.Lean))
}

//golean:export
func Discard(_ Context, _ fg.Discard) lean.Result[cg.Binder, build.Diagnostics] {
	return lean.Ok[cg.Binder, build.Diagnostics](cg.MakeDiscard())
}

//golean:export
func BoolValue(_ Context, v fg.BoolValue) lean.Result[cg.ScalarValue, build.Diagnostics] {
	return lean.Ok[cg.ScalarValue, build.Diagnostics](cg.MakeBoolValue(v.Value))
}
