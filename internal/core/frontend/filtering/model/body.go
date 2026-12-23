package filteringmodel

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	tg "github.com/frederik-jatzkowski/go-lean/internal/core/middle/filteredgo"
	lg "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

type bindState struct {
	Remaining lean.Array[Node]
	Index     uint
	Bindings  lean.List[tg.BindingInitializer]
}

func bindStep(name Node, s bindState) bindState {
	value := s.Remaining.Get(s.Index).UnwrapOr(expression(tg.MakeZero(name.Type.Value)))
	init := tg.MakeBindingInitializer(binder(name.Object, name.Name), name.Type.Value, value.Expr)
	return bindState{Remaining: s.Remaining, Index: s.Index + 1, Bindings: lean.Cons(init, s.Bindings)}
}

func reverseBinding(x tg.BindingInitializer, xs lean.List[tg.BindingInitializer]) lean.List[tg.BindingInitializer] {
	return lean.Cons(x, xs)
}

func Bind(_ Context, names lean.List[Node], values lean.List[Node]) lean.Result[Node, build.Diagnostics] {
	state := lean.FoldList(names, bindState{Remaining: lean.FoldList(values, lean.Array[Node]{}, nodeStep), Index: 0, Bindings: lean.List[tg.BindingInitializer]{}}, bindStep)
	bindings := lean.FoldList(state.Bindings, lean.List[tg.BindingInitializer]{}, reverseBinding)
	return accepted(Node{Expr: first(values).Expr, Type: first(values).Type, Object: 0, Name: "", Selection: lg.MakeSelection(0, lg.GoType{}, 0, false), Stmts: lean.Cons(tg.MakeBind(bindings), lean.List[tg.Statement]{}), Decls: lean.List[tg.Declaration]{}, Values: lean.List[tg.Expr]{}, Missing: false, IsType: false})
}

func Keyed(_ Context, key Node, value Node) lean.Result[Node, build.Diagnostics] {
	return accepted(Node{Expr: value.Expr, Type: value.Type, Object: 0, Name: key.Name, Selection: lg.MakeSelection(0, lg.GoType{}, 0, false), Stmts: lean.List[tg.Statement]{}, Decls: lean.List[tg.Declaration]{}, Values: lean.List[tg.Expr]{}, Missing: false, IsType: false})
}

func indexField(n Node, m lean.OrderedMap[string, tg.Expr]) lean.OrderedMap[string, tg.Expr] {
	return m.Insert(n.Name, n.Expr)
}

type recordValues struct {
	Fields lean.OrderedMap[string, tg.Expr]
	Values lean.List[tg.Expr]
}

func fieldValue(f tg.Field, state recordValues) recordValues {
	return recordValues{Fields: state.Fields, Values: lean.Cons(state.Fields.Find(f.Name).UnwrapOr(tg.Expr{}), state.Values)}
}
func reverseField(f tg.Field, values lean.List[tg.Field]) lean.List[tg.Field] {
	return lean.Cons(f, values)
}

func Composite(_ Context, t TypePart, values lean.List[Node]) lean.Result[Node, build.Diagnostics] {
	if values.IsEmpty() {
		return accepted(expression(tg.MakeZero(t.Value)))
	}
	fields := lean.FoldList(values, lean.OrderedMap[string, tg.Expr]{}, indexField)
	if t.Curated == "FoldControl" {
		return accepted(expression(tg.MakeMakeFoldControl(t.Value, fields.Find("State").UnwrapOr(tg.Expr{}), fields.Find("Stop").UnwrapOr(tg.Expr{}))))
	}
	state := lean.FoldList(lean.FoldList(t.Fields, lean.List[tg.Field]{}, reverseField), recordValues{Fields: fields, Values: lean.List[tg.Expr]{}}, fieldValue)
	return accepted(expression(tg.MakeRecordLiteral(t.Value, state.Values)))
}

func Arm(c Context, types lean.List[Node], binding uint, body lean.List[Node]) lean.Result[Node, build.Diagnostics] {
	variant := first(types)
	identity := object(c, variant.Type.ID)
	stmts := lean.FoldList(lean.FoldList(body, lean.List[Node]{}, reverseNodes), lean.List[tg.Statement]{}, joinStmt)
	arm := tg.MakeEnumArm(tg.MakeVariantRef(tg.MakeSymbol("", "", ""), identity.Name), binder(binding, object(c, binding).Name), stmts)
	return accepted(statement(arm))
}

type EnumArms struct {
	Enum tg.Symbol
	Arms lean.List[tg.Statement]
}

func setArmEnum(arm tg.Statement, state EnumArms) EnumArms {
	switch a := arm.Case().(type) {
	case tg.EnumArm:
		next := tg.MakeEnumArm(tg.MakeVariantRef(state.Enum, a.Variant.Name), a.Payload, a.Body)
		return EnumArms{Enum: state.Enum, Arms: lean.Cons(next, state.Arms)}
	case tg.Return:
		return state
	case tg.Bind:
		return state
	case tg.If:
		return state
	case tg.MatchEnum:
		return state
	}
	return state
}

func Match(_ Context, value Node, body Node) lean.Result[Node, build.Diagnostics] {
	switch t := value.Type.Value.Case().(type) {
	case tg.NamedType:
		state := lean.FoldList(lean.FoldList(body.Stmts, lean.List[tg.Statement]{}, appendStmt), EnumArms{Enum: t.Symbol, Arms: lean.List[tg.Statement]{}}, setArmEnum)
		return accepted(statement(tg.MakeMatchEnum(value.Expr, state.Arms)))
	case tg.BoolType:
		return lean.Err[Node](failure("checked enum match lost its enum identity"))
	case tg.StringType:
		return lean.Err[Node](failure("checked enum match lost its enum identity"))
	case tg.Int8Type:
		return lean.Err[Node](failure("checked enum match lost its enum identity"))
	case tg.Int16Type:
		return lean.Err[Node](failure("checked enum match lost its enum identity"))
	case tg.Int32Type:
		return lean.Err[Node](failure("checked enum match lost its enum identity"))
	case tg.Int64Type:
		return lean.Err[Node](failure("checked enum match lost its enum identity"))
	case tg.Uint8Type:
		return lean.Err[Node](failure("checked enum match lost its enum identity"))
	case tg.Uint16Type:
		return lean.Err[Node](failure("checked enum match lost its enum identity"))
	case tg.Uint32Type:
		return lean.Err[Node](failure("checked enum match lost its enum identity"))
	case tg.Uint64Type:
		return lean.Err[Node](failure("checked enum match lost its enum identity"))
	case tg.ByteArrayType:
		return lean.Err[Node](failure("checked enum match lost its enum identity"))
	case tg.BitVecType:
		return lean.Err[Node](failure("checked enum match lost its enum identity"))
	case tg.ArrayType:
		return lean.Err[Node](failure("checked enum match lost its enum identity"))
	case tg.OrderedMapType:
		return lean.Err[Node](failure("checked enum match lost its enum identity"))
	case tg.OrderedSetType:
		return lean.Err[Node](failure("checked enum match lost its enum identity"))
	case tg.BoxType:
		return lean.Err[Node](failure("checked enum match lost its enum identity"))
	case tg.OptionType:
		return lean.Err[Node](failure("checked enum match lost its enum identity"))
	case tg.ListType:
		return lean.Err[Node](failure("checked enum match lost its enum identity"))
	case tg.FoldControlType:
		return lean.Err[Node](failure("checked enum match lost its enum identity"))
	case tg.ResultType:
		return lean.Err[Node](failure("checked enum match lost its enum identity"))
	}
	return lean.Err[Node](failure("invalid enum type"))
}
