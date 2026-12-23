package filteringmodel

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	lg "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	tg "github.com/frederik-jatzkowski/go-lean/internal/core/middle/filteredgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

func nodeStep(n Node, nodes lean.Array[Node]) lean.Array[Node]  { return nodes.Push(n) }
func exprStep(n Node, xs lean.List[tg.Expr]) lean.List[tg.Expr] { return lean.Cons(n.Expr, xs) }
func expressions(nodes lean.List[Node]) lean.List[tg.Expr] {
	return lean.FoldList(lean.FoldList(nodes, lean.List[Node]{}, reverseNodes), lean.List[tg.Expr]{}, exprStep)
}
func firstExpr(value tg.Expr, _ tg.Expr) lean.FoldControl[tg.Expr] {
	return lean.FoldControl[tg.Expr]{State: value, Stop: true}
}
func baseExpr(target Node) tg.Expr {
	return lean.FoldListUntil(target.Values, tg.Expr{}, firstExpr).State
}

func receiverObject(value lg.GoType) uint {
	switch t := value.Case().(type) {
	case lg.ResolvedType:
		if t.Kind == "alias" {
			return resolvedObject(t.Underlying)
		}
		return t.Object
	case lg.MissingType:
		return 0
	case lg.RecursiveType:
		return 0
	case lg.TypeMember:
		return 0
	case lg.UnionTerm:
		return 0
	}
	return 0
}

func resolvedObject(value lg.GoType) uint {
	switch t := value.Case().(type) {
	case lg.ResolvedType:
		return t.Object
	case lg.MissingType:
		return 0
	case lg.RecursiveType:
		return 0
	case lg.TypeMember:
		return 0
	case lg.UnionTerm:
		return 0
	}
	return 0
}

type AbstractLookup struct{ ID uint }

func findContract(dep lg.AbstractCallee, state AbstractLookup) lean.FoldControl[AbstractLookup] {
	return lean.FoldControl[AbstractLookup]{State: state, Stop: dep.Object == state.ID}
}

func gatherMethodArg(n Node, state MethodArgs) MethodArgs {
	if !state.HaveReceiver {
		return MethodArgs{HaveReceiver: true, Receiver: n.Expr, Arguments: lean.List[Node]{}}
	}
	return MethodArgs{HaveReceiver: true, Receiver: state.Receiver, Arguments: lean.Cons(n, state.Arguments)}
}

type MethodArgs struct {
	HaveReceiver bool
	Receiver     tg.Expr
	Arguments    lean.List[Node]
}

func Call(c Context, t TypePart, constant lg.Constant, target Node, nodes lean.List[Node]) lean.Result[Node, build.Diagnostics] {
	if constant.Present {
		return accepted(expression(pickLiteral(t, constant)))
	}
	if target.IsType {
		return accepted(first(nodes))
	}
	o := object(c, target.Object)
	if o.EnumCase != 0 {
		receiver := selectorReceiver(c, target.Selection.Receiver)
		return accepted(Node{Expr: baseExpr(target), Type: receiver, Object: 0, Name: "", Selection: lg.MakeSelection(0, lg.GoType{}, 0, false), Stmts: lean.List[tg.Statement]{}, Decls: lean.List[tg.Declaration]{}, Values: lean.List[tg.Expr]{}, Missing: false, IsType: false})
	}
	if o.EnumConstructorOwner != 0 {
		return accepted(expression(tg.MakeConstructVariant(tg.MakeVariantRef(symbol(c, o.EnumConstructorOwner), o.EnumConstructorVariant), first(nodes).Expr)))
	}
	if o.Package == "github.com/frederik-jatzkowski/go-lean/pkg/lean" {
		return primitive(c, t.Value, o.Name, object(c, receiverObject(target.Selection.Receiver)).Name, baseExpr(target), nodes)
	}
	if target.Selection.Kind == 2 {
		return accepted(expression(tg.MakeCallMethod(t.Value, methodSymbol(c, target.Object), baseExpr(target), expressions(nodes))))
	}
	if target.Selection.Kind == 3 {
		args := lean.FoldList(nodes, MethodArgs{HaveReceiver: false, Receiver: tg.Expr{}, Arguments: lean.List[Node]{}}, gatherMethodArg)
		values := lean.FoldList(args.Arguments, lean.List[tg.Expr]{}, exprStep)
		return accepted(expression(tg.MakeCallMethod(t.Value, methodSymbol(c, target.Object), args.Receiver, values)))
	}
	callee := symbol(c, target.Object)
	if lean.FoldListUntil(object(c, c.Function).Function.Abstract, AbstractLookup{ID: target.Object}, findContract).Stop {
		return accepted(expression(tg.MakeCallContract(t.Value, callee, expressions(nodes))))
	}
	return accepted(expression(tg.MakeCallFunction(t.Value, callee, expressions(nodes))))
}

func primitive(c Context, t tg.Type, name string, receiver string, base tg.Expr, nodes lean.List[Node]) lean.Result[Node, build.Diagnostics] {
	args := lean.FoldList(nodes, lean.Array[Node]{}, nodeStep)
	x := args.Get(0).UnwrapOr(Empty()).Expr
	y := args.Get(1).UnwrapOr(Empty()).Expr
	stepID := args.Get(2).UnwrapOr(Empty()).Object
	abstract := lean.FoldListUntil(object(c, c.Function).Function.Abstract, AbstractLookup{ID: stepID}, findContract).Stop
	step := tg.MakeFoldStep(symbol(c, stepID), abstract)
	if name == "FoldN" {
		return accepted(expression(tg.MakeFoldN(t, x, y, step)))
	}
	if name == "FoldNUntil" {
		return accepted(expression(tg.MakeFoldNUntil(t, x, y, step)))
	}
	if name == "FoldList" {
		return accepted(expression(tg.MakeFoldList(t, x, y, step)))
	}
	if name == "FoldListUntil" {
		return accepted(expression(tg.MakeFoldListUntil(t, x, y, step)))
	}
	if name == "NewBox" {
		return accepted(expression(tg.MakeNewBox(t, x)))
	}
	if name == "Some" {
		return accepted(expression(tg.MakeSome(t, x)))
	}
	if name == "None" {
		return accepted(expression(tg.MakeNone(t)))
	}
	if name == "Nil" {
		return accepted(expression(tg.MakeListNil(t)))
	}
	if name == "Cons" {
		return accepted(expression(tg.MakeListCons(t, x, y)))
	}
	if name == "NewBitVec" {
		return accepted(expression(tg.MakeNewBitVec(t, x, y)))
	}
	if name == "Ok" {
		return accepted(expression(tg.MakeOk(t, x)))
	}
	if name == "Err" {
		return accepted(expression(tg.MakeErr(t, x)))
	}
	if receiver == "Array" {
		if name == "Push" {
			return accepted(expression(tg.MakeArrayPush(t, base, x)))
		}
		if name == "Pop" {
			return accepted(expression(tg.MakeArrayPop(t, base)))
		}
		if name == "Get" {
			return accepted(expression(tg.MakeArrayGet(t, base, x)))
		}
		if name == "Set" {
			return accepted(expression(tg.MakeArraySet(t, base, x, y)))
		}
		if name == "Size" {
			return accepted(expression(tg.MakeArraySize(t, base)))
		}
	}
	if receiver == "ByteArray" {
		if name == "Push" {
			return accepted(expression(tg.MakeByteArrayPush(t, base, x)))
		}
		if name == "Get" {
			return accepted(expression(tg.MakeByteArrayGet(t, base, x)))
		}
		if name == "Set" {
			return accepted(expression(tg.MakeByteArraySet(t, base, x, y)))
		}
		if name == "Size" {
			return accepted(expression(tg.MakeByteArraySize(t, base)))
		}
		if name == "Extract" {
			return accepted(expression(tg.MakeByteArrayExtract(t, base, x, y)))
		}
	}
	if receiver == "OrderedMap" {
		if name == "Find" {
			return accepted(expression(tg.MakeMapFind(t, base, x)))
		}
		if name == "Contains" {
			return accepted(expression(tg.MakeMapContains(base, x)))
		}
		if name == "Insert" {
			return accepted(expression(tg.MakeMapInsert(t, base, x, y)))
		}
		if name == "Erase" {
			return accepted(expression(tg.MakeMapErase(t, base, x)))
		}
	}
	if receiver == "OrderedSet" {
		if name == "Contains" {
			return accepted(expression(tg.MakeSetContains(base, x)))
		}
		if name == "Insert" {
			return accepted(expression(tg.MakeSetInsert(t, base, x)))
		}
		if name == "Erase" {
			return accepted(expression(tg.MakeSetErase(t, base, x)))
		}
	}
	if receiver == "Box" {
		if name == "IsSome" {
			return accepted(expression(tg.MakeBoxIsSome(base)))
		}
		if name == "Get" {
			return accepted(expression(tg.MakeBoxGet(t, base)))
		}
	}
	if receiver == "Option" {
		if name == "IsSome" {
			return accepted(expression(tg.MakeOptionIsSome(base)))
		}
		if name == "UnwrapOr" {
			return accepted(expression(tg.MakeOptionUnwrapOr(t, base, x)))
		}
	}
	if receiver == "List" {
		if name == "IsEmpty" {
			return accepted(expression(tg.MakeListIsEmpty(base)))
		}
	}
	if receiver == "Result" {
		if name == "IsOk" {
			return accepted(expression(tg.MakeResultIsOk(base)))
		}
		if name == "IsErr" {
			return accepted(expression(tg.MakeResultIsErr(base)))
		}
		if name == "Value" {
			return accepted(expression(tg.MakeResultValue(t, base)))
		}
		if name == "Error" {
			return accepted(expression(tg.MakeResultError(t, base)))
		}
	}
	if receiver == "BitVec" {
		if name == "Get" {
			return accepted(expression(tg.MakeBitVecGet(t, base, x)))
		}
		if name == "Set" {
			return accepted(expression(tg.MakeBitVecSet(t, base, x, y)))
		}
		if name == "Width" {
			return accepted(expression(tg.MakeBitVecWidth(t, base)))
		}
		if name == "ToUint64" {
			return accepted(expression(tg.MakeBitVecToUint64(base)))
		}
	}
	return lean.Err[Node](failure("unsupported curated operation in checked tree"))
}

func selectorReceiver(c Context, value lg.GoType) TypePart {
	id := receiverObject(value)
	return TypePart{Basic: "", Curated: "", Value: tg.MakeNamedType(symbol(c, id)), Name: "", Member: "", ID: id, Fields: lean.List[tg.Field]{}, Parameters: lean.List[tg.Parameter]{}, Receiver: tg.MakeParameter(tg.MakeDiscard(), tg.Type{}), Result: tg.Type{}}
}
