package lowerleanmodel

import (
	lm "github.com/frederik-jatzkowski/go-lean/internal/core/backend/leanmodel"
	cg "github.com/frederik-jatzkowski/go-lean/internal/core/middle/corego"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

func (c *context) exprs(xs lean.List[cg.Expr]) []lm.Term {
	var values []lm.Term
	for _, x := range list(xs) {
		values = append(values, c.expr(x))
	}
	return values
}

func (c *context) reference(s cg.Symbol) lm.Term {
	if c.group[s] {
		return ident(symbolName(s))
	}
	return qualified(s)
}

func (c *context) fold(name string, step cg.FoldStep, input lm.Term, initial cg.Expr, counted bool) lm.Term {
	if c.group[step.Callee] && !counted {
		return c.memberFold(name, step.Callee, input, initial)
	}
	c.folds[name] = true
	fn := c.reference(step.Callee)
	if step.Abstract {
		fn = project(ident("dependency:"+step.Callee.Package+"."+step.Callee.Name), "operation")
	}
	nameRef := namespace(c.pkg.Path, part("fold"), literal(name))
	nameRef.Root = true
	args := []lm.Term{fn, input}
	if counted {
		args = append(args, number(0))
	}
	return app(lm.MakeReference(nameRef), append(args, c.expr(initial))...)
}

// memberFold folds with a step that calls back into the current function. The
// step receives a proof that its item is in the list, which the termination
// proof needs.
func (c *context) memberFold(name string, step cg.Symbol, input lm.Term, initial cg.Expr) lm.Term {
	c.folds[name], c.memberFolds[name] = true, true
	fold := namespace(c.pkg.Path, part("fold"), literal(name+"In"))
	fold.Root = true
	item, state := bare("item"), bare("state")
	apply := lm.MakeLambda(seq(item, lm.MakeWildcard(), state), app(c.reference(step), item, state))
	return app(lm.MakeReference(fold), input, apply, c.expr(initial))
}

func (c *context) order(op string, lhs, rhs cg.Expr) lm.Term {
	l, r := c.expr(lhs), c.expr(rhs)
	if _, ok := c.underlying(exprType(lhs)).Case().(cg.StringType); ok && op != "=" && op != "≠" {
		comparison := call("Ord.compare", l, r)
		switch op {
		case "<":
			l, r, op = comparison, global("Ordering.lt"), "="
		case "≤":
			l, r, op = comparison, global("Ordering.gt"), "≠"
		case ">":
			l, r, op = comparison, global("Ordering.gt"), "="
		case "≥":
			l, r, op = comparison, global("Ordering.lt"), "≠"
		}
	}
	return call("Decidable.decide", lm.MakeInfix(op, l, r))
}

func (c *context) expr(e cg.Expr) lm.Term {
	switch v := e.Case().(type) {
	case cg.BooleanLiteral:
		return lm.MakeBoolLiteral(v.Value)
	case cg.StringLiteral:
		return lm.MakeByteString(v.Value)
	case cg.SignedLiteral:
		return lm.MakeAnnotation(lm.MakeSignedLiteral(v.Value), c.typ(v.Type))
	case cg.UnsignedLiteral:
		return lm.MakeAnnotation(number(v.Value), c.typ(v.Type))
	case cg.LocalRef:
		return c.bound(v.Binding)
	case cg.ConstantRef:
		if declaration, ok := c.declarations[v.Symbol].Case().(cg.Constant); ok {
			return lm.MakeAnnotation(scalar(declaration.Value), c.typ(v.Type))
		}
		c.fail("missing constant " + v.Symbol.Name)
	case cg.Zero:
		return c.zero(v.Type, map[cg.Symbol]bool{})
	case cg.ReadField:
		r := c.expr(v.Record)
		if _, ok := c.underlying(exprType(v.Record)).Case().(cg.FoldControlType); ok {
			if v.Field == "State" {
				return project(r, "1")
			}
			return project(r, "2")
		}
		return lm.MakeProjection(r, field(v.Field))
	case cg.RecordLiteral:
		if t, ok := c.underlying(v.Type).Case().(cg.NamedType); ok {
			return app(qualified(t.Symbol, literal("mk")), c.exprs(v.Values)...)
		}
		c.fail("record literal has no record type")
	case cg.ConstructVariant:
		return app(qualified(v.Variant.Enum, part(v.Variant.Name)), c.expr(v.Payload))
	case cg.CallFunction:
		return app(c.reference(v.Function), c.exprs(v.Arguments)...)
	case cg.CallContract:
		return app(project(ident("dependency:"+v.Callee.Package+"."+v.Callee.Name), "operation"), c.exprs(v.Arguments)...)
	case cg.Add:
		op := "+"
		if _, ok := c.underlying(v.Type).Case().(cg.StringType); ok {
			op = "++"
		}
		return lm.MakeInfix(op, c.expr(v.Left), c.expr(v.Right))
	case cg.Subtract:
		return lm.MakeInfix("-", c.expr(v.Left), c.expr(v.Right))
	case cg.Equal:
		return c.order("=", v.Left, v.Right)
	case cg.NotEqual:
		return c.order("≠", v.Left, v.Right)
	case cg.Less:
		return c.order("<", v.Left, v.Right)
	case cg.LessEqual:
		return c.order("≤", v.Left, v.Right)
	case cg.Greater:
		return c.order(">", v.Left, v.Right)
	case cg.GreaterEqual:
		return c.order("≥", v.Left, v.Right)
	case cg.And:
		return lm.MakeIf(c.expr(v.Left), c.expr(v.Right), lm.MakeBoolLiteral(false))
	case cg.Or:
		return lm.MakeIf(c.expr(v.Left), lm.MakeBoolLiteral(true), c.expr(v.Right))
	case cg.Not:
		return lm.MakePrefix("!", c.expr(v.Operand))
	case cg.BoxGet:
		t := v.Type
		if box, ok := c.underlying(exprType(v.Box)).Case().(cg.BoxType); ok {
			t = box.UseElement()
		}
		return call("Option.getD", c.expr(v.Box), c.zero(t, map[cg.Symbol]bool{}))
	case cg.None:
		return lm.MakeAnnotation(global("Option.none"), c.typ(v.Type))
	case cg.ListNil:
		return lm.MakeAnnotation(lm.MakeListLiteral(lean.List[lm.Term]{}), c.typ(v.Type))
	case cg.ArrayGet:
		return lm.MakeIndexOption(c.expr(v.Array), nat(c.expr(v.Index)))
	case cg.ByteArrayGet:
		return lm.MakeIndexOption(c.expr(v.Bytes), nat(c.expr(v.Index)))
	case cg.ArraySize:
		return call(c.word+".ofNat", project(c.expr(v.Array), "size"))
	case cg.ByteArraySize:
		return call(c.word+".ofNat", project(c.expr(v.Bytes), "size"))
	case cg.MakeFoldControl:
		return tuple(c.expr(v.State), c.expr(v.Stop))
	case cg.FoldN:
		return c.fold("count", v.Step, nat(c.expr(v.Count)), v.Initial, true)
	case cg.FoldNUntil:
		return c.fold("countUntil", v.Step, nat(c.expr(v.Count)), v.Initial, true)
	case cg.FoldList:
		return c.fold("list", v.Step, c.expr(v.Items), v.Initial, false)
	case cg.FoldListUntil:
		return c.fold("listUntil", v.Step, c.expr(v.Items), v.Initial, false)
	case cg.NewBitVec:
		w := bare("w")
		h := bare("h")
		packed := tuple(tuple(w, h), call("BitVec.ofNat", w, nat(c.expr(v.Value))))
		return lm.MakeAnnotation(lm.MakeLet(w, nat(c.expr(v.Width)), lm.MakeDependentIf(local("h"), lm.MakeInfix("≤", w, number(64)), call("Option.some", packed), global("Option.none"))), c.typ(v.Type))
	case cg.BitVecGet:
		return app(project(project(c.expr(v.Bits), "2"), "getLsb?"), nat(c.expr(v.Index)))
	case cg.BitVecSet:
		bits, index, mask := bare("bits"), bare("i"), bare("mask")
		width := project(project(bits, "1"), "val")
		state := project(bits, "2")
		changed := lm.MakeIf(c.expr(v.Value), lm.MakeInfix("|||", state, mask), lm.MakeInfix("&&&", state, lm.MakePrefix("~~~", mask)))
		update := lm.MakeLet(mask, call("BitVec.ofNat", width, lm.MakeInfix("<<<", number(1), index)), tuple(project(bits, "1"), changed))
		return lm.MakeAnnotation(lm.MakeLet(bits, c.expr(v.Bits), lm.MakeLet(index, nat(c.expr(v.Index)), lm.MakeIf(lm.MakeInfix("<", index, width), update, bits))), c.typ(v.Type))
	case cg.BitVecWidth:
		return call(c.word+".ofNat", project(project(c.expr(v.Bits), "1"), "val"))
	case cg.BitVecToUint64:
		return call("UInt64.ofNat", nat(project(c.expr(v.Bits), "2")))
	case cg.ResultIsOk:
		return call("Option.isSome", call("Except.toOption", c.expr(v.Result)))
	case cg.ResultIsErr:
		return call("Option.isNone", call("Except.toOption", c.expr(v.Result)))
	case cg.ResultError:
		failure := bare("failure")
		return lm.MakeMatch(c.expr(v.Result), seq(
			lm.MakeArm(call("Except.ok", lm.MakeWildcard()), global("Option.none")),
			lm.MakeArm(call("Except.error", failure), call("Option.some", failure))))
	case cg.NewBox:
		return call("Option.some", c.expr(v.Value))
	case cg.BoxIsSome:
		return call("Option.isSome", c.expr(v.Box))
	case cg.Some:
		return call("Option.some", c.expr(v.Value))
	case cg.OptionIsSome:
		return call("Option.isSome", c.expr(v.Option))
	case cg.OptionUnwrapOr:
		c.optionSize = c.optionSize || c.measured
		return call("Option.getD", c.expr(v.Option), c.expr(v.Fallback))
	case cg.ListCons:
		return call("List.cons", c.expr(v.Head), c.expr(v.Tail))
	case cg.ListIsEmpty:
		return call("List.isEmpty", c.expr(v.Items))
	case cg.ArrayPush:
		return call("Array.push", c.expr(v.Array), c.expr(v.Value))
	case cg.ArrayPop:
		return call("Array.pop", c.expr(v.Array))
	case cg.ArraySet:
		return call("Array.set!", c.expr(v.Array), nat(c.expr(v.Index)), c.expr(v.Value))
	case cg.ByteArrayPush:
		return call("ByteArray.push", c.expr(v.Bytes), c.expr(v.Value))
	case cg.ByteArraySet:
		return call("ByteArray.set!", c.expr(v.Bytes), nat(c.expr(v.Index)), c.expr(v.Value))
	case cg.ByteArrayExtract:
		return call("ByteArray.extract", c.expr(v.Bytes), nat(c.expr(v.Start)), nat(c.expr(v.End)))
	case cg.MapFind:
		return call("Std.TreeMap.get?", c.expr(v.Map), c.expr(v.Key))
	case cg.MapContains:
		return call("Std.TreeMap.contains", c.expr(v.Map), c.expr(v.Key))
	case cg.MapInsert:
		return call("Std.TreeMap.insert", c.expr(v.Map), c.expr(v.Key), c.expr(v.Value))
	case cg.MapErase:
		return call("Std.TreeMap.erase", c.expr(v.Map), c.expr(v.Key))
	case cg.SetContains:
		return call("Std.TreeSet.contains", c.expr(v.Set), c.expr(v.Value))
	case cg.SetInsert:
		return call("Std.TreeSet.insert", c.expr(v.Set), c.expr(v.Value))
	case cg.SetErase:
		return call("Std.TreeSet.erase", c.expr(v.Set), c.expr(v.Value))
	case cg.Ok:
		return lm.MakeAnnotation(call("Except.ok", c.expr(v.Value)), c.typ(v.Type))
	case cg.Err:
		return lm.MakeAnnotation(call("Except.error", c.expr(v.Failure)), c.typ(v.Type))
	case cg.ResultValue:
		return call("Except.toOption", c.expr(v.Result))
	}
	return lm.MakeAbsent()
}

func exprType(x cg.Expr) cg.Type {
	switch v := x.Case().(type) {
	case cg.SignedLiteral:
		return v.Type
	case cg.UnsignedLiteral:
		return v.Type
	case cg.LocalRef:
		return v.Type
	case cg.ConstantRef:
		return v.Type
	case cg.Zero:
		return v.Type
	case cg.ReadField:
		return v.Type
	case cg.RecordLiteral:
		return v.Type
	case cg.CallFunction:
		return v.Type
	case cg.CallContract:
		return v.Type
	case cg.Add:
		return v.Type
	case cg.Subtract:
		return v.Type
	case cg.NewBox:
		return v.Type
	case cg.BoxGet:
		return v.Type
	case cg.Some:
		return v.Type
	case cg.None:
		return v.Type
	case cg.OptionUnwrapOr:
		return v.Type
	case cg.ListNil:
		return v.Type
	case cg.ListCons:
		return v.Type
	case cg.ArrayPush:
		return v.Type
	case cg.ArrayPop:
		return v.Type
	case cg.ArrayGet:
		return v.Type
	case cg.ArraySet:
		return v.Type
	case cg.ArraySize:
		return v.Type
	case cg.ByteArrayPush:
		return v.Type
	case cg.ByteArrayGet:
		return v.Type
	case cg.ByteArraySet:
		return v.Type
	case cg.ByteArraySize:
		return v.Type
	case cg.ByteArrayExtract:
		return v.Type
	case cg.MapFind:
		return v.Type
	case cg.MapInsert:
		return v.Type
	case cg.MapErase:
		return v.Type
	case cg.SetInsert:
		return v.Type
	case cg.SetErase:
		return v.Type
	case cg.NewBitVec:
		return v.Type
	case cg.BitVecGet:
		return v.Type
	case cg.BitVecSet:
		return v.Type
	case cg.BitVecWidth:
		return v.Type
	case cg.Ok:
		return v.Type
	case cg.Err:
		return v.Type
	case cg.ResultValue:
		return v.Type
	case cg.ResultError:
		return v.Type
	case cg.MakeFoldControl:
		return v.Type
	case cg.FoldN:
		return v.Type
	case cg.FoldNUntil:
		return v.Type
	case cg.FoldList:
		return v.Type
	case cg.FoldListUntil:
		return v.Type
	case cg.StringLiteral:
		return cg.MakeStringType()
	case cg.ConstructVariant:
		return cg.MakeNamedType(v.Variant.Enum)
	default:
		return cg.MakeBoolType()
	}
}
