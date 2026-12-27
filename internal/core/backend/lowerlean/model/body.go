package lowerleanmodel

import (
	"fmt"
	lm "github.com/frederik-jatzkowski/go-lean/internal/core/backend/leanmodel"
	cg "github.com/frederik-jatzkowski/go-lean/internal/core/middle/corego"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

func (c *context) underlying(t cg.Type) cg.Type {
	for {
		n, named := t.Case().(cg.NamedType)
		if !named {
			return t
		}
		switch d := c.declarations[n.Symbol].Case().(type) {
		case cg.Alias:
			t = d.Target
		case cg.ScalarDefinition:
			t = d.Type
		default:
			return t
		}
	}
}

func (c *context) zero(t cg.Type, active map[cg.Symbol]bool) lm.Term {
	switch v := t.Case().(type) {
	case cg.NamedType:
		if active[v.Symbol] {
			c.fail("non-finite zero value for " + v.Symbol.Name)
			return lm.MakeAbsent()
		}
		active[v.Symbol] = true
		defer delete(active, v.Symbol)
		switch d := c.declarations[v.Symbol].Case().(type) {
		case cg.Record:
			var args []lm.Term
			for _, f := range list(d.Fields) {
				args = append(args, c.zero(f.Type, active))
			}
			return app(qualified(v.Symbol, literal("mk")), args...)
		case cg.Enum:
			for _, arm := range list(d.Variants) {
				if arm.Name == d.Default.Name {
					return app(qualified(v.Symbol, part(arm.Name)), c.zero(arm.Payload, active))
				}
			}
		case cg.Alias:
			return c.zero(d.Target, active)
		case cg.ScalarDefinition:
			return c.zero(d.Type, active)
		}
		c.fail("missing zero constructor for " + v.Symbol.Name)
		return lm.MakeAbsent()
	case cg.BoolType:
		return lm.MakeBoolLiteral(false)
	case cg.StringType:
		return lm.MakeByteString("")
	case cg.Int8Type, cg.Int16Type, cg.Int32Type, cg.Int64Type, cg.Uint8Type, cg.Uint16Type, cg.Uint32Type, cg.Uint64Type:
		return lm.MakeAnnotation(number(0), c.typ(t))
	case cg.ArrayType:
		return lm.MakeAnnotation(lm.MakeArrayLiteral(lean.List[lm.Term]{}), c.typ(t))
	case cg.ByteArrayType:
		return global("ByteArray.empty")
	case cg.OptionType, cg.BoxType:
		return lm.MakeAnnotation(global("Option.none"), c.typ(t))
	case cg.ListType:
		return lm.MakeAnnotation(lm.MakeListLiteral(lean.List[lm.Term]{}), c.typ(t))
	case cg.OrderedMapType:
		return lm.MakeAnnotation(global("Std.TreeMap.empty"), c.typ(t))
	case cg.OrderedSetType:
		return lm.MakeAnnotation(global("Std.TreeSet.empty"), c.typ(t))
	case cg.BitVecType:
		return lm.MakeAnnotation(tuple(tuple(number(0), lm.MakeDecide()), call("BitVec.ofNat", number(0), number(0))), c.typ(t))
	case cg.FoldControlType:
		return tuple(c.zero(v.UseState(), active), lm.MakeBoolLiteral(false))
	case cg.ResultType:
		return lm.MakeAnnotation(call("Except.ok", c.zero(v.UseOk(), active)), c.typ(t))
	}
	panic("unknown zero type")
}

// exits counts syntactic fallthrough paths, saturating at two since only sharing matters.
func exits(t cg.Term) int {
	switch n := t.Case().(type) {
	case cg.Continue:
		return 1
	case cg.Let:
		return exits(n.UseBody())
	case cg.Branch:
		return min(2, (exits(n.UseThen())+exits(n.UseElse()))*exits(n.UseNext()))
	case cg.Match:
		return min(2, exits(n.UseArms())*exits(n.UseNext()))
	case cg.Arm:
		return min(2, exits(n.UseBody())+exits(n.UseNext()))
	}
	return 0
}

// A single exit keeps the continuation inside its guard and lexical scope.
// Multiple exits share a delayed computation at the enclosing scope.
func (c *context) continuation(next cg.Term, count int, outer func() lm.Term, lower func(func() lm.Term) lm.Term) lm.Term {
	if count == 0 {
		return lower(outer)
	}
	if _, empty := next.Case().(cg.Continue); empty {
		return lower(outer)
	}
	if count == 1 {
		return lower(func() lm.Term { return c.lowerBody(next, outer) })
	}
	name := ident(fmt.Sprintf("continuation:%d", c.continuations))
	c.continuations++
	value := lm.MakeLambda(seq(lm.MakeBinder(lm.MakeWildcard(), global("Unit"))), c.lowerBody(next, outer))
	return lm.MakeLet(name, value, lower(func() lm.Term { return app(name, global("Unit.unit")) }))
}

func (c *context) body(t cg.Term) lm.Term {
	return c.lowerBody(t, func() lm.Term {
		c.fail("function can fall through without a result")
		return lm.MakeAbsent()
	})
}

func (c *context) lowerBody(t cg.Term, next func() lm.Term) lm.Term {
	switch n := t.Case().(type) {
	case cg.Continue:
		return next()
	case cg.Returned:
		return c.expr(n.Value)
	case cg.Let:
		result := c.lowerBody(n.UseBody(), next)
		bindings := list(n.Initializers)
		for i := len(bindings) - 1; i >= 0; i-- {
			binding := bindings[i]
			result = lm.MakeLet(c.binder(binding.Binder), c.expr(binding.Value), result)
		}
		return result
	case cg.Branch:
		return c.continuation(n.UseNext(), min(2, exits(n.UseThen())+exits(n.UseElse())), next, func(next func() lm.Term) lm.Term {
			condition, yes, no := n.Condition, n.UseThen(), n.UseElse()
			if c.measured {
				if neg, ok := condition.Case().(cg.Not); ok {
					condition, yes, no = neg.Operand, no, yes
				}
				return lm.MakeDependentIf(local("_guard"), c.expr(condition), c.lowerBody(yes, next), c.lowerBody(no, next))
			}
			return lm.MakeIf(c.expr(condition), c.lowerBody(yes, next), c.lowerBody(no, next))
		})
	case cg.Match:
		return c.continuation(n.UseNext(), exits(n.UseArms()), next, func(next func() lm.Term) lm.Term {
			var arms []lm.Term
			for arm := n.UseArms(); ; {
				if _, end := arm.Case().(cg.EndArms); end {
					break
				}
				an, ok := arm.Case().(cg.Arm)
				if !ok {
					c.fail("malformed normalized match")
					break
				}
				pattern := app(qualified(an.Variant.Enum, part(an.Variant.Name)), c.binder(an.Payload))
				arms = append(arms, lm.MakeArm(pattern, c.lowerBody(an.UseBody(), next)))
				arm = an.UseNext()
			}
			return lm.MakeMatch(c.expr(n.Value), seq(arms...))
		})
	}
	c.fail("function can fall through without a result")
	return lm.MakeAbsent()
}
