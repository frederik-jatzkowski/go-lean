package lowerleanmodel

import (
	"strings"

	lm "github.com/frederik-jatzkowski/go-lean/internal/core/backend/leanmodel"
	cg "github.com/frederik-jatzkowski/go-lean/internal/core/middle/corego"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

func list[T any](items lean.List[T]) []T {
	return lean.FoldList(items, nil, func(item T, all []T) []T {
		return append(all, item)
	})
}

func seq[T any](items ...T) lean.List[T] {
	var result lean.List[T]
	for i := len(items) - 1; i >= 0; i-- {
		result = lean.Cons(items[i], result)
	}
	return result
}

func part(text string) lm.NamePart    { return lm.MakeNamePart(text, true) }
func literal(text string) lm.NamePart { return lm.MakeNamePart(text, false) }
func local(text string) lm.Name       { return lm.MakeName(false, seq(part(text))) }
func ident(text string) lm.Term       { return lm.MakeReference(local(text)) }
func bare(text string) lm.Term        { return lm.MakeReference(lm.MakeName(false, seq(literal(text)))) }

func global(text string) lm.Term {
	parts := strings.Split(text, ".")
	names := make([]lm.NamePart, len(parts))
	for i, p := range parts {
		names[i] = literal(p)
	}
	return lm.MakeReference(lm.MakeName(true, seq(names...)))
}

func namespace(path string, suffix ...lm.NamePart) lm.Name {
	return lm.MakeName(false, seq(append([]lm.NamePart{literal("GoLean"), part(path)}, suffix...)...))
}

func symbolName(s cg.Symbol) string {
	if s.Receiver != "" {
		return s.Receiver + "$" + s.Name
	}
	return s.Name
}

func qualified(s cg.Symbol, suffix ...lm.NamePart) lm.Term {
	n := namespace(s.Package, append([]lm.NamePart{part(symbolName(s))}, suffix...)...)
	n.Root = true
	return lm.MakeReference(n)
}

func app(fn lm.Term, args ...lm.Term) lm.Term { return lm.MakeApply(fn, seq(args...)) }
func call(fn string, args ...lm.Term) lm.Term { return app(global(fn), args...) }
func nat(value lm.Term) lm.Term {
	return lm.MakeProjection(value, lm.MakeName(false, seq(literal("toNat"))))
}
func project(value lm.Term, field string) lm.Term {
	return lm.MakeProjection(value, lm.MakeName(false, seq(literal(field))))
}

func number(n uint64) lm.Term { return lm.MakeUnsignedLiteral(n) }
func (c *context) bound(id uint) lm.Term {
	index, found := c.bindings[id]
	if !found {
		index = uint(len(c.bindings))
		c.bindings[id] = index
	}
	return lm.MakeBound(index)
}

func (c *context) binder(b cg.Binder) lm.Term {
	if v, ok := b.Case().(cg.LocalBinder); ok {
		return c.bound(v.ID)
	}
	return lm.MakeWildcard()
}

func parameter(p cg.Parameter, c *context) lm.Term {
	return lm.MakeBinder(c.binder(p.Binder), c.typ(p.Type))
}

func field(name string) lm.Name { return local("field:" + name) }
func fieldBinder(name string, typ lm.Term) lm.Term {
	return lm.MakeBinder(lm.MakeReference(field(name)), typ)
}
func tuple(terms ...lm.Term) lm.Term             { return lm.MakeTuple(seq(terms...)) }
func arrow(typ lm.Term, args ...lm.Term) lm.Term { return lm.MakeArrow(seq(args...), typ) }

func (c *context) typ(t cg.Type) lm.Term {
	switch v := t.Case().(type) {
	case cg.BoolType:
		return global("Bool")
	case cg.StringType:
		return call("List", global("UInt8"))
	case cg.Int8Type:
		return global("Int8")
	case cg.Int16Type:
		return global("Int16")
	case cg.Int32Type:
		return global("Int32")
	case cg.Int64Type:
		return global("Int64")
	case cg.Uint8Type:
		return global("UInt8")
	case cg.Uint16Type:
		return global("UInt16")
	case cg.Uint32Type:
		return global("UInt32")
	case cg.Uint64Type:
		return global("UInt64")
	case cg.ByteArrayType:
		return global("ByteArray")
	case cg.BitVecType:
		w := bare("w")
		n := bare("n")
		width := lm.MakeSubtype(n, global("Nat"), lm.MakeInfix("≤", n, number(64)))
		return call("Sigma", lm.MakeLambda(seq(lm.MakeBinder(w, width)), call("BitVec", project(w, "val"))))
	case cg.NamedType:
		if c.recursive[v.Symbol] {
			return ident(v.Symbol.Name)
		}
		return qualified(v.Symbol)
	case cg.ArrayType:
		return call("Array", c.typ(v.UseElement()))
	case cg.OrderedMapType:
		return call("Std.TreeMap", c.typ(v.UseKey()), c.typ(v.UseValue()), global("Ord.compare"))
	case cg.OrderedSetType:
		return call("Std.TreeSet", c.typ(v.UseElement()), global("Ord.compare"))
	case cg.BoxType:
		return call("Option", c.typ(v.UseElement()))
	case cg.OptionType:
		return call("Option", c.typ(v.UseElement()))
	case cg.ListType:
		return call("List", c.typ(v.UseElement()))
	case cg.FoldControlType:
		return call("Prod", c.typ(v.UseState()), global("Bool"))
	case cg.ResultType:
		return call("Except", c.typ(v.UseError()), c.typ(v.UseOk()))
	}
	panic("unknown core Go type")
}

func scalar(value cg.ScalarValue) lm.Term {
	switch v := value.Case().(type) {
	case cg.BoolValue:
		return lm.MakeBoolLiteral(v.Value)
	case cg.StringValue:
		return lm.MakeByteString(v.Value)
	case cg.SignedValue:
		return lm.MakeSignedLiteral(v.Value)
	case cg.UnsignedValue:
		return lm.MakeUnsignedLiteral(v.Value)
	}
	panic("unknown core Go scalar")
}
