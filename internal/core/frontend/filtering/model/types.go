package filteringmodel

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	lg "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	tg "github.com/frederik-jatzkowski/go-lean/internal/core/middle/filteredgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

type Context struct {
	Objects  lean.OrderedMap[uint, lg.Object]
	Types    lean.OrderedMap[uint, tg.Symbol]
	Packages lean.OrderedSet[string]
	WordBits int
	Function uint
	Top      bool
}

//golean:export
func Initial(p lg.Program) Context {
	return Context{Objects: lean.FoldList(p.Objects, lean.OrderedMap[uint, lg.Object]{}, addObject), Types: lean.FoldList(p.Objects, lean.OrderedMap[uint, tg.Symbol]{}, addType), Packages: lean.FoldList(p.Packages, lean.OrderedSet[string]{}, addPackage), WordBits: 64, Function: 0, Top: true}
}

func addPackage(p lg.Package, packages lean.OrderedSet[string]) lean.OrderedSet[string] {
	return packages.Insert(p.Path)
}

func addObject(o lg.Object, objects lean.OrderedMap[uint, lg.Object]) lean.OrderedMap[uint, lg.Object] {
	return objects.Insert(o.Identity, o)
}

func addType(o lg.Object, types lean.OrderedMap[uint, tg.Symbol]) lean.OrderedMap[uint, tg.Symbol] {
	if o.Kind == "type" {
		switch t := o.Type.Case().(type) {
		case lg.ResolvedType:
			if t.Kind == "named" {
				return types.Insert(t.Identity, tg.MakeSymbol(o.Package, o.Name, ""))
			}
		case lg.MissingType:
			return types
		case lg.RecursiveType:
			return types
		case lg.TypeMember:
			return types
		case lg.UnionTerm:
			return types
		}
	}
	return types
}

//golean:export
func InPackage(c Context, p lg.Package) lean.Result[Context, build.Diagnostics] {
	return lean.Ok[Context, build.Diagnostics](Context{Objects: c.Objects, Types: c.Types, Packages: c.Packages, WordBits: p.WordBits, Function: 0, Top: true})
}

//golean:export
func InFunction(c Context, f lg.FuncDecl) lean.Result[Context, build.Diagnostics] {
	return lean.Ok[Context, build.Diagnostics](Context{Objects: c.Objects, Types: c.Types, Packages: c.Packages, WordBits: c.WordBits, Function: f.Object, Top: false})
}

//golean:verify missingObjectID : ∀ c, lookupObject c 0 = none
//golean:verify objectLookup : ∀ c id, id ≠ 0 → lookupObject c id = c.«field:Objects».get? id
func lookupObject(c Context, id uint) lean.Option[lg.Object] {
	if id == 0 {
		return lean.None[lg.Object]()
	}
	return c.Objects.Find(id)
}

func object(c Context, id uint) lg.Object {
	return lookupObject(c, id).UnwrapOr(lg.MakeObject(0, "", false, "", "", "", "", "", "", lg.GoType{}, lg.GoType{}, emptyConstant(), emptyFunction(), false, false, lean.List[lg.Identity]{}, "", 0, "", 0))
}

func symbol(c Context, id uint) tg.Symbol {
	o := object(c, id)
	return tg.MakeSymbol(o.Package, o.Name, "")
}

func methodSymbol(c Context, id uint) tg.Symbol {
	o := object(c, id)
	switch t := o.Type.Case().(type) {
	case lg.ResolvedType:
		switch receiver := t.Receiver.Case().(type) {
		case lg.TypeMember:
			switch named := receiver.Type.Case().(type) {
			case lg.ResolvedType:
				return tg.MakeSymbol(o.Package, o.Name, object(c, named.Object).Name)
			case lg.MissingType:
				return symbol(c, id)
			case lg.RecursiveType:
				return symbol(c, id)
			case lg.TypeMember:
				return symbol(c, id)
			case lg.UnionTerm:
				return symbol(c, id)
			}
		case lg.MissingType:
			return symbol(c, id)
		case lg.RecursiveType:
			return symbol(c, id)
		case lg.ResolvedType:
			return symbol(c, id)
		case lg.UnionTerm:
			return symbol(c, id)
		}
	case lg.MissingType:
		return symbol(c, id)
	case lg.RecursiveType:
		return symbol(c, id)
	case lg.TypeMember:
		return symbol(c, id)
	case lg.UnionTerm:
		return symbol(c, id)
	}
	return symbol(c, id)
}

func failure(message string) build.Diagnostics {
	d := build.NewDiagnostic("filtering", "inconsistent_checked_source", message, lean.None[build.SourceSpan]())
	return lean.Cons(d, build.Diagnostics{})
}

type TypePart struct {
	Value      tg.Type
	Name       string
	Basic      string
	Curated    string
	Member     string
	ID         uint
	Fields     lean.List[tg.Field]
	Parameters lean.List[tg.Parameter]
	Receiver   tg.Parameter
	Result     tg.Type
}

func EmptyType(_ Context, _ lg.MissingType) lean.Result[TypePart, build.Diagnostics] {
	return lean.Ok[TypePart, build.Diagnostics](emptyType())
}

func CycleType(c Context, cycle lg.RecursiveType) lean.Result[TypePart, build.Diagnostics] {
	named := c.Types.Find(cycle.Identity)
	if named.IsSome() {
		return lean.Ok[TypePart, build.Diagnostics](TypePart{Basic: "", Curated: "", Value: tg.MakeNamedType(named.UnwrapOr(tg.MakeSymbol("", "", ""))), Name: "", Member: "", ID: 0, Fields: lean.List[tg.Field]{}, Parameters: lean.List[tg.Parameter]{}, Receiver: tg.MakeParameter(tg.MakeDiscard(), tg.Type{}), Result: tg.Type{}})
	}
	return lean.Ok[TypePart, build.Diagnostics](emptyType())
}

func UnionType(_ Context, _ lg.UnionTerm) lean.Result[TypePart, build.Diagnostics] {
	return lean.Ok[TypePart, build.Diagnostics](emptyType())
}

func Member(_ Context, id uint, name string, value TypePart) lean.Result[TypePart, build.Diagnostics] {
	return lean.Ok[TypePart, build.Diagnostics](TypePart{Basic: "", Curated: "", Value: value.Value, Name: "", Member: name, ID: id, Fields: lean.List[tg.Field]{}, Parameters: lean.List[tg.Parameter]{}, Receiver: tg.MakeParameter(tg.MakeDiscard(), tg.Type{}), Result: tg.Type{}})
}

func reverseType(t TypePart, values lean.List[TypePart]) lean.List[TypePart] {
	return lean.Cons(t, values)
}

func fieldStep(t TypePart, fields lean.List[tg.Field]) lean.List[tg.Field] {
	return lean.Cons(tg.MakeField(t.Member, t.Value), fields)
}

func parameter(t TypePart) tg.Parameter {
	return tg.MakeParameter(binder(t.ID, t.Member), t.Value)
}

func parameterStep(t TypePart, params lean.List[tg.Parameter]) lean.List[tg.Parameter] {
	return lean.Cons(parameter(t), params)
}

func firstType(t TypePart, _ TypePart) lean.FoldControl[TypePart] {
	return lean.FoldControl[TypePart]{State: t, Stop: true}
}

func resolveBasic(c Context, name string) tg.Type {
	if name == "string" || name == "untyped string" {
		return tg.MakeStringType()
	}
	if name == "int8" {
		return tg.MakeInt8Type()
	}
	if name == "int16" {
		return tg.MakeInt16Type()
	}
	if name == "int32" || name == "untyped rune" {
		return tg.MakeInt32Type()
	}
	if name == "int64" {
		return tg.MakeInt64Type()
	}
	if name == "uint8" {
		return tg.MakeUint8Type()
	}
	if name == "uint16" {
		return tg.MakeUint16Type()
	}
	if name == "uint32" {
		return tg.MakeUint32Type()
	}
	if name == "uint64" {
		return tg.MakeUint64Type()
	}
	if name == "int" || name == "untyped int" {
		if c.WordBits == 32 {
			return tg.MakeInt32Type()
		}
		return tg.MakeInt64Type()
	}
	if name == "uint" {
		if c.WordBits == 32 {
			return tg.MakeUint32Type()
		}
		return tg.MakeUint64Type()
	}
	return tg.MakeBoolType()
}

type TypesPair struct {
	First  TypePart
	Second TypePart
	Count  uint
}

func pairStep(t TypePart, p TypesPair) TypesPair {
	if p.Count == 0 {
		return TypesPair{First: t, Second: emptyType(), Count: 1}
	}
	return TypesPair{First: p.First, Second: t, Count: p.Count + 1}
}

func curatedName(s tg.Symbol) string {
	if s.Package == "github.com/frederik-jatzkowski/go-lean/pkg/lean" {
		return s.Name
	}
	return ""
}

func namedType(s tg.Symbol, args lean.List[TypePart]) tg.Type {
	if s.Package != "github.com/frederik-jatzkowski/go-lean/pkg/lean" {
		return tg.MakeNamedType(s)
	}
	pair := lean.FoldList(args, TypesPair{First: emptyType(), Second: emptyType(), Count: 0}, pairStep)
	x := pair.First.Value
	y := pair.Second.Value
	if s.Name == "Array" {
		return tg.MakeArrayType(x)
	}
	if s.Name == "ByteArray" {
		return tg.MakeByteArrayType()
	}
	if s.Name == "OrderedMap" {
		return tg.MakeOrderedMapType(x, y)
	}
	if s.Name == "OrderedSet" {
		return tg.MakeOrderedSetType(x)
	}
	if s.Name == "Box" {
		return tg.MakeBoxType(x)
	}
	if s.Name == "Option" {
		return tg.MakeOptionType(x)
	}
	if s.Name == "BitVec" {
		return tg.MakeBitVecType()
	}
	if s.Name == "List" {
		return tg.MakeListType(x)
	}
	if s.Name == "FoldControl" {
		return tg.MakeFoldControlType(x)
	}
	if s.Name == "Result" {
		return tg.MakeResultType(x, y)
	}
	return tg.MakeNamedType(s)
}

func Type(c Context, kind string, basic string, id uint, underlying TypePart, args lean.List[TypePart], receiver TypePart, fields lean.List[TypePart], params lean.List[TypePart], results lean.List[TypePart]) lean.Result[TypePart, build.Diagnostics] {
	if kind == "named" {
		return lean.Ok[TypePart, build.Diagnostics](TypePart{Basic: underlying.Basic, Curated: curatedName(symbol(c, id)), Value: namedType(symbol(c, id), args), Name: underlying.Name, Member: "", ID: id, Fields: underlying.Fields, Parameters: lean.List[tg.Parameter]{}, Receiver: tg.MakeParameter(tg.MakeDiscard(), tg.Type{}), Result: underlying.Value})
	}
	if kind == "alias" {
		return lean.Ok[TypePart, build.Diagnostics](TypePart{Basic: underlying.Basic, Curated: underlying.Curated, Value: underlying.Value, Name: "alias", Member: "", ID: underlying.ID, Fields: underlying.Fields, Parameters: lean.List[tg.Parameter]{}, Receiver: tg.MakeParameter(tg.MakeDiscard(), tg.Type{}), Result: underlying.Value})
	}
	if kind == "struct" {
		return lean.Ok[TypePart, build.Diagnostics](TypePart{Basic: "", Curated: "", Value: tg.Type{}, Name: kind, Member: "", ID: 0, Fields: lean.FoldList(lean.FoldList(fields, lean.List[TypePart]{}, reverseType), lean.List[tg.Field]{}, fieldStep), Parameters: lean.List[tg.Parameter]{}, Receiver: tg.MakeParameter(tg.MakeDiscard(), tg.Type{}), Result: tg.Type{}})
	}
	if kind == "signature" {
		result := lean.FoldListUntil(results, emptyType(), firstType).State
		return lean.Ok[TypePart, build.Diagnostics](TypePart{Basic: "", Curated: "", Value: tg.Type{}, Name: kind, Member: "", ID: 0, Fields: lean.List[tg.Field]{}, Parameters: lean.FoldList(lean.FoldList(params, lean.List[TypePart]{}, reverseType), lean.List[tg.Parameter]{}, parameterStep), Receiver: parameter(receiver), Result: result.Value})
	}
	return lean.Ok[TypePart, build.Diagnostics](TypePart{Basic: basic, Curated: "", Value: resolveBasic(c, basic), Name: kind, Member: "", ID: 0, Fields: lean.List[tg.Field]{}, Parameters: lean.List[tg.Parameter]{}, Receiver: tg.MakeParameter(tg.MakeDiscard(), tg.Type{}), Result: resolveBasic(c, basic)})
}

func emptyType() TypePart {
	return TypePart{Basic: "", Curated: "", Value: tg.Type{}, Name: "", Member: "", ID: 0, Fields: lean.List[tg.Field]{}, Parameters: lean.List[tg.Parameter]{}, Receiver: tg.MakeParameter(tg.MakeDiscard(), tg.Type{}), Result: tg.Type{}}
}

func emptyConstant() lg.Constant {
	return lg.MakeConstant(false, false, false, 0, 0, "", false, 0, false, 0)
}
func emptyFunction() lg.FunctionMetadata {
	return lg.MakeFunctionMetadata(false, false, false, "", "", "", lean.List[lg.Proposition]{}, lean.List[lg.Proposition]{}, lean.List[lg.Text]{}, lean.List[lg.AbstractCallee]{})
}
