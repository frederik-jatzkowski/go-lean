package load

import (
	"fmt"
	"go/types"
	"slices"

	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

func toList[T any](values []T) lean.List[T] {
	return mapList(values, func(value T) T { return value })
}

func valueReceiver(receiver *types.Var) bool {
	if receiver == nil {
		return false
	}
	named, ok := types.Unalias(receiver.Type()).(*types.Named)
	return ok && !types.IsInterface(named)
}

func (l syntaxLoader) readSelection(sel *types.Selection) loadedgo.Selection {
	if sel == nil {
		return loadedgo.Selection{}
	}
	return loadedgo.Selection{
		Kind:     uint(sel.Kind()) + 1,
		Receiver: l.readType(sel.Recv()),
		Object:   l.objectID(sel.Obj()),
		Direct:   !sel.Indirect() && len(sel.Index()) == 1,
	}
}

func mapList[T, U any](values []T, read func(T) U) lean.List[U] {
	var list lean.List[U]
	for _, value := range slices.Backward(values) {
		list = lean.Cons(read(value), list)
	}
	return list
}

func (l syntaxLoader) readTypeList(list *types.TypeList) lean.List[loadedgo.GoType] {
	return mapList(slices.Collect(list.Types()), l.readType)
}

type loadedTypeCache struct {
	roots   map[types.Type]loadedgo.GoType
	acyclic map[types.Type]loadedgo.GoType
}

func newLoadedTypeCache() *loadedTypeCache {
	return &loadedTypeCache{
		roots:   make(map[types.Type]loadedgo.GoType),
		acyclic: make(map[types.Type]loadedgo.GoType),
	}
}

func (l syntaxLoader) readType(typ types.Type) loadedgo.GoType {
	if typ == nil {
		return loadedgo.MakeMissingType()
	}
	if cached, ok := l.typeCache.roots[typ]; ok {
		return cached
	}
	var cycles uint
	result := l.expandType(typ, make(map[types.Type]bool), &cycles)
	l.typeCache.roots[typ] = result
	return result
}

func (l syntaxLoader) expandType(typ types.Type, active map[types.Type]bool, cycles *uint) loadedgo.GoType {
	if typ == nil {
		return loadedgo.MakeMissingType()
	}
	id := l.typeID(typ)
	if active[typ] {
		*cycles++
		return loadedgo.MakeRecursiveType(id)
	}
	if cached, ok := l.typeCache.acyclic[typ]; ok {
		return cached
	}
	cyclesBefore := *cycles
	active[typ] = true
	defer delete(active, typ)

	t := loadedgo.ResolvedType{Identity: id, Display: typ.String()}
	read := func(sub types.Type) loadedgo.GoType { return l.expandType(sub, active, cycles) }
	member := func(obj types.Object, tag string) loadedgo.GoType {
		if obj == nil {
			return loadedgo.MakeMissingType()
		}
		variable, _ := obj.(*types.Var)
		return loadedgo.MakeTypeMember(l.objectID(obj), obj.Name(), variable != nil && variable.Embedded(), tag, read(obj.Type()))
	}
	variable := func(v *types.Var) loadedgo.GoType { return member(v, "") }
	typeParams := func(params *types.TypeParamList) lean.List[loadedgo.GoType] {
		var list lean.List[loadedgo.GoType]
		for i := params.Len() - 1; i >= 0; i-- {
			list = lean.Cons(read(params.At(i)), list)
		}
		return list
	}
	switch concrete := typ.(type) {
	case *types.Basic:
		t.Kind, t.Basic = "basic", types.Typ[concrete.Kind()].Name()
	case *types.Alias:
		t.Kind, t.Object, t.Generic = "alias", l.objectID(concrete.Obj()), concrete.TypeParams().Len() != 0
		t.Underlying = read(types.Unalias(concrete))
		t.Arguments = mapList(slices.Collect(concrete.TypeArgs().Types()), read)
		t.TypeParameters = typeParams(concrete.TypeParams())
	case *types.Named:
		obj := concrete.Obj()
		t.Kind, t.Object, t.Generic = "named", l.objectID(obj), concrete.TypeParams().Len() != 0
		t.PackageScope = obj.Pkg() != nil && obj.Parent() == obj.Pkg().Scope()
		t.Underlying = read(concrete.Underlying())
		t.Arguments = mapList(slices.Collect(concrete.TypeArgs().Types()), read)
		t.TypeParameters = typeParams(concrete.TypeParams())
	case *types.Struct:
		t.Kind = "struct"
		for i := concrete.NumFields() - 1; i >= 0; i-- {
			t.Fields = lean.Cons(member(concrete.Field(i), concrete.Tag(i)), t.Fields)
		}
	case *types.Signature:
		t.Kind, t.Generic, t.Variadic = "signature", concrete.TypeParams().Len() != 0, concrete.Variadic()
		if recv := concrete.Recv(); recv != nil {
			t.Receiver, t.ValueReceiver = variable(recv), valueReceiver(recv)
		}
		t.TypeParameters = typeParams(concrete.TypeParams())
		t.ReceiverTypeParameters = typeParams(concrete.RecvTypeParams())
		t.Parameters = mapList(slices.Collect(concrete.Params().Variables()), variable)
		t.Results = mapList(slices.Collect(concrete.Results().Variables()), variable)
	case *types.Pointer:
		t.Kind, t.Underlying = "pointer", read(concrete.Elem())
	case *types.Slice:
		t.Kind, t.Underlying = "slice", read(concrete.Elem())
	case *types.Array:
		t.Kind, t.Underlying, t.Length = "array", read(concrete.Elem()), concrete.Len()
	case *types.Map:
		t.Kind, t.Underlying = "map", read(concrete.Elem())
		t.Arguments = lean.Cons(read(concrete.Key()), lean.List[loadedgo.GoType]{})
	case *types.Chan:
		t.Kind, t.Underlying, t.Direction = "channel", read(concrete.Elem()), uint(concrete.Dir())
	case *types.Tuple:
		t.Kind, t.Fields = "tuple", mapList(slices.Collect(concrete.Variables()), variable)
	case *types.Interface:
		t.Kind = "interface"
		var methods []types.Object
		for i := 0; i < concrete.NumExplicitMethods(); i++ {
			methods = append(methods, concrete.ExplicitMethod(i))
		}
		t.Fields = mapList(methods, func(method types.Object) loadedgo.GoType { return member(method, "") })
		var constraints []types.Type
		for i := 0; i < concrete.NumEmbeddeds(); i++ {
			constraints = append(constraints, concrete.EmbeddedType(i))
		}
		t.Arguments = mapList(constraints, read)
	case *types.TypeParam:
		t.Kind, t.Object, t.Underlying = "type parameter", l.objectID(concrete.Obj()), read(concrete.Constraint())
	case *types.Union:
		t.Kind = "union"
		var terms []*types.Term
		for i := 0; i < concrete.Len(); i++ {
			terms = append(terms, concrete.Term(i))
		}
		t.Arguments = mapList(terms, func(term *types.Term) loadedgo.GoType {
			return loadedgo.MakeUnionTerm(term.Tilde(), read(term.Type()))
		})
	default:
		t.Kind, t.Display = "unsupported", fmt.Sprintf("%s (%T)", t.Display, typ)
	}
	result := loadedgo.NewGoTypeResolvedType(t)
	// Only a subtree with no back edges can be reused beneath another root.
	if cyclesBefore == *cycles {
		l.typeCache.acyclic[typ] = result
	}
	return result
}
