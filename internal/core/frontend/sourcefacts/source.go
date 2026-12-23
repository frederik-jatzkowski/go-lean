package sourcefacts

import (
	lg "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

const CuratedPackage = "github.com/frederik-jatzkowski/go-lean/pkg/lean"

func Items[T any](items lean.List[T]) []T {
	return lean.FoldList(items, nil, func(item T, all []T) []T { return append(all, item) })
}

func List[T any](items []T) lean.List[T] {
	var result lean.List[T]
	for i := len(items) - 1; i >= 0; i-- {
		result = lean.Cons(items[i], result)
	}
	return result
}

func NameID(node lg.Node) uint {
	if name, ok := node.Case().(lg.Ident); ok {
		return name.Object
	}
	return 0
}

type Index struct {
	Objects      map[uint]lg.Object
	Packages     map[string]lg.Package
	Declarations map[uint]lg.Node
	Types        map[uint]uint
}

func New(program lg.Program) Index {
	index := Index{Objects: map[uint]lg.Object{}, Packages: map[string]lg.Package{}, Declarations: map[uint]lg.Node{}, Types: map[uint]uint{}}
	for _, object := range Items(program.Objects) {
		index.Objects[object.Identity] = object
		if t, ok := object.Type.Case().(lg.ResolvedType); ok && object.Kind == "type" && t.Kind == "named" {
			index.Types[t.Identity] = object.Identity
		}
	}
	for _, pkg := range Items(program.Packages) {
		index.Packages[pkg.Path] = pkg
		for _, file := range Items(pkg.Files) {
			for _, decl := range Declarations(file, index) {
				for _, id := range IDs(decl) {
					index.Declarations[id] = decl
				}
			}
		}
	}
	return index
}

func IDs(node lg.Node) []uint {
	switch n := node.Case().(type) {
	case lg.FuncDecl:
		return []uint{n.Object}
	case lg.TypeSpec:
		return []uint{NameID(n.Name)}
	case lg.ValueSpec:
		var ids []uint
		for _, name := range Items(n.Names) {
			ids = append(ids, NameID(name))
		}
		return ids
	}
	return nil
}

func Declarations(node lg.Node, index Index) []lg.Node {
	file, ok := node.Case().(lg.File)
	if !ok {
		return nil
	}
	var declarations []lg.Node
	for _, node := range Items(file.Decls) {
		switch d := node.Case().(type) {
		case lg.GenDecl:
			for _, spec := range Items(d.Specs) {
				switch entry := spec.Case().(type) {
				case lg.TypeSpec:
					if !file.Generated || index.Objects[NameID(entry.Name)].HasEnum {
						declarations = append(declarations, spec)
					}
				case lg.ValueSpec:
					if !file.Generated {
						declarations = append(declarations, spec)
					}
				}
			}
		default:
			if !file.Generated {
				declarations = append(declarations, node)
			}
		}
	}
	return declarations
}

func Callee(node lg.Node) uint {
	switch n := node.Case().(type) {
	case lg.Ident:
		return n.Object
	case lg.SelectorExpr:
		return n.Object
	case lg.ParenExpr:
		return Callee(n.Operand)
	case lg.IndexExpr:
		return Callee(n.Operand)
	case lg.IndexListExpr:
		return Callee(n.Operand)
	}
	return 0
}

func Abstract(object lg.Object) map[uint]bool {
	result := map[uint]bool{}
	for _, target := range Items(object.Function.Abstract) {
		result[target.Object] = true
	}
	return result
}

func (index Index) TypeRefs(typ lg.GoType, visit func(uint)) {
	switch t := typ.Case().(type) {
	case lg.RecursiveType:
		if id := index.Types[t.Identity]; id != 0 {
			visit(id)
		}
	case lg.TypeMember:
		index.TypeRefs(t.Type, visit)
	case lg.ResolvedType:
		if (t.Kind == "named" || t.Kind == "alias") && t.Object != 0 && index.Objects[t.Object].Package != CuratedPackage {
			visit(t.Object)
			return
		}
		index.TypeRefs(t.Underlying, visit)
		index.TypeRefs(t.Receiver, visit)
		for _, children := range []lean.List[lg.GoType]{t.Arguments, t.Fields, t.Parameters, t.Results} {
			for _, child := range Items(children) {
				index.TypeRefs(child, visit)
			}
		}
	}
}
