package frontend

import (
	"slices"

	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/filter/model"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/supportedgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

func listSlice[T any](list lean.List[T]) []T {
	return lean.FoldList(list, nil, func(value T, values []T) []T {
		return append(values, value)
	})
}

func listArray[T, U any](list lean.List[T], convert func(T) U) lean.Array[U] {
	return lean.ArrayFromSlice(lean.FoldList(list, nil, func(value T, values []U) []U {
		return append(values, convert(value))
	}))
}

func isMissing(node loadedgo.Node) bool {
	_, missing := node.Case().(loadedgo.Missing)
	return missing
}

func isTypeSyntax(node loadedgo.Node) bool {
	typed, ok := node.Case().(interface{ UseIsType() bool })
	return ok && typed.UseIsType()
}

func namedTypeObject(node loadedgo.Node) supportedgo.ObjectID {
	typed, ok := node.Case().(interface{ UseType() loadedgo.GoType })
	if !ok {
		return 0
	}
	typ := typed.UseType()
	for {
		resolved, ok := typ.Case().(loadedgo.ResolvedType)
		if !ok {
			return 0
		}
		switch resolved.Kind {
		case "named":
			return supportedgo.ObjectID(resolved.Object)
		case "alias":
			typ = resolved.Underlying
		default:
			return 0
		}
	}
}

func indexConstant(c loadedgo.Constant) filtermodel.Constant {
	return filtermodel.Constant{
		Present: c.Present, Integer: c.Integer, Negative: c.Negative,
		MagnitudeBits: c.MagnitudeBits, SignedBits: c.SignedBits, Value: c.Value,
	}
}

func indexProposition(p loadedgo.Proposition) supportedgo.Proposition {
	return supportedgo.Proposition{Name: p.Name, Lean: p.Lean}
}

type filterIndex struct {
	types       []filtermodel.Type
	seen        map[uint]bool
	expressions []filtermodel.Expression
	statements  []filtermodel.Statement
}

func (index *filterIndex) typeID(input loadedgo.GoType) filtermodel.TypeID {
	switch t := input.Case().(type) {
	case loadedgo.RecursiveType:
		return filtermodel.TypeID(t.Identity)
	case loadedgo.ResolvedType:
		id := filtermodel.TypeID(t.Identity)
		if index.seen[t.Identity] {
			return id
		}
		index.seen[t.Identity] = true
		for uint(len(index.types)) <= t.Identity {
			index.types = append(index.types, filtermodel.Type{})
		}
		entry := filtermodel.Type{Display: t.Display, Basic: t.Basic}
		switch t.Kind {
		case "basic":
			entry.Kind = filtermodel.BasicType
		case "alias", "named":
			entry.Kind = filtermodel.AliasType
			if t.Kind == "named" {
				entry.Kind = filtermodel.NamedType
			}
			entry.Object = supportedgo.ObjectID(t.Object)
			entry.Underlying = index.typeID(t.Underlying)
			entry.Generic, entry.PackageScope = t.Generic, t.PackageScope
			entry.Args = listArray(t.Arguments, index.typeID)
		case "struct":
			entry.Kind = filtermodel.StructType
			entry.Fields = listArray(t.Fields, index.memberID)
		case "signature":
			entry.Kind, entry.Generic, entry.Variadic = filtermodel.SignatureType, t.Generic, t.Variadic
			entry.ValueReceiver, entry.Receiver = t.ValueReceiver, index.memberID(t.Receiver)
			entry.Params = listArray(t.Parameters, index.memberID)
			entry.Results = listArray(t.Results, index.memberID)
		}
		index.types[id] = entry
		return id
	default:
		return 0
	}
}

func (index *filterIndex) memberID(input loadedgo.GoType) supportedgo.ObjectID {
	if member, ok := input.Case().(loadedgo.TypeMember); ok {
		index.typeID(member.Type)
		return supportedgo.ObjectID(member.Object)
	}
	return 0
}

func (index *filterIndex) object(o loadedgo.Object) filtermodel.Object {
	entry := filtermodel.Object{
		Embedded: o.Embedded,
		Name:     o.Name, ModelName: o.ModelName, Package: o.Package, FullName: o.FullName,
		Pos: o.Position, Issue: o.Issue, Type: index.typeID(o.Type), DefaultType: index.typeID(o.DefaultType),
		Value: indexConstant(o.Value), EnumCase: supportedgo.ObjectID(o.EnumCase),
	}
	switch o.Kind {
	case "function":
		entry.Kind = filtermodel.FunctionObject
	case "type":
		entry.Kind = filtermodel.TypeName
	case "constant":
		entry.Kind = filtermodel.ConstantObject
	case "variable":
		entry.Kind = filtermodel.Variable
	}
	if o.HasFunction {
		meta := o.Function
		entry.Function = lean.Some(filtermodel.Function{
			HasBody: meta.HasBody, Export: meta.Export, Selected: meta.Selected,
			Pos: meta.Position, Termination: meta.Termination, Issue: meta.Issue,
			Laws: listArray(meta.Laws, indexProposition), Assumptions: listArray(meta.Assumptions, indexProposition),
			LawPositions: listArray(meta.LawPositions, loadedgo.Text.UseValue),
			Abstract: listArray(meta.Abstract, func(a loadedgo.AbstractCallee) filtermodel.AbstractCallee {
				return filtermodel.AbstractCallee{Name: a.Name, Object: supportedgo.ObjectID(a.Object)}
			}),
		})
	}
	if o.HasEnum {
		entry.Enum = lean.Some(filtermodel.Enum{
			Default:  o.EnumDefault,
			Payloads: listArray(o.EnumPayloads, func(id loadedgo.Identity) supportedgo.ObjectID { return supportedgo.ObjectID(id.Value) }),
		})
	}
	if o.EnumConstructorOwner != 0 {
		entry.Constructor = lean.Some(filtermodel.EnumConstructor{Owner: supportedgo.ObjectID(o.EnumConstructorOwner), Variant: o.EnumConstructorVariant})
	}
	return entry
}

func indexForFilter(input loadedgo.Program) filtermodel.Program {
	index := filterIndex{
		types: []filtermodel.Type{{}}, seen: make(map[uint]bool),
		expressions: []filtermodel.Expression{{}}, statements: []filtermodel.Statement{{}},
	}
	objects := []filtermodel.Object{{}}
	for _, object := range listSlice(input.Objects) {
		for uint(len(objects)) <= object.Identity {
			objects = append(objects, filtermodel.Object{})
		}
		objects[object.Identity] = index.object(object)
	}

	var program filtermodel.Program
	var selected []string
	for _, p := range listSlice(input.Packages) {
		if p.Selected && p.Modeled {
			selected = append(selected, p.Path)
		}
		var declarations []filtermodel.Declaration
		if p.Modeled {
			for _, file := range listSlice(p.Files) {
				syntax, ok := file.Case().(loadedgo.File)
				if !ok {
					continue
				}
				for _, declaration := range listSlice(syntax.Decls) {
					declarations = indexDeclaration(declarations, declaration, syntax.Generated)
					function, ok := declaration.Case().(loadedgo.FuncDecl)
					if !ok || syntax.Generated || !function.HasBody || function.Object == 0 || function.Object >= uint(len(objects)) {
						continue
					}
					body, ok := function.Body.Case().(loadedgo.BlockStmt)
					if !ok {
						continue
					}
					object := &objects[function.Object]
					meta := object.Function.UnwrapOr(filtermodel.Function{})
					meta.Body = readBody(listSlice(body.List), index.typeID, &index.expressions, &index.statements)
					object.Function = lean.Some(meta)
				}
			}
		}
		program.Packages = program.Packages.Insert(p.Path, filtermodel.Package{
			Path: p.Path, Name: p.Name, Dir: p.Directory, Module: p.Module,
			WordBits: p.WordBits, Modeled: p.Modeled, Issue: p.Issue,
			Declarations: lean.ArrayFromSlice(declarations),
			Laws:         listArray(p.Laws, indexProposition),
			LeanImports:  listArray(p.LeanImports, loadedgo.Text.UseValue),
		})

	}
	slices.Sort(selected)
	program.SelectedPackages = lean.ArrayFromSlice(selected)
	program.Objects = lean.ArrayFromSlice(objects)
	program.Types = lean.ArrayFromSlice(index.types)
	program.Expressions = lean.ArrayFromSlice(index.expressions)
	program.Statements = lean.ArrayFromSlice(index.statements)
	return program
}

func indexDeclaration(declarations []filtermodel.Declaration, node loadedgo.Node, generated bool) []filtermodel.Declaration {
	add := func(node loadedgo.Node, object uint) {
		declarations = append(declarations, filtermodel.Declaration{Pos: syntaxPosition(node), Object: supportedgo.ObjectID(object)})
	}
	nameObject := func(node loadedgo.Node) uint {
		identifier, _ := node.Case().(loadedgo.Ident)
		return identifier.Object
	}

	switch declaration := node.Case().(type) {
	case loadedgo.GenDecl:
		for _, spec := range listSlice(declaration.Specs) {
			switch entry := spec.Case().(type) {
			case loadedgo.TypeSpec:
				add(spec, nameObject(entry.Name))
			case loadedgo.ValueSpec:
				if !generated {
					for _, name := range listSlice(entry.Names) {
						add(name, nameObject(name))
					}
				}
			case loadedgo.ImportSpec:
			default:
				add(spec, 0)
			}
		}
	case loadedgo.FuncDecl:
		if !generated {
			add(node, declaration.Object)
		}
	default:
		add(node, 0)
	}
	return declarations
}

func selectedSyntax(input loadedgo.Program) loadedgo.Program {
	var packages lean.List[loadedgo.Package]
	for _, p := range slices.Backward(listSlice(input.Packages)) {
		if !p.Selected || !p.Modeled {
			continue
		}
		var files lean.List[loadedgo.Node]
		for _, file := range slices.Backward(listSlice(p.Files)) {
			if syntax, ok := file.Case().(loadedgo.File); !ok || !syntax.Generated {
				files = lean.Cons(file, files)
			}
		}
		packages = lean.Cons(loadedgo.Package{Files: files}, packages)
	}
	return loadedgo.Program{Packages: packages}
}
