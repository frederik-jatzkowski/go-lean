package load

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	"golang.org/x/tools/go/packages"
)

func build(roots []*packages.Package) (loadedgo.Program, error) {
	var loadedPackages []loadedgo.Package
	objects := []loadedgo.Object{{}}
	rawObjects := []types.Object{nil}
	typeCache := newLoadedTypeCache()
	objectIDs := make(map[types.Object]uint)
	typeIDs := make(map[types.Type]uint)
	packagesByPath := make(map[string]*packages.Package)
	packages.Visit(roots, nil, func(p *packages.Package) { packagesByPath[p.PkgPath] = p })

	objectID := func(obj types.Object) uint {
		if obj == nil {
			return 0
		}
		if id, ok := objectIDs[obj]; ok {
			return id
		}
		// Reserve the ID before following types, which can refer back to this object.
		id := uint(len(objects))
		objectIDs[obj] = id
		rawObjects = append(rawObjects, obj)
		entry := loadedgo.Object{Identity: id, Name: obj.Name(), ModelName: obj.Name()}
		if pkg := obj.Pkg(); pkg != nil {
			entry.Package = pkg.Path()
			if p := packagesByPath[entry.Package]; p != nil {
				entry.Position = p.Fset.PositionFor(obj.Pos(), false).String()
			}
		}
		switch obj := obj.(type) {
		case *types.TypeName:
			entry.Kind = "type"
		case *types.Func:
			entry.Kind = "function"
			entry.FullName = obj.FullName()
			if receiver := obj.Signature().Recv(); receiver != nil {
				if named, ok := types.Unalias(receiver.Type()).(*types.Named); ok {
					entry.ModelName = named.Obj().Name() + "$" + entry.Name
				}
			}
		case *types.Var:
			entry.Kind = "variable"
			entry.Embedded = obj.Embedded()
		case *types.Const:
			entry.Kind = "constant"
			entry.Value = constantValue(obj.Val())
		case *types.Builtin, *types.Label, *types.Nil, *types.PkgName:
			// These have no declaration in the modeled subset. Their use is
			// checked in context (for example, as a package qualifier).
		}
		objects = append(objects, entry)
		return id
	}
	typeID := func(typ types.Type) uint {
		if typ == nil {
			return 0
		}
		if id, ok := typeIDs[typ]; ok {
			return id
		}
		id := uint(len(typeIDs)) + 1
		typeIDs[typ] = id
		return id
	}
	requested := make(map[string]bool)
	for _, p := range roots {
		requested[p.ID] = true
	}
	var diagnostics []string
	packages.Visit(roots, nil, func(p *packages.Package) {
		entry := loadedgo.Package{Path: p.PkgPath, Name: p.Name, Directory: packageDir(p), WordBits: 64, Selected: requested[p.ID]}
		if p.Module != nil {
			entry.Module = p.Module.Path
		}
		if p.TypesSizes.Sizeof(types.Typ[types.Uint]) == 4 {
			entry.WordBits = 32
		}

		files := slices.Clone(p.Syntax)
		slices.SortFunc(files, func(a, b *ast.File) int {
			return strings.Compare(p.Fset.PositionFor(a.Pos(), false).Filename, p.Fset.PositionFor(b.Pos(), false).Filename)
		})
		generated, err := readEnums(p, files, objectID, &objects)
		if err != nil {
			entry.Issue = err.Error()
			if requested[p.ID] {
				diagnostics = append(diagnostics, entry.Issue)
			}
			loadedPackages = append(loadedPackages, entry)
			return
		}
		var laws []loadedgo.Proposition
		var imports []string
		var marked bool
		for _, file := range files {
			if file == generated {
				continue
			}
			if entry.Issue == "" {
				laws, imports, entry.Issue = readPackageDirectives(p, file.Doc, laws, imports)
			}
			for _, raw := range file.Decls {
				d, ok := raw.(*ast.FuncDecl)
				if !ok || d.Doc == nil {
					continue
				}
				fn, ok := p.TypesInfo.Defs[d.Name].(*types.Func)
				if !ok {
					continue
				}
				meta := readDirectives(p, file, d, objectID)
				if meta.Selected || !meta.Assumptions.IsEmpty() || meta.Issue != "" {
					id := objectID(fn)
					objects[id].Function, objects[id].HasFunction = meta, true
				}
				marked = marked || meta.Selected
			}
		}
		entry.Modeled = p.PkgPath != "github.com/frederik-jatzkowski/go-lean/pkg/lean" && (marked || generated != nil || len(laws) != 0)
		var syntax []loadedgo.Node
		if entry.Modeled {
			readDeclarationMetadata(p, files, generated, objectID, &objects)
		} else {
			// A referenced type may belong to an otherwise unmodeled dependency.
			for _, file := range files {
				for _, raw := range file.Decls {
					d, ok := raw.(*ast.GenDecl)
					if !ok || d.Tok != token.TYPE {
						continue
					}
					for _, raw := range d.Specs {
						spec := raw.(*ast.TypeSpec)
						if pos := firstDirective(d.Doc, spec.Doc); pos.IsValid() {
							id := objectID(p.TypesInfo.Defs[spec.Name])
							objects[id].Issue = sourceError(p, pos, "type directives are unsupported; attach laws to functions")
						}
					}
				}
			}
		}
		if entry.Modeled || entry.Selected {
			loader := syntaxLoader{pkg: p, generated: generated, objectID: objectID, typeID: typeID, typeCache: typeCache}
			for _, file := range files {
				syntax = append(syntax, loader.read(file))
			}
		}
		entry.Laws = toList(laws)
		entry.LeanImports = mapList(imports, loadedgo.MakeText)
		entry.Files = toList(syntax)
		if requested[p.ID] && entry.Issue != "" {
			diagnostics = append(diagnostics, entry.Issue)
		}
		loadedPackages = append(loadedPackages, entry)
	})
	if len(diagnostics) != 0 {
		slices.Sort(diagnostics)
		return loadedgo.Program{}, fmt.Errorf("%s", strings.Join(slices.Compact(diagnostics), "\n"))
	}
	loader := syntaxLoader{objectID: objectID, typeID: typeID, typeCache: typeCache}
	for i := 1; i < len(objects); i++ {
		raw := rawObjects[i]
		typ := loader.readType(raw.Type())
		objects[i].Type = typ
		if c, ok := raw.(*types.Const); ok {
			fallback := loader.readType(types.Default(c.Type()))
			objects[i].DefaultType = fallback
		}
	}
	return loadedgo.Program{Packages: toList(loadedPackages), Objects: toList(objects[1:])}, nil
}

func constantValue(value constant.Value) loadedgo.Constant {
	if value == nil {
		return loadedgo.Constant{}
	}
	if value.Kind() == constant.String {
		return loadedgo.Constant{Present: true, Value: constant.StringVal(value)}
	}
	entry := loadedgo.Constant{Present: true, Value: value.ExactString()}
	if value.Kind() == constant.Int {
		entry.Integer = true
		entry.Signed, entry.FitsSigned = constant.Int64Val(value)
		entry.Unsigned, entry.FitsUnsigned = constant.Uint64Val(value)
		entry.Negative = constant.Sign(value) < 0
		entry.MagnitudeBits = constant.BitLen(value)
		if entry.Negative {
			// A negative integer needs one sign bit plus the width of its bitwise complement.
			inverted := constant.UnaryOp(token.XOR, value, 0)
			entry.SignedBits = constant.BitLen(inverted) + 1
		} else {
			entry.SignedBits = entry.MagnitudeBits + 1
		}
	}
	return entry
}

func readDeclarationMetadata(p *packages.Package, files []*ast.File, generated *ast.File,
	objectID func(types.Object) uint, objects *[]loadedgo.Object,
) {
	for _, file := range files {
		if file == generated {
			continue
		}
		for _, raw := range file.Decls {
			switch d := raw.(type) {
			case *ast.GenDecl:
				if d.Tok != token.TYPE {
					continue
				}
				for _, raw := range d.Specs {
					spec := raw.(*ast.TypeSpec)
					if pos := firstDirective(d.Doc, spec.Doc); pos.IsValid() {
						id := objectID(p.TypesInfo.Defs[spec.Name])
						(*objects)[id].Issue = sourceError(p, pos, "type directives are unsupported; attach laws to functions")
					}
				}
			case *ast.FuncDecl:
				fn, ok := p.TypesInfo.Defs[d.Name].(*types.Func)
				if !ok {
					continue
				}
				id := objectID(fn)
				meta := (*objects)[id].Function
				if !(*objects)[id].HasFunction {
					meta = readDirectives(p, file, d, objectID)
				}
				meta.HasBody = d.Body != nil
				(*objects)[id].Function, (*objects)[id].HasFunction = meta, true
			}
		}
	}
}
