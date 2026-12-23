package selectionmodel

import (
	"slices"
	"strconv"

	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	lg "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	sf "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/sourcefacts"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

type Context struct{}

func Initialize(lg.Program) Context { return Context{} }

func Select(_ Context, input lg.Program) lean.Result[lg.Program, build.Diagnostics] {
	available := map[string]lg.Package{}
	selected := map[string]lg.Package{}
	imports := map[string][]lg.Text{}
	for _, pkg := range sf.Items(input.Packages) {
		if pkg.Modeled {
			available[pkg.Path] = pkg
		}
	}
	var include func(lg.Package)
	include = func(pkg lg.Package) {
		if _, exists := selected[pkg.Path]; exists {
			return
		}
		selected[pkg.Path] = pkg
		var paths []string
		for _, path := range goImports(pkg) {
			if dep, ok := available[path]; ok && pkg.Module != "" && dep.Module == pkg.Module {
				include(dep)
				paths = append(paths, path)
			}
		}
		slices.Sort(paths)
		for _, path := range slices.Compact(paths) {
			imports[pkg.Path] = append(imports[pkg.Path], lg.MakeText(path))
		}
	}
	for _, pkg := range sf.Items(input.Packages) {
		if pkg.Selected && pkg.Modeled {
			include(pkg)
		}
	}

	objects := map[uint]lg.Object{}
	for _, object := range sf.Items(input.Objects) {
		objects[object.Identity] = object
	}
	var packages []lg.Package
	for _, pkg := range sf.Items(input.Packages) {
		if _, exists := selected[pkg.Path]; !exists {
			continue
		}
		var files []lg.Node
		for _, node := range sf.Items(pkg.Files) {
			if file, ok := node.Case().(lg.File); ok {
				node = lg.NewNodeFile(prepare(file, objects))
			}
			files = append(files, node)
		}
		pkg.Files = sf.List(files)
		pkg.ModelImports = sf.List(imports[pkg.Path])
		packages = append(packages, pkg)
	}
	return lean.Ok[lg.Program, build.Diagnostics](lg.Program{Packages: sf.List(packages), Objects: input.Objects})
}

func goImports(pkg lg.Package) []string {
	var paths []string
	for _, node := range sf.Items(pkg.Files) {
		file, ok := node.Case().(lg.File)
		if !ok {
			continue
		}
		for _, node := range sf.Items(file.Decls) {
			decl, ok := node.Case().(lg.GenDecl)
			if !ok || decl.Tok != "import" {
				continue
			}
			for _, node := range sf.Items(decl.Specs) {
				if spec, ok := node.Case().(lg.ImportSpec); ok {
					if literal, ok := spec.Path.Case().(lg.BasicLit); ok {
						if path, err := strconv.Unquote(literal.Text); err == nil {
							paths = append(paths, path)
						}
					}
				}
			}
		}
	}
	return paths
}

func prepare(file lg.File, objects map[uint]lg.Object) lg.File {
	var declarations []lg.Node
	for _, node := range sf.Items(file.Decls) {
		switch d := node.Case().(type) {
		case lg.FuncDecl:
			if file.Generated {
				continue
			}
			var signatures []lg.GoType
			for _, target := range sf.Items(objects[d.Object].Function.Abstract) {
				signatures = append(signatures, objects[target.Object].Type)
			}
			d.ContractTypes = sf.List(signatures)
			node = lg.NewNodeFuncDecl(d)
		case lg.GenDecl:
			var specs []lg.Node
			for _, spec := range sf.Items(d.Specs) {
				switch entry := spec.Case().(type) {
				case lg.TypeSpec:
					if file.Generated && !objects[sf.NameID(entry.Name)].HasEnum {
						continue
					}
				case lg.ValueSpec:
					if file.Generated {
						continue
					}
					if d.Tok == "const" {
						entry.Values = lean.Nil[lg.Node]()
						spec = lg.NewNodeValueSpec(entry)
					}
				default:
					if file.Generated {
						continue
					}
				}
				specs = append(specs, spec)
			}
			d.Specs = sf.List(specs)
			node = lg.NewNodeGenDecl(d)
		default:
			if file.Generated {
				continue
			}
		}
		declarations = append(declarations, node)
	}
	file.Decls = sf.List(declarations)
	return file
}
