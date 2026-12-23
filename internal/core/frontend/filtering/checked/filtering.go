// Package checkedfiltering runs subset checks before the standalone lowering pass.
package checkedfiltering

import (
	"fmt"
	"slices"

	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/filter/model"
	tg "github.com/frederik-jatzkowski/go-lean/internal/core/middle/filteredgo"
	lg "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	checked "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/supportedgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

// Run validates the Go subset before lowering the original structured bodies.
func Run(input lg.Program) lean.Result[tg.Program, build.Diagnostics] {
	findings, analysis := frontend.Check(input)
	if !findings.IsEmpty() || !analysis.Complete || analysis.Failures.Size() != 0 {
		return lean.Err[tg.Program](checkDiagnostics(findings, analysis.Complete, analysis.Failures))
	}
	source, packages := project(input, analysis.Packages)
	lowered := frontend.Run(build.Settings{}, source)
	if diagnostic := lowered.Error(); diagnostic.IsSome() {
		return lean.Err[tg.Program](diagnostic.UnwrapOr(build.Diagnostics{}))
	}
	return lean.Ok[tg.Program, build.Diagnostics](attachMetadata(lowered.Value().UnwrapOr(frontend.Results{}).Value1, packages, input.Objects))
}

func collect[T any](xs lean.List[T]) []T {
	return lean.FoldList(xs, nil, func(value T, values []T) []T { return append(values, value) })
}

func list[T any](xs []T) lean.List[T] {
	var values lean.List[T]
	for _, x := range slices.Backward(xs) {
		values = lean.Cons(x, values)
	}
	return values
}

func checkDiagnostics(syntax build.Diagnostics, complete bool, failures lean.Array[filtermodel.CheckFailure]) build.Diagnostics {
	diagnostics := collect(syntax)
	for i := range failures.Size() {
		failure := failures.Get(i).UnwrapOr(filtermodel.CheckFailure{})
		issue := failure.Diagnostic
		diagnostics = append(diagnostics, build.NewDiagnostic("filtering", fmt.Sprintf("subset_%d", issue.Code), frontend.FormatFailure(failure).Error(), lean.None[build.SourceSpan]()))
	}
	if !complete {
		diagnostics = append(diagnostics, build.NewDiagnostic("filtering", "incomplete_analysis", "Go subset checking exceeded its traversal bound", lean.None[build.SourceSpan]()))
	}
	return list(diagnostics)
}

func selectedObjects(pkg checked.CheckedPackage) map[uint]bool {
	keep := make(map[uint]bool)
	for i := range pkg.Declarations.Size() {
		switch d := pkg.Declarations.Get(i).UnwrapOr(checked.CheckedDeclaration{}).Case().(type) {
		case checked.NamedTypeDeclaration:
			keep[uint(d.Object)] = true
		case checked.MutualTypeDeclaration:
			for j := range d.Group.Size() {
				keep[uint(d.Group.Get(j).UnwrapOr(0))] = true
			}
		case checked.AliasDeclaration:
			keep[uint(d.Object)] = true
		case checked.ConstantDeclaration:
			keep[uint(d.Object)] = true
		case checked.FunctionDeclaration:
			keep[uint(d.Object)] = true
		}
	}
	return keep
}

func nameID(node lg.Node) uint {
	if name, ok := node.Case().(lg.Ident); ok {
		return name.Object
	}
	return 0
}

func projectFile(file lg.File, keep map[uint]bool) lg.File {
	var declarations []lg.Node
	for _, node := range collect(file.Decls) {
		switch d := node.Case().(type) {
		case lg.FuncDecl:
			if !file.Generated && keep[d.Object] {
				declarations = append(declarations, node)
			}
		case lg.GenDecl:
			var specs []lg.Node
			for _, spec := range collect(d.Specs) {
				switch entry := spec.Case().(type) {
				case lg.TypeSpec:
					if keep[nameID(entry.Name)] {
						specs = append(specs, spec)
					}
				case lg.ValueSpec:
					var names []lg.Node
					for _, name := range collect(entry.Names) {
						if keep[nameID(name)] {
							names = append(names, name)
						}
					}
					if len(names) != 0 {
						entry.Names, entry.Values = list(names), lean.List[lg.Node]{}
						specs = append(specs, lg.NewNodeValueSpec(entry))
					}
				}
			}
			if len(specs) != 0 {
				d.Specs = list(specs)
				declarations = append(declarations, lg.NewNodeGenDecl(d))
			}
		}
	}
	file.Decls = list(declarations)
	return file
}

func project(input lg.Program, analysis lean.Array[checked.CheckedPackage]) (lg.Program, map[string]checked.CheckedPackage) {
	source := make(map[string]lg.Package)
	for _, p := range collect(input.Packages) {
		source[p.Path] = p
	}
	metadata := make(map[string]checked.CheckedPackage)
	var packages []lg.Package
	for i := range analysis.Size() {
		checkedPackage := analysis.Get(i).UnwrapOr(checked.CheckedPackage{})
		p, ok := source[checkedPackage.Path]
		if !ok {
			continue
		}
		keep := selectedObjects(checkedPackage)
		var files []lg.Node
		for _, n := range collect(p.Files) {
			if f, ok := n.Case().(lg.File); ok {
				files = append(files, lg.NewNodeFile(projectFile(f, keep)))
			}
		}
		p.Files = list(files)
		packages = append(packages, p)
		metadata[p.Path] = checkedPackage
	}
	return lg.Program{Packages: list(packages), Objects: input.Objects}, metadata
}
