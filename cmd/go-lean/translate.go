package main

import (
	"fmt"
	"path/filepath"

	"github.com/frederik-jatzkowski/go-lean/internal/core/backend/leanprint"
	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	"github.com/frederik-jatzkowski/go-lean/internal/core/translate"
	"github.com/frederik-jatzkowski/go-lean/internal/genfile"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

func translateProgram(workspace *lakeWorkspace, pattern string, source loadedgo.Program) ([]string, error) {
	filtered := frontend.Run(build.Settings{}, source)
	if failures := filtered.Error(); failures.IsSome() {
		return nil, reportSubset(failures.UnwrapOr(build.Diagnostics{}))
	}
	translated := translate.Run(build.Settings{}, filtered.Value().UnwrapOr(frontend.Results{}).Value4)
	if failures := translated.Error(); failures.IsSome() {
		return nil, reportSubset(failures.UnwrapOr(build.Diagnostics{}))
	}
	model := translated.Value().UnwrapOr(translate.Results{}).Value1
	directories := make(map[string]string)
	for _, pkg := range lean.FoldList(source.Packages, nil, appendItem[loadedgo.Package]) {
		directories[pkg.Path] = pkg.Directory
	}
	locations := make(map[string]location)
	moduleNames := make(map[string]leanprint.Modules)
	owners := make(map[string]string)
	modules := lean.FoldList(model.Modules, nil, appendItem)
	for _, module := range modules {
		loc, err := workspace.locate(directories[module.Package])
		if err != nil {
			return nil, err
		}
		locations[module.Package] = loc
		name := loc.module(module.Stem)
		if owner, found := owners[name]; found {
			return nil, fmt.Errorf("Go packages %s and %s map to the same Lean module %s", owner, module.Package, name)
		}
		owners[name] = module.Package
		names := moduleNames[module.Package]
		if module.Scaffold {
			names.Proof = genfile.LeanModule(loc.rel, module.Stem)
		} else if names.Model == "" {
			names.Model = genfile.LeanModule(loc.rel, module.Stem)
		}
		moduleNames[module.Package] = names
	}
	var outputs []leanOutput
	var targets []string
	workspace.clearSelection(pattern, locations)
	for _, module := range modules {
		content, err := leanprint.Render(module, moduleNames)
		if err != nil {
			return nil, err
		}
		loc := locations[module.Package]
		name := loc.module(module.Stem)
		workspace.blocks[loc.block].roots[name] = true
		if module.Check {
			targets = append(targets, "+"+name)
		}
		outputs = append(outputs, leanOutput{path: filepath.Join(directories[module.Package], module.Stem+".lean"), content: content, preserve: module.Scaffold})
	}
	return writeOutputs(workspace, targets, outputs)
}

func appendItem[T any](item T, all []T) []T {
	return append(all, item)
}
