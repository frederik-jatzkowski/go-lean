package main

import (
	"bytes"
	"context"
	"fmt"
	"os"
	"path/filepath"

	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/filter/model"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/legacy"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/supportedgo"
	"github.com/frederik-jatzkowski/go-lean/internal/core/ir"
	"github.com/frederik-jatzkowski/go-lean/internal/emit"
	"github.com/frederik-jatzkowski/go-lean/internal/genfile"
	"github.com/frederik-jatzkowski/go-lean/internal/load"
)

func generate(ctx context.Context, pattern string, gosetta bool) ([]string, error) {
	workspace, err := readLake()
	if err != nil {
		return nil, err
	}
	source, err := load.Read(ctx, ".", pattern)
	if err != nil {
		return nil, err
	}
	if gosetta {
		return generateGosetta(workspace, pattern, source)
	}
	return generateLegacy(workspace, pattern, source)
}

type leanOutput struct {
	path     string
	content  string
	preserve bool
}

func generateLegacy(workspace *lakeWorkspace, pattern string, source loadedgo.Program) ([]string, error) {
	checked := legacy.RunLegacy(source)
	if !checked.Complete {
		return nil, fmt.Errorf("internal error: program checking exceeded its traversal bound")
	}
	var diagnostics []error
	for i := range checked.SemanticFailures.Size() {
		diagnostics = append(diagnostics, legacy.FormatFailure(checked.SemanticFailures.Get(i).UnwrapOr(filtermodel.CheckFailure{})))
	}
	if err := reportSubset(checked.SyntaxFindings, diagnostics...); err != nil {
		return nil, err
	}

	if !checked.Program.IsSome() {
		return nil, fmt.Errorf("internal error: validated input did not produce a supported program")
	}
	program := ir.FromSupported(checked.Program.UnwrapOr(supportedgo.Program{}))
	if !program.Complete {
		return nil, fmt.Errorf("internal error: checked IR construction exceeded its traversal bound")
	}
	packages := make([]ir.Package, program.Packages.Size())
	for index := range packages {
		packages[index] = program.Packages.Get(uint(index)).UnwrapOr(ir.Package{})
	}

	modules := make(map[string]string)
	locations := make(map[string]location)
	owners := make(map[string]string)
	for _, p := range packages {
		loc, err := workspace.locate(p.Dir)
		if err != nil {
			return nil, err
		}
		locations[p.Path] = loc
		modules[p.Path] = genfile.LeanModule(loc.rel, p.Name)
		if owner, found := owners[modules[p.Path]]; found {
			return nil, fmt.Errorf("Go packages %s and %s map to the same Lean module", owner, p.Path)
		}
		owners[modules[p.Path]] = p.Path
	}
	var outputs []leanOutput
	var targets []string
	workspace.clearSelection(pattern, locations)
	for _, p := range packages {
		loc := locations[p.Path]
		checkStem := p.Name
		if !p.Laws.IsEmpty() {
			checkStem += "_verify"
		}
		for _, artifact := range emit.Render(&p, modules) {
			outputs = append(outputs, leanOutput{path: filepath.Join(p.Dir, artifact.Stem+".lean"), content: artifact.Content, preserve: artifact.Preserve})
			name := loc.module(artifact.Stem)
			workspace.blocks[loc.block].roots[name] = true
			if artifact.Stem == checkStem {
				targets = append(targets, "+"+name)
			}
		}
	}
	return writeOutputs(workspace, targets, outputs)
}

func writeOutputs(workspace *lakeWorkspace, targets []string, outputs []leanOutput) ([]string, error) {
	for _, out := range outputs {
		if out.preserve {
			continue
		}
		data, err := os.ReadFile(out.path)
		if err != nil && !os.IsNotExist(err) {
			return nil, err
		}
		if err == nil && !bytes.HasPrefix(data, []byte(genfile.LeanHeader)) {
			return nil, fmt.Errorf("%s: generated output would overwrite a handwritten file", out.path)
		}
	}
	for _, out := range outputs {
		if out.preserve {
			if err := createProof(out.path, out.content); err != nil {
				return nil, err
			}
		} else if err := genfile.WriteChanged(out.path, out.content); err != nil {
			return nil, err
		}
	}
	if err := genfile.WriteChanged("lakefile.toml", workspace.render()); err != nil {
		return nil, err
	}
	return targets, nil
}

func createProof(path, content string) error {
	f, err := os.OpenFile(path, os.O_CREATE|os.O_EXCL|os.O_WRONLY, 0o644)
	if os.IsExist(err) {
		info, statErr := os.Stat(path)
		if statErr != nil {
			return statErr
		}
		if info.Mode().IsRegular() {
			return nil
		}
		return fmt.Errorf("%s: expected a regular proof file", path)
	}
	if err != nil {
		return err
	}
	_, err = f.WriteString(content)
	closeErr := f.Close()
	if err != nil || closeErr != nil {
		_ = os.Remove(path)
		if err != nil {
			return err
		}
		return closeErr
	}
	return nil
}
