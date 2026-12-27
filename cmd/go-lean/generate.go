package main

import (
	"bytes"
	"context"
	"fmt"
	"os"

	"github.com/frederik-jatzkowski/go-lean/internal/genfile"
	"github.com/frederik-jatzkowski/go-lean/internal/load"
)

func generate(ctx context.Context, pattern string) ([]string, error) {
	workspace, err := readLake()
	if err != nil {
		return nil, err
	}
	source, err := load.Read(ctx, ".", pattern)
	if err != nil {
		return nil, err
	}
	return translateProgram(workspace, pattern, source)
}

type leanOutput struct {
	path     string
	content  string
	preserve bool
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
