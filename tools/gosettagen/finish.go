//go:build ignore

package main

import (
	"log"
	"os"
	"path/filepath"
	"strings"
)

// These stages use runtime Go callbacks. Their generated Go drivers work,
// but the generated Lean models cannot represent those callbacks.
var runtimeStages = []string{
	"frontend/selection",
	"frontend/declarationcheck",
	"frontend/dependencycheck",
	"frontend",
	"backend/lowerlean",
	"translate",
}

func main() {
	log.SetFlags(0)
	if err := removeRuntimeModels(); err != nil {
		log.Fatal(err)
	}
}

func removeRuntimeModels() error {
	removeRoots := map[string]bool{}
	for _, stage := range runtimeStages {
		dir := filepath.Join("internal/core", stage)
		err := os.Remove(filepath.Join(dir, "pass_gen.lean"))
		if err != nil && !os.IsNotExist(err) {
			return err
		}
		if err := removeLines(filepath.Join(dir, "pass_gen.go"), func(line string) bool {
			return strings.HasPrefix(line, "//golean:assume matchesModel :")
		}); err != nil {
			return err
		}
		removeRoots["'internal.core."+strings.ReplaceAll(stage, "/", ".")+".pass_gen',"] = true
	}

	return removeLines("lakefile.toml", func(line string) bool {
		return removeRoots[strings.TrimSpace(line)]
	})
}

func removeLines(path string, remove func(string) bool) error {
	data, err := os.ReadFile(path)
	if err != nil {
		return err
	}
	var output strings.Builder
	for line := range strings.SplitAfterSeq(string(data), "\n") {
		if !remove(line) {
			output.WriteString(line)
		}
	}
	if output.String() == string(data) {
		return nil
	}
	return os.WriteFile(path, []byte(output.String()), 0644)
}
