package main

import (
	"bytes"
	"fmt"
	"io/fs"
	"log"
	"os"
	"path/filepath"
	"strings"
)

const module = "github.com/frederik-jatzkowski/go-lean"

const enumCLI = `package main
import ("context"; "log"; "os"; "github.com/frederik-jatzkowski/go-lean/internal/enums")
func main() {
	if len(os.Args) != 3 || os.Args[1] != "generate" {
		log.Fatal("expected generate <path>")
	}
	if err := enums.Process(context.Background(), ".", os.Args[2], true); err != nil {
		log.Fatal(err)
	}
}
`

func main() {
	log.SetFlags(0)
	if err := run(os.Args[1:]); err != nil {
		log.Fatal(err)
	}
}

func run(args []string) error {
	switch {
	case len(args) == 1 && args[0] == "stage":
		return stage()
	case len(args) == 2 && args[0] == "clean":
		root, err := filepath.Abs(args[1])
		if err != nil {
			return err
		}
		temp, err := filepath.Abs(os.TempDir())
		if err != nil {
			return err
		}
		if filepath.Dir(root) != temp || !strings.HasPrefix(filepath.Base(root), "golean-gosetta-") {
			return fmt.Errorf("invalid Gosetta staging directory: %s", root)
		}
		return os.RemoveAll(root)
	case len(args) == 2 && args[0] == "restore-cli":
		cli := filepath.Join(args[1], "cmd/go-lean")
		if err := os.Remove(filepath.Join(cli, "main.go")); err != nil {
			return err
		}
		if err := os.Remove(cli); err != nil {
			return err
		}
		return os.Rename(cli+"-bootstrap", cli)
	case len(args) == 4 && args[0] == "prepare":
		return prepare(args[1], args[2], args[3] == "schema")
	case len(args) == 2 && args[0] == "finish":
		return finish(args[1])
	case len(args) == 2 && (args[0] == "copy" || args[0] == "check"):
		return publish(args[1], args[0] == "check")
	default:
		return fmt.Errorf("invalid Gosetta staging command %q", args)
	}
}

func stage() error {
	root, err := os.MkdirTemp("", "golean-gosetta-")
	if err != nil {
		return err
	}
	if err := stageSources(root); err != nil {
		os.RemoveAll(root)
		return err
	}
	fmt.Println(root)
	return nil
}

func stageSources(root string) error {
	for _, path := range []string{"cmd", "internal", "pkg"} {
		if err := os.CopyFS(filepath.Join(root, path), os.DirFS(path)); err != nil {
			return err
		}
	}
	for _, path := range []string{
		"go.mod", "go.sum", "lakefile.toml", "lean-toolchain",
		"assets.go", ".agents/skills/go-lean/SKILL.md",
	} {
		if err := copyFile(path, filepath.Join(root, path)); err != nil {
			return err
		}
	}
	if err := enableSpec(filepath.Join(root, "internal/core/build/types.go")); err != nil {
		return err
	}
	cli := filepath.Join(root, "cmd/go-lean")
	if err := os.Rename(cli, cli+"-bootstrap"); err != nil {
		return err
	}
	if err := os.Mkdir(cli, 0755); err != nil {
		return err
	}
	return os.WriteFile(filepath.Join(cli, "main.go"), []byte(enumCLI), 0644)
}

func prepare(root, stage string, schema bool) error {
	dir := filepath.Join(root, "internal/core", stage)
	if err := enableSpec(filepath.Join(dir, "spec.go")); err != nil {
		return err
	}
	if schema {
		// The schema can bootstrap without an older copy of its generated types.
		for _, name := range []string{"ir_gen.go", "lean.gen.go"} {
			if err := os.Remove(filepath.Join(dir, name)); err != nil && !os.IsNotExist(err) {
				return err
			}
		}
	}
	runner := fmt.Sprintf(`//go:build ignore

package main

import (
	"log"
	stage "%s/internal/core/%s"
)

func main() {
	if err := stage.Spec().Generate(); err != nil {
		log.Fatal(err)
	}
}
`, module, stage)
	return os.WriteFile(filepath.Join(root, "gosetta_generate.go"), []byte(runner), 0644)
}

func enableSpec(path string) error {
	return edit(path, func(source string) (string, error) {
		const tag = "//go:build ignore\n"
		if !strings.HasPrefix(source, tag) {
			return "", fmt.Errorf("%s must start with //go:build ignore", path)
		}
		return "//go:build gosetta\n" + strings.TrimPrefix(source, tag), nil
	})
}

func finish(root string) error {
	runtime := []string{
		"frontend/selection", "frontend/declarationcheck", "frontend/dependencycheck",
		"frontend", "backend/lowerlean", "translate",
	}
	// Runtime callbacks have generated Go drivers without a Lean model.
	for _, stage := range runtime {
		dir := filepath.Join(root, "internal/core", stage)
		if err := os.Remove(filepath.Join(dir, "pass_gen.lean")); err != nil {
			return err
		}
		if err := edit(filepath.Join(dir, "pass_gen.go"), func(source string) (string, error) {
			var output strings.Builder
			for line := range strings.SplitAfterSeq(source, "\n") {
				if !strings.HasPrefix(line, "//golean:assume matchesModel :") {
					output.WriteString(line)
				}
			}
			return output.String(), nil
		}); err != nil {
			return err
		}
	}
	return edit(filepath.Join(root, "lakefile.toml"), func(source string) (string, error) {
		lakeRoot := func(stage string) string {
			return "  'internal.core." + strings.ReplaceAll(stage, "/", ".") + ".pass_gen',\n"
		}
		var modeled strings.Builder
		for _, stage := range []string{"frontend/syntaxcheck", "frontend/filtering", "middle/normalize"} {
			entry := lakeRoot(stage)
			source = strings.ReplaceAll(source, entry, "")
			modeled.WriteString(entry)
		}
		for _, stage := range runtime {
			source = strings.ReplaceAll(source, lakeRoot(stage), "")
		}
		const anchor = "  'internal.core.frontend.supportedgo.checked_type_termination',\n"
		if !strings.Contains(source, anchor) {
			return "", fmt.Errorf("CoreIR is missing its checked type termination root")
		}
		source = strings.Replace(source, anchor, anchor+modeled.String(), 1)
		return strings.ReplaceAll(source, "  # BEGIN gosetta managed roots\n  # END gosetta managed roots\n", ""), nil
	})
}

func publish(root string, check bool) error {
	publishFile := func(path string) error {
		source := filepath.Join(root, path)
		if !check {
			return copyFile(source, path)
		}
		got, err := read(source)
		if err != nil {
			return err
		}
		want, err := read(path)
		if os.IsNotExist(err) || err == nil && got != want {
			return fmt.Errorf("generated source differs: %s", path)
		}
		return err
	}
	if err := publishFile("lakefile.toml"); err != nil {
		return err
	}
	return fs.WalkDir(os.DirFS(root), "internal/core", func(path string, entry fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		name := entry.Name()
		if !entry.IsDir() && (strings.HasSuffix(name, ".lean") || strings.HasSuffix(name, "_gen.go") || name == "lean.gen.go") {
			return publishFile(path)
		}
		return nil
	})
}

func copyFile(source, target string) error {
	content, err := os.ReadFile(source)
	if err != nil {
		return err
	}
	if err := os.MkdirAll(filepath.Dir(target), 0755); err != nil {
		return err
	}
	return os.WriteFile(target, content, 0644)
}

func read(path string) (string, error) {
	content, err := os.ReadFile(path)
	return string(bytes.ReplaceAll(content, []byte("\r\n"), []byte("\n"))), err
}

func edit(path string, update func(string) (string, error)) error {
	source, err := read(path)
	if err != nil {
		return err
	}
	output, err := update(source)
	if err != nil {
		return err
	}
	return os.WriteFile(path, []byte(output), 0644)
}
