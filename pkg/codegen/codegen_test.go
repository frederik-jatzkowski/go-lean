package codegen_test

import (
	"go/ast"
	"go/parser"
	"go/token"
	"strings"
	"testing"

	"github.com/frederik-jatzkowski/go-lean/pkg/codegen"
)

func enums(t *testing.T, sources map[string]string) (string, error) {
	t.Helper()
	fset := token.NewFileSet()
	var files []*ast.File
	for name, source := range sources {
		file, err := parser.ParseFile(fset, name, source, parser.ParseComments)
		if err != nil {
			t.Fatal(err)
		}
		files = append(files, file)
	}
	data, err := codegen.Enums(fset, files)
	return string(data), err
}

func TestEnums(t *testing.T) {
	const directive = "//golean:generate:enum Tree { Leaf default, Node }\n"
	got, err := enums(t, map[string]string{
		"a.go":       directive + "package shapes\n",
		"b.go":       "package shapes\ntype Leaf struct{}\ntype Node struct{ Left Tree }\n",
		codegen.File: "package shapes\ntype Tree struct{}\nfunc NewTreeLeaf() {}\n",
	})
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{"package shapes", "type Tree struct", "func NewTreeNode(value Node) Tree"} {
		if !strings.Contains(got, want) {
			t.Errorf("missing %q in\n%s", want, got)
		}
	}
	if !codegen.Owns([]byte(got)) || codegen.Owns([]byte("package shapes\n")) {
		t.Error("Owns does not recognize generated content")
	}

	if got, err := enums(t, map[string]string{"a.go": "package shapes\ntype Leaf struct{}\n"}); err != nil || got != "" {
		t.Errorf("package without enums: %q, %v", got, err)
	}
	for source, want := range map[string]string{
		directive + "package shapes\ntype Leaf struct{}\n":                                 "requires a package-local defined payload type Node",
		directive + "package shapes\ntype (Leaf struct{}; Node struct{}; Tree struct{})\n": "generated enum declaration Tree collides",
		"//golean:generate:enum Tree { Leaf }\npackage shapes\ntype Leaf struct{}\n":       "exactly one default variant",
	} {
		if _, err := enums(t, map[string]string{"a.go": source}); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("error = %v, want %q", err, want)
		}
	}
}
