package load

import (
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"strings"
	"testing"

	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
	"golang.org/x/tools/go/packages"
)

type futureType struct{}

func (t futureType) Underlying() types.Type { return t }
func (futureType) String() string           { return "future-type" }

func TestUnrecognizedTypeRetainsDisplay(t *testing.T) {
	loader := syntaxLoader{typeID: func(types.Type) uint { return 1 }, typeCache: newLoadedTypeCache()}
	entry := loader.readType(futureType{}).Case().(loadedgo.ResolvedType)
	if entry.Kind != "unsupported" || !strings.Contains(entry.Display, "future-type") || !strings.Contains(entry.Display, "futureType") {
		t.Fatalf("unexpected type: %+v", entry)
	}
}

func listItem[T any](t *testing.T, list lean.List[T], n int) T {
	t.Helper()
	values := lean.FoldList(list, nil, func(value T, values []T) []T { return append(values, value) })
	if n >= len(values) {
		t.Fatalf("item %d missing from list of length %d", n, len(values))
	}
	return values[n]
}

func TestLoadedTreeHasInlineTypes(t *testing.T) {
	const source = `package sample
type Node struct{ Next *Node }
type Alias = Node
type Box[T any] struct{ Value T }
func Id[T any](x T) T { return x }
func Read(box Box[int], n Alias) int { return Id(box.Value) + 0x1 }
`
	files := token.NewFileSet()
	syntax, err := parser.ParseFile(files, "sample.go", source, parser.ParseComments)
	if err != nil {
		t.Fatal(err)
	}
	info := &types.Info{
		Types: make(map[ast.Expr]types.TypeAndValue), Defs: make(map[*ast.Ident]types.Object),
		Uses: make(map[*ast.Ident]types.Object), Selections: make(map[*ast.SelectorExpr]*types.Selection),
		Instances: make(map[*ast.Ident]types.Instance), Implicits: make(map[ast.Node]types.Object),
	}
	config := types.Config{Sizes: types.SizesFor("gc", "amd64")}
	checked, err := config.Check("example.test/sample", files, []*ast.File{syntax}, info)
	if err != nil {
		t.Fatal(err)
	}
	program, err := build([]*packages.Package{{
		ID: checked.Path(), PkgPath: checked.Path(), Name: checked.Name(),
		Fset: files, Syntax: []*ast.File{syntax}, Types: checked, TypesInfo: info, TypesSizes: config.Sizes,
	}})
	if err != nil {
		t.Fatal(err)
	}

	p := listItem(t, program.Packages, 0)
	file := listItem(t, p.Files, 0).Case().(loadedgo.File)
	if _, ok := file.Name.Case().(loadedgo.Ident).Type.Case().(loadedgo.MissingType); !ok {
		t.Fatal("package name has a type")
	}
	function := listItem(t, file.Decls, 4).Case().(loadedgo.FuncDecl)
	signature := function.Type.Case().(loadedgo.ResolvedType)
	param := listItem(t, signature.Parameters, 1).Case().(loadedgo.TypeMember)
	alias := param.Type.Case().(loadedgo.ResolvedType)
	node := alias.Underlying.Case().(loadedgo.ResolvedType)
	next := listItem(t, node.Underlying.Case().(loadedgo.ResolvedType).Fields, 0).Case().(loadedgo.TypeMember)
	pointer := next.Type.Case().(loadedgo.ResolvedType)
	backEdge, ok := pointer.Underlying.Case().(loadedgo.RecursiveType)
	if alias.Kind != "alias" || node.Kind != "named" || pointer.Kind != "pointer" || !ok || backEdge.Identity != node.Identity {
		t.Fatal("recursive alias parameter lost its inline type structure")
	}

	body := function.Body.Case().(loadedgo.BlockStmt)
	ret := listItem(t, body.List, 0).Case().(loadedgo.ReturnStmt)
	sum := listItem(t, ret.Results, 0).Case().(loadedgo.BinaryExpr)
	literal := sum.Right.Case().(loadedgo.BasicLit)
	if sum.Operator != "+" || sum.Type.Case().(loadedgo.ResolvedType).Basic != "int" ||
		literal.Text != "0x1" || literal.Constant.Value != "1" {
		t.Fatalf("unexpected binary expression or literal: %+v, %+v", sum, literal)
	}
	call := sum.Left.Case().(loadedgo.CallExpr)
	id := call.Fun.Case().(loadedgo.Ident)
	if arg := listItem(t, id.TypeArguments, 0).Case().(loadedgo.ResolvedType); arg.Basic != "int" {
		t.Fatalf("unexpected inferred type argument: %+v", arg)
	}
	selector := listItem(t, call.Args, 0).Case().(loadedgo.SelectorExpr)
	if !selector.Selection.Direct || selector.Object == 0 || selector.Selection.Object != selector.Object ||
		selector.Type.Case().(loadedgo.ResolvedType).Basic != "int" {
		t.Fatalf("unexpected resolved field selection: %+v", selector)
	}
}
