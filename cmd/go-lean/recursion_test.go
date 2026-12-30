package main

import (
	"os/exec"
	"strings"
	"testing"
)

const typesPackage = `//golean:generate:enum Type { Scalar default, Composite, Pointer }
package types
import "github.com/frederik-jatzkowski/go-lean/pkg/lean"

type Scalar struct { Size uint64 }
type Composite struct { Items lean.List[Item] }
type Pointer struct { Target lean.Option[Type] }
type Item struct { Offset uint64; Type Type }
`

// The walker recurses across types, through both list folds and through an
// option, over types that another package declares.
const walkerPackage = `package walker
import (
	"example.test/model/types"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

//golean:termination:by 2 * sizeOf input
func size(input types.Type, total uint64) uint64 {
	switch node := input.Case().(type) {
	case types.Scalar:
		return total + node.Size
	case types.Composite:
		return lean.FoldList(node.Items, total, itemStep)
	case types.Pointer:
		if !node.Target.IsSome() {
			return total
		}
		return size(node.Target.UnwrapOr(types.Type{}), total)
	}
	return total
}

//golean:termination:by 2 * sizeOf value + 1
func itemStep(value types.Item, total uint64) uint64 { return item(value, total) }

//golean:termination:by 2 * sizeOf input
func item(input types.Item, total uint64) uint64 { return size(input.Type, total) }

//golean:termination:by 2 * sizeOf input
func findEmpty(input types.Type, found bool) lean.FoldControl[bool] {
	switch node := input.Case().(type) {
	case types.Scalar:
		empty := node.Size == 0
		return lean.FoldControl[bool]{State: empty, Stop: empty}
	case types.Composite:
		return lean.FoldListUntil(node.Items, found, findEmptyStep)
	case types.Pointer:
		return findOptional(node.Target, found)
	}
	return lean.FoldControl[bool]{State: found, Stop: false}
}

//golean:termination:by 2 * sizeOf value + 1
func findEmptyStep(value types.Item, found bool) lean.FoldControl[bool] { return findEmpty(value.Type, found) }

//golean:termination:by 2 * sizeOf input
func findOptional(input lean.Option[types.Type], found bool) lean.FoldControl[bool] {
	if input.IsSome() {
		return findEmpty(input.UnwrapOr(types.Type{}), found)
	}
	return lean.FoldControl[bool]{State: found, Stop: false}
}

func sample() types.Type {
	scalar := types.NewTypeScalar(types.Scalar{Size: 4})
	pointer := types.NewTypePointer(types.Pointer{Target: lean.Some(scalar)})
	items := lean.Cons(types.Item{Offset: 0, Type: scalar}, lean.Cons(types.Item{Offset: 4, Type: pointer}, lean.List[types.Item]{}))
	return types.NewTypeComposite(types.Composite{Items: items})
}

//golean:verify total : Demo = 8
//golean:export
func Demo() uint64 { return size(sample(), 0) }

//golean:verify itemIsType : ∀ input total, ItemSize input total = TypeSize input.«field:Type» total
//golean:export
func ItemSize(input types.Item, total uint64) uint64 { return item(input, total) }

//golean:export
func TypeSize(input types.Type, total uint64) uint64 { return size(input, total) }

//golean:export
func HasEmpty(input types.Type) bool { return findEmpty(input, false).State }
`

func TestMutualRecursionAcrossPackages(t *testing.T) {
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is unavailable")
	}
	workspace(t, true)
	put(t, "types/types.go", typesPackage)
	put(t, "walker/walker.go", walkerPackage)
	put(t, "walker/walker_test.go", `package walker
import "testing"
func TestDemo(t *testing.T) {
	if got := Demo(); got != 8 { t.Fatal(got) }
	if HasEmpty(sample()) { t.Fatal("unexpected empty type") }
}
`)
	if err := command("generate", "./types"); err != nil {
		t.Fatal(err)
	}
	if out, err := exec.Command("go", "test", "./walker").CombinedOutput(); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
	if err := command("transpile", "./..."); err != nil {
		t.Fatal(err)
	}
	const proofs = "walker/walker_proofs.lean"
	contents := strings.Replace(get(t, proofs), "sorry", `
  simp [Laws.«total», Demo, sample, size, item, itemStep, fold.listIn,
    GoLean.«example.test/model/types».Composite.«field_mk:Items», GoLean.«example.test/model/types».Pointer.«field_mk:Target»,
    GoLean.«example.test/model/types».Item.«field_mk:Type»]`, 1)
	contents = strings.Replace(contents, "sorry", `
  intro input total
  rw [ItemSize, item, TypeSize]`, 1)
	put(t, proofs, contents)
	if err := command("verify", "./walker"); err != nil {
		t.Fatal(err)
	}
}

func TestRecursiveRecordsWithoutEnum(t *testing.T) {
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is unavailable")
	}
	workspace(t, true)
	put(t, "model.go", `package model
import "github.com/frederik-jatzkowski/go-lean/pkg/lean"

type Tree struct {
	Value byte
	Next lean.Box[Tree]
	Children lean.List[Tree]
	Others lean.Array[Tree]
}

//golean:termination:by 2 * sizeOf tree
func sum(tree Tree, total byte) byte { return lean.FoldList(tree.Children, total + tree.Value, step) }

//golean:termination:by 2 * sizeOf tree + 1
func step(tree Tree, total byte) byte { return sum(tree, total) }

//golean:export
func Sum(tree Tree) byte { return sum(tree, 0) }
`)
	if err := command("verify", "."); err != nil {
		t.Fatal(err)
	}
}

func TestRejectUnmeasuredMutualRecursion(t *testing.T) {
	const missing = "recursive call requires a termination directive"
	for _, tc := range []struct{ name, source, want string }{
		{"no directive", "func F(n byte) byte { return G(n) }\nfunc G(n byte) byte { return F(n) }", missing},
		{"one directive", "//golean:termination:by n.toNat\nfunc F(n byte) byte { return G(n) }\nfunc G(n byte) byte { return F(n) }", "model.go:5:30"},
		{"unused directive", "//golean:termination:by n.toNat\nfunc F(n byte) byte { return G(n) }\nfunc G(n byte) byte { return n }", "termination directive requires a recursive call"},
		{"fold step", "//golean:termination:by sizeOf items\nfunc F(items lean.List[byte], n byte) byte { return lean.FoldList(items, n, step) }\nfunc step(item, n byte) byte { return F(lean.List[byte]{}, n) }", missing},
	} {
		t.Run(tc.name, func(t *testing.T) {
			workspace(t, true)
			header := "package model\n"
			if strings.Contains(tc.source, "lean.") {
				header += "import \"github.com/frederik-jatzkowski/go-lean/pkg/lean\"\n"
			}
			put(t, "model.go", header+"//golean:export\n"+tc.source+"\n")
			if err := command("transpile", "."); err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("wanted %q, got %v", tc.want, err)
			}
		})
	}
}

func TestRejectNondecreasingFoldStep(t *testing.T) {
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is unavailable")
	}
	workspace(t, true)
	put(t, "model.go", `package model
import "github.com/frederik-jatzkowski/go-lean/pkg/lean"
type Tree struct { Children lean.List[Tree] }

//golean:export
//golean:termination:by sizeOf tree
func Walk(tree Tree, total byte) byte { return lean.FoldList(tree.Children, total, step) }

//golean:termination:by sizeOf tree
func step(tree Tree, total byte) byte { return Walk(tree, total) }
`)
	if err := command("transpile", "."); err != nil {
		t.Fatal(err)
	}
	out, err := exec.Command("lake", "build", "+model").CombinedOutput()
	if err == nil || !strings.Contains(string(out), "could not prove that the recursive call decreases") {
		t.Fatalf("expected Lean to reject the equal measure, got %v\n%s", err, out)
	}
}
