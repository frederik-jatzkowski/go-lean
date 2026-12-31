package main

import (
	"os/exec"
	"testing"
)

// The generated fixed points of Gosetta have this shape.
const optionPipeline = `package pipeline
import (
	"example.test/model/tree"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

type Settings struct { Limit uint; Fail bool }
func (s Settings) Rounds() uint { return s.Limit }

type Step struct { Value tree.Tree; Changed bool }

func round(settings Settings, input tree.Tree) lean.Result[Step, lean.List[string]] {
	if settings.Fail { return lean.Err[Step](lean.Cons("failed", lean.List[string]{})) }
	result0 := tree.Shrink(input)
	if result0.IsErr() { return lean.Err[Step](result0.Error().Get()) }
	step0 := result0.Value().Get()
	return lean.Ok[Step, lean.List[string]](Step{Value: step0.Value, Changed: step0.Changed || false})
}

type rounds struct { Settings Settings; Step Step; Failure lean.Option[lean.List[string]] }

func nextRound(_ uint, state rounds) lean.FoldControl[rounds] {
	result := round(state.Settings, state.Step.Value)
	if result.IsErr() {
		return lean.FoldControl[rounds]{State: rounds{Settings: state.Settings, Step: state.Step, Failure: result.Error()}, Stop: true}
	}
	step := result.Value().Get()
	next := Step{Value: step.Value, Changed: state.Step.Changed || step.Changed}
	return lean.FoldControl[rounds]{State: rounds{Settings: state.Settings, Step: next, Failure: state.Failure}, Stop: !step.Changed}
}

//golean:verify zeroRounds : ∀ tree, RunTracked ⟨0, false⟩ tree = .ok ⟨tree, false⟩
//golean:verify stops : RunTracked ⟨9, false⟩ (.Node ⟨[1], .some ⟨2⟩⟩) = .ok ⟨.Leaf ⟨⟩, true⟩
//golean:verify fails : ∀ tree, RunTracked ⟨1, true⟩ tree = .error [[102, 97, 105, 108, 101, 100]]
func RunTracked(settings Settings, input tree.Tree) lean.Result[Step, lean.List[string]] {
	start := rounds{Settings: settings, Step: Step{Value: input, Changed: false}, Failure: lean.None[lean.List[string]]()}
	final := lean.FoldNUntil(Settings.Rounds(settings), start, nextRound).State
	if final.Failure.IsSome() { return lean.Err[Step](final.Failure.Get()) }
	return lean.Ok[Step, lean.List[string]](final.Step)
}

type Chain struct { Rest lean.Option[Link] }
type Link struct { Next lean.Box[Chain] }

//golean:termination:by sizeOf chain
func Links(chain Chain) uint { return maybeLink(chain.Rest) }

//golean:termination:by sizeOf link
func maybeLink(link lean.Option[Link]) uint {
	if link.IsSome() { return linkOf(link.Get()) }
	return 0
}

//golean:termination:by sizeOf link
func linkOf(link Link) uint {
	if link.Next.IsSome() { return Links(link.Next.Get()) + 1 }
	return 1
}

//golean:verify zeroRecord : Label none = 0
func Label(label lean.Option[tree.Label]) uint { return label.Get().ID }
`

const optionTree = `// Package tree holds the input.
//
//golean:generate:enum Tree { Leaf default, Node }
package tree
import "github.com/frederik-jatzkowski/go-lean/pkg/lean"

type Label struct { ID uint }
type Leaf struct{}
type Node struct { Items lean.List[uint]; Label lean.Option[Label] }
type Step struct { Value Tree; Changed bool }

//golean:export
func Shrink(input Tree) lean.Result[Step, lean.List[string]] {
	switch input.Case().(type) {
	case Leaf:
		return lean.Ok[Step, lean.List[string]](Step{Value: input, Changed: false})
	case Node:
		return lean.Ok[Step, lean.List[string]](Step{Value: NewTreeLeaf(Leaf{}), Changed: true})
	}
	return lean.Ok[Step, lean.List[string]](Step{Value: input, Changed: false})
}
`

func TestOptionGetAndPipelines(t *testing.T) {
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is unavailable")
	}
	workspace(t, true)
	put(t, "tree/tree.go", optionTree)
	put(t, "pipeline/pipeline.go", optionPipeline)
	if err := command("generate", "./tree"); err != nil {
		t.Fatal(err)
	}
	put(t, "pipeline/pipeline_proofs.lean", `import «pipeline».«pipeline»

namespace GoLean.«example.test/model/pipeline».Proofs

theorem zeroRounds : Laws.zeroRounds := fun _ => rfl
theorem stops : Laws.stops := by cbv
theorem fails : Laws.fails := by intro tree; cbv
theorem zeroRecord : Laws.zeroRecord := rfl

end GoLean.«example.test/model/pipeline».Proofs
`)
	if err := command("verify", "./..."); err != nil {
		t.Fatal(err)
	}
}
