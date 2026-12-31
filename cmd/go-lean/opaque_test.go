package main

import (
	"os/exec"
	"strings"
	"testing"
)

// Everything that only the opaque bodies use is outside the subset.
const opaqueWorker = `package worker
import (
	"strconv"
	"sync"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

var cache = map[string]uint{}
var lock sync.Mutex

type entry struct { values []uint; next *entry }
func (e *entry) String() string { return strconv.Itoa(len(e.values)) }

type Weight struct { Amount uint }

//golean:export
func Unit() Weight { return Weight{Amount: 1} }

func lookup(name string) uint {
	lock.Lock()
	defer lock.Unlock()
	first := &entry{}
	for range 3 { cache[name]++; first = first.next }
	return cache[name]
}

//golean:opaque
//golean:assume positive : ∀ name weight,
//golean:assume+   Parse name = .ok weight → weight.«field:Amount» ≠ 0
func Parse(name string) lean.Result[Weight, lean.List[string]] {
	return lean.Ok[Weight, lean.List[string]](Weight{Amount: lookup(name)})
}

//golean:export
func ParseAgain(name string) lean.Result[Weight, lean.List[string]] { return Parse(name) }

//golean:opaque
func Add(weight Weight, total uint) uint { total += weight.Amount; return total }

//golean:opaque
//golean:assume doubles : ∀ weight, «Weight$Double» weight = .mk (weight.«field:Amount» * 2)
func (weight Weight) Double() Weight { weight.Amount *= 2; return weight }
`

const opaqueWalker = `package walker
import (
	"example.test/model/worker"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

//golean:export
func Parse(name string) lean.Result[worker.Weight, lean.List[string]] { return worker.Parse(name) }

//golean:export
func Sum(weights lean.List[worker.Weight]) uint { return lean.FoldList(weights, 0, worker.Add) }

//golean:export
func Two() worker.Weight { return worker.Unit().Double() }
`

const opaqueClient = `package client
import (
	"example.test/model/walker"
	"example.test/model/worker"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

//golean:verify positive : GoLean.«example.test/model/worker».Assumptions.positive →
//golean:verify+   ∀ name weight, Run name = .ok weight → weight.«field:Amount» ≠ 0
func Run(name string) lean.Result[worker.Weight, lean.List[string]] { return walker.Parse(name) }

//golean:verify two : GoLean.«example.test/model/worker».Assumptions.doubles → Two = .mk 2
func Two() worker.Weight { return walker.Two() }

//golean:verify empty : Empty = 0
func Empty() uint { return walker.Sum(lean.List[worker.Weight]{}) }
`

func TestOpaqueFunctionsAcrossPackages(t *testing.T) {
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is unavailable")
	}
	workspace(t, true)
	put(t, "worker/worker.go", opaqueWorker)
	put(t, "walker/walker.go", opaqueWalker)
	put(t, "client/client.go", opaqueClient)
	put(t, "client/client_proofs.lean", `import «client».«client»

namespace GoLean.«example.test/model/client».Proofs

theorem positive : Laws.positive := fun law name weight parsed => law name weight parsed

theorem two : Laws.two := by
  intro law
  exact law _

theorem empty : Laws.empty := rfl

end GoLean.«example.test/model/client».Proofs
`)
	if err := command("verify", "./..."); err != nil {
		t.Fatal(err)
	}
	model := get(t, "worker/worker.lean")
	for _, hidden := range []string{"cache", "lock", "entry", "lookup"} {
		if strings.Contains(model, hidden) {
			t.Errorf("model contains %s, which only opaque bodies use", hidden)
		}
	}
}

func TestOpaqueValueIsHidden(t *testing.T) {
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is unavailable")
	}
	for _, tactic := range []string{"rfl", "decide", "simp [Run, Work]", "native_decide"} {
		t.Run(tactic, func(t *testing.T) {
			workspace(t, true)
			put(t, "model.go", `package model
//golean:opaque
func Work() uint { return 0 }
//golean:verify zero : Run = 0
func Run() uint { return Work() }
`)
			put(t, "model_proofs.lean", `import model

namespace GoLean.«example.test/model».Proofs

theorem zero : Laws.zero := by
  unfold Laws.zero
  `+tactic+`

end GoLean.«example.test/model».Proofs
`)
			if err := command("verify", "."); err == nil {
				t.Fatal("a proof used the placeholder value of an opaque function")
			}
		})
	}
}

func TestOpaqueHidesOnlyWhatItUses(t *testing.T) {
	workspace(t, true)
	const source = `package model
//golean:opaque
func Work() uint { return shared(helper()) }
func helper() uint { n := uint(0); n++; return n }
func shared(n uint) uint { n++; return n }
`
	put(t, "model.go", source)
	if err := command("transpile", "."); err != nil {
		t.Fatal(err)
	}
	for name, extra := range map[string]string{
		"used by a modeled function": "//golean:export\nfunc Run() uint { return shared(1) }\n",
		"used by nothing":            "func unused(n uint) uint { n++; return n }\n",
	} {
		put(t, "model.go", source+extra)
		if err := command("transpile", "."); err == nil {
			t.Errorf("a function outside the subset was accepted: %s", name)
		}
	}
}

func TestRejectInvalidOpaqueFunctions(t *testing.T) {
	for _, tc := range []struct{ name, source, want string }{
		{"export", "//golean:opaque\n//golean:export\nfunc Work() uint { return 0 }", "golean:opaque cannot be combined with golean:export"},
		{"verify", "//golean:opaque\n//golean:verify law : True\nfunc Work() uint { return 0 }", "golean:opaque cannot be combined with golean:verify"},
		{"termination", "//golean:opaque\n//golean:termination:by 0\nfunc Work() uint { return 0 }", "golean:opaque cannot be combined with golean:termination:by"},
		{"argument", "//golean:opaque Other\nfunc Work() uint { return 0 }", "expected one bare golean:opaque"},
		{"repeated", "//golean:opaque\n//golean:opaque\nfunc Work() uint { return 0 }", "expected one bare golean:opaque"},
		{"duplicate assumption", "//golean:opaque\n//golean:assume law : True\nfunc A() uint { return 0 }\n//golean:opaque\n//golean:assume law : True\nfunc B() uint { return 0 }", "duplicate package assumption law"},
		{"assumption without opaque", "//golean:assume law : True\nfunc Work() uint { return 0 }", "golean:assume needs golean:opaque on the same function"},
		{"abstract", "func Work() uint { return 0 }\n//golean:abstract Work\nfunc Run() uint { return Work() }", "golean:abstract was replaced: mark the called function with golean:opaque instead"},
		{"map result", "//golean:opaque\nfunc Work() map[int]int { return nil }", "expected supported parameter and result types"},
		{"pointer parameter", "//golean:opaque\nfunc Work(x *int) int { return 0 }", "expected supported parameter and result types"},
		{"interface parameter", "//golean:opaque\nfunc Work(x any) int { return 0 }", "expected supported parameter and result types"},
		{"function result", "//golean:opaque\nfunc Work() func() int { return nil }", "expected supported parameter and result types"},
		{"variadic", "//golean:opaque\nfunc Work(x ...int) int { return 0 }", "expected a concrete, non-variadic function with one result"},
		{"generic", "//golean:opaque\nfunc Work[T any](x T) int { return 0 }", "expected a concrete, non-variadic function with one result"},
		{"multiple results", "//golean:opaque\nfunc Work() (int, int) { return 0, 0 }", "expected a concrete, non-variadic function with one result"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			workspace(t, true)
			put(t, "model.go", "package model\n"+tc.source+"\n")
			if err := command("transpile", "."); err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("wanted %q, got %v", tc.want, err)
			}
		})
	}
}

func TestOpaqueFoldSteps(t *testing.T) {
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is unavailable")
	}
	workspace(t, true)
	put(t, "model.go", `package model
import "github.com/frederik-jatzkowski/go-lean/pkg/lean"

//golean:opaque
//golean:assume identity : ∀ i s, step i s = s
func step(_, state uint) uint { return state }

//golean:opaque
//golean:assume stops : ∀ i s, stop i s = (s, true)
func stop(_, state uint) lean.FoldControl[uint] {
	return lean.FoldControl[uint]{State: state, Stop: true}
}

//golean:verify count : Assumptions.identity → Count = 0
func Count() uint { return lean.FoldN(1, uint(0), step) }

//golean:verify items : Assumptions.identity → Items = 0
func Items() uint { return lean.FoldList(lean.Cons(uint(1), lean.Nil[uint]()), uint(0), step) }

//golean:verify countUntil : Assumptions.stops → CountUntil = (0, true)
func CountUntil() lean.FoldControl[uint] { return lean.FoldNUntil(1, uint(0), stop) }

//golean:verify itemsUntil : Assumptions.stops → ItemsUntil = (0, true)
func ItemsUntil() lean.FoldControl[uint] { return lean.FoldListUntil(lean.Cons(uint(1), lean.Nil[uint]()), uint(0), stop) }
`)
	put(t, "model_proofs.lean", `import model

namespace GoLean.«example.test/model».Proofs

theorem count : Laws.count := fun law => by
  simp [Count, «fold».count, law 0 0]

theorem items : Laws.items := fun law => by
  simp [Items, «fold».list, law 1 0]

theorem countUntil : Laws.countUntil := fun law => by
  simp [CountUntil, «fold».countUntil, law 0 0]

theorem itemsUntil : Laws.itemsUntil := fun law => by
  simp [ItemsUntil, «fold».listUntil, law 1 0]

end GoLean.«example.test/model».Proofs
`)
	if err := command("verify", "."); err != nil {
		t.Fatal(err)
	}
}
