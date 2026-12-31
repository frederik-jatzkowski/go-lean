package main

import (
	"os/exec"
	"strings"
	"testing"
)

func TestTranslator(t *testing.T) {
	workspace(t, false)
	const source = `package model
import "math"
//golean:export
func Value(useLimit bool) int {
    if useLimit { return math.MaxInt }
    return 17
}

`
	put(t, "model.go", source)
	if err := command("transpile", "."); err != nil {
		t.Fatal(err)
	}
	translated := get(t, "model.lean")
	if !strings.Contains(translated, "def «Value»") {
		t.Fatalf("Translator did not emit the expected model:\n%s", translated)
	}
	if err := command("transpile", "."); err != nil {
		t.Fatal(err)
	}
	if got := get(t, "model.lean"); got != translated {
		t.Fatal("Gosetta generation is not deterministic")
	}
	config := get(t, "lakefile.toml")
	put(t, "model.go", `package model
//golean:export
func Value() int { for {} }
`)
	if err := command("transpile", "."); err == nil {
		t.Fatal("translator accepted a raw loop")
	}
	if get(t, "model.lean") != translated || get(t, "lakefile.toml") != config {
		t.Fatal("a rejected translation changed the workspace")
	}
}

func TestCuratedLeanSemantics(t *testing.T) {
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is unavailable")
	}
	workspace(t, true)
	put(t, "model.go", curatedGo)
	if err := command("transpile", "."); err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(get(t, "model.lean"), "namespace GoLean.«example.test/model».Laws\n\nset_option autoImplicit false\n") {
		t.Fatal("expected autoImplicit to be disabled in the generated Laws namespace")
	}
	put(t, "lakefile.toml", strings.Replace(get(t, "lakefile.toml"), "-DwarningAsError=true", "-DwarningAsError=false", 1))
	if output, err := exec.Command("lake", "build", "+model_verify").CombinedOutput(); err == nil ||
		!strings.Contains(string(output), "unapproved axiom sorryAx") {
		t.Fatalf("expected the generated scaffold to fail the axiom audit, got %v\n%s", err, output)
	}
	const namespace = "GoLean.«example.test/model».Proofs"
	var proofs strings.Builder
	proofs.WriteString("import model\n\nnamespace " + namespace + "\n")
	for _, law := range []string{"arrays", "bits", "bytes", "branches", "folds", "lists", "options", "ordered", "overflow", "packageDefinitions", "signedMinimum", "strings"} {
		proofs.WriteString("theorem «" + law + "» : Laws.«" + law + "» := by\n  unfold Laws.«" + law + "»\n  decide\n")
	}
	proofs.WriteString("end " + namespace + "\n")
	put(t, "model_proofs.lean", proofs.String())
	if err := command("verify", "."); err != nil {
		t.Fatal(err)
	}
	if got := get(t, "model_proofs.lean"); got != proofs.String() {
		t.Fatal("translator rewrote the proof companion")
	}
}

func TestModelsWholeImportedPackages(t *testing.T) {
	workspace(t, false)
	put(t, "client/client.go", `package client
import "example.test/model/helper"
//golean:export
func Apply(x int) int { return helper.Add(x) }
`)
	put(t, "helper/helper.go", `package helper
//golean:export
func Add(x int) int { return successor(x) }
func successor(x int) int { return x + 1 }
func unused(x int) int { return x * 2 }
`)
	if err := command("transpile", "./client"); err == nil || !strings.Contains(err.Error(), "unsupported binary operator") {
		t.Fatalf("the imported package should check unused declarations, got %v", err)
	}
	put(t, "helper/helper.go", strings.Replace(get(t, "helper/helper.go"), "x * 2", "x + 2", 1))
	if err := command("transpile", "./client"); err != nil {
		t.Fatal(err)
	}
	generated := get(t, "helper/helper.lean")
	if !strings.Contains(generated, "def «successor»") || !strings.Contains(generated, "def «unused»") {
		t.Fatalf("missing declarations from the imported package:\n%s", generated)
	}
}

func TestRejectsTypesFromAnUnmarkedPackage(t *testing.T) {
	workspace(t, false)
	put(t, "client/client.go", `package client
import "example.test/model/data"
//golean:export
func Read(record data.Record) int { return record.Value }
`)
	put(t, "data/data.go", `package data
type Record struct{ Value int }
var Unused int
`)
	if err := command("transpile", "./client"); err == nil || !strings.Contains(err.Error(), "type has no model in a selected package") {
		t.Fatalf("expected the type from an unmarked package to be rejected, got %v", err)
	}
}

func TestStructuredContinuations(t *testing.T) {
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is unavailable")
	}
	workspace(t, true)
	put(t, "model.go", `//golean:generate:enum Choice { First default, Second }
package model

type First byte
type Second byte

//golean:export
func Pick(x byte, a bool, b bool, choice Choice) byte {
    if a {
        x := byte(9)
        if b { return x }
    } else {
        if b { return 7 }
    }
    switch v := choice.Case().(type) {
    case First:
        if v == 1 { return 3 }
    case Second:
        if v == 2 { return 4 }
    }
    return x
}

//golean:termination:by n.toNat
func Count(n uint) uint {
    if n == 0 { return 0 }
    return Count(n-1) + 1
}

//golean:termination:by n.toNat
func CountShared(n uint, a bool) uint {
    if n == 0 { return 0 }
    if a { if n == 1 { return 1 } } else { if n == 2 { return 2 } }
    return CountShared(n-1, a) + 1
}
`)
	if err := command("generate", "."); err != nil {
		t.Fatal(err)
	}
	if err := command("transpile", "."); err != nil {
		t.Fatal(err)
	}
	model := get(t, "model.lean")
	if !strings.Contains(model, "continuation:") {
		t.Fatal("missing shared continuation")
	}
	put(t, "continuation_test.lean", `import model
open GoLean.«example.test/model»
example : Pick 5 true true (Choice.First 0) = 9 := by decide
example : Pick 5 false true (Choice.First 0) = 7 := by decide
example : Pick 5 true false (Choice.First 1) = 3 := by decide
example : Pick 5 false false (Choice.Second 2) = 4 := by decide
example : Pick 5 true false (Choice.Second 0) = 5 := by decide
example : Count 3 = 3 := by native_decide
example : CountShared 3 true = 3 := by native_decide
example : CountShared 3 false = 3 := by native_decide
`)
	if output, err := exec.Command("lake", "build", "+model").CombinedOutput(); err != nil {
		t.Fatalf("%v\n%s", err, output)
	}
	if output, err := exec.Command("lake", "env", "lean", "continuation_test.lean").CombinedOutput(); err != nil {
		t.Fatalf("%v\n%s", err, output)
	}
}

func TestContinuationGrowth(t *testing.T) {
	workspace(t, false)
	generate := func(count int) int {
		var source strings.Builder
		source.WriteString("package model\n//golean:export\nfunc Value(a, b bool) byte {\n")
		for range count {
			source.WriteString("if a { if b { return 1 } } else { if b { return 2 } }\n")
		}
		source.WriteString("return 3\n}\n")
		put(t, "model.go", source.String())
		if err := command("transpile", "."); err != nil {
			t.Fatal(err)
		}
		return len(get(t, "model.lean"))
	}
	small, large := generate(8), generate(16)
	if large > 2*small {
		t.Fatalf("output growth exceeds linear bound: %d -> %d", small, large)
	}
}

func TestRejectCuratedMethodExpression(t *testing.T) {
	workspace(t, true)
	put(t, "model.go", `package model
import "github.com/frederik-jatzkowski/go-lean/pkg/lean"
//golean:export
func Read() byte { return lean.Box[byte].Get(lean.NewBox(byte(7))) }
`)
	if err := command("transpile", "."); err == nil || !strings.Contains(err.Error(), "unsupported curated operation Get") || !strings.Contains(err.Error(), "model.go:4:") {
		t.Fatalf("expected source-located curated operation diagnostic, got %v", err)
	}
	missing(t, "model.lean")
}

func TestRejectReadingCollections(t *testing.T) {
	for _, test := range []struct{ method, result, param string }{
		{"ToSlice", "[]byte", "lean.List[byte]"},
		{"ToSlice", "[]byte", "lean.Array[byte]"},
		{"ToSlice", "[]byte", "lean.OrderedSet[byte]"},
		{"ToMap", "map[byte]byte", "lean.OrderedMap[byte, byte]"},
		{"ToBytes", "[]byte", "lean.ByteArray"},
	} {
		t.Run(test.param, func(t *testing.T) {
			workspace(t, true)
			put(t, "model.go", "package model\nimport \"github.com/frederik-jatzkowski/go-lean/pkg/lean\"\n//golean:export\nfunc Read(input "+test.param+") bool {\n\tvalues := input."+test.method+"()\n\treturn values == nil\n}\n")
			if err := command("transpile", "."); err == nil || !strings.Contains(err.Error(), "model.go:5:") {
				t.Fatalf("expected an error in line 5, got %v", err)
			} else {
				t.Log(err)
			}
			missing(t, "model.lean")
		})
	}
}
