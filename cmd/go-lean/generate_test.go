package main

import (
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func command(args ...string) error {
	cmd := newCommand()
	cmd.SetArgs(args)
	return cmd.Execute()
}

func put(t *testing.T, name, contents string) {
	t.Helper()
	if err := os.MkdirAll(filepath.Dir(name), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(name, []byte(contents), 0o644); err != nil {
		t.Fatal(err)
	}
}

func get(t *testing.T, name string) string {
	t.Helper()
	data, err := os.ReadFile(name)
	if err != nil {
		t.Fatal(err)
	}
	return string(data)
}

func missing(t *testing.T, name string) {
	t.Helper()
	if _, err := os.Stat(name); !os.IsNotExist(err) {
		t.Fatalf("%s: expected missing, got %v", name, err)
	}
}

func workspace(t *testing.T, leanPackage bool) {
	t.Helper()
	repo, err := filepath.Abs("../..")
	if err != nil {
		t.Fatal(err)
	}
	repo = filepath.ToSlash(repo)
	t.Chdir(t.TempDir())
	t.Setenv("GOWORK", "off")
	mod := "module example.test/model\n\ngo 1.27.1\n"
	if leanPackage {
		mod += "\nrequire github.com/frederik-jatzkowski/go-lean v0.0.0\n" +
			"replace github.com/frederik-jatzkowski/go-lean => \"" + repo + "\"\n"
	}
	put(t, "go.mod", mod)
	if err := command("setup"); err != nil {
		t.Fatal(err)
	}
}

func TestPackageSelection(t *testing.T) {
	workspace(t, false)
	const source = `package client
import numbers "example.test/model/math"
//golean:verify law : Client 0 = 1
func Client(x int64) int64 { return numbers.Increment(x) }
func Unmarked() bool { return true }
`
	put(t, "client/client.go", source)
	put(t, "math/math.go", `package math
//golean:export
func Increment(x int64) int64 { return helper(x) }
func helper(x int64) int64 { return x + 1 }
`)
	put(t, "math/other.go", "package math\nfunc uncalled() bool { return true }\n")
	put(t, "math/other_test.go", "package math\nvar testOnly = []int{1}\n")
	put(t, "math/excluded.go", "//go:build ignore\n\npackage math\nvar excluded int\n")
	put(t, "ordinary/runtime.go", `//golean:verify:import Some.Unused.Module
package ordinary
var mutable int
func init() { mutable++ }
//golean:assume identity : ∀ x, Identity x = x
func Identity(x int64) int64 { return x }
`)
	put(t, "client/nested/nested.go", "package nested\n//golean:export\nfunc Export() bool { return true }\n")
	put(t, "legacy/go.mod", "module example.test/legacy\n")
	put(t, "legacy/broken.go", "package this won't parse\n")
	// A manual root should survive both focused and workspace generation.
	put(t, "lakefile.toml", strings.Replace(get(t, "lakefile.toml"), "roots = [", "roots = [\n  'Manual',", 1))
	if err := command("transpile", "./client"); err != nil {
		t.Fatal(err)
	}
	missing(t, "client/nested/nested.lean")
	client := get(t, "client/client.lean")
	missing(t, "client/client_laws.lean")
	if !strings.Contains(client, "-- law :\n--   Client 0 = 1") ||
		strings.Index(client, "-- law :") > strings.Index(client, "import Std") ||
		!strings.Contains(client, "def «law» : Prop :=") {
		t.Fatal("model is missing the law review header or formal definition")
	}
	numbers := get(t, "math/math.lean")
	if !strings.Contains(client, "import «math».«math»") ||
		!strings.Contains(client, "def «Unmarked»") ||
		!strings.Contains(numbers, "def «uncalled»") ||
		strings.Index(numbers, "def «helper»") > strings.Index(numbers, "def «Increment»") {
		t.Fatal("dependency was not generated and ordered")
	}
	proofFile := "client/client_proofs.lean"
	if !strings.HasPrefix(get(t, proofFile), "import «client».«client»\n") {
		t.Fatal("proof companion does not import the merged model")
	}
	if !strings.Contains(get(t, proofFile), "theorem «law» : Laws.«law»") {
		t.Fatal("missing scaffold")
	}
	const handwritten = "-- Handwritten proof companion.\r\n"
	put(t, proofFile, handwritten)
	if err := command("transpile", "./client/..."); err != nil {
		t.Fatal(err)
	}
	get(t, "client/nested/nested.lean")
	if err := command("transpile", "./..."); err != nil {
		t.Fatal(err)
	}
	lake := get(t, "lakefile.toml")
	missing(t, "ordinary/ordinary.lean")
	if !strings.Contains(lake, "'Manual'") || strings.Contains(lake, "legacy") || get(t, proofFile) != handwritten {
		t.Fatal("generation changed a manual entry or proof, or selected an archived package")
	}
	if err := command("transpile", "./..."); err != nil {
		t.Fatal(err)
	}
	if get(t, "lakefile.toml") != lake || get(t, "client/client.lean") != client {
		t.Fatal("generation is not deterministic")
	}

	put(t, "math/other.go", "package math\nfunc uncalled() bool { for { return true } }\n")
	err := command("transpile", "./client")
	if err == nil || !strings.Contains(err.Error(), "other.go:2:") || !strings.Contains(err.Error(), "raw loops are unsupported") {
		t.Fatalf("expected an error in the uncalled dependency function, got %v", err)
	}
	put(t, "math/other.go", "package math\nfunc uncalled() bool { return true }\n")
	put(t, "client/client.go", strings.Replace(source, "numbers.Increment(x)", "numbers.GoOnly(x)", 1))
	put(t, "math/other.go", "package math\nfunc GoOnly(x int64) int64 { return x }\n")
	err = command("transpile", "./client")
	if err == nil || !strings.Contains(err.Error(), "requires golean:export or a contract") {
		t.Fatalf("expected a cross-package export error, got %v", err)
	}
	put(t, "math/other.go", "package math\nfunc uncalled() bool { return true }\n")

	put(t, "client/client.go", strings.Replace(source, "return numbers.Increment(x)",
		"for x > 0 { x-- }; return numbers.Increment(x)", 1))
	err = command("transpile", "./...")
	if err == nil || !strings.Contains(err.Error(), "client.go:4:") || !strings.Contains(err.Error(), "raw loops are unsupported") {
		t.Fatalf("expected source-located loop rejection, got %v", err)
	}
	if get(t, "client/client.lean") != client || get(t, "math/math.lean") != numbers || get(t, "lakefile.toml") != lake {
		t.Fatal("a subset error changed generated output")
	}
}

func TestPackageLaws(t *testing.T) {
	workspace(t, false)
	put(t, "spec/Spec.lean", "def expected : Int64 := 1\n")
	put(t, "model/a.go", `//golean:verify:import spec.Spec
//golean:verify fromBoth : Step 0 = expected ∧
//golean:verify+ Initial = 0
package model

//golean:export
func Step(n int64) int64 { return n + 1 }

func Initial() int64 { return 0 }
`)
	put(t, "model/b.go", `//golean:verify:import spec.Spec
//golean:verify afterFirst : Initial = 0
package model
`)
	put(t, "model/excluded.go", "//go:build ignore\n\n//golean:verify+ This is ignored.\npackage model\n")
	put(t, "client/client.go", `package client
import "example.test/model/model"
//golean:export
func Call(n int64) int64 { return model.Step(n) }
`)
	put(t, "standalone/doc.go", "//golean:verify onlyLaw : True\npackage standalone\n")
	if err := command("transpile", "./client"); err != nil {
		t.Fatal(err)
	}
	modelFile := "model/model.lean"
	model := get(t, modelFile)
	if strings.Count(model, "import «spec».«Spec»") != 1 ||
		!strings.Contains(model, "-- fromBoth :\n--   Step 0 = expected ∧\n--   Initial = 0") ||
		!strings.Contains(model, "def «Initial»") ||
		!strings.Contains(model, "def «fromBoth» : Prop :=\n  Step 0 = expected ∧\n  Initial = 0") ||
		strings.Index(model, "-- afterFirst :") <= strings.Index(model, "-- fromBoth :") {
		t.Fatalf("unexpected model:\n%s", model)
	}
	missing(t, "model/model_laws.lean")
	missing(t, "standalone/standalone.lean")
	proofFile := "model/model_proofs.lean"
	if !strings.Contains(get(t, proofFile), "theorem «fromBoth» : Laws.«fromBoth»") ||
		!strings.Contains(get(t, "model/model_verify.lean"), "Checked.«fromBoth»") {
		t.Fatal("missing proof scaffold or checked theorem")
	}
	const handwritten = "import model.model\n-- A handwritten companion.\n"
	put(t, proofFile, handwritten)
	if err := command("transpile", "./client"); err != nil {
		t.Fatal(err)
	}
	if get(t, modelFile) != model || get(t, proofFile) != handwritten {
		t.Fatal("focused regeneration changed the dependency model or its handwritten proof")
	}
	if err := command("transpile", "./standalone"); err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(get(t, "standalone/standalone.lean"), "def «onlyLaw» : Prop") {
		t.Fatal("a package law must select a package with no modeled functions")
	}
}

func TestModelledPackageDeclarationDiagnostics(t *testing.T) {
	workspace(t, false)
	for _, tc := range []struct{ marker, decl, diagnostic string }{
		{"package example\n//golean:export\nfunc F() bool { return true }", "type unused []byte", "unsupported type"},
		{"package example\ntype Value int\n//golean:verify law : True\nfunc (v Value) Check() bool { return v == 0 }", "var mutable int", "package variables"},
		{"//golean:verify law : True\npackage example", "func init() {}", "unsupported function declaration init"},
	} {
		put(t, "f.go", tc.marker+"\n")
		put(t, "unused.go", "package example\n"+tc.decl+"\n")
		err := command("transpile", ".")
		if err == nil || !strings.Contains(err.Error(), "unused.go:2:") || !strings.Contains(err.Error(), tc.diagnostic) {
			t.Errorf("%s: expected %q at unused.go:2, got %v", tc.decl, tc.diagnostic, err)
		}
	}
	missing(t, "example.lean")
}

func TestPackageDirectiveDiagnostics(t *testing.T) {
	workspace(t, false)
	for _, tc := range []struct{ source, diagnostic, position string }{
		{"//golean:verify:import spec..Bad\npackage example\n", "expected golean:verify:import Lean.Module", "f.go:1:"},
		{"//golean:verify:import Good Other\npackage example\n", "expected golean:verify:import Lean.Module", "f.go:1:"},
		{"//golean:verify+ True\npackage example\n", "unexpected golean:verify+ continuation", "f.go:1:"},
		{"//golean:verify law :\npackage example\n", "expected golean:verify name : proposition", "f.go:1:"},
		{"//golean:verify law : True\n//golean:verify law : True\npackage example\n", "duplicate package law law", "f.go:2:"},
		{"//golean:verify law : True\npackage example\n//golean:verify law : F = true\nfunc F() bool { return true }\n", "duplicate package law law", "f.go:3:"},
	} {
		put(t, "f.go", tc.source)
		err := command("transpile", ".")
		if err == nil || !strings.Contains(err.Error(), tc.diagnostic) || !strings.Contains(err.Error(), tc.position) {
			t.Errorf("got %v, expected %q at %s", err, tc.diagnostic, tc.position)
		}
	}
	missing(t, "example.lean")
}

func TestSubsetDiagnostics(t *testing.T) {
	workspace(t, false)
	for _, tc := range []struct{ body, diagnostic string }{
		{"func F() bool { for { return true } }", "raw loops are unsupported"},
		{"func F() bool { return helper() }; func helper() bool { for range 1 { return true }; return false }", "raw loops are unsupported"},
		{"func F(x int64) int64 { return F(x) }", "recursive call"},
		{"func F(x int64) int64 { y := x; y = 1; return y }", "only immutable"},
		{"func F(x *[]int64) int64 { return 0 }", "unsupported type"},
		{"func F(x int64) int64 { return x * 2 }", "unsupported binary operator"},
		{"func F() bool { return len([1]int{}) == 1 }", "unsupported constant builtin call"},
		{"func F(v Value) bool { return v.Check() }; type Value struct{}; func (*Value) Check() bool { return true }", "concrete value receiver"},
		{"func F() bool { return Outer{}.Check() }; type Outer struct{ Value }; type Value bool; func (v Value) Check() bool { return v == true }", "concrete value receiver"},
		{"func F(v interface{ Check() bool }) bool { return v.Check() }", "unsupported type"},
	} {
		put(t, "f.go", "package example\n//golean:export\n"+tc.body+"\n")
		err := command("transpile", ".")
		if err == nil || !strings.Contains(err.Error(), tc.diagnostic) || !strings.Contains(err.Error(), "f.go:3:") {
			t.Errorf("%s: got %v, expected %q at a source position", tc.body, err, tc.diagnostic)
		}
	}
	missing(t, "example.lean")

	put(t, "f.go", "package example\n//golean:export\nfunc F() bool { return true }\n")
	const handwritten = "-- handwritten model at the new output path\n"
	put(t, "example.lean", handwritten)
	err := command("transpile", ".")
	if err == nil || !strings.Contains(err.Error(), "would overwrite a handwritten file") || get(t, "example.lean") != handwritten {
		t.Fatalf("expected the handwritten file to be preserved, got %v", err)
	}
}

func TestFoldCallbackDiagnostics(t *testing.T) {
	workspace(t, true)
	for _, tc := range []struct{ body, diagnostic string }{
		{"return lean.FoldN(1, n, func(i, state uint) uint { return i + state })", "directly named"},
		{"return lean.FoldN(1, n, saved)", "directly named"},
		{"return lean.FoldN(1, n, generic[uint])", "non-generic"},
		{"return lean.FoldN(1, n, receiver{}.step)", "directly named"},
		{"return lean.FoldN(1, n, recursive)", "recursive call"},
	} {
		put(t, "f.go", `package example
import "github.com/frederik-jatzkowski/go-lean/pkg/lean"
//golean:export
func F(n uint) uint { `+tc.body+` }
func add(i, state uint) uint { return i + state }
var saved = add
func generic[T ~uint](i uint, state T) T { return state }
func recursive(i, state uint) uint { return F(i + state) }
type receiver struct{}
func (receiver) step(i, state uint) uint { return i + state }
`)
		err := command("transpile", ".")
		if err == nil || !strings.Contains(err.Error(), tc.diagnostic) {
			t.Errorf("%s: got %v, expected %q", tc.body, err, tc.diagnostic)
		}
	}
}

func TestAbstractFoldSteps(t *testing.T) {
	workspace(t, true)
	put(t, "model.go", `package model
import "github.com/frederik-jatzkowski/go-lean/pkg/lean"

//golean:assume identity : ∀ i s, step i s = s
func step(i, state uint) uint { return state }

//golean:verify countLaw : True
//golean:abstract step
func Count(n uint) uint { return lean.FoldN(n, uint(1), step) }

//golean:verify listLaw : True
//golean:abstract step
func Items(items lean.List[uint]) uint { return lean.FoldList(items, uint(2), step) }
`)
	if err := command("transpile", "."); err != nil {
		t.Fatal(err)
	}
	model := get(t, "model.lean")
	for _, want := range []string{
		".«fold».count «dependency:example.test/model.step».operation («local:0»).toNat 0 ",
		".«fold».list «dependency:example.test/model.step».operation «local:0» ",
	} {
		if !strings.Contains(model, want) {
			t.Errorf("expected fold using the contract operation %q", want)
		}
	}
}

func TestAbstractEarlyStopFolds(t *testing.T) {
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is unavailable")
	}
	workspace(t, true)
	put(t, "model.go", `package model
import "github.com/frederik-jatzkowski/go-lean/pkg/lean"

//golean:assume stopLaw : forall i s, step i s = (s, true)
func step(_, state uint) lean.FoldControl[uint] {
	return lean.FoldControl[uint]{State: state, Stop: true}
}

//golean:verify countLaw : Count dependency0 = (0, true)
//golean:abstract step
func Count() lean.FoldControl[uint] { return lean.FoldNUntil(1, uint(0), step) }

//golean:verify listLaw : Items dependency0 = (0, true)
//golean:abstract step
func Items() lean.FoldControl[uint] { return lean.FoldListUntil(lean.Cons(uint(1), lean.Nil[uint]()), uint(0), step) }
`)
	put(t, "model_proofs.lean", `import model

namespace GoLean.«example.test/model».Proofs

theorem countLaw : Laws.countLaw := by
  intro dep
  have h := dep.stopLaw 0 0
  simp [Count, «fold».countUntil, h]

theorem listLaw : Laws.listLaw := by
  intro dep
  have h := dep.stopLaw 1 0
  simp [Items, «fold».listUntil, h]

end GoLean.«example.test/model».Proofs
`)
	if err := command("verify", "."); err != nil {
		t.Fatal(err)
	}
	if err := command("verify", "--gosetta", "."); err != nil {
		t.Fatal(err)
	}
}

func TestAbstractModeledSignature(t *testing.T) {
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is unavailable")
	}
	workspace(t, true)
	put(t, "ast/ast.go", `//golean:generate:enum Program { Empty default, Literal }
package ast

type Empty struct{}
type Literal struct{ Value int64 }
type CompileError struct{ Code int64 }
`)
	if err := command("generate", "./ast"); err != nil {
		t.Fatal(err)
	}
	put(t, "parser/parser.go", `package parser
import (
	"example.test/model/ast"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

//golean:assume parseLaw : forall input flags,
//golean:assume+   match Parse input flags with
//golean:assume+   | .ok (.Literal literal) => literal.«field:Value» = 7
//golean:assume+   | .ok (.Empty _) => False
//golean:assume+   | .error failure => failure.«field:Code» = 1
func Parse(input lean.ByteArray, flags lean.List[lean.Option[bool]]) lean.Result[ast.Program, ast.CompileError] {
	return parse(int(input.Size()))
}
func parse(n int) lean.Result[ast.Program, ast.CompileError] {
	if n == 0 { return lean.Err[ast.Program](ast.CompileError{Code: 1}) }
	return next(n - 1)
}
func next(n int) lean.Result[ast.Program, ast.CompileError] {
	if n == 0 { return lean.Ok[ast.Program, ast.CompileError](ast.NewProgramLiteral(ast.Literal{Value: 7})) }
	return parse(n - 1)
}
`)
	put(t, "client/client.go", `package client
import (
	"example.test/model/ast"
	"example.test/model/parser"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

//golean:abstract parser.Parse
//golean:verify checkedParse : forall input flags,
//golean:verify+   match Check dependency0 input flags with
//golean:verify+   | .ok (.Literal literal) => literal.«field:Value» = 7
//golean:verify+   | .ok (.Empty _) => False
//golean:verify+   | .error failure => failure.«field:Code» = 1
func Check(input lean.ByteArray, flags lean.List[lean.Option[bool]]) lean.Result[ast.Program, ast.CompileError] {
	return parser.Parse(input, flags)
}
`)
	put(t, "client/client_proofs.lean", `import «client».«client»

namespace GoLean.«example.test/model/client».Proofs

theorem checkedParse : Laws.checkedParse := by
  intro dep input flags
  exact dep.parseLaw input flags

end GoLean.«example.test/model/client».Proofs
`)
	if err := command("verify", "./client"); err != nil {
		t.Fatal(err)
	}
	model := get(t, "client/client.lean")
	if !strings.Contains(model, "import «ast».«ast»") || strings.Contains(model, "import «parser»") {
		t.Fatalf("unexpected imports in model:\n%s", model)
	}
	missing(t, "parser/parser.lean")
	if !strings.Contains(get(t, "client/client_verify.lean"), "preserve the modeled representation") {
		t.Fatal("expected runtime contract assumption in verification module")
	}
	if err := command("verify", "--gosetta", "./client"); err != nil {
		t.Fatal(err)
	}
	missing(t, "parser/parser.lean")
}

func TestAbstractUnsupportedSignature(t *testing.T) {
	workspace(t, false)
	for _, tc := range []struct {
		name, signature, diagnostic string
	}{
		{"slice parameter", "(x []int) int", "unsupported type []int"},
		{"map result", "() map[int]int", "unsupported type map[int]int"},
		{"pointer parameter", "(x *int) int", "unsupported type *int"},
		{"interface parameter", "(x any) int", "unsupported type any"},
		{"function result", "() func() int", "unsupported type func() int"},
		{"variadic", "(x ...int) int", "must be a non-generic, non-variadic function with one result"},
		{"generic", "[T any](x T) int", "must be a non-generic, non-variadic function with one result"},
		{"multiple results", "() (int, int)", "must be a non-generic, non-variadic function with one result"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			put(t, "worker/worker.go", `package worker
const Marker = true

//golean:assume law : True
func Work`+tc.signature+` { panic("opaque") }
`)
			put(t, "model.go", `package model
import "example.test/model/worker"
//golean:abstract worker.Work
//golean:verify law : True
func Run() bool { return worker.Marker }
`)
			err := command("transpile", ".")
			if err == nil || !strings.Contains(err.Error(), tc.diagnostic) {
				t.Fatalf("expected %q, got %v", tc.diagnostic, err)
			}
		})
	}
}

func TestDirectValueMethods(t *testing.T) {
	workspace(t, false)
	put(t, "example.go", `package example
type First struct { Value int64 }
type Second int64

//golean:export
func (v First) Add(n int64) int64 { return v.Value + n }
func (v Second) Add(n int64) int64 {
	if v == 0 { return n }
	return n - 1
}

//golean:export
func Run(first First, second Second, n int64) int64 {
	return first.Add(Second.Add(second, n))
}
`)
	if err := command("transpile", "."); err != nil {
		t.Fatal(err)
	}
	model := get(t, "example.lean")
	for _, want := range []string{
		"def «First$Add» («local:0» : ",
		".«First$Add» «local:0» (",
		"def «Second$Add» («local:0» : _root_.Int64)",
		".«Second$Add» «local:1» «local:2»",
	} {
		if !strings.Contains(model, want) {
			t.Errorf("expected %q in the generated model:\n%s", want, model)
		}
	}
}

func TestBodyContinuationDiagnosticOrder(t *testing.T) {
	workspace(t, false)
	put(t, "model.go", `package model
//golean:export
func Run(n int, branch bool) int {
 if branch {
 } else {
  return n * n
 }
 return n / n
}
`)
	err := command("transpile", ".")
	if err == nil || !strings.Contains(err.Error(), "unsupported binary operator /") {
		t.Fatalf("expected the continuation error before the else-branch error, got %v", err)
	}
}

func TestLoadedObjectIdentity(t *testing.T) {
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is unavailable")
	}
	workspace(t, false)
	put(t, "first/step.go", `package first
//golean:export
func Step(x int64) int64 { return x + 1 }
`)
	put(t, "second/step.go", `package second
//golean:export
func Step(x int64) int64 { return x + 2 }
`)
	put(t, "client/client.go", `package client
import (
 a "example.test/model/first"
 b "example.test/model/second"
)
//golean:verify identity : Run true 4 = 7 ∧ Run false 4 = 5
func Run(shadow bool, x int64) int64 {
 if shadow {
  x := b.Step(x)
  return a.Step(x)
 }
 return a.Step(x)
}
`)
	put(t, "client/client_proofs.lean", `import «client».«client»

namespace GoLean.«example.test/model/client».Proofs

theorem «identity» : Laws.«identity» := ⟨rfl, rfl⟩

end GoLean.«example.test/model/client».Proofs
`)
	if err := command("verify", "./client"); err != nil {
		t.Fatal(err)
	}
}

func TestIdentityScalarConversion(t *testing.T) {
	workspace(t, true)
	put(t, "index.go", `package index
import "github.com/frederik-jatzkowski/go-lean/pkg/lean"
type ObjectID uint
type OtherID ObjectID
type Byte byte
//golean:verify identity : Index 3 = 3
func Index(id ObjectID) uint { return uint(OtherID(id)) }
func Get(items lean.Array[byte], id ObjectID) lean.Option[byte] { return items.Get(uint(id)) }
func ByteValue(value Byte) uint8 { return uint8(value) }
`)
	if err := command("transpile", "."); err != nil {
		t.Fatal(err)
	}
	model := get(t, "index.lean")
	if !strings.Contains(model, "def «Index» («local:0» : _root_.UInt") ||
		!strings.Contains(model, " :=\n  «local:0»\n") {
		t.Fatalf("expected the conversion to emit the operand directly:\n%s", model)
	}
	if _, err := exec.LookPath("lake"); err == nil {
		put(t, "index_proofs.lean", `import «index»

namespace GoLean.«example.test/model».Proofs

theorem «identity» : Laws.«identity» := rfl

end GoLean.«example.test/model».Proofs
`)
		if err := command("verify", "."); err != nil {
			t.Fatal(err)
		}
	}
	for _, decl := range []string{
		"func Bad(x uint64) uint32 { return uint32(x) }",
		"func Bad(x int) uint { return uint(x) }",
		"func Bad(x uint64) uint { return uint(x) }",
		"type Record struct { Value uint }; type Other Record; func Bad(x Record) Other { return Other(x) }",
	} {
		put(t, "bad.go", "package index\n"+decl+"\n")
		err := command("transpile", ".")
		if err == nil || !strings.Contains(err.Error(), "expected a direct call to a supported function") {
			t.Errorf("%s: expected the unsupported-conversion diagnostic, got %v", decl, err)
		}
	}
}

func TestTargetWordSize(t *testing.T) {
	workspace(t, true)
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "386")
	put(t, "word.go", `package word
import "github.com/frederik-jatzkowski/go-lean/pkg/lean"
const Default = 1<<31 - 1
const Minimum = -1<<31
const Wide uint64 = 1<<64 - 1
func next(index, x uint) uint { return x + index }
//golean:export
func Sum(n uint) uint { return lean.FoldN(n, uint(0), next) }
`)
	if err := command("transpile", "."); err != nil {
		t.Fatal(err)
	}
	model := get(t, "word.lean")
	if !strings.Contains(model, "step : _root_.UInt32") ||
		!strings.Contains(model, "def «Default» : _root_.Int32") ||
		!strings.Contains(model, "def «Minimum» : _root_.Int32") ||
		!strings.Contains(model, "def «Wide» : _root_.UInt64") {
		t.Fatalf("Go 386 word size did not reach the model:\n%s", model)
	}
	put(t, "overflow.go", "package word\nconst Overflow = 1<<31\n")
	err := command("transpile", ".")
	if err == nil || !strings.Contains(err.Error(), "overflow.go:2:") || !strings.Contains(err.Error(), "not representable as int") {
		t.Fatalf("expected a target-width error, got %v", err)
	}
	put(t, "overflow.go", "package word\nconst Underflow = -1<<31 - 1\n")
	err = command("transpile", ".")
	if err == nil || !strings.Contains(err.Error(), "constant Underflow is not representable as int") {
		t.Fatalf("expected a target-width underflow error, got %v", err)
	}
	if get(t, "word.lean") != model {
		t.Fatal("an unrepresentable constant changed generated output")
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
	file := "model_proofs.lean"
	scaffold := get(t, file)
	// Exercise the axiom audit even with warning-as-error disabled.
	put(t, "lakefile.toml", strings.Replace(get(t, "lakefile.toml"), "-DwarningAsError=true", "-DwarningAsError=false", 1))
	cmd := exec.Command("lake", "build", "+model_verify")
	output, err := cmd.CombinedOutput()
	var failure *exec.ExitError
	if !errors.As(err, &failure) || !strings.Contains(string(output), "unapproved axiom sorryAx") {
		t.Fatalf("expected scaffold to fail axiom audit, got %v\n%s", err, output)
	}
	for _, law := range []string{"arrays", "bits", "bytes", "branches", "folds", "lists", "options", "ordered", "overflow", "packageDefinitions", "signedMinimum"} {
		proof := "theorem «" + law + "» : Laws.«" + law + "» := by\n"
		scaffold = strings.Replace(scaffold, proof+"  sorry", proof+"  unfold Laws.«"+law+"»\n  decide", 1)
	}
	put(t, file, scaffold)
	output, err = exec.Command("lake", "build", "+model_verify").CombinedOutput()
	if err != nil {
		t.Fatalf("proof verification failed: %v\n%s", err, output)
	}
}

const curatedGo = `//golean:verify packageDefinitions : let value : Scalar := Seven
//golean:verify+   let result : Alias := unreferenced value
//golean:verify+   result.«field:Value» = 7
package model

import curated "github.com/frederik-jatzkowski/go-lean/pkg/lean"

type key int16
type Scalar uint8
type Record struct { Value Scalar }
type Alias = Record
const Seven Scalar = 7
func unreferenced(value Scalar) Record { return Record{Value: value} }

//golean:export
func Bool() bool { return true }

//golean:verify branches : Branches true = 7 ∧ Branches false = 7
func Branches(choose bool) int8 {
	x := int8(7)
	if choose {
		var x = x - 1
		if x == 0 { return x }
	} else {
		var x = x + 1
		if x == 0 { return x }
	}
	return x
}

//golean:verify arrays : Arrays = true
func Arrays() bool {
	empty := curated.Array[int8]{}
	a := empty.Push(5).Push(7)
	b := a.Set(0, 9).Set(8, 11).Pop()
	return empty.Pop().Size() == 0 && b.Size() == 1 &&
		b.Get(0).UnwrapOr(0) == 9 && !b.Get(1).IsSome() && a.Get(0).UnwrapOr(0) == 5
}

//golean:verify bytes : Bytes = true
func Bytes() bool {
	a := curated.ByteArray{}.Push(5).Push(7).Push(9)
	b := a.Set(1, 8).Set(9, 12).Extract(1, 10)
	return b.Size() == 2 && b.Get(0).UnwrapOr(0) == 8 && b.Get(1).UnwrapOr(0) == 9 &&
		!b.Get(2).IsSome() && b.Extract(1, 0).Size() == 0 && b.Extract(5, 9).Size() == 0
}

//golean:verify ordered : Ordered = true
func Ordered() bool {
	m := curated.OrderedMap[string, int8]{}.Insert("\xff", 7).Insert("\x00", 1)
	r := m.Insert("\xff", 8).Erase("\x00")
	s := curated.OrderedSet[key]{}.Insert(-2).Insert(1).Insert(-2).Erase(1)
	return before("\x00", "\xff") && !before("\xff", "\x00") && m.Find("\xff").UnwrapOr(0) == 7 &&
		r.Find("\xff").UnwrapOr(0) == 8 && !r.Contains("\x00") &&
		s.Contains(-2) && !s.Contains(1)
}

func before(a, b string) bool { return a < b }

//golean:verify options : Options = true
func Options() bool {
	a := curated.None[int8]()
	b := curated.Option[int8]{}
	c := curated.Some(int8(0))
	return !a.IsSome() && !b.IsSome() && c.IsSome() &&
		a.UnwrapOr(9) == 9 && c.UnwrapOr(9) == 0
}

//golean:verify lists : Lists = true
func Lists() bool {
	a := curated.Nil[int8]()
	b := curated.List[int8]{}
	return a.IsEmpty() && b.IsEmpty() && !curated.Cons(int8(0), a).IsEmpty()
}

//golean:verify bits : Bits = true
func Bits() bool {
	empty := curated.BitVec{}
	zero := curated.NewBitVec(0, 7).UnwrapOr(empty)
	a := curated.NewBitVec(64, 1).UnwrapOr(empty)
	b := a.Set(63, true).Set(0, false).Set(64, true)
	return zero.Width() == 0 && zero.ToUint64() == 0 && !zero.Get(0).IsSome() &&
		a.Width() == 64 && a.Get(0).UnwrapOr(false) && b.Get(63).UnwrapOr(false) &&
		!b.Get(0).UnwrapOr(true) && !b.Get(64).IsSome() &&
		b.ToUint64() == 9223372036854775808 && !curated.NewBitVec(65, 0).IsSome()
}

//golean:verify overflow : Overflow 127 = -128
func Overflow(x int8) int8 { return x + 1 }

//golean:verify signedMinimum : SignedMinimum = true
func SignedMinimum() bool { return Overflow(127) == -128 }

func grow(index uint, state uint) uint { return state + state + index }
func nested(index uint, state uint) uint { return curated.FoldN(index, state, grow) }
func stopAtOne(index uint, state uint) curated.FoldControl[uint] {
	return curated.FoldControl[uint]{Stop: index == 1, State: grow(index, state)}
}
func record(value int8, state int8) int8 { return state + state + value }
func stopAtTwo(value int8, state int8) curated.FoldControl[int8] {
	return curated.FoldControl[int8]{State: record(value, state), Stop: value == 2}
}

//golean:verify folds : Folds = true
func Folds() bool {
	one := curated.FoldN(1, uint(2), grow)
	count := curated.FoldN(3, one, nested)
	empty := curated.FoldNUntil(0, uint(1), stopAtOne)
	done := curated.FoldNUntil(8, uint(1), stopAtOne)
	last := curated.FoldNUntil(2, uint(1), stopAtOne)
	exhausted := curated.FoldNUntil(1, uint(1), stopAtOne)
	items := curated.Cons(int8(2), curated.Cons(int8(3), curated.Nil[int8]()))
	first := curated.FoldListUntil(items, int8(1), stopAtTwo)
	return count == 33 && empty.State == 1 && !empty.Stop &&
		done.Stop && done.State == 5 && last.Stop && last.State == 5 &&
		!exhausted.Stop && exhausted.State == 2 &&
		first.Stop && first.State == 4 && curated.FoldList(items, int8(1), record) == 11
}
`

func TestBoxedRecursion(t *testing.T) {
	for _, gosetta := range []bool{false, true} {
		name := "legacy"
		if gosetta {
			name = "gosetta"
		}
		t.Run(name, func(t *testing.T) { testBoxedRecursion(t, gosetta) })
	}
}

func testBoxedRecursion(t *testing.T, gosetta bool) {
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is unavailable")
	}
	workspace(t, true)
	put(t, "model.go", `package model
import "github.com/frederik-jatzkowski/go-lean/pkg/lean"

type Tree struct {
	Value byte
	Left, Right lean.Box[Tree]
}

//golean:termination:by sizeOf tree
func Sum(tree Tree) byte {
	if tree.Left.IsSome() {
		left := Sum(tree.Left.Get())
		if tree.Right.IsSome() {
			return tree.Value + left + Sum(tree.Right.Get())
		}
		return tree.Value + left
	}
	return tree.Value
}

//golean:termination:by n.toNat
func Countdown(n byte) byte {
	if n > 0 {
		return Countdown(n - 1) + 1
	}
	return 0
}

//golean:verify result : Demo = 10
func Demo() byte {
	empty := lean.Box[Tree]{}
	zero := empty.Get()
	boxedZero := lean.NewBox(zero)
	leaf := Tree{Value: 2, Left: empty, Right: empty}
	tree := Tree{Value: 3, Left: lean.NewBox(leaf), Right: lean.NewBox(leaf)}
	if !empty.IsSome() && boxedZero.IsSome() && !zero.Left.IsSome() && !zero.Right.IsSome() {
		return Sum(tree) + Countdown(3)
	}
	return 0
}
`)
	args := []string{"."}
	if gosetta {
		args = []string{"--gosetta", "."}
	}
	if err := command(append([]string{"transpile"}, args...)...); err != nil {
		t.Fatal(err)
	}
	proofs := "model_proofs.lean"
	put(t, proofs, strings.Replace(get(t, proofs), "sorry", "simp [Laws.«result», Demo, Sum.eq_def, Countdown.eq_def, Tree.«field:Left», Tree.«field:Right», Tree.«field:Value»]", 1))
	if err := command(append([]string{"verify"}, args...)...); err != nil {
		t.Fatal(err)
	}
}

func TestRejectInvalidBoxedRecursion(t *testing.T) {
	for _, tc := range []struct {
		name, declaration, want string
	}{
		{"slice", "func F(x lean.Box[[]byte]) byte { return 0 }", "unsupported type []byte"},
		{"map", "func F(x lean.Box[map[byte]byte]) byte { return 0 }", "unsupported type map"},
		{"pointer", "func F(x lean.Box[*byte]) byte { return 0 }", "unsupported type *byte"},
		{"unannotated", "func F(x lean.Box[byte]) byte { return F(x) }", "recursive call"},
		{"mutual", "//golean:termination:by x.toNat\nfunc F(x byte) byte { return other(x) }\nfunc other(x byte) byte { return F(x) }", "recursive call"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			workspace(t, true)
			imports := ""
			if strings.Contains(tc.declaration, "lean.Box") {
				imports = "import \"github.com/frederik-jatzkowski/go-lean/pkg/lean\"\n"
			}
			put(t, "model.go", "package model\n"+imports+"//golean:export\n"+tc.declaration+"\n")
			if err := command("transpile", "."); err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("expected %q, got %v", tc.want, err)
			}
			if err := command("transpile", "--gosetta", "."); err == nil {
				t.Fatal("Gosetta accepted unsupported boxed recursion")
			}
		})
	}
}

func TestRejectNondecreasingCall(t *testing.T) {
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is unavailable")
	}
	workspace(t, false)
	put(t, "model.go", `package model

//golean:export
//golean:termination:by n.toNat
func Bad(n byte) byte { return Bad(n + 1) }
`)
	if err := command("transpile", "."); err != nil {
		t.Fatal(err)
	}
	out, err := exec.Command("lake", "build", "+model").CombinedOutput()
	if err == nil || !strings.Contains(string(out), "could not prove that the recursive call decreases") {
		t.Fatalf("expected Lean to reject the decrease, got %v\n%s", err, out)
	}
}

func TestCollectSubsetDiagnostics(t *testing.T) {
	workspace(t, false)
	put(t, "sample/model.go", `package sample
//golean:export
func Loop(n uint) uint {
    for n > 0 {
        n = n - 1
    }
    return n
}
`)
	put(t, "sample/other.go", `package sample
func Named[T any]() (result uint) { return 1 }
func Recursive() bool { return Recursive() }
`)
	originalLake := get(t, "lakefile.toml")
	err := command("transpile", "./sample")
	if err == nil {
		t.Fatal("expected subset violations")
	}
	model, pathErr := filepath.Abs("sample/model.go")
	if pathErr != nil {
		t.Fatal(pathErr)
	}
	other, pathErr := filepath.Abs("sample/other.go")
	if pathErr != nil {
		t.Fatal(pathErr)
	}
	messages := strings.Split(err.Error(), "\n")
	if len(messages) != 5 ||
		!strings.HasPrefix(messages[0], model+":4:5: raw loops are unsupported") ||
		!strings.HasPrefix(messages[1], model+":5:9: only immutable short declarations") ||
		messages[2] != other+":2:1: expected a concrete, non-variadic function with one result" ||
		messages[3] != other+":2:1: named results are unsupported" ||
		!strings.Contains(messages[4], "recursive call") {
		t.Fatalf("unexpected diagnostics:\n%s", err)
	}
	missing(t, "sample/sample.lean")
	if get(t, "lakefile.toml") != originalLake {
		t.Fatal("failed validation modified Lake roots")
	}
}

func TestRelatedCalleeLocation(t *testing.T) {
	workspace(t, false)
	put(t, "provider/provider.go", `package provider
//golean:export
func Public() bool { return true }

func Hidden() bool { return true }
`)
	put(t, "consumer/consumer.go", `package consumer
import "example.test/model/provider"
//golean:export
func Call() bool { return provider.Hidden() }
`)
	err := command("transpile", "./consumer")
	provider, pathErr := filepath.Abs("provider/provider.go")
	if pathErr != nil {
		t.Fatal(pathErr)
	}
	consumer, pathErr := filepath.Abs("consumer/consumer.go")
	if pathErr != nil {
		t.Fatal(pathErr)
	}
	if err == nil {
		t.Fatal("expected an export diagnostic")
	}
	lines := strings.Split(err.Error(), "\n")
	if len(lines) != 2 || !strings.HasPrefix(lines[0], consumer+":4:27: cross-package call") ||
		lines[1] != provider+":5:6: note: the callee is declared here" {
		t.Fatalf("unexpected diagnostics:\n%s", err)
	}
}
