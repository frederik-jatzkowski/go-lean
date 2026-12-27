package frontend_test

import (
	"context"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend"
	sf "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/sourcefacts"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	lg "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	tg "github.com/frederik-jatzkowski/go-lean/internal/core/middle/filteredgo"
	"github.com/frederik-jatzkowski/go-lean/internal/enums"
	"github.com/frederik-jatzkowski/go-lean/internal/load"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

func loadFixture(t *testing.T, source string, generated bool) lg.Program {
	t.Helper()
	root, err := filepath.Abs("../../..")
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	module := "module example.test/model\n\ngo 1.27.1\n\nrequire github.com/frederik-jatzkowski/go-lean v0.0.0\nreplace github.com/frederik-jatzkowski/go-lean => " + filepath.ToSlash(root) + "\n"
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte(module), 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "source.go"), []byte(source), 0600); err != nil {
		t.Fatal(err)
	}
	if generated {
		if err := enums.Process(context.Background(), dir, ".", true); err != nil {
			t.Fatal(err)
		}
	}
	input, err := load.Read(context.Background(), dir, ".")
	if err != nil {
		t.Fatal(err)
	}
	return input
}

func Run(input lg.Program) lean.Result[tg.Program, build.Diagnostics] {
	result := frontend.Run(build.Settings{}, input)
	if failures := result.Error(); failures.IsSome() {
		return lean.Err[tg.Program](failures.UnwrapOr(build.Diagnostics{}))
	}
	return lean.Ok[tg.Program, build.Diagnostics](result.Value().UnwrapOr(frontend.Results{}).Value4)
}

func TestRunPreservesStructuredBody(t *testing.T) {
	input := loadFixture(t, `package model
//golean:export
func Choose(first, second int) int {
    x, y := first + 1, second - 2
    if x < y {
        return y
    }
    return x
}
`, false)
	result := Run(input)
	if !result.IsOk() {
		t.Fatalf("lowering failed: %+v", sf.Items(result.Error().UnwrapOr(build.Diagnostics{})))
	}
	pkg := sf.Items(result.Value().UnwrapOr(tg.Program{}).Packages)[0]
	f := sf.Items(pkg.Declarations)[0].Case().(tg.Function)
	body := sf.Items(f.Body)
	if len(body) != 3 {
		t.Fatalf("body has %d statements", len(body))
	}
	init := sf.Items(body[0].Case().(tg.Bind).Initializers)
	if len(init) != 2 {
		t.Fatalf("got %d simultaneous initializers", len(init))
	}
	if _, ok := init[0].Value.Case().(tg.Add); !ok {
		t.Fatalf("unexpected initializer %T", init[0].Value.Case())
	}
	branch := body[1].Case().(tg.If)
	if !branch.Else.IsEmpty() || len(sf.Items(branch.Then)) != 1 {
		t.Fatal("branch structure was lost")
	}
	if _, ok := body[2].Case().(tg.Return); !ok {
		t.Fatalf("unexpected last statement %T", body[2].Case())
	}
}

func TestRunRejectsUnsupportedPrograms(t *testing.T) {
	cases := map[string]string{
		"loop":         "for n > 0 { return n }; return 0",
		"reassignment": "x := n; x = 1; return x",
		"recursion":    "return Compute(n)",
	}
	for name, body := range cases {
		t.Run(name, func(t *testing.T) {
			input := loadFixture(t, "package model\n//golean:export\nfunc Compute(n int) int {"+body+"}\n", false)
			result := Run(input)
			if result.IsOk() || result.Error().UnwrapOr(build.Diagnostics{}).IsEmpty() {
				t.Fatal("expected diagnostics and no output tree")
			}
		})
	}
}

func TestRunLowersRecursiveEnumMatchAndMethod(t *testing.T) {
	input := loadFixture(t, `//golean:generate:enum Tree { Leaf default, Branch }
package model
import "github.com/frederik-jatzkowski/go-lean/pkg/lean"
type Leaf int
type LeafAlias = Leaf
type Branch struct { Children lean.List[Tree] }
type Chain struct { Next lean.Box[Chain] }
//golean:export
func (leaf Leaf) Value() int { return int(leaf) }
//golean:export
func Read(t Tree) int {
    switch c := t.Case().(type) {
    case LeafAlias:
        return c.Value()
    case Branch:
        return 0
    }
    return 0
}
`, true)
	result := Run(input)
	if !result.IsOk() {
		t.Fatalf("lowering failed: %+v", sf.Items(result.Error().UnwrapOr(build.Diagnostics{})))
	}
	p := sf.Items(result.Value().UnwrapOr(tg.Program{}).Packages)[0]
	var sawEnum, sawMatch, sawRecord bool
	for _, declaration := range sf.Items(p.Declarations) {
		switch d := declaration.Case().(type) {
		case tg.Enum:
			sawEnum = d.Symbol.Name == "Tree" && d.Default.Name == "Leaf"
		case tg.Record:
			if d.Symbol.Name == "Chain" {
				fields := sf.Items(d.Fields)
				ref := fields[0].Type.Case().(tg.BoxType).Element.Case().(tg.NamedType)
				sawRecord = ref.Symbol.Name == "Chain"
			}
		case tg.Function:
			if d.Symbol.Name != "Read" {
				continue
			}
			match := sf.Items(d.Body)[0].Case().(tg.MatchEnum)
			leaf := sf.Items(match.Arms)[0].Case().(tg.EnumArm)
			call := sf.Items(leaf.Body)[0].Case().(tg.Return).Value.Case().(tg.CallMethod)
			sawMatch = leaf.Variant.Enum.Name == "Tree" && leaf.Variant.Name == "Leaf" && call.Method.Name == "Value"
		}
	}
	if !sawEnum || !sawMatch || !sawRecord {
		t.Fatalf("missing enum, match or recursive record: %v/%v/%v", sawEnum, sawMatch, sawRecord)
	}
}

func TestRunLowersCuratedFolds(t *testing.T) {
	input := loadFixture(t, `package model
import "github.com/frederik-jatzkowski/go-lean/pkg/lean"
func step(_ uint, state int) int { return state + 1 }
func early(_ uint, state int) lean.FoldControl[int] {
    return lean.FoldControl[int]{State: state, Stop: true}
}
func itemStep(item int, state int) int { return item + state }
func itemEarly(item int, state int) lean.FoldControl[int] {
    return lean.FoldControl[int]{State: item + state, Stop: true}
}
//golean:export
func Count(n uint) int { return lean.FoldN(n, 0, step) }
//golean:export
func CountUntil(n uint) lean.FoldControl[int] { return lean.FoldNUntil(n, 0, early) }
//golean:export
func List(items lean.List[int]) int { return lean.FoldList(items, 0, itemStep) }
//golean:export
func ListUntil(items lean.List[int]) lean.FoldControl[int] { return lean.FoldListUntil(items, 0, itemEarly) }
`, false)
	result := Run(input)
	if !result.IsOk() {
		t.Fatalf("lowering failed: %+v", sf.Items(result.Error().UnwrapOr(build.Diagnostics{})))
	}
	p := sf.Items(result.Value().UnwrapOr(tg.Program{}).Packages)[0]
	var count int
	for _, declaration := range sf.Items(p.Declarations) {
		f, ok := declaration.Case().(tg.Function)
		if !ok {
			continue
		}
		stmt := sf.Items(f.Body)[0].Case().(tg.Return)
		if f.Symbol.Name == "early" {
			stop := stmt.Value.Case().(tg.MakeFoldControl).Stop.Case().(tg.BooleanLiteral)
			if !stop.Value {
				t.Fatal("lost boolean constant in the fold step")
			}
		}
		switch fold := stmt.Value.Case().(type) {
		case tg.FoldN:
			if fold.Step.Callee.Name != "step" {
				t.Fatalf("unexpected callback %+v", fold.Step)
			}
			count++
		case tg.FoldNUntil:
			if fold.Step.Callee.Name != "early" {
				t.Fatalf("unexpected callback %+v", fold.Step)
			}
			count++
		case tg.FoldList:
			if fold.Step.Callee.Name != "itemStep" {
				t.Fatalf("unexpected callback %+v", fold.Step)
			}
			count++
		case tg.FoldListUntil:
			if fold.Step.Callee.Name != "itemEarly" {
				t.Fatalf("unexpected callback %+v", fold.Step)
			}
			count++
		}
	}
	if count != 4 {
		t.Fatalf("got %d folds", count)
	}
}

func TestRunLowersCallerLocalContract(t *testing.T) {
	input := loadFixture(t, `package model
//golean:assume identity : ∀ x, Runtime x = x
func Runtime(x int) int { return x }
//golean:abstract Runtime
//golean:verify usesRuntime : True
func Caller(x int) int { return Runtime(x) }
`, false)
	result := Run(input)
	if !result.IsOk() {
		t.Fatalf("lowering failed: %+v", sf.Items(result.Error().UnwrapOr(build.Diagnostics{})))
	}
	p := sf.Items(result.Value().UnwrapOr(tg.Program{}).Packages)[0]
	for _, declaration := range sf.Items(p.Declarations) {
		f, ok := declaration.Case().(tg.Function)
		if !ok || f.Symbol.Name != "Caller" {
			continue
		}
		contract := sf.Items(f.Contracts)[0]
		call := sf.Items(f.Body)[0].Case().(tg.Return).Value.Case().(tg.CallContract)
		if contract.Callee != call.Callee || call.Callee.Name != "Runtime" || sf.Items(contract.Assumptions)[0].Name != "identity" {
			t.Fatalf("incorrect contract or call: %+v, %+v", contract, call)
		}
		return
	}
	t.Fatal("missing caller")
}

func TestRunLowersMachineWidthConstants(t *testing.T) {
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			input := loadFixture(t, `package model
//golean:export
func Word() uint { return 4294967295 }
//golean:export
func Signed() int { return -2147483648 }
//golean:export
func Maximum() uint64 { return 18446744073709551615 }
`, false)
			result := Run(input)
			if !result.IsOk() {
				t.Fatalf("lowering failed: %+v", sf.Items(result.Error().UnwrapOr(build.Diagnostics{})))
			}
			p := sf.Items(result.Value().UnwrapOr(tg.Program{}).Packages)[0]
			for _, declaration := range sf.Items(p.Declarations) {
				f := declaration.Case().(tg.Function)
				expr := sf.Items(f.Body)[0].Case().(tg.Return).Value
				switch f.Symbol.Name {
				case "Word":
					literal := expr.Case().(tg.UnsignedLiteral)
					if literal.Value != 4294967295 {
						t.Fatalf("lost unsigned value: %d", literal.Value)
					}
					switch literal.Type.Case().(type) {
					case tg.Uint32Type:
						if arch != "386" {
							t.Fatalf("unexpected 32-bit type on %s", arch)
						}
					case tg.Uint64Type:
						if arch != "amd64" {
							t.Fatalf("unexpected 64-bit type on %s", arch)
						}
					default:
						t.Fatalf("wrong word type: %T", literal.Type.Case())
					}
				case "Signed":
					if expr.Case().(tg.SignedLiteral).Value != -2147483648 {
						t.Fatal("lost signed value")
					}
				case "Maximum":
					if expr.Case().(tg.UnsignedLiteral).Value != 18446744073709551615 {
						t.Fatal("lost uint64 boundary")
					}
				}
			}
		})
	}
}

func TestRunRejectsNonExhaustiveMatch(t *testing.T) {
	input := loadFixture(t, `//golean:generate:enum Choice { First default, Second }
package model
type First int
type Second int
//golean:export
func Read(c Choice) int {
    switch c.Case().(type) {
    case First:
        return 1
    }
    return 0
}
`, true)
	result := Run(input)
	if result.IsOk() {
		t.Fatal("non-exhaustive match produced a tree")
	}
	for _, finding := range sf.Items(result.Error().UnwrapOr(build.Diagnostics{})) {
		if strings.Contains(finding.Message, "non-exhaustive enum switch, missing Second") {
			return
		}
	}
	t.Fatal("missing exhaustiveness diagnostic")
}
func TestDiagnosticsHaveFrontendOwners(t *testing.T) {
	for _, test := range []struct{ name, function, stage, code string }{
		{"loop", "func F() bool { for { return true } }", "syntaxcheck", "raw_loop"},
		{"unused declaration", "func F() bool { return true }; func unused() int { return 7 * 2 }", "declarationcheck", "binary_operator"},
		{"recursive call", "func F() bool { return F() }", "dependencycheck", "missing_termination"},
	} {
		t.Run(test.name, func(t *testing.T) {
			input := loadFixture(t, "package model\n//golean:export\n"+test.function, false)
			result := Run(input)
			if result.IsOk() {
				t.Fatal("invalid source produced filtered Go")
			}
			for _, issue := range sf.Items(result.Error().UnwrapOr(build.Diagnostics{})) {
				if issue.Stage == test.stage && issue.Code == test.code && issue.Span.IsSome() {
					return
				}
			}
			t.Fatalf("expected source-located %s from %s, got %+v", test.code, test.stage, sf.Items(result.Error().UnwrapOr(build.Diagnostics{})))
		})
	}
}
