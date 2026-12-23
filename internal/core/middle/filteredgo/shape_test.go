package filteredgo

import (
	"testing"

	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

func treeList[T any](values ...T) lean.List[T] {
	var result lean.List[T]
	for i := len(values) - 1; i >= 0; i-- {
		result = lean.Cons(values[i], result)
	}
	return result
}

func elements[T any](list lean.List[T]) []T {
	return lean.FoldList(list, nil, func(value T, all []T) []T {
		return append(all, value)
	})
}

func TestStructuredBody(t *testing.T) {
	number := MakeInt64Type()
	x := MakeLocalBinder(1, "x")
	y := MakeLocalBinder(2, "y")
	one := MakeSignedLiteral(number, 1)
	two := MakeAdd(number, one, one)
	body := treeList(
		MakeBind(treeList(MakeBindingInitializer(x, number, one), MakeBindingInitializer(y, number, two))),
		MakeIf(MakeLess(MakeLocalRef(number, 1), MakeLocalRef(number, 2)),
			treeList(MakeReturn(MakeLocalRef(number, 2))), lean.Nil[Statement]()),
		MakeReturn(MakeLocalRef(number, 1)),
	)
	declaration := NewDeclarationFunction(Function{Result: number, Body: body}).Case().(Function)
	statements := elements(declaration.Body)
	bindings := elements(statements[0].Case().(Bind).Initializers)
	sum := bindings[1].Value.Case().(Add)
	if sum.Right.Case().(SignedLiteral).Value != 1 {
		t.Fatal("lost the inline operand")
	}
	branch := statements[1].Case().(If)
	if !branch.Else.IsEmpty() || elements(branch.Then)[0].Case().(Return).Value.Case().(LocalRef).Binding != 2 {
		t.Fatal("lost the early return or its binding")
	}
}

func TestRecursiveDeclarationsAndEnumMatch(t *testing.T) {
	node := MakeSymbol("example.test/tree", "Node", "")
	branch := MakeSymbol("example.test/tree", "Branch", "")
	leaf := MakeSymbol("example.test/tree", "Leaf", "")
	chain := MakeSymbol("example.test/tree", "Chain", "")
	leafCase := MakeVariantRef(node, "Leaf")
	branchCase := MakeVariantRef(node, "Branch")
	schema := MakeProgram(treeList(Package{
		Path: "example.test/tree", Name: "tree", WordBits: 64,
		Declarations: treeList(
			MakeRecord(chain, treeList(MakeField("Next", MakeBoxType(MakeNamedType(chain))))),
			MakeScalarDefinition(leaf, MakeInt64Type()),
			MakeEnum(node, treeList(MakeVariant("Leaf", MakeNamedType(leaf)), MakeVariant("Branch", MakeNamedType(branch))), leafCase),
			MakeRecord(branch, treeList(MakeField("Children", MakeListType(MakeNamedType(node))))),
			NewDeclarationFunction(Function{
				Symbol:     MakeSymbol("example.test/tree", "IsBranch", ""),
				Parameters: treeList(MakeParameter(MakeLocalBinder(1, "node"), MakeNamedType(node))),
				Result:     MakeBoolType(),
				Body: treeList(MakeMatchEnum(MakeLocalRef(MakeNamedType(node), 1), treeList(
					MakeEnumArm(leafCase, MakeDiscard(), treeList(MakeReturn(MakeBooleanLiteral(false)))),
					MakeEnumArm(branchCase, MakeDiscard(), treeList(MakeReturn(MakeBooleanLiteral(true)))),
				))),
			}),
		),
	}))
	declarations := elements(elements(schema.Packages)[0].Declarations)
	if got := elements(declarations[0].Case().(Record).Fields)[0].Type.Case().(BoxType).Element.Case().(NamedType).Symbol; got != chain {
		t.Fatalf("recursive field refers to %+v", got)
	}
	enum := declarations[2].Case().(Enum)
	match := elements(declarations[4].Case().(Function).Body)[0].Case().(MatchEnum)
	arms := elements(match.Arms)
	if arms[0].Case().(EnumArm).Variant != enum.Default || arms[1].Case().(EnumArm).Variant != branchCase {
		t.Fatal("lost the enum default or match variant")
	}
}

func TestCallsAndFolds(t *testing.T) {
	number := MakeUint64Type()
	seq := MakeListType(number)
	seed := MakeUnsignedLiteral(number, 0)
	items := MakeListNil(seq)
	method := MakeSymbol("example.test/model", "Value", "Counter")
	external := MakeSymbol("example.test/worker", "Lookup", "")
	countedStep := MakeSymbol("example.test/model", "CountStep", "")
	listStep := MakeSymbol("example.test/model", "ListStep", "")
	countedUntilStep := MakeSymbol("example.test/model", "CountUntilStep", "")
	listUntilStep := MakeSymbol("example.test/model", "ListUntilStep", "")
	receiverType := MakeNamedType(MakeSymbol("example.test/model", "Counter", ""))
	receiver := MakeParameter(MakeLocalBinder(1, "counter"), receiverType)
	declarations := treeList(
		NewDeclarationValueMethod(ValueMethod{
			Symbol: method, Receiver: receiver, Result: number,
			Body: treeList(MakeReturn(seed)),
		}),
		NewDeclarationFunction(Function{
			Result:    number,
			Contracts: treeList(MakeContract(external, treeList(number), number, treeList(MakeProposition("law", "True")))),
			Body:      treeList(MakeReturn(MakeCallContract(number, external, treeList(MakeCallMethod(number, method, MakeZero(receiverType), lean.Nil[Expr]()))))),
		}),
	)
	d := elements(declarations)
	call := elements(d[1].Case().(Function).Body)[0].Case().(Return).Value.Case().(CallContract)
	if call.Callee != external || elements(call.Arguments)[0].Case().(CallMethod).Method != d[0].Case().(ValueMethod).Symbol {
		t.Fatal("lost a resolved call target")
	}
	folds := []Expr{
		MakeFoldN(number, seed, seed, MakeFoldStep(countedStep, false)),
		MakeFoldNUntil(MakeFoldControlType(number), seed, seed, MakeFoldStep(countedUntilStep, false)),
		MakeFoldList(number, items, seed, MakeFoldStep(listStep, false)),
		MakeFoldListUntil(MakeFoldControlType(number), items, seed, MakeFoldStep(listUntilStep, true)),
	}
	steps := []FoldStep{
		MakeFoldStep(countedStep, false), MakeFoldStep(countedUntilStep, false),
		MakeFoldStep(listStep, false), MakeFoldStep(listUntilStep, true),
	}
	for i, fold := range folds {
		actual := fold.Case().(interface{ UseStep() FoldStep }).UseStep()
		if actual != steps[i] {
			t.Errorf("fold %d step = %+v, want %+v", i, actual, steps[i])
		}
	}
}
