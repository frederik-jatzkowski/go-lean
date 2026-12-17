package ir

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/loaded"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

type contractAssumptions struct {
	Source lean.Array[loaded.Proposition]
	Laws   lean.List[Proposition]
}

func prependContractAssumption(index uint, state contractAssumptions) contractAssumptions {
	prop := state.Source.Get(state.Source.Size() - 1 - index).UnwrapOr(loaded.Proposition{Name: "", Lean: ""})
	value := Proposition{Name: prop.Name, Lean: prop.Lean}
	return contractAssumptions{Source: state.Source, Laws: lean.Cons(value, state.Laws)}
}

type contractParams struct {
	Program loaded.Program
	Source  lean.Array[loaded.CheckedType]
	Types   lean.List[Type]
}

func prependContractParam(index uint, state contractParams) contractParams {
	param := state.Source.Get(state.Source.Size() - 1 - index).UnwrapOr(emptyExpressionType())
	return contractParams{Program: state.Program, Source: state.Source, Types: lean.Cons(TypeFromChecked(state.Program, param), state.Types)}
}

// ContractFromChecked constructs an IR contract from a checked signature.
//
//golean:export
func ContractFromChecked(source loaded.Program, caller Symbol, target Symbol, assumptions lean.Array[loaded.Proposition], checked loaded.CheckedContract) Contract {
	laws := lean.FoldN(assumptions.Size(), contractAssumptions{Source: assumptions, Laws: lean.List[Proposition]{}}, prependContractAssumption)
	params := lean.FoldN(checked.Params.Size(), contractParams{Program: source, Source: checked.Params, Types: lean.List[Type]{}}, prependContractParam)
	return Contract{Caller: caller, Callee: target, Params: params.Types, Result: TypeFromChecked(source, checked.Result), Assumptions: laws.Laws}
}
