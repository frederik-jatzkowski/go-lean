package filteringmodel

import (
	lg "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	tg "github.com/frederik-jatzkowski/go-lean/internal/core/middle/filteredgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

type contractState struct {
	Context    Context
	Signatures lean.Array[TypePart]
	Next       uint
	Contracts  lean.List[tg.Contract]
}

func addSignature(signature TypePart, all lean.Array[TypePart]) lean.Array[TypePart] {
	return all.Push(signature)
}

func parameterType(parameter tg.Parameter, all lean.List[tg.Type]) lean.List[tg.Type] {
	return lean.Cons(parameter.Type, all)
}

func reverseParameter(parameter tg.Parameter, all lean.List[tg.Parameter]) lean.List[tg.Parameter] {
	return lean.Cons(parameter, all)
}

func addContract(target lg.AbstractCallee, s contractState) contractState {
	signature := s.Signatures.Get(s.Next).UnwrapOr(emptyType())
	parameters := lean.FoldList(lean.FoldList(signature.Parameters, lean.List[tg.Parameter]{}, reverseParameter), lean.List[tg.Type]{}, parameterType)
	contract := tg.MakeContract(symbol(s.Context, target.Object), parameters, signature.Result, laws(object(s.Context, target.Object).Function.Assumptions))
	return contractState{Context: s.Context, Signatures: s.Signatures, Next: s.Next + 1, Contracts: lean.Cons(contract, s.Contracts)}
}

func reverseContract(contract tg.Contract, all lean.List[tg.Contract]) lean.List[tg.Contract] {
	return lean.Cons(contract, all)
}

func functionContracts(c Context, targets lean.List[lg.AbstractCallee], signatures lean.List[TypePart]) lean.List[tg.Contract] {
	initial := contractState{Context: c, Signatures: lean.FoldList(signatures, lean.Array[TypePart]{}, addSignature), Next: 0, Contracts: lean.List[tg.Contract]{}}
	return lean.FoldList(lean.FoldList(targets, initial, addContract).Contracts, lean.List[tg.Contract]{}, reverseContract)
}
