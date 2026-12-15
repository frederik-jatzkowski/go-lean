package checked_count

import "github.com/frederik-jatzkowski/go-lean/pkg/lean"

type Count struct {
	Value int64
}

type Problem struct {
	Code uint8
}

//golean:verify accepts : Check 42 = Except.ok (Count.mk 42)
//golean:verify rejects : Check (-1) = Except.error (Problem.mk 1)
func Check(value int64) lean.Result[Count, Problem] {
	if value < 0 {
		return lean.Err[Count, Problem](Problem{Code: 1})
	}
	return lean.Ok[Count, Problem](Count{Value: value})
}

type Observation struct {
	Succeeded bool
	Failed    bool
	Value     int64
	Code      uint8
}

//golean:verify inspectsSuccess : Inspect (Check 42) = Observation.mk true false 42 0
//golean:verify inspectsFailure : Inspect (Check (-1)) = Observation.mk false true 0 1
func Inspect(outcome lean.Result[Count, Problem]) Observation {
	value := outcome.Value().UnwrapOr(Count{Value: 0})
	problem := outcome.Error().UnwrapOr(Problem{Code: 0})
	return Observation{
		Succeeded: outcome.IsOk(),
		Failed:    outcome.IsErr(),
		Value:     value.Value,
		Code:      problem.Code,
	}
}

//golean:verify zeroLiteralSucceeds : ZeroLiteral = Except.ok (Count.mk 0)
func ZeroLiteral() lean.Result[Count, Problem] {
	return lean.Result[Count, Problem]{}
}
