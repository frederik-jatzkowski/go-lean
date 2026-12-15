package checked_count

import (
	"testing"

	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

func TestResultBranches(t *testing.T) {
	var zero lean.Result[Count, Problem]
	tests := []struct {
		name   string
		result lean.Result[Count, Problem]
		want   Observation
	}{
		{"success", Check(42), Observation{Succeeded: true, Value: 42}},
		{"failure", Check(-1), Observation{Failed: true, Code: 1}},
		{"zero", zero, Observation{Succeeded: true}},
		{"zero literal", ZeroLiteral(), Observation{Succeeded: true}},
		{"zero failure payload", lean.Err[Count, Problem](Problem{}), Observation{Failed: true}},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if got := Inspect(test.result); got != test.want {
				t.Errorf("Inspect = %+v, want %+v", got, test.want)
			}
			if test.result.Value().IsSome() != test.want.Succeeded || test.result.Error().IsSome() != test.want.Failed {
				t.Error("payload presence does not match the result branch")
			}
		})
	}
}
