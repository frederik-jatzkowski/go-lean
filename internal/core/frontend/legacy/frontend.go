//go:build !gosettagen

// Package frontend coordinates subset validation before Lean lowering.
package legacy

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/filter/model"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/syntaxcheck"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/supportedgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

type Result struct {
	Program          lean.Option[supportedgo.Program]
	SyntaxFindings   build.Diagnostics
	SemanticFailures lean.Array[filtermodel.CheckFailure]
	Complete         bool
}

// Check validates the selected source and computes the checked declaration set.
func Check(input loadedgo.Program) (build.Diagnostics, filtermodel.Analysis) {
	validation := syntaxcheck.Run(selectedSyntax(input))
	return validation.Error().UnwrapOr(build.Diagnostics{}), indexForFilter(input).Analyze()
}

func RunLegacy(input loadedgo.Program) Result {
	findings, semantic := Check(input)
	result := Result{SyntaxFindings: findings, SemanticFailures: semantic.Failures, Complete: semantic.Complete}
	if findings.IsEmpty() && semantic.Complete && semantic.Failures.Size() == 0 {
		result.Program = semantic.Lower()
	}
	return result
}
