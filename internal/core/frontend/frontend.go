// Package frontend coordinates subset validation before Lean lowering.
package frontend

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/filter/model"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/supportcheck"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/supportedgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

type Result struct {
	Program          lean.Option[supportedgo.Program]
	SyntaxFindings   build.Diagnostics
	SemanticFailures lean.Array[filtermodel.CheckFailure]
	Complete         bool
}

func Run(input loadedgo.Program) Result {
	validation := supportcheck.Run(selectedSyntax(input))
	semantic := indexForFilter(input).Analyze()
	result := Result{SyntaxFindings: validation.Error().UnwrapOr(build.Diagnostics{}), SemanticFailures: semantic.Failures, Complete: semantic.Complete}
	if validation.IsOk() && semantic.Complete && semantic.Failures.Size() == 0 {
		result.Program = semantic.Lower()
	}
	return result
}
