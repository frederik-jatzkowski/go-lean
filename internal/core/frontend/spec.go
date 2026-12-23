//go:build ignore

package frontend

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/filtering"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/supportcheck"
	"github.com/frederik-jatzkowski/gosetta/pkg/gosetta"
)

// Spec composes validation and lowering for source prepared by the checked adapter.
func Spec() *gosetta.AnalysisPipelineSpec[build.Settings, build.Diagnostic] {
	return gosetta.Pipelines().AnalysisFactory(build.Types()).Analysis(
		supportcheck.Spec(),
		filtering.Spec(),
	)
}
