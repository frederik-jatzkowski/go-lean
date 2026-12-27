//go:build gosetta

package translate

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/backend/lowerlean"
	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	"github.com/frederik-jatzkowski/go-lean/internal/core/middle/normalize"
	"github.com/frederik-jatzkowski/gosetta/pkg/gosetta"
)

func Spec() *gosetta.AnalysisPipelineSpec[build.Settings, build.Diagnostic] {
	return gosetta.Pipelines().AnalysisFactory(build.Types()).Analysis(
		normalize.Spec(),
		lowerlean.Spec(),
	)
}
