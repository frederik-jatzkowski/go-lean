//go:build gosetta

package translate

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/backend/lowerlean"
	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend"
	"github.com/frederik-jatzkowski/go-lean/internal/core/middle/normalize"
	"github.com/frederik-jatzkowski/gosetta/pkg/gosetta"
)

// Spec translates loaded Go source to Lean modules.
func Spec() *gosetta.PipelineSpec[build.Settings, build.Diagnostic] {
	return gosetta.Pipelines().PipelineFactory(build.Types()).Pipeline(
		frontend.Spec(),
		normalize.Spec(),
		lowerlean.Spec(),
	)
}
