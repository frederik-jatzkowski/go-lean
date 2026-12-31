//go:build gosetta

package frontend

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/declarationcheck"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/dependencycheck"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/filtering"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/selection"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/syntaxcheck"
	"github.com/frederik-jatzkowski/gosetta/pkg/gosetta"
)

// Spec selects, checks, and lowers loaded Go source.
func Spec() *gosetta.PipelineSpec[build.Settings, build.Diagnostic] {
	return gosetta.Pipelines().PipelineFactory(build.Types()).Pipeline(
		selection.Spec(),
		syntaxcheck.Spec(),
		declarationcheck.Spec(),
		dependencycheck.Spec(),
		filtering.Spec(),
	)
}
