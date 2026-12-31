package lowerleanmodel

import (
	lm "github.com/frederik-jatzkowski/go-lean/internal/core/backend/leanmodel"
	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	cg "github.com/frederik-jatzkowski/go-lean/internal/core/middle/corego"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

type Context struct{}

//golean:export
func Initialize(_ cg.Program) Context { return Context{} }

//golean:opaque
func Lower(_ Context, program cg.Program) lean.Result[lm.Workspace, build.Diagnostics] {
	workspace, err := lower(program)
	if err != nil {
		diagnostic := build.NewDiagnostic("lowerlean", "lean_lowering", err.Error(), lean.None[build.SourceSpan]())
		return lean.Err[lm.Workspace](lean.Cons(diagnostic, build.Diagnostics{}))
	}
	return lean.Ok[lm.Workspace, build.Diagnostics](workspace)
}
