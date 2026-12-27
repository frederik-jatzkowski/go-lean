//go:build gosetta

package lowerlean

import (
	lm "github.com/frederik-jatzkowski/go-lean/internal/core/backend/leanmodel"
	model "github.com/frederik-jatzkowski/go-lean/internal/core/backend/lowerlean/model"
	cg "github.com/frederik-jatzkowski/go-lean/internal/core/middle/corego"
	"github.com/frederik-jatzkowski/gosetta/pkg/gosetta"
)

func Spec() *gosetta.LowerSpec {
	f := gosetta.IR().LoweringFactory[model.Context](cg.WholeProgramSpec(), lm.Spec())
	return f.Pass(model.Initialize, f.For[cg.Program]().Compute(model.Lower)).Abstract()
}
