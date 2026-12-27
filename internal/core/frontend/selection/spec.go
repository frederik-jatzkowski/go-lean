//go:build gosetta

package selection

import (
	lg "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/selection/model"
	"github.com/frederik-jatzkowski/gosetta/pkg/gosetta"
)

func Spec() *gosetta.LowerSpec {
	f := gosetta.IR().LoweringFactory[selectionmodel.Context](lg.WholeProgramSpec(), lg.Spec())
	root := f.For[lg.Program]()
	return f.Pass(selectionmodel.Initialize, root.Compute(selectionmodel.Select)).Abstract()
}
