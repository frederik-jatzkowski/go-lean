//go:build gosetta

package supportcheck

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/supportcheck/model"
	"github.com/frederik-jatzkowski/gosetta/pkg/gosetta"
)

func Spec() *gosetta.ValidationSpec {
	f := gosetta.Passes().ValidationFactory(loadedgo.Spec())
	return f.CollectingPass(
		f.Check(supportcheckmodel.CheckSignature), f.Check(supportcheckmodel.CheckReceiver), f.Check(supportcheckmodel.CheckResult),
		f.Check(supportcheckmodel.CheckLoop), f.Check(supportcheckmodel.CheckAssignment), f.Check(supportcheckmodel.CheckIf), f.Check(supportcheckmodel.CheckUnsupportedStatement),
		f.Check(supportcheckmodel.CheckUnsupportedSyntax),
	)
}
