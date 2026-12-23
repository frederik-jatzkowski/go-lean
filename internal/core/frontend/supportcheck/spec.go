//go:build ignore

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
		f.Check(supportcheckmodel.CheckLoop), f.Check(supportcheckmodel.CheckAssignment), f.Check(supportcheckmodel.CheckIf), f.Check(supportcheckmodel.CheckRange),
		f.Check(supportcheckmodel.CheckBadDecl),
		f.Check(supportcheckmodel.CheckBadExpr),
		f.Check(supportcheckmodel.CheckBadStmt),
		f.Check(supportcheckmodel.CheckBranchStmt),
		f.Check(supportcheckmodel.CheckDeferStmt),
		f.Check(supportcheckmodel.CheckEmptyStmt),
		f.Check(supportcheckmodel.CheckGoStmt),
		f.Check(supportcheckmodel.CheckIncDecStmt),
		f.Check(supportcheckmodel.CheckLabeledStmt),
		f.Check(supportcheckmodel.CheckSelectStmt),
		f.Check(supportcheckmodel.CheckSendStmt),
		f.Check(supportcheckmodel.CheckSwitchStmt),

		f.Check(supportcheckmodel.CheckUnsupportedSyntax),
	)
}
