//go:build gosetta

package syntaxcheck

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/syntaxcheck/model"
	"github.com/frederik-jatzkowski/gosetta/pkg/gosetta"
)

func Spec() *gosetta.ValidationSpec {
	f := gosetta.Passes().ValidationFactory(loadedgo.Spec())
	return f.CollectingPass(
		f.Check(syntaxcheckmodel.CheckSignature), f.Check(syntaxcheckmodel.CheckReceiver), f.Check(syntaxcheckmodel.CheckResult),
		f.Check(syntaxcheckmodel.CheckLoop), f.Check(syntaxcheckmodel.CheckAssignment), f.Check(syntaxcheckmodel.CheckIf), f.Check(syntaxcheckmodel.CheckRange),
		f.Check(syntaxcheckmodel.CheckBadDecl),
		f.Check(syntaxcheckmodel.CheckBadExpr),
		f.Check(syntaxcheckmodel.CheckBadStmt),
		f.Check(syntaxcheckmodel.CheckBranchStmt),
		f.Check(syntaxcheckmodel.CheckDeferStmt),
		f.Check(syntaxcheckmodel.CheckEmptyStmt),
		f.Check(syntaxcheckmodel.CheckGoStmt),
		f.Check(syntaxcheckmodel.CheckIncDecStmt),
		f.Check(syntaxcheckmodel.CheckLabeledStmt),
		f.Check(syntaxcheckmodel.CheckSelectStmt),
		f.Check(syntaxcheckmodel.CheckSendStmt),
		f.Check(syntaxcheckmodel.CheckSwitchStmt),

		f.Check(syntaxcheckmodel.CheckUnsupportedSyntax),
		f.Check(syntaxcheckmodel.CheckFuncLit), f.Check(syntaxcheckmodel.CheckSliceExpr), f.Check(syntaxcheckmodel.CheckCommClause),
	)
}
