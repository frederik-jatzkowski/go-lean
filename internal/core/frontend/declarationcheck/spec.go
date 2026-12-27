//go:build gosetta

package declarationcheck

import (
	model "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/declarationcheck/model"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	"github.com/frederik-jatzkowski/gosetta/pkg/gosetta"
)

func Spec() *gosetta.ValidationSpec {
	f := gosetta.Passes().ValidationFactory(loadedgo.WholeProgramSpec())
	return f.CollectingPass(f.Check(model.Check)).Abstract()
}
