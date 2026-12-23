package filtermodel

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/supportedgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

type checkingPackage struct {
	Source               Package
	Imports, LeanImports lean.Array[string]
	Declarations         lean.Array[supportedgo.CheckedDeclaration]
	Laws                 lean.Array[supportedgo.CheckedLaw]
	Folds                supportedgo.FoldFlavor
}
