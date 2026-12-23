package loadedgo

import "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/filter/model"

// Input combines the syntax tree with the semantic tables referenced by its nodes.
type Input struct {
	Syntax Program
	Facts  filtermodel.Program
}
