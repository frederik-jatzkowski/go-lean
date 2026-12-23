//go:build gosetta

package build

import "github.com/frederik-jatzkowski/gosetta/pkg/gosetta"

func Types() gosetta.CompilerTypes[Settings, Diagnostic, SourceSpan] {
	return gosetta.NewCompilerTypes[Settings](NewDiagnostic)
}
