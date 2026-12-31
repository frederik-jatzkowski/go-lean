// Package codegen generates the Go code of go-lean directives for tools that
// already hold a parsed package.
package codegen

import (
	"go/ast"
	"go/token"

	"github.com/frederik-jatzkowski/go-lean/internal/enums"
)

// File is the name of the generated file in each package.
const File = enums.File

// Enums returns the content of [File] for the parsed files of one package, or
// nil if they declare no enums. It ignores an existing [File] among them.
//
// The files need their comments. Enums neither reads nor writes files, so the
// caller also removes an outdated [File] that it [Owns].
func Enums(fset *token.FileSet, files []*ast.File) ([]byte, error) {
	return enums.Generate(fset, files)
}

// Owns reports whether go-lean generated the content of a file.
func Owns(data []byte) bool { return enums.Owns(data) }
