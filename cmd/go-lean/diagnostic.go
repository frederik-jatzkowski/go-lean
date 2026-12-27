package main

import (
	"cmp"
	"errors"
	"fmt"
	"slices"
	"strings"

	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

func reportSubset(findings build.Diagnostics) error {
	lines := lean.FoldList(findings, []diagnosticLine(nil), func(issue build.Diagnostic, lines []diagnosticLine) []diagnosticLine {
		message := issue.Message
		switch issue.Code {
		case "unsupported_statement":
			message = "unsupported statement " + message
		case "unsupported_syntax":
			message = "unsupported Go syntax node " + message
		}
		span := issue.Span.UnwrapOr(build.SourceSpan{})
		if span.Path == "" || span.Line == 0 || span.Column == 0 {
			span = build.SourceSpan{}
		}
		return append(lines, diagnosticLine{span: span, message: message})
	})
	if len(lines) == 0 {
		return nil
	}
	slices.SortFunc(lines, compareDiagnosticLines)
	messages := make([]string, len(lines))
	for index, issue := range lines {
		messages[index] = issue.message
		if issue.span.Path != "" {
			messages[index] = fmt.Sprintf("%s:%d:%d: %s", issue.span.Path, issue.span.Line, issue.span.Column, issue.message)
		}
	}
	return errors.New(strings.Join(slices.Compact(messages), "\n"))
}

type diagnosticLine struct {
	span    build.SourceSpan
	message string
}

func compareDiagnosticLines(left, right diagnosticLine) int {
	return cmp.Or(cmp.Compare(left.span.Path, right.span.Path), cmp.Compare(left.span.Line, right.span.Line),
		cmp.Compare(left.span.Column, right.span.Column), cmp.Compare(left.message, right.message))
}
