package main

import (
	"cmp"
	"errors"
	"fmt"
	"regexp"
	"slices"
	"strconv"

	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
	"strings"
)

func reportSubset(findings build.Diagnostics, semantic ...error) error {
	var messages []string
	messages = lean.FoldList(findings, messages, func(issue build.Diagnostic, messages []string) []string {
		message := issue.Message
		switch issue.Code {
		case "unsupported_statement":
			message = "unsupported statement " + message
		case "unsupported_syntax":
			message = "unsupported Go syntax node " + message
		}
		if issue.Span.IsSome() {
			span := issue.Span.UnwrapOr(build.SourceSpan{})
			if span.Path != "" && span.Line != 0 && span.Column != 0 {
				return append(messages, fmt.Sprintf("%s:%d:%d: %s", span.Path, span.Line, span.Column, message))
			}
		}
		return append(messages, message)
	})
	for _, issue := range semantic {
		if issue != nil {
			messages = append(messages, issue.Error())
		}
	}
	if len(messages) == 0 {
		return nil
	}
	ordered := make([]diagnosticLine, len(messages))
	for index, message := range messages {
		ordered[index] = parseDiagnosticLine(message)
	}
	slices.SortFunc(ordered, compareDiagnosticLines)
	for index, issue := range ordered {
		messages[index] = issue.message
	}
	return errors.New(strings.Join(slices.Compact(messages), "\n"))
}

var sourceLocationPattern = regexp.MustCompile(`^(.+?):([0-9]+):([0-9]+): `)

type diagnosticLine struct {
	path         string
	line, column int
	message      string
}

func parseDiagnosticLine(message string) diagnosticLine {
	parts := sourceLocationPattern.FindStringSubmatch(message)
	if parts == nil {
		return diagnosticLine{message: message}
	}
	line, _ := strconv.Atoi(parts[2])
	column, _ := strconv.Atoi(parts[3])
	return diagnosticLine{path: parts[1], line: line, column: column, message: message}
}

func compareDiagnosticLines(left, right diagnosticLine) int {
	return cmp.Or(cmp.Compare(left.path, right.path), cmp.Compare(left.line, right.line),
		cmp.Compare(left.column, right.column), cmp.Compare(left.message, right.message))
}
