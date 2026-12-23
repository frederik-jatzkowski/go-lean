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

	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/filter/model"
)

func subsetError(issue filtermodel.Diagnostic) error {
	switch issue.Code {
	case filtermodel.Valid:
		return nil
	case filtermodel.UnsupportedBinaryOperator:
		return diagnostic(issue.Pos, "unsupported binary operator %s", issue.Detail)
	case filtermodel.UnsupportedUnaryOperator:
		return diagnostic(issue.Pos, "unsupported unary operator %s", issue.Detail)
	case filtermodel.UnsupportedConstantBuiltin:
		return diagnostic(issue.Pos, "unsupported constant builtin call")
	case filtermodel.UnsupportedExpression:
		return diagnostic(issue.Pos, "unsupported expression %s", issue.Detail)
	case filtermodel.IfInitializer:
		return diagnostic(issue.Pos, build.IfInitializerMessage)
	case filtermodel.RawLoop:
		return diagnostic(issue.Pos, build.RawLoopMessage)
	case filtermodel.InvalidShortDeclaration:
		return diagnostic(issue.Pos, build.ShortDeclarationMessage)
	case filtermodel.ExpectedLocalName:
		return diagnostic(issue.Pos, "expected a local name")
	case filtermodel.InvalidLocalVariableDeclaration:
		return diagnostic(issue.Pos, "expected a single initialized local var declaration")
	case filtermodel.UnsupportedStatement:
		return diagnostic(issue.Pos, "unsupported statement %s", issue.Detail)
	case filtermodel.InvalidFunctionSignature:
		return diagnostic(issue.Pos, build.InvalidSignatureMessage)
	case filtermodel.InvalidValueReceiver:
		return diagnostic(issue.Pos, build.InvalidReceiverMessage)
	case filtermodel.NamedResult:
		return diagnostic(issue.Pos, build.NamedResultMessage)
	case filtermodel.InvalidCallTarget:
		return diagnostic(issue.Pos, "expected a direct call to a supported function")
	case filtermodel.EnumCaseAsCall:
		return diagnostic(issue.Pos, "enum Case() is only supported in an exhaustive enum switch")
	case filtermodel.InvalidCallReceiver:
		return diagnostic(issue.Pos, "expected a direct call on a concrete value receiver")
	case filtermodel.InvalidEnumSwitch:
		return diagnostic(issue.Pos, "expected a type switch on enum.Case() without an initializer")
	case filtermodel.InvalidSwitchClause:
		return diagnostic(issue.Pos, "enum switches require exactly one variant per case and no default")
	case filtermodel.InvalidReturn:
		return diagnostic(issue.Pos, "expected a return with one value at the end of a block")
	case filtermodel.DependencyIssue:
		return errors.New(issue.Detail)
	case filtermodel.ExternalDependency:
		return diagnostic(issue.Pos, "concrete dependency %s must be in the same Go module", issue.Detail)
	case filtermodel.UnexportedCall:
		return diagnostic(issue.Pos, "cross-package call to %s requires golean:export or a contract", issue.Detail)
	case filtermodel.UnhandledEnumPayload:
		return diagnostic(issue.Pos, "expected an unhandled enum payload type")
	case filtermodel.LoadedTypeIssue:
		return errors.New(issue.Detail)
	case filtermodel.UnsupportedScalarType:
		return diagnostic(issue.Pos, "unsupported scalar type %s", issue.Detail)
	case filtermodel.UnsupportedGoType:
		return diagnostic(issue.Pos, "unsupported type %s", issue.Detail)
	case filtermodel.UnsupportedRecordField:
		return diagnostic(issue.Pos, "embedded and blank fields are unsupported")
	case filtermodel.UnknownLocalOperand:
		return diagnostic(issue.Pos, "expected an immutable local or constant, got %s", issue.Detail)
	case filtermodel.UnsupportedBinaryOperands:
		return diagnostic(issue.Pos, "unsupported operands for %s", issue.Detail)
	case filtermodel.PrivateEnumStorage:
		return diagnostic(issue.Pos, "generated enum storage is private to lean.gen.go")
	case filtermodel.NonEmptyEnumLiteral:
		return diagnostic(issue.Pos, "construct enum values with generated constructors or an empty literal")
	case filtermodel.UnsupportedCompositeLiteral:
		return diagnostic(issue.Pos, "expected a record literal or an empty curated value")
	case filtermodel.IncompleteRecordLiteral:
		return diagnostic(issue.Pos, "record literals must initialize every field")
	case filtermodel.UnkeyedRecordLiteral:
		return diagnostic(issue.Pos, "record literals require keyed fields")
	case filtermodel.UnsupportedCuratedOperation:
		return diagnostic(issue.Pos, "unsupported curated operation %s", issue.Detail)
	case filtermodel.InvalidFoldCallback:
		return diagnostic(issue.Pos, "fold step must be a directly named, non-generic function")
	case filtermodel.MissingFunctionSource:
		return fmt.Errorf("no Go source for %s", issue.Detail)
	case filtermodel.FunctionSourceIssue:
		return errors.New(issue.Detail)
	case filtermodel.ActiveFunctionEntry:
		return diagnostic(issue.Pos, "recursive call graph through %s", issue.Detail)
	case filtermodel.ActiveCallEdge:
		return diagnostic(issue.Pos, "recursive call to %s", issue.Detail)
	case filtermodel.RecursiveContractRoot:
		return diagnostic(issue.Pos, "measured recursion does not support caller-local contracts")
	case filtermodel.UnverifiedContractRoot:
		return diagnostic(issue.Pos, "go-lean abstraction requires a verified root")
	case filtermodel.CallerLocalContracts:
		return diagnostic(issue.Pos, "cannot call a function with caller-local contracts")
	case filtermodel.MissingContractAssumptions:
		return diagnostic(issue.Pos, "abstract callee %q must name another function with golean:assume laws", issue.Detail)
	case filtermodel.DuplicateContractTarget:
		return diagnostic(issue.Pos, "duplicate abstract callee %q", issue.Detail)
	case filtermodel.UnusedContractTarget:
		return diagnostic(issue.Pos, "unused abstract callee %q", issue.Detail)
	case filtermodel.MissingMeasuredSelfCall:
		return diagnostic(issue.Pos, "termination measure requires a direct recursive call")
	case filtermodel.InvalidContractSignature:
		return diagnostic(issue.Pos, "abstract callee %s must be a non-generic, non-variadic function with one result", issue.Detail)
	case filtermodel.UnsupportedFunctionDeclaration:
		return diagnostic(issue.Pos, "unsupported function declaration %s", issue.Detail)
	case filtermodel.UnsupportedGenericAlias:
		return diagnostic(issue.Pos, "unsupported generic type alias %s", issue.Detail)
	case filtermodel.UnsupportedPackageVariable:
		return diagnostic(issue.Pos, "package variables are unsupported in modeled Go")
	case filtermodel.UnsupportedDeclaration:
		return diagnostic(issue.Pos, "unsupported package declaration")
	default:
		panic("unknown subset diagnostic")
	}
}

func diagnostic(pos, message string, args ...any) error {
	return fmt.Errorf("%s: %s", pos, fmt.Sprintf(message, args...))
}

func checkError(failure filtermodel.CheckFailure) error {
	issue := failure.Diagnostic
	switch issue.Code {
	case filtermodel.UnexportedCall:
		message := subsetError(issue)
		if failure.Extra == "" {
			return message
		}
		return fmt.Errorf("%s\n%s: note: the callee is declared here", message, failure.Extra)
	case filtermodel.TypeCheckBound:
		return diagnostic(issue.Pos, "internal error: enum zero-value traversal exceeded its bound")
	case filtermodel.EnumZeroCycle:
		names := make([]string, failure.Cycle.Size())
		for index := range names {
			names[index] = failure.Cycle.Get(uint(index)).UnwrapOr("")
		}
		return diagnostic(issue.Pos, "cyclic enum zero value: %s", strings.Join(names, " -> "))
	case filtermodel.ConstantOutOfRange:
		return diagnostic(issue.Pos, "constant %s is not representable as %s", issue.Detail, failure.Extra)
	case filtermodel.MissingBodyReturn:
		return diagnostic(issue.Pos, "supported function paths must return a value")
	case filtermodel.UnreachableBodySuffix:
		return diagnostic(issue.Pos, "unreachable statements after unconditional return")
	case filtermodel.MissingInitializers:
		return diagnostic(issue.Pos, "local bindings require individual initializers")
	case filtermodel.ReassignedBinding:
		return diagnostic(issue.Pos, "reassignment is unsupported")
	case filtermodel.NonExhaustiveMatch:
		return diagnostic(issue.Pos, "non-exhaustive enum switch, missing %s", issue.Detail)
	case filtermodel.DuplicatePackageLaw:
		return diagnostic(issue.Pos, "duplicate package law %s", issue.Detail)
	case filtermodel.PackageCheckIssue:
		return errors.New(issue.Detail)
	case filtermodel.RecursiveEdgeIssue:
		return diagnostic(issue.Pos, "recursive type edge %s -> %s through unsupported container", issue.Detail, failure.Extra)
	case filtermodel.RecursiveRecordIssue:
		return diagnostic(issue.Pos, "recursive record %s", issue.Detail)
	case filtermodel.PackageGraphBound:
		return diagnostic(issue.Pos, "internal error: type graph traversal exceeded its bound")
	}
	return subsetError(issue)
}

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
