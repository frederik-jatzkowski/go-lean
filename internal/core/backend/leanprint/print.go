package leanprint

import (
	"fmt"
	"strconv"
	"strings"

	lm "github.com/frederik-jatzkowski/go-lean/internal/core/backend/leanmodel"
	"github.com/frederik-jatzkowski/go-lean/internal/genfile"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

type Modules struct {
	Model string
	Proof string
}

type printer struct {
	companion string
}

func list[T any](items lean.List[T]) []T {
	return lean.FoldList(items, nil, func(item T, all []T) []T {
		return append(all, item)
	})
}

func Render(module lm.Module, modules map[string]Modules) (string, error) {
	var out strings.Builder
	if !module.Scaffold {
		fmt.Fprintln(&out, genfile.LeanHeader)
	}
	p := printer{companion: modules[module.Package].Proof}
	seen := make(map[string]bool)
	for _, imp := range list(module.Imports) {
		var path string
		switch item := imp.Case().(type) {
		case lm.ExternalImport:
			path = item.Module
		case lm.ModelImport:
			path = modules[item.Package].Model
		case lm.ProofImport:
			path = modules[item.Package].Proof
		}
		if path == "" {
			return "", fmt.Errorf("%s: unresolved Lean import", module.Package)
		}
		if !seen[path] {
			fmt.Fprintln(&out, "import", path)
			seen[path] = true
		}
	}
	for _, command := range list(module.Commands) {
		p.command(&out, command)
	}
	return out.String(), nil
}

func name(n lm.Name) string {
	var parts []string
	if n.Root {
		parts = append(parts, "_root_")
	}
	for _, part := range list(n.Parts) {
		text := part.Text
		if part.Quoted {
			text = "«" + text + "»"
		}
		parts = append(parts, text)
	}
	return strings.Join(parts, ".")
}

func terms(values lean.List[lm.Term], separator string) string {
	var parts []string
	for _, value := range list(values) {
		parts = append(parts, term(value))
	}
	return strings.Join(parts, separator)
}

func term(t lm.Term) string {
	switch v := t.Case().(type) {
	case lm.Absent:
		return ""
	case lm.Reference:
		return name(v.Name)
	case lm.Bound:
		return fmt.Sprintf("«local:%d»", v.ID)
	case lm.Wildcard:
		return "_"
	case lm.BoolLiteral:
		return strconv.FormatBool(v.Value)
	case lm.SignedLiteral:
		return strconv.FormatInt(v.Value, 10)
	case lm.UnsignedLiteral:
		return strconv.FormatUint(v.Value, 10)
	case lm.ByteString:
		values := make([]string, len(v.Bytes))
		for index, value := range []byte(v.Bytes) {
			values[index] = strconv.FormatUint(uint64(value), 10)
		}
		return "([" + strings.Join(values, ", ") + "] : _root_.List _root_.UInt8)"
	case lm.Apply:
		args := terms(v.Arguments, " ")
		if args == "" {
			return term(v.UseFunction())
		}
		return "(" + term(v.UseFunction()) + " " + args + ")"
	case lm.Annotation:
		return "(" + term(v.UseValue()) + " : " + term(v.UseType()) + ")"
	case lm.Binder:
		return "(" + term(v.UseName()) + " : " + term(v.UseType()) + ")"
	case lm.ImplicitBinder:
		return "{" + term(v.UseName()) + " : " + term(v.UseType()) + "}"
	case lm.Let:
		return "(let " + term(v.UseName()) + " := " + term(v.UseValue()) + "; " + term(v.UseBody()) + ")"
	case lm.If:
		return "(if " + term(v.UseCondition()) + " then " + term(v.UseThen()) + " else " + term(v.UseElse()) + ")"
	case lm.DependentIf:
		return "(if " + name(v.Proof) + " : " + term(v.UseCondition()) + " then " + term(v.UseThen()) + " else " + term(v.UseElse()) + ")"
	case lm.Match:
		return "(match " + term(v.UseValue()) + " with " + terms(v.Arms, " ") + ")"
	case lm.Arm:
		return "| " + strings.TrimSuffix(strings.TrimPrefix(term(v.UsePattern()), "("), ")") + " => " + term(v.UseBody())
	case lm.Arrow:
		params := terms(v.Parameters, " → ")
		if params == "" {
			return term(v.UseResult())
		}
		return "(" + params + " → " + term(v.UseResult()) + ")"
	case lm.Lambda:
		return "(fun " + terms(v.Parameters, " ") + " => " + term(v.UseBody()) + ")"
	case lm.Projection:
		return "(" + term(v.UseValue()) + ")." + name(v.Field)
	case lm.Tuple:
		return "⟨" + terms(v.Values, ", ") + "⟩"
	case lm.Subtype:
		return "{" + term(v.UseBinder()) + " : " + term(v.UseType()) + " // " + term(v.UsePredicate()) + "}"
	case lm.ArrayLiteral:
		return "#[" + terms(v.Values, ", ") + "]"
	case lm.ListLiteral:
		return "[" + terms(v.Values, ", ") + "]"
	case lm.IndexOption:
		return "(" + term(v.UseCollection()) + ")[" + term(v.UseIndex()) + "]?"
	case lm.Infix:
		return "(" + term(v.UseLeft()) + " " + v.Operator + " " + term(v.UseRight()) + ")"
	case lm.Prefix:
		return "(" + v.Operator + term(v.UseValue()) + ")"
	case lm.UserFragment:
		return "(" + v.Source + ")"
	case lm.ProofHole:
		return "by sorry"
	case lm.Decide:
		return "by decide"
	}
	panic("unknown Lean term")
}

func fields(out *strings.Builder, fields lean.List[lm.Term], prefix string) {
	for _, field := range list(fields) {
		switch binder := field.Case().(type) {
		case lm.Binder:
			fmt.Fprintf(out, "  %s%s : %s\n", prefix, term(binder.UseName()), term(binder.UseType()))
		default:
			panic("invalid Lean field")
		}
	}
}

func parameters(params lean.List[lm.Term]) string {
	if params.IsEmpty() {
		return ""
	}
	return " " + terms(params, " ")
}

func (p printer) command(out *strings.Builder, command lm.Command) {
	switch v := command.Case().(type) {
	case lm.Abbrev:
		fmt.Fprintf(out, "\nabbrev %s : %s := %s\n", name(v.Name), term(v.Type), term(v.Value))
	case lm.Definition:
		fmt.Fprintln(out)
		_, absent := v.Termination.Case().(lm.Absent)
		definitionOptions(out, !absent)
		definition(out, v)
	case lm.Opaque:
		fmt.Fprintln(out)
		definitionOptions(out, false)
		fmt.Fprintf(out, "opaque %s%s : %s :=\n  %s\n", name(v.Name), parameters(v.Parameters), term(v.Type), term(v.Value))
	case lm.Theorem:
		fmt.Fprintf(out, "\ntheorem %s%s : %s := %s\n", name(v.Name), parameters(v.Parameters), term(v.Type), term(v.Proof))
	case lm.SimpTheorem:
		fmt.Fprintf(out, "\n@[simp] theorem %s%s : %s := %s\n", name(v.Name), parameters(v.Parameters), term(v.Type), term(v.Proof))
	case lm.Structure:
		fmt.Fprintf(out, "\nstructure %s where\n", name(v.Name))
		fields(out, v.Fields, "")
	case lm.Inductive:
		fmt.Fprintf(out, "\ninductive %s where\n", name(v.Name))
		fields(out, v.Constructors, "| ")
	case lm.Mutual:
		fmt.Fprintln(out)
		declarations := list(v.Declarations)
		if _, ok := declarations[0].Case().(lm.Definition); ok {
			definitionOptions(out, true)
		}
		fmt.Fprintln(out, "mutual")
		for _, child := range declarations {
			// Options cannot be set inside a mutual block.
			if d, ok := child.Case().(lm.Definition); ok {
				fmt.Fprintln(out)
				definition(out, d)
				continue
			}
			p.command(out, child)
		}
		fmt.Fprintln(out, "end")
	case lm.Namespace:
		fmt.Fprintln(out, "\nnamespace", name(v.Name))
		for _, child := range list(v.Declarations) {
			p.command(out, child)
		}
		fmt.Fprintln(out, "\nend", name(v.Name))
	case lm.DisableAutoImplicit:
		fmt.Fprintln(out, "\nset_option autoImplicit false")
	case lm.AuditProof:
		fmt.Fprintf(out, "\nrun_cmd auditGoProof %c%s %c%s %c%s\n", 96, p.companion, 96, name(v.Proof), 96, name(v.Law))
	case lm.ProjectionSize:
		projectionSize(out, v)
	case lm.DeclareAudit:
		fmt.Fprint(out, audit)
	case lm.MemberFold:
		if v.Until {
			fmt.Fprint(out, memberFoldUntil)
		} else {
			fmt.Fprint(out, memberFold)
		}
	case lm.OptionSize:
		fmt.Fprint(out, optionSize)
	}
}

func definitionOptions(out *strings.Builder, recursive bool) {
	fmt.Fprintln(out, "set_option linter.unusedVariables false in")
	if recursive {
		fmt.Fprintln(out, "set_option linter.unusedSimpArgs false in")
	}
}

func definition(out *strings.Builder, v lm.Definition) {
	fmt.Fprintf(out, "def %s%s : %s :=\n  %s\n", name(v.Name), parameters(v.Parameters), term(v.Type), term(v.Value))
	if measure := term(v.Termination); measure != "" {
		fmt.Fprintln(out, "termination_by", measure)
		fmt.Fprint(out, decreasing)
	}
}

func projectionSize(out *strings.Builder, projection lm.ProjectionSize) {
	theorem := name(projection.Name)
	proj := name(projection.Projection)
	selectField := "node." + name(lm.MakeName(false, seqPart(projection.Projection)))
	fallback := term(projection.FallbackType)
	if fallback == "" {
		fmt.Fprintf(out, "\ntheorem %s (node : %s) :\n", theorem, term(projection.RecordType))
		fmt.Fprintf(out, "    sizeOf %s < sizeOf node := by\n", selectField)
		fmt.Fprintf(out, "  cases node <;> simp [%s] <;> omega\n", proj)
		fmt.Fprintf(out, "grind_pattern %s => %s\n", theorem, selectField)
		return
	}
	args := make([]string, projection.Arity)
	for i := range args {
		args[i] = fmt.Sprintf("arg%d", i)
	}
	fmt.Fprintf(out, "\n@[local simp] theorem %s (node : %s) (fallback : %s)\n", theorem, term(projection.RecordType), fallback)
	fmt.Fprintf(out, "    (present : %s.isSome = true) :\n    sizeOf (%s.getD fallback) < sizeOf node := by\n", selectField, selectField)
	fmt.Fprintf(out, "  cases node with\n  | mk %s => cases %s <;> simp_all [%s] <;> omega\n", strings.Join(args, " "), args[projection.Index], proj)
	fmt.Fprintf(out, "grind_pattern %s => %s.getD fallback\n", theorem, selectField)
}

func seqPart(n lm.Name) lean.List[lm.NamePart] {
	parts := list(n.Parts)
	return lean.Cons(parts[len(parts)-1], lean.List[lm.NamePart]{})
}
