package lowerleanmodel

import (
	"fmt"
	"slices"

	lm "github.com/frederik-jatzkowski/go-lean/internal/core/backend/leanmodel"
	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	cg "github.com/frederik-jatzkowski/go-lean/internal/core/middle/corego"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

type context struct {
	pkg           cg.Package
	declarations  map[cg.Symbol]cg.Declaration
	recursive     map[cg.Symbol]bool
	word          string
	group         map[cg.Symbol]bool // functions that are mutually recursive with the current one
	measured      bool
	optionSize    bool
	bindings      map[uint]uint
	continuations int
	span          lean.Option[build.SourceSpan]
	folds         map[string]bool
	memberFolds   map[string]bool
	err           error
}

func (c *context) fail(message string) {
	if c.err == nil {
		if span := c.span.UnwrapOr(build.SourceSpan{}); span.Path != "" {
			c.err = fmt.Errorf("%s:%d:%d: %s", span.Path, span.Line, span.Column, message)
			return
		}
		c.err = fmt.Errorf("%s: %s", c.pkg.Path, message)
	}
}

// lower builds Lean declarations and expressions without filesystem dependencies.
func lower(program cg.Program) (lm.Workspace, error) {
	packages := list(program.Packages)
	all := make(map[cg.Symbol]cg.Declaration)
	for _, pkg := range packages {
		for _, decl := range list(pkg.Declarations) {
			key := symbol(decl)
			if _, found := all[key]; found {
				return lm.Workspace{}, fmt.Errorf("duplicate declaration %s.%s", key.Package, key.Name)
			}
			all[key] = decl
		}
	}

	var modules []lm.Module
	for _, pkg := range packages {
		word := "UInt64"
		if pkg.WordBits == 32 {
			word = "UInt32"
		}
		c := context{pkg: pkg, declarations: all, word: word, folds: map[string]bool{}, memberFolds: map[string]bool{}}
		built, err := c.modules()
		if err != nil {
			return lm.Workspace{}, err
		}
		modules = append(modules, built...)
	}
	return lm.MakeWorkspace(seq(modules...)), nil
}

func lawName(path string, role string, law string) lm.Name {
	return namespace(path, literal(role), part(law))
}

func (c *context) modules() ([]lm.Module, error) {
	decls := list(c.pkg.Declarations)
	groups, dependencies, err := order(decls, c.declarations)
	if err != nil {
		return nil, fmt.Errorf("%s: %w", c.pkg.Path, err)
	}
	var commands, assumptions, laws, proofs, checks []lm.Command
	for _, group := range groups {
		if functions, ok := functionGroup(decls, group); ok {
			c.group = make(map[cg.Symbol]bool, len(group))
			for _, fn := range functions {
				if fn.Termination == "" {
					return nil, fmt.Errorf("%s: recursive function %s has no termination directive", c.pkg.Path, fn.Symbol.Name)
				}
				c.group[fn.Symbol] = true
			}
			var definitions []lm.Command
			for _, fn := range functions {
				definitions = append(definitions, c.function(fn))
			}
			commands = append(commands, lm.MakeMutual(seq(definitions...)))
			c.group = nil
			continue
		}
		if len(group) > 1 {
			c.recursive = make(map[cg.Symbol]bool, len(group))
			for _, index := range group {
				switch d := decls[index].Case().(type) {
				case cg.Record:
					c.recursive[d.Symbol] = true
				case cg.Enum:
					c.recursive[d.Symbol] = true
				default:
					return nil, fmt.Errorf("%s: unsupported recursive declaration group involving %s", c.pkg.Path, symbol(decls[index]).Name)
				}
			}
			var types, projections []lm.Command
			for _, index := range group {
				d := decls[index]
				types = append(types, c.declaration(d)...)
				if r, ok := d.Case().(cg.Record); ok {
					projections = append(projections, c.projections(r)...)
				}
			}
			commands = append(commands, lm.MakeMutual(seq(types...)))
			commands = append(commands, projections...)
			c.recursive = nil
			continue
		}
		decl := decls[group[0]]
		key := symbol(decl)
		self := false
		references(decl, func(ref cg.Symbol) { self = self || ref == key })
		if self {
			switch d := decl.Case().(type) {
			case cg.Record:
				c.recursive = map[cg.Symbol]bool{key: true}
				commands = append(commands, c.declaration(decl)...)
				commands = append(commands, c.projections(d)...)
				c.recursive = nil
				continue
			case cg.Enum:
				c.recursive = map[cg.Symbol]bool{key: true}
			case cg.Function:
				if d.Termination == "" {
					return nil, fmt.Errorf("%s: recursive function %s has no termination directive", c.pkg.Path, key.Name)
				}
				c.group = map[cg.Symbol]bool{key: true}
			default:
				return nil, fmt.Errorf("%s: unsupported recursive declaration %s", c.pkg.Path, key.Name)
			}
		}
		commands = append(commands, c.declaration(decl)...)
		c.recursive, c.group = nil, nil
	}

	addLaw := func(proposition cg.Proposition) {
		key := proposition.Name
		law, proof := lawName(c.pkg.Path, "Laws", key), lawName(c.pkg.Path, "Proofs", key)
		laws = append(laws, propositionDefinition(proposition))
		proofs = append(proofs, lm.MakeTheorem(local(key), seq[lm.Term](), lm.MakeReference(law), lm.MakeProofHole()))
		checks = append(checks, lm.MakeAuditProof(proof, law), lm.MakeTheorem(lawName(c.pkg.Path, "Checked", key), seq[lm.Term](), lm.MakeReference(law), lm.MakeReference(proof)))
	}
	for _, prop := range list(c.pkg.Laws) {
		addLaw(prop)
	}
	for _, decl := range decls {
		if fn, ok := decl.Case().(cg.Function); ok {
			for _, prop := range list(fn.Laws) {
				addLaw(prop)
			}
		}
		if fn, ok := decl.Case().(cg.OpaqueFunction); ok {
			for _, prop := range list(fn.Assumptions) {
				assumptions = append(assumptions, propositionDefinition(prop))
			}
		}
	}

	imports := []lm.Import{lm.MakeExternalImport("Std")}
	for _, dependency := range dependencies {
		imports = append(imports, lm.MakeModelImport(dependency))
	}
	if len(assumptions) != 0 {
		// Assumptions replace hidden bodies, so they can mention what those use.
		for _, imported := range list(c.pkg.Imports) {
			if !slices.Contains(dependencies, imported.Value) {
				imports = append(imports, lm.MakeModelImport(imported.Value))
			}
		}
	}
	for _, extra := range list(c.pkg.LeanImports) {
		imports = append(imports, lm.MakeExternalImport(extra.Value))
	}
	commands = append(c.helperDefinitions(), commands...)
	model := []lm.Command{lm.MakeNamespace(namespace(c.pkg.Path), seq(commands...))}
	if len(assumptions) != 0 {
		assumptionCommands := append([]lm.Command{lm.MakeDisableAutoImplicit()}, assumptions...)
		model = append(model, lm.MakeNamespace(namespace(c.pkg.Path, literal("Assumptions")), seq(assumptionCommands...)))
	}
	if len(laws) != 0 {
		lawCommands := append([]lm.Command{lm.MakeDisableAutoImplicit()}, laws...)
		model = append(model, lm.MakeNamespace(namespace(c.pkg.Path, literal("Laws")), seq(lawCommands...)))
	}
	modules := []lm.Module{lm.MakeModule(c.pkg.Path, c.pkg.Name, false, len(laws) == 0, seq(imports...), seq(model...))}
	if len(laws) != 0 {
		modules = append(modules,
			lm.MakeModule(c.pkg.Path, c.pkg.Name+"_proofs", true, false, seq(lm.MakeModelImport(c.pkg.Path)), seq(lm.MakeNamespace(namespace(c.pkg.Path, literal("Proofs")), seq(proofs...)))),
			lm.MakeModule(c.pkg.Path, c.pkg.Name+"_verify", false, true, seq(lm.MakeExternalImport("Lean.Elab.Command"), lm.MakeExternalImport("Lean.Util.CollectAxioms"), lm.MakeModelImport(c.pkg.Path), lm.MakeProofImport(c.pkg.Path)), seq(append([]lm.Command{lm.MakeDeclareAudit()}, checks...)...)))
	}
	return modules, c.err
}

func propositionDefinition(proposition cg.Proposition) lm.Command {
	return lm.MakeDefinition(local(proposition.Name), seq[lm.Term](), bare("Prop"), lm.MakeUserFragment(proposition.Lean), lm.MakeAbsent())
}

func (c *context) declaration(decl cg.Declaration) []lm.Command {
	switch d := decl.Case().(type) {
	case cg.Alias:
		return []lm.Command{lm.MakeAbbrev(local(d.Symbol.Name), bare("Type"), c.typ(d.Target))}
	case cg.ScalarDefinition:
		return []lm.Command{lm.MakeAbbrev(local(d.Symbol.Name), bare("Type"), c.typ(d.Type))}
	case cg.Constant:
		return []lm.Command{lm.MakeDefinition(local(d.Symbol.Name), seq[lm.Term](), c.typ(d.Type), scalar(d.Value), lm.MakeAbsent())}
	case cg.Record:
		var fields []lm.Term
		for _, f := range list(d.Fields) {
			fields = append(fields, fieldBinder(f.Name, c.typ(f.Type)))
		}
		if c.recursive[d.Symbol] {
			var types []lm.Term
			for _, f := range list(d.Fields) {
				types = append(types, c.typ(f.Type))
			}
			constructor := lm.MakeBinder(bare("mk"), arrow(ident(d.Symbol.Name), types...))
			return []lm.Command{lm.MakeInductive(local(d.Symbol.Name), seq(constructor))}
		}
		return []lm.Command{lm.MakeStructure(local(d.Symbol.Name), seq(fields...))}
	case cg.Enum:
		var constructors []lm.Term
		for _, v := range list(d.Variants) {
			constructors = append(constructors, lm.MakeBinder(ident(v.Name), arrow(ident(d.Symbol.Name), c.typ(v.Payload))))
		}
		return []lm.Command{lm.MakeInductive(local(d.Symbol.Name), seq(constructors...))}
	case cg.Function:
		return []lm.Command{c.function(d)}
	case cg.OpaqueFunction:
		return []lm.Command{c.opaqueFunction(d)}
	}
	panic("unknown declaration")
}

// opaqueFunction declares a function whose placeholder value Lean hides.
func (c *context) opaqueFunction(fn cg.OpaqueFunction) lm.Command {
	c.span = fn.Span
	c.bindings = make(map[uint]uint)
	defer func() { c.span = lean.None[build.SourceSpan]() }()
	var params []lm.Term
	for _, p := range list(fn.Parameters) {
		params = append(params, parameter(p, c))
	}
	return lm.MakeOpaque(local(symbolName(fn.Symbol)), seq(params...), c.typ(fn.Result), c.zero(fn.Result, map[cg.Symbol]bool{}))
}

func (c *context) function(fn cg.Function) lm.Command {
	c.measured = fn.Termination != ""
	c.span = fn.Span
	c.bindings = make(map[uint]uint)
	c.continuations = 0
	defer func() { c.span = lean.None[build.SourceSpan]() }()
	var params []lm.Term
	for _, p := range list(fn.Parameters) {
		params = append(params, parameter(p, c))
	}
	measure := lm.MakeAbsent()
	if c.measured {
		measure = lm.MakeAnnotation(lm.MakeUserFragment(fn.Termination), global("Nat"))
		for _, p := range list(fn.Parameters) {
			if b, ok := p.Binder.Case().(cg.LocalBinder); ok {
				measure = lm.MakeLet(ident(b.Name), c.binder(p.Binder), measure)
			}
		}
	}
	return lm.MakeDefinition(local(symbolName(fn.Symbol)), seq(params...), c.typ(fn.Result), c.body(fn.UseBody()), measure)
}

// functionGroup selects the members of a mutually recursive function group.
func functionGroup(decls []cg.Declaration, group []int) ([]cg.Function, bool) {
	if len(group) < 2 {
		return nil, false
	}
	functions := make([]cg.Function, len(group))
	for i, index := range group {
		fn, ok := decls[index].Case().(cg.Function)
		if !ok {
			return nil, false
		}
		functions[i] = fn
	}
	return functions, true
}

func (c *context) recursiveElement(element cg.Type, group map[cg.Symbol]bool) bool {
	named, ok := c.underlying(element).Case().(cg.NamedType)
	return ok && group[named.Symbol]
}

func (c *context) projections(record cg.Record) []lm.Command {
	var definitions []lm.Command
	fields := list(record.Fields)
	typ := ident(record.Symbol.Name)
	node := bare("node")
	saved := c.recursive
	c.recursive = nil
	defer func() { c.recursive = saved }()
	for index, f := range fields {
		args := make([]lm.Term, len(fields))
		for i := range args {
			args[i] = lm.MakeWildcard()
		}
		value := bare("value")
		args[index] = value
		pattern := app(qualified(record.Symbol, literal("mk")), args...)
		projection := lm.MakeName(false, seq(part(record.Symbol.Name), part("field:"+f.Name)))
		projections := lm.MakeMatch(node, seq(lm.MakeArm(pattern, value)))
		definitions = append(definitions, lm.MakeDefinition(projection, seq(lm.MakeBinder(node, typ)), c.typ(f.Type), projections, lm.MakeAbsent()))
		var arguments, binders []lm.Term
		for i, member := range fields {
			argument := bare(fmt.Sprintf("arg%d", i))
			arguments = append(arguments, argument)
			binders = append(binders, lm.MakeBinder(argument, c.typ(member.Type)))
		}
		constructed := app(qualified(record.Symbol, literal("mk")), arguments...)
		equation := lm.MakeInfix("=", app(lm.MakeReference(projection), constructed), arguments[index])
		equationName := lm.MakeName(false, seq(part(record.Symbol.Name), part("field_mk:"+f.Name)))
		definitions = append(definitions, lm.MakeSimpTheorem(equationName, seq(binders...), equation, bare("rfl")))
		var direct bool
		fallback := lm.MakeAbsent()
		switch t := c.underlying(f.Type).Case().(type) {
		case cg.NamedType:
			direct = saved[t.Symbol]
		case cg.ListType:
			direct = c.recursiveElement(t.UseElement(), saved)
		case cg.ArrayType:
			direct = c.recursiveElement(t.UseElement(), saved)
		case cg.OptionType:
			direct = c.recursiveElement(t.UseElement(), saved)
		case cg.BoxType:
			if element, ok := c.underlying(t.UseElement()).Case().(cg.NamedType); ok && saved[element.Symbol] {
				fallback = c.typ(t.UseElement())
				direct = true
			}
		}
		if direct {
			prefix := "field_size:"
			if _, empty := fallback.Case().(lm.Absent); !empty {
				prefix = "box_size:"
			}
			lemma := lm.MakeName(false, seq(part(record.Symbol.Name), part(prefix+f.Name)))
			definitions = append(definitions, lm.MakeProjectionSize(lemma, projection, typ, fallback, index, len(fields)))
		}
	}
	return definitions
}
