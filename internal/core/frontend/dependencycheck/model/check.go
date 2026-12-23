package dependencycheckmodel

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	lg "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	sf "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/sourcefacts"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

type checker struct {
	index    sf.Index
	failures []build.Diagnostic
	active   map[uint]bool
	done     map[uint]bool
	calls    map[uint][]call
}

type call struct {
	target uint
	span   build.SourceSpan
}

func (c *checker) reject(code, message string, span build.SourceSpan) {
	c.failures = append(c.failures, build.NewDiagnostic("dependencycheck", code, message, lean.Some(span)))
}

func Check(program lg.Program) lean.Result[bool, build.Diagnostics] {
	c := checker{index: sf.New(program), active: map[uint]bool{}, done: map[uint]bool{}, calls: map[uint][]call{}}
	var functions, types []uint
	for _, pkg := range sf.Items(program.Packages) {
		for _, file := range sf.Items(pkg.Files) {
			for _, declaration := range sf.Declarations(file, c.index) {
				c.typesIn(declaration, pkg)
				switch d := declaration.Case().(type) {
				case lg.FuncDecl:
					functions = append(functions, d.Object)
					c.function(d, pkg)
				case lg.TypeSpec:
					id := sf.NameID(d.Name)
					types = append(types, id)
					if c.zeroCycle(id, map[uint]bool{}, map[uint]bool{}) {
						c.reject("zero_cycle", "recursive Go zero value for "+c.index.Objects[id].Name, d.Span)
					}
				}
			}
		}
	}
	c.checkTypeGroups(types)
	for _, id := range functions {
		c.visit(id)
	}
	if len(c.failures) != 0 {
		return lean.Err[bool](sf.List(c.failures))
	}
	return lean.Ok[bool, build.Diagnostics](true)
}

func (c *checker) typesIn(declaration lg.Node, pkg lg.Package) {
	seen := map[uint]bool{}
	check := func(target uint) {
		if seen[target] {
			return
		}
		seen[target] = true
		object := c.index.Objects[target]
		if object.Package == "" || object.Package == pkg.Path {
			return
		}
		other, exists := c.index.Packages[object.Package]
		if !exists || pkg.Module == "" || other.Module != pkg.Module {
			c.reject("external_type", "type has no model in a selected package: "+object.Package+"."+object.Name, sf.Span(declaration))
		}
	}
	for _, id := range sf.IDs(declaration) {
		object := c.index.Objects[id]
		if object.Kind == "type" {
			if typ, ok := object.Type.Case().(lg.ResolvedType); ok {
				c.index.TypeRefs(typ.Underlying, check)
			}
		} else {
			c.index.TypeRefs(object.Type, check)
		}
		for _, dep := range sf.Items(object.Function.Abstract) {
			c.index.TypeRefs(c.index.Objects[dep.Object].Type, check)
		}
	}
	if function, ok := declaration.Case().(lg.FuncDecl); ok {
		sf.Walk(function.Body, func(node lg.Node) bool {
			c.index.TypeRefs(sf.TypeOf(node), check)
			return true
		})
	}
}

func (c *checker) function(d lg.FuncDecl, pkg lg.Package) {
	caller := c.index.Objects[d.Object]
	abstract := sf.Abstract(caller)
	for _, ref := range sf.Items(caller.Function.Abstract) {
		target := c.index.Objects[ref.Object]
		sig, ok := target.Type.Case().(lg.ResolvedType)
		if target.Kind != "function" || ref.Object == d.Object || !ok || sf.HasReceiver(sig) || !c.index.SupportsSignature(target.Type) {
			c.reject("contract_target", "invalid abstract target "+ref.Name, d.Span)
		}
		if target.Function.Assumptions.IsEmpty() {
			c.reject("contract_assumption", "missing assumptions for "+ref.Name, d.Span)
		}
	}
	sf.Walk(d.Body, func(node lg.Node) bool {
		n, ok := node.Case().(lg.CallExpr)
		if !ok {
			return true
		}
		id := c.index.ConcreteCallTarget(n)
		if id == 0 || abstract[id] {
			return true
		}
		target := c.index.Objects[id]
		if !target.Function.Abstract.IsEmpty() {
			c.reject("caller_local_contract", "a function with abstract dependencies cannot be called directly", n.Span)
		}
		if target.Package != pkg.Path {
			other, exists := c.index.Packages[target.Package]
			if !exists || pkg.Module == "" || pkg.Module != other.Module {
				c.reject("external_dependency", "unsupported external dependency "+target.FullName, n.Span)
			} else if !target.Function.Export {
				c.reject("unexported_call", "dependency is not exported for modeling: "+target.FullName, n.Span)
			}
		}
		if _, exists := c.index.Declarations[id]; !exists {
			c.reject("missing_dependency", "missing modeled declaration for "+target.FullName, n.Span)
		}
		c.calls[d.Object] = append(c.calls[d.Object], call{target: id, span: n.Span})
		return true
	})
}

func (c *checker) visit(id uint) {
	if c.done[id] {
		return
	}
	c.active[id] = true
	recursive := false
	for _, edge := range c.calls[id] {
		switch {
		case edge.target == id:
			recursive = true
			if c.index.Objects[id].Function.Termination == "" {
				c.reject("missing_termination", "recursive call requires a termination directive", edge.span)
			}
		case c.active[edge.target]:
			c.reject("mutual_recursion", "mutual function recursion is unsupported", edge.span)
		default:
			c.visit(edge.target)
		}
	}
	declaration := c.index.Declarations[id]
	if object := c.index.Objects[id]; recursive && !object.Function.Abstract.IsEmpty() {
		c.reject("recursive_contract_root", "recursive functions cannot declare abstract dependencies", sf.Span(declaration))
	} else if !recursive && object.Function.Termination != "" {
		c.reject("unused_termination", "termination directive requires a recursive call", sf.Span(declaration))
	}
	delete(c.active, id)
	c.done[id] = true
}

func (c *checker) zeroCycle(id uint, active, done map[uint]bool) bool {
	if active[id] {
		return true
	}
	if id == 0 || done[id] {
		return false
	}
	active[id] = true
	object := c.index.Objects[id]
	cycle := false
	if object.HasEnum {
		for _, payload := range sf.Items(object.EnumPayloads) {
			if c.index.Objects[payload.Value].Name == object.EnumDefault {
				cycle = c.zeroCycle(payload.Value, active, done)
				break
			}
		}
	} else if t, ok := object.Type.Case().(lg.ResolvedType); ok {
		cycle = c.zeroType(t.Underlying, active, done)
	}
	delete(active, id)
	done[id] = true
	return cycle
}

func (c *checker) zeroType(typ lg.GoType, active, done map[uint]bool) bool {
	switch t := typ.Case().(type) {
	case lg.TypeMember:
		return c.zeroType(t.Type, active, done)
	case lg.RecursiveType:
		return c.zeroCycle(c.index.Types[t.Identity], active, done)
	case lg.ResolvedType:
		switch t.Kind {
		case "alias":
			return c.zeroType(t.Underlying, active, done)
		case "struct":
			for _, field := range sf.Items(t.Fields) {
				if c.zeroType(field, active, done) {
					return true
				}
			}
		case "named":
			if o := c.index.Objects[t.Object]; o.Package == sf.CuratedPackage {
				args := sf.Items(t.Arguments)
				return (o.Name == "FoldControl" || o.Name == "Result") && len(args) > 0 && c.zeroType(args[0], active, done)
			}
			return c.zeroCycle(t.Object, active, done)
		}
	}
	return false
}
