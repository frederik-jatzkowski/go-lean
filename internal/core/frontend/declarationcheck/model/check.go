package declarationcheckmodel

import (
	"fmt"
	"strings"

	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	lg "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	sf "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/sourcefacts"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

type checker struct {
	index    sf.Index
	failures []build.Diagnostic
	wordBits int
}

func (c *checker) reject(code, message string, span lean.Option[build.SourceSpan]) {
	c.failures = append(c.failures, build.NewDiagnostic("declarationcheck", code, message, span))
}

//golean:opaque
func Check(program lg.Program) lean.Result[bool, build.Diagnostics] {
	c := checker{index: sf.New(program)}
	for _, pkg := range sf.Items(program.Packages) {
		c.wordBits = pkg.WordBits
		var span lean.Option[build.SourceSpan]
		if files := sf.Items(pkg.Files); len(files) > 0 {
			span = sf.Span(files[0])
		}
		if pkg.Issue != "" {
			c.reject("package_issue", pkg.Issue, span)
		}
		laws, assumptions := map[string]bool{}, map[string]bool{}
		c.laws(laws, pkg.Laws, span)
		for _, file := range sf.Items(pkg.Files) {
			for _, declaration := range sf.Declarations(file, c.index) {
				c.declaration(declaration, laws, assumptions)
			}
		}
	}
	if len(c.failures) != 0 {
		return lean.Err[bool](sf.List(c.failures))
	}
	return lean.Ok[bool, build.Diagnostics](true)
}

func (c *checker) laws(names map[string]bool, laws lean.List[lg.Proposition], span lean.Option[build.SourceSpan]) {
	for _, law := range sf.Items(laws) {
		if names[law.Name] {
			c.reject("duplicate_law", "duplicate package law "+law.Name, span)
		}
		names[law.Name] = true
	}
}

func (c *checker) assumptions(names map[string]bool, assumptions lean.List[lg.Proposition], span lean.Option[build.SourceSpan]) {
	for _, assumption := range sf.Items(assumptions) {
		if names[assumption.Name] {
			c.reject("duplicate_assumption", "duplicate package assumption "+assumption.Name, span)
		}
		names[assumption.Name] = true
	}
}

func (c *checker) declaration(node lg.Node, laws, assumptions map[string]bool) {
	switch d := node.Case().(type) {
	case lg.FuncDecl:
		object := c.index.Objects[d.Object]
		if object.Name == "_" || object.Name == "init" && !d.HasReceiver {
			c.reject("function_declaration", "unsupported function declaration", d.Span)
		}
		if object.Function.Issue != "" {
			c.reject("function_issue", object.Function.Issue, d.Span)
		}
		c.laws(laws, object.Function.Laws, d.Span)
		if !d.HasBody {
			c.reject("missing_body", "modeled function has no body", d.Span)
			return
		}
		if !c.index.SupportsSignature(d.Type) {
			c.reject("invalid_signature", "expected supported parameter and result types", d.Span)
		}
		if object.Function.Opaque {
			c.assumptions(assumptions, object.Function.Assumptions, d.Span)
			return
		}
		c.body(d.Body)
		if !c.returns(d.Body) {
			c.reject("missing_return", "function body must return a value on every path", d.Span)
		}
	case lg.TypeSpec:
		object := c.index.Objects[sf.NameID(d.Name)]
		if object.Issue != "" {
			c.reject("type_issue", object.Issue, d.Span)
		}
		if t, ok := object.Type.Case().(lg.ResolvedType); !ok || t.Generic ||
			!object.HasEnum && !c.index.SupportsType(t.Underlying, t.Kind == "named") {
			c.reject("unsupported_type", "unsupported type declaration "+object.Name, d.Span)
		}
	case lg.ValueSpec:
		for _, name := range sf.Items(d.Names) {
			object := c.index.Objects[sf.NameID(name)]
			if object.Kind != "constant" {
				c.reject("package_variable", "package variables are unsupported", sf.Span(name))
			} else if !c.index.SupportsType(object.Type, false) {
				c.reject("constant_type", "unsupported constant type", sf.Span(name))
			} else {
				c.constant(object.Value, object.Type, sf.Span(name))
			}
		}
	default:
		c.reject("unsupported_declaration", "unsupported declaration", sf.Span(node))
	}
}

func (c *checker) constant(value lg.Constant, typ lg.GoType, span lean.Option[build.SourceSpan]) {
	if !value.Integer {
		return
	}
	basic := sf.Basic(typ)
	bits := 0
	switch basic {
	case "int8", "uint8":
		bits = 8
	case "int16", "uint16":
		bits = 16
	case "int32", "uint32", "untyped rune":
		bits = 32
	case "int64", "uint64":
		bits = 64
	case "int", "uint", "untyped int":
		bits = c.wordBits
	}
	if bits == 0 {
		return
	}
	if strings.HasPrefix(basic, "uint") {
		if value.Negative || value.MagnitudeBits > bits {
			c.reject("constant_range", "constant is out of range", span)
		}
	} else if value.SignedBits > bits {
		c.reject("constant_range", "constant is out of range", span)
	}
}

func (c *checker) body(node lg.Node) {
	switchAssertions := map[lean.Option[build.SourceSpan]]bool{}
	switchAssignments := map[lean.Option[build.SourceSpan]]bool{}
	switchCalls := map[lean.Option[build.SourceSpan]]bool{}
	sf.Walk(node, func(node lg.Node) bool {
		if match, ok := node.Case().(lg.TypeSwitchStmt); ok {
			if span, call, valid := sf.EnumSwitchParts(match.Assign); valid {
				switchAssertions[span] = true
				switchAssignments[sf.Span(match.Assign)] = true
				switchCalls[call.Span] = true
			}
		}
		return true
	})
	sf.Walk(node, func(node lg.Node) bool {
		switch n := node.Case().(type) {
		case lg.BinaryExpr:
			switch n.Operator {
			case "+", "-", "==", "!=", "<", "<=", ">", ">=", "&&", "||":
			default:
				c.reject("binary_operator", "unsupported binary operator "+n.Operator, n.Span)
			}
			if n.Constant.Present {
				c.expressionConstant(n.Constant, n.Type, n.Span)
			} else {
				operand := sf.Basic(sf.TypeOf(n.Left))
				if operand == "" {
					c.reject("binary_operands", "unsupported binary operands", n.Span)
				}
			}
		case lg.UnaryExpr:
			if n.Operator != "!" && !(n.Constant.Present && (n.Operator == "+" || n.Operator == "-")) {
				c.reject("unary_operator", "unsupported unary operator "+n.Operator, n.Span)
			}
			if n.Constant.Present {
				c.expressionConstant(n.Constant, n.Type, n.Span)
			}
		case lg.AssignStmt:
			if switchAssignments[n.Span] {
				break
			}
			for _, lhs := range sf.Items(n.Lhs) {
				id, ok := lhs.Case().(lg.Ident)
				if !ok || id.Name != "_" && !id.Definition {
					c.reject("reassigned_binding", "short declaration reassigns an existing binding", n.Span)
				} else if id.Name != "_" && !c.index.SupportsType(c.index.Objects[id.Object].Type, false) {
					c.reject("binding_type", "unsupported local type", id.Span)
				}
			}
		case lg.ValueSpec:
			for _, lhs := range sf.Items(n.Names) {
				if !c.index.SupportsType(c.index.Objects[sf.NameID(lhs)].Type, false) {
					c.reject("binding_type", "unsupported local type", sf.Span(lhs))
				}
			}
		case lg.DeclStmt:
			if declaration, ok := n.Decl.Case().(lg.GenDecl); !ok || declaration.Tok != "var" {
				c.reject("local_declaration", "unsupported local declaration", n.Span)
			}
		case lg.ReturnStmt:
			if len(sf.Items(n.Results)) != 1 {
				c.reject("return_arity", "expected one return value", n.Span)
			}
		case lg.SelectorExpr:
			if n.Selection.Kind != 0 && !n.Selection.Direct {
				c.reject("indirect_selection", "promoted or indirect selections are unsupported", n.Span)
			}
			if n.Selection.Kind == 0 && c.index.Objects[n.Object].Kind == "variable" {
				c.reject("package_variable", "package variables are unsupported", n.Span)
			}
			if receiver, ok := sf.Unalias(sf.TypeOf(n.Base)).Case().(lg.ResolvedType); ok && n.Selection.Kind == 1 && c.index.Objects[receiver.Object].HasEnum {
				c.reject("enum_storage", "reads of generated enum storage are unsupported", n.Span)
			}
		case lg.TypeSwitchStmt:
			c.match(n)
		case lg.TypeAssertExpr:
			if !switchAssertions[n.Span] {
				c.reject("type_assertion", "type assertions are only supported in enum switches", n.Span)
			}
		case lg.ExprStmt:
			if !switchAssignments[n.Span] {
				c.reject("expression_statement", "standalone expression statements are unsupported", n.Span)
			}
		case lg.IndexExpr:
			if !isGenericCallee(c.index, n.Operand) {
				c.reject("index_expression", "raw indexing is unsupported", n.Span)
			}
		case lg.IndexListExpr:
			if !isGenericCallee(c.index, n.Operand) {
				c.reject("index_expression", "unsupported type arguments", n.Span)
			}
		case lg.StarExpr:
			if !n.IsType {
				c.reject("pointer_expression", "pointer dereferences are unsupported", n.Span)
			}
		case lg.CallExpr:
			if c.index.Objects[sf.Callee(n.Fun)].EnumCase != 0 && !switchCalls[n.Span] {
				c.reject("enum_case_call", "enum Case is only supported in a type switch", n.Span)
			}
			c.call(n)
		case lg.CompositeLit:
			c.composite(n)
		case lg.BasicLit:
			c.expressionConstant(n.Constant, n.Type, n.Span)
		}
		return true
	})
}

func (c *checker) expressionConstant(value lg.Constant, typ lg.GoType, span lean.Option[build.SourceSpan]) {
	// An untyped intermediate can exceed machine width before its enclosing
	// expression produces a representable value.
	if !strings.HasPrefix(sf.Basic(typ), "untyped ") {
		c.constant(value, typ, span)
	}
}

func isGenericCallee(index sf.Index, node lg.Node) bool {
	target := index.Objects[sf.Callee(node)]
	return target.Kind == "function" || target.Kind == "type"
}

func (c *checker) call(n lg.CallExpr) {
	id := sf.Callee(n.Fun)
	object := c.index.Objects[id]
	if typ, ok := n.Fun.Case().(interface{ UseIsType() bool }); ok && typ.UseIsType() {
		args := sf.Items(n.Args)
		basic := sf.Basic(n.Type)
		if len(args) != 1 || basic == "" || !n.Constant.Present && sf.Basic(sf.TypeOf(args[0])) != basic {
			c.reject("conversion", "unsupported scalar conversion", n.Span)
		}
		c.constant(n.Constant, n.Type, n.Span)
		return
	}
	if object.EnumCase != 0 || object.EnumConstructorOwner != 0 {
		return
	}
	if object.Package == sf.CuratedPackage {
		selector, selected := n.Fun.Case().(lg.SelectorExpr)
		if !operations[object.Name] || selected && selector.Selection.Kind == 3 {
			c.reject("curated_operation", "unsupported curated operation "+object.Name, n.Span)
		}
		if isFold(object.Name) {
			args := sf.Items(n.Args)
			if len(args) != 3 {
				c.reject("fold_callback", "invalid fold arguments", n.Span)
				return
			}
			step := c.index.Objects[sf.Callee(args[2])]
			sig, ok := step.Type.Case().(lg.ResolvedType)
			if !ok || step.Kind != "function" || sig.Generic || sf.HasReceiver(sig) {
				c.reject("fold_callback", "fold callback must be a named non-generic function", n.Span)
			}
		}
		return
	}
	if object.Kind != "function" {
		c.reject("call_target", "expected a statically resolved function or method", n.Span)
	}
}

var operations = map[string]bool{
	"FoldN": true, "FoldNUntil": true, "FoldList": true, "FoldListUntil": true,
	"NewBox": true, "Some": true, "None": true, "Nil": true, "Cons": true, "NewBitVec": true, "Ok": true, "Err": true,
	"Push": true, "Pop": true, "Get": true, "Set": true, "Size": true, "Extract": true, "Find": true, "Contains": true,
	"Insert": true, "Erase": true, "IsSome": true, "UnwrapOr": true, "IsEmpty": true, "Width": true, "ToUint64": true,
	"IsOk": true, "IsErr": true, "Value": true, "Error": true,
}

func isFold(name string) bool {
	return name == "FoldN" || name == "FoldNUntil" || name == "FoldList" || name == "FoldListUntil"
}

func (c *checker) composite(n lg.CompositeLit) {
	typ := sf.Unalias(n.Type)
	t, ok := typ.Case().(lg.ResolvedType)
	if !ok || t.Kind != "named" {
		c.reject("composite_type", "unsupported composite literal", n.Span)
		return
	}
	object := c.index.Objects[t.Object]
	fields := sf.Items(n.Elts)
	if len(fields) == 0 {
		return
	}
	if object.Package == sf.CuratedPackage && object.Name != "FoldControl" || object.HasEnum {
		c.reject("composite_fields", "expected an empty literal", n.Span)
		return
	}
	underlying, _ := t.Underlying.Case().(lg.ResolvedType)
	if len(fields) != len(sf.Items(underlying.Fields)) {
		c.reject("composite_fields", "record literal must supply every field", n.Span)
	}
	for _, field := range fields {
		if _, ok := field.Case().(lg.KeyValueExpr); !ok {
			c.reject("unkeyed_field", "record literal requires keyed fields", n.Span)
		}
	}
}

func (c *checker) match(n lg.TypeSwitchStmt) {
	if _, missing := n.Init.Case().(lg.Missing); !missing {
		c.reject("enum_switch_initializer", "enum switches cannot have initializers", n.Span)
	}
	call, ok := sf.EnumSwitchCall(n.Assign)
	if !ok {
		c.reject("enum_switch", "expected an enum Case type switch", n.Span)
		return
	}
	selector, ok := call.Fun.Case().(lg.SelectorExpr)
	if !ok {
		c.reject("enum_switch", "expected an enum Case type switch", n.Span)
		return
	}
	enum := c.index.Objects[c.index.Objects[selector.Object].EnumCase]
	if !enum.HasEnum {
		if t, ok := sf.Unalias(sf.TypeOf(selector.Base)).Case().(lg.ResolvedType); ok {
			enum = c.index.Objects[t.Object]
		}
	}
	if !enum.HasEnum {
		c.reject("enum_switch", "expected an enum Case type switch", n.Span)
		return
	}
	arms, _ := n.Body.Case().(lg.BlockStmt)
	seen := map[uint]bool{}
	for _, arm := range sf.Items(arms.List) {
		clause, ok := arm.Case().(lg.CaseClause)
		if !ok {
			continue
		}
		choices := sf.Items(clause.List)
		if len(choices) != 1 {
			c.reject("enum_arm", "expected one enum payload type per case", clause.Span)
			continue
		}
		payload, ok := sf.Unalias(sf.TypeOf(choices[0])).Case().(lg.ResolvedType)
		if !ok {
			c.reject("enum_arm", "expected a named enum payload", clause.Span)
			continue
		}
		member := false
		for _, item := range sf.Items(enum.EnumPayloads) {
			member = member || item.Value == payload.Object
		}
		if !member || seen[payload.Object] {
			c.reject("enum_arm", "unexpected enum payload", clause.Span)
		}
		seen[payload.Object] = true
	}
	for _, payload := range sf.Items(enum.EnumPayloads) {
		if !seen[payload.Value] {
			c.reject("enum_coverage", fmt.Sprintf("non-exhaustive enum switch, missing %s", c.index.Objects[payload.Value].Name), n.Span)
		}
	}
}

func (c *checker) returns(node lg.Node) bool {
	switch n := node.Case().(type) {
	case lg.ReturnStmt:
		return true
	case lg.BlockStmt:
		return c.returnList(n.List)
	case lg.IfStmt:
		return c.returns(n.Body) && c.returns(n.Else)
	case lg.TypeSwitchStmt:
		body, _ := n.Body.Case().(lg.BlockStmt)
		if body.List.IsEmpty() {
			return false
		}
		hasDefault := false
		for _, node := range sf.Items(body.List) {
			arm, ok := node.Case().(lg.CaseClause)
			if !ok || !c.returnList(arm.Body) {
				return false
			}
			hasDefault = hasDefault || arm.List.IsEmpty()
		}
		return hasDefault
	}
	return false
}

func (c *checker) returnList(nodes lean.List[lg.Node]) bool {
	found := false
	for _, node := range sf.Items(nodes) {
		if found {
			c.reject("unreachable_suffix", "unreachable statements after a returning statement", sf.Span(node))
			break
		}
		found = c.returns(node)
	}
	return found
}
