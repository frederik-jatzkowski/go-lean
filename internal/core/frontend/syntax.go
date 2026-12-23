package frontend

import (
	"fmt"
	"reflect"

	"github.com/frederik-jatzkowski/go-lean/internal/core/build"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/filter/model"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/supportedgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

func syntaxName(node loadedgo.Node) string {
	if unknown, ok := node.Case().(loadedgo.UnsupportedSyntax); ok {
		return unknown.Kind
	}
	return "*ast." + reflect.TypeOf(node.Case()).Name()
}

func syntaxPosition(node loadedgo.Node) string {
	if placed, ok := node.Case().(interface{ UseSpan() build.SourceSpan }); ok {
		span := placed.UseSpan()
		return fmt.Sprintf("%s:%d:%d", span.Path, span.Line, span.Column)
	}
	return ""
}

func readBody(body []loadedgo.Node, typeID func(loadedgo.GoType) filtermodel.TypeID,
	expressions *[]filtermodel.Expression, statements *[]filtermodel.Statement,
) lean.Array[filtermodel.StmtID] {
	selection := func(sel loadedgo.Selection) filtermodel.Selection {
		return filtermodel.Selection{
			Kind: filtermodel.SelectionKind(sel.Kind), Receiver: typeID(sel.Receiver),
			Object: supportedgo.ObjectID(sel.Object), Direct: sel.Direct,
		}
	}
	var expr func(loadedgo.Node) filtermodel.ExprID
	exprs := func(nodes []loadedgo.Node) lean.Array[filtermodel.ExprID] {
		ids := make([]filtermodel.ExprID, 0, len(nodes))
		for _, node := range nodes {
			ids = append(ids, expr(node))
		}
		return lean.ArrayFromSlice(ids)
	}
	expr = func(node loadedgo.Node) filtermodel.ExprID {
		if isMissing(node) {
			return 0
		}
		entry := filtermodel.Expression{Pos: syntaxPosition(node), Syntax: syntaxName(node)}
		if typed, ok := node.Case().(interface {
			UseType() loadedgo.GoType
			UseConstant() loadedgo.Constant
		}); ok {
			entry.Type, entry.Constant = typeID(typed.UseType()), indexConstant(typed.UseConstant())
		}
		switch e := node.Case().(type) {
		case loadedgo.ParenExpr:
			entry.Form = filtermodel.NewExprFormParenthesized(filtermodel.Parenthesized{Inner: expr(e.Operand)})
		case loadedgo.Ident:
			entry.Form = filtermodel.NewExprFormIdentifier(filtermodel.Identifier{Name: e.Name, Object: supportedgo.ObjectID(e.Object)})
		case loadedgo.UnaryExpr:
			entry.Form = filtermodel.NewExprFormUnaryExpr(filtermodel.UnaryExpr{Operator: e.Operator, Operand: expr(e.Operand)})
		case loadedgo.BinaryExpr:
			entry.Form = filtermodel.NewExprFormBinaryExpr(filtermodel.BinaryExpr{Operator: e.Operator, Left: expr(e.Left), Right: expr(e.Right)})
		case loadedgo.SelectorExpr:
			entry.Form = filtermodel.NewExprFormSelectorExpr(filtermodel.SelectorExpr{Base: expr(e.Base), Object: supportedgo.ObjectID(e.Object), Selection: selection(e.Selection)})
		case loadedgo.CompositeLit:
			entry.Form = filtermodel.NewExprFormCompositeExpr(filtermodel.CompositeExpr{Elements: exprs(listSlice(e.Elts))})
		case loadedgo.KeyValueExpr:
			keyed := filtermodel.KeyedExpr{Value: expr(e.Value)}
			if key, ok := e.Key.Case().(loadedgo.Ident); ok {
				keyed.Name = key.Name
			}
			entry.Form = filtermodel.NewExprFormKeyedExpr(keyed)
		case loadedgo.CallExpr:
			call := filtermodel.CallExpr{Args: exprs(listSlice(e.Args)), Ellipsis: e.EllipsisPos != 0, Conversion: isTypeSyntax(e.Fun)}
			switch target := callBase(e.Fun).Case().(type) {
			case loadedgo.Ident:
				call.Object = supportedgo.ObjectID(target.Object)
			case loadedgo.SelectorExpr:
				call.Object, call.Selection = supportedgo.ObjectID(target.Object), selection(target.Selection)
				if call.Selection.Kind == filtermodel.MethodValue {
					call.Receiver = expr(target.Base)
				}
			}
			entry.Form = filtermodel.NewExprFormCallExpr(call)
		default:
			// Constant-valued forms are handled by validation in context.
			entry.Form = filtermodel.NewExprFormUnsupportedExpr(filtermodel.UnsupportedExpr{})
		}
		id := filtermodel.ExprID(len(*expressions))
		*expressions = append(*expressions, entry)
		return id
	}
	binding := func(node loadedgo.Node) filtermodel.Binding {
		id, ok := node.Case().(loadedgo.Ident)
		entry := filtermodel.Binding{Pos: syntaxPosition(node), Identifier: ok}
		if ok && id.Definition {
			entry.Object = supportedgo.ObjectID(id.Object)
		}
		return entry
	}
	var stmt func(loadedgo.Node) filtermodel.StmtID
	block := func(nodes []loadedgo.Node) lean.Array[filtermodel.StmtID] {
		ids := make([]filtermodel.StmtID, 0, len(nodes))
		for _, node := range nodes {
			ids = append(ids, stmt(node))
		}
		return lean.ArrayFromSlice(ids)
	}
	stmt = func(node loadedgo.Node) filtermodel.StmtID {
		entry := filtermodel.Statement{Pos: syntaxPosition(node)}
		switch s := node.Case().(type) {
		case loadedgo.ReturnStmt:
			entry.Form = filtermodel.NewStmtFormReturnStmt(filtermodel.ReturnStmt{Values: exprs(listSlice(s.Results))})
		case loadedgo.IfStmt:
			branch := filtermodel.IfStmt{HasInitializer: !isMissing(s.Init), Condition: expr(s.Cond), Then: block(listSlice(s.Body.Case().(loadedgo.BlockStmt).List))}
			switch other := s.Else.Case().(type) {
			case loadedgo.BlockStmt:
				branch.Else = block(listSlice(other.List))
			case loadedgo.Missing:
			default:
				branch.Else = block([]loadedgo.Node{s.Else})
			}
			entry.Form = filtermodel.NewStmtFormIfStmt(branch)
		case loadedgo.TypeSwitchStmt:
			match := filtermodel.SwitchStmt{}
			if sel, ok := caseSelector(s); ok {
				target := selection(sel.Selection)
				if target.Kind == filtermodel.MethodValue && target.Direct {
					match.CaseMethod, match.Receiver = target.Object, expr(sel.Base)
				}
			}
			var cases []filtermodel.SwitchClause
			for _, node := range listSlice(s.Body.Case().(loadedgo.BlockStmt).List) {
				clause, ok := node.Case().(loadedgo.CaseClause)
				if !ok {
					cases = append(cases, filtermodel.SwitchClause{Pos: syntaxPosition(node)})
					continue
				}
				arm := filtermodel.SwitchClause{Pos: syntaxPosition(node), Count: len(listSlice(clause.List)), Body: block(listSlice(clause.Body))}
				arm.Binding = supportedgo.ObjectID(clause.ImplicitObject)
				if arm.Count == 1 {
					arm.Variant = namedTypeObject(listSlice(clause.List)[0])
				}
				cases = append(cases, arm)
			}
			match.Cases = lean.ArrayFromSlice(cases)
			entry.Form = filtermodel.NewStmtFormSwitchStmt(match)
		case loadedgo.ForStmt, loadedgo.RangeStmt:
			entry.Form = filtermodel.NewStmtFormLoopStmt(filtermodel.LoopStmt{})
		case loadedgo.AssignStmt:
			decl := filtermodel.ShortDecl{ValidForm: s.Short && s.Individual}
			if decl.ValidForm {
				var names []filtermodel.Binding
				for _, name := range listSlice(s.Lhs) {
					names = append(names, binding(name))
				}
				decl.Names, decl.Values = lean.ArrayFromSlice(names), exprs(listSlice(s.Rhs))
			}
			entry.Form = filtermodel.NewStmtFormShortDecl(decl)
		case loadedgo.DeclStmt:
			d, ok := s.Decl.Case().(loadedgo.GenDecl)
			decl := filtermodel.VarDecl{ValidForm: ok && d.Tok == "var" && len(listSlice(d.Specs)) == 1}
			if decl.ValidForm {
				v := listSlice(d.Specs)[0].Case().(loadedgo.ValueSpec)
				var names []filtermodel.Binding
				for _, name := range listSlice(v.Names) {
					names = append(names, binding(name))
				}
				decl.Names, decl.Values = lean.ArrayFromSlice(names), exprs(listSlice(v.Values))
				if v.Values.IsEmpty() && len(listSlice(v.Names)) == 1 {
					decl.ZeroType, decl.ZeroTypePos = typeID(listSlice(v.Names)[0].Case().(loadedgo.Ident).Type), syntaxPosition(listSlice(d.Specs)[0])
				}
			}
			entry.Form = filtermodel.NewStmtFormVarDecl(decl)
		default:
			entry.Form = filtermodel.NewStmtFormUnsupportedStmt(filtermodel.UnsupportedStmt{Syntax: syntaxName(node)})
		}
		id := filtermodel.StmtID(len(*statements))
		*statements = append(*statements, entry)
		return id
	}
	return block(body)
}

func caseSelector(stmt loadedgo.TypeSwitchStmt) (loadedgo.SelectorExpr, bool) {
	if !isMissing(stmt.Init) {
		return loadedgo.SelectorExpr{}, false
	}
	var expression loadedgo.Node
	switch assign := stmt.Assign.Case().(type) {
	case loadedgo.AssignStmt:
		rhs := listSlice(assign.Rhs)
		if !assign.Short || len(rhs) != 1 {
			return loadedgo.SelectorExpr{}, false
		}
		expression = rhs[0]
	case loadedgo.ExprStmt:
		expression = assign.Operand
	default:
		return loadedgo.SelectorExpr{}, false
	}
	assertion, ok := expression.Case().(loadedgo.TypeAssertExpr)
	if !ok {
		return loadedgo.SelectorExpr{}, false
	}
	call, ok := assertion.Operand.Case().(loadedgo.CallExpr)
	if !ok || !call.Args.IsEmpty() {
		return loadedgo.SelectorExpr{}, false
	}
	selector, ok := call.Fun.Case().(loadedgo.SelectorExpr)
	return selector, ok
}

func callBase(e loadedgo.Node) loadedgo.Node {
	for {
		switch node := e.Case().(type) {
		case loadedgo.ParenExpr:
			e = node.Operand
		case loadedgo.IndexExpr:
			e = node.Operand
		case loadedgo.IndexListExpr:
			e = node.Operand
		default:
			return e
		}
	}
}
