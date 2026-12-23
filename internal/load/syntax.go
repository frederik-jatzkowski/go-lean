package load

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"

	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/filter/model"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/supportedgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
	"golang.org/x/tools/go/packages"
)

func readBody(p *packages.Package, body []ast.Stmt, objectID func(types.Object) supportedgo.ObjectID, typeID func(types.Type) filtermodel.TypeID,
	expressions *[]filtermodel.Expression, statements *[]filtermodel.Statement,
) lean.Array[filtermodel.StmtID] {
	position := func(pos token.Pos) string { return p.Fset.PositionFor(pos, false).String() }
	info := p.TypesInfo
	selection := func(sel *types.Selection) filtermodel.Selection {
		if sel == nil {
			return filtermodel.Selection{}
		}
		var kind filtermodel.SelectionKind
		switch sel.Kind() {
		case types.FieldVal:
			kind = filtermodel.FieldValue
		case types.MethodVal:
			kind = filtermodel.MethodValue
		case types.MethodExpr:
			kind = filtermodel.MethodExpression
		default:
			// A non-direct selection is rejected by the receiver and field
			// checks rather than being mistaken for a package-qualified name.
			return filtermodel.Selection{Kind: filtermodel.UnknownSelection}
		}
		return filtermodel.Selection{Kind: kind, Receiver: typeID(sel.Recv()),
			Object: objectID(sel.Obj()), Direct: !sel.Indirect() && len(sel.Index()) == 1}
	}
	var expr func(ast.Expr) filtermodel.ExprID
	exprs := func(nodes []ast.Expr) lean.Array[filtermodel.ExprID] {
		ids := make([]filtermodel.ExprID, 0, len(nodes))
		for _, node := range nodes {
			ids = append(ids, expr(node))
		}
		return lean.ArrayFromSlice(ids)
	}
	expr = func(node ast.Expr) filtermodel.ExprID {
		if node == nil {
			return 0
		}
		entry := filtermodel.Expression{Pos: position(node.Pos()), Syntax: fmt.Sprintf("%T", node), Type: typeID(info.TypeOf(node)), Constant: constantValue(info.Types[node].Value)}
		switch e := node.(type) {
		case *ast.ParenExpr:
			entry.Form = filtermodel.NewExprFormParenthesized(filtermodel.Parenthesized{Inner: expr(e.X)})
		case *ast.Ident:
			entry.Form = filtermodel.NewExprFormIdentifier(filtermodel.Identifier{Name: e.Name, Object: objectID(info.Uses[e])})
		case *ast.UnaryExpr:
			entry.Form = filtermodel.NewExprFormUnaryExpr(filtermodel.UnaryExpr{Operator: e.Op.String(), Operand: expr(e.X)})
		case *ast.BinaryExpr:
			entry.Form = filtermodel.NewExprFormBinaryExpr(filtermodel.BinaryExpr{Operator: e.Op.String(), Left: expr(e.X), Right: expr(e.Y)})
		case *ast.SelectorExpr:
			entry.Form = filtermodel.NewExprFormSelectorExpr(filtermodel.SelectorExpr{Base: expr(e.X), Object: objectID(info.Uses[e.Sel]), Selection: selection(info.Selections[e])})
		case *ast.CompositeLit:
			entry.Form = filtermodel.NewExprFormCompositeExpr(filtermodel.CompositeExpr{Elements: exprs(e.Elts)})
		case *ast.KeyValueExpr:
			keyed := filtermodel.KeyedExpr{Value: expr(e.Value)}
			if key, ok := e.Key.(*ast.Ident); ok {
				keyed.Name = key.Name
			}
			entry.Form = filtermodel.NewExprFormKeyedExpr(keyed)
		case *ast.CallExpr:
			call := filtermodel.CallExpr{Args: exprs(e.Args), Ellipsis: e.Ellipsis.IsValid(), Conversion: info.Types[e.Fun].IsType()}
			switch target := callBase(e.Fun).(type) {
			case *ast.Ident:
				call.Object = objectID(info.Uses[target])
			case *ast.SelectorExpr:
				call.Object, call.Selection = objectID(info.Uses[target.Sel]), selection(info.Selections[target])
				if call.Selection.Kind == filtermodel.MethodValue {
					call.Receiver = expr(target.X)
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
	binding := func(node ast.Expr) filtermodel.Binding {
		id, ok := node.(*ast.Ident)
		entry := filtermodel.Binding{Pos: position(node.Pos()), Identifier: ok}
		if ok {
			entry.Object = objectID(info.Defs[id])
		}
		return entry
	}
	var stmt func(ast.Stmt) filtermodel.StmtID
	block := func(nodes []ast.Stmt) lean.Array[filtermodel.StmtID] {
		ids := make([]filtermodel.StmtID, 0, len(nodes))
		for _, node := range nodes {
			ids = append(ids, stmt(node))
		}
		return lean.ArrayFromSlice(ids)
	}
	stmt = func(node ast.Stmt) filtermodel.StmtID {
		entry := filtermodel.Statement{Pos: position(node.Pos())}
		switch s := node.(type) {
		case *ast.ReturnStmt:
			entry.Form = filtermodel.NewStmtFormReturnStmt(filtermodel.ReturnStmt{Values: exprs(s.Results)})
		case *ast.IfStmt:
			branch := filtermodel.IfStmt{HasInitializer: s.Init != nil, Condition: expr(s.Cond), Then: block(s.Body.List)}
			switch other := s.Else.(type) {
			case *ast.IfStmt:
				branch.Else = block([]ast.Stmt{other})
			case *ast.BlockStmt:
				branch.Else = block(other.List)
			case nil:
			default:
				branch.Else = block([]ast.Stmt{other})
			}
			entry.Form = filtermodel.NewStmtFormIfStmt(branch)
		case *ast.TypeSwitchStmt:
			match := filtermodel.SwitchStmt{}
			if sel := caseSelector(s); sel != nil {
				target := selection(info.Selections[sel])
				if target.Kind == filtermodel.MethodValue && target.Direct {
					match.CaseMethod, match.Receiver = target.Object, expr(sel.X)
				}
			}
			var cases []filtermodel.SwitchClause
			for _, node := range s.Body.List {
				clause, ok := node.(*ast.CaseClause)
				if !ok {
					cases = append(cases, filtermodel.SwitchClause{Pos: position(node.Pos())})
					continue
				}
				arm := filtermodel.SwitchClause{Pos: position(clause.Pos()), Count: len(clause.List), Body: block(clause.Body)}
				arm.Binding = objectID(info.Implicits[clause])
				if arm.Count == 1 {
					if typ, ok := types.Unalias(info.TypeOf(clause.List[0])).(*types.Named); ok {
						arm.Variant = objectID(typ.Obj())
					}
				}
				cases = append(cases, arm)
			}
			match.Cases = lean.ArrayFromSlice(cases)
			entry.Form = filtermodel.NewStmtFormSwitchStmt(match)
		case *ast.ForStmt, *ast.RangeStmt:
			entry.Form = filtermodel.NewStmtFormLoopStmt(filtermodel.LoopStmt{})
		case *ast.AssignStmt:
			decl := filtermodel.ShortDecl{ValidForm: s.Tok == token.DEFINE && len(s.Lhs) == len(s.Rhs)}
			if decl.ValidForm {
				var names []filtermodel.Binding
				for _, name := range s.Lhs {
					names = append(names, binding(name))
				}
				decl.Names, decl.Values = lean.ArrayFromSlice(names), exprs(s.Rhs)
			}
			entry.Form = filtermodel.NewStmtFormShortDecl(decl)
		case *ast.DeclStmt:
			d, ok := s.Decl.(*ast.GenDecl)
			decl := filtermodel.VarDecl{ValidForm: ok && d.Tok == token.VAR && len(d.Specs) == 1}
			if decl.ValidForm {
				v := d.Specs[0].(*ast.ValueSpec)
				var names []filtermodel.Binding
				for _, name := range v.Names {
					names = append(names, binding(name))
				}
				decl.Names, decl.Values = lean.ArrayFromSlice(names), exprs(v.Values)
				if len(v.Values) == 0 && len(v.Names) == 1 {
					decl.ZeroType, decl.ZeroTypePos = typeID(info.Defs[v.Names[0]].Type()), position(v.Pos())
				}
			}
			entry.Form = filtermodel.NewStmtFormVarDecl(decl)
		default:
			entry.Form = filtermodel.NewStmtFormUnsupportedStmt(filtermodel.UnsupportedStmt{Syntax: fmt.Sprintf("%T", node)})
		}
		id := filtermodel.StmtID(len(*statements))
		*statements = append(*statements, entry)
		return id
	}
	return block(body)
}

func caseSelector(stmt *ast.TypeSwitchStmt) *ast.SelectorExpr {
	if stmt.Init != nil {
		return nil
	}
	var expr ast.Expr
	switch assign := stmt.Assign.(type) {
	case *ast.AssignStmt:
		if assign.Tok != token.DEFINE || len(assign.Rhs) != 1 {
			return nil
		}
		expr = assign.Rhs[0]
	case *ast.ExprStmt:
		expr = assign.X
	default:
		return nil
	}
	assertion, ok := expr.(*ast.TypeAssertExpr)
	if !ok {
		return nil
	}
	call, ok := assertion.X.(*ast.CallExpr)
	if !ok || len(call.Args) != 0 {
		return nil
	}
	selector, _ := call.Fun.(*ast.SelectorExpr)
	return selector
}

func callBase(e ast.Expr) ast.Expr {
	for {
		switch node := e.(type) {
		case *ast.ParenExpr:
			e = node.X
		case *ast.IndexExpr:
			e = node.X
		case *ast.IndexListExpr:
			e = node.X
		default:
			return e
		}
	}
}
