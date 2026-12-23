package sourcefacts

import lg "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"

// Walk visits a syntax tree in source field order. Return false to skip a subtree.
func Walk(root lg.Node, visit func(lg.Node) bool) {
	if !visit(root) {
		return
	}
	switch n := root.Case().(type) {
	case lg.CommentGroup:
		for _, child := range Items(n.List) {
			Walk(child, visit)
		}
	case lg.Field:
		Walk(n.Doc, visit)
		for _, child := range Items(n.Names) {
			Walk(child, visit)
		}
		Walk(n.TypeSyntax, visit)
		Walk(n.Tag, visit)
		Walk(n.Comment, visit)
	case lg.FieldList:
		for _, child := range Items(n.List) {
			Walk(child, visit)
		}
	case lg.Ellipsis:
		Walk(n.Elt, visit)
	case lg.FuncLit:
		Walk(n.TypeSyntax, visit)
		Walk(n.Body, visit)
	case lg.CompositeLit:
		Walk(n.TypeSyntax, visit)
		for _, child := range Items(n.Elts) {
			Walk(child, visit)
		}
	case lg.ParenExpr:
		Walk(n.Operand, visit)
	case lg.SelectorExpr:
		Walk(n.Base, visit)
		Walk(n.Selector, visit)
	case lg.IndexExpr:
		Walk(n.Operand, visit)
		Walk(n.Index, visit)
	case lg.IndexListExpr:
		Walk(n.Operand, visit)
		for _, child := range Items(n.Indices) {
			Walk(child, visit)
		}
	case lg.SliceExpr:
		Walk(n.Operand, visit)
		Walk(n.Low, visit)
		Walk(n.High, visit)
		Walk(n.Max, visit)
	case lg.TypeAssertExpr:
		Walk(n.Operand, visit)
		Walk(n.TypeSyntax, visit)
	case lg.CallExpr:
		Walk(n.Fun, visit)
		for _, child := range Items(n.Args) {
			Walk(child, visit)
		}
	case lg.StarExpr:
		Walk(n.Operand, visit)
	case lg.UnaryExpr:
		Walk(n.Operand, visit)
	case lg.BinaryExpr:
		Walk(n.Left, visit)
		Walk(n.Right, visit)
	case lg.KeyValueExpr:
		Walk(n.Key, visit)
		Walk(n.Value, visit)
	case lg.ArrayType:
		Walk(n.Len, visit)
		Walk(n.Elt, visit)
	case lg.StructType:
		Walk(n.Fields, visit)
	case lg.FuncType:
		Walk(n.TypeParams, visit)
		Walk(n.Params, visit)
		Walk(n.Results, visit)
	case lg.InterfaceType:
		Walk(n.Methods, visit)
	case lg.MapType:
		Walk(n.Key, visit)
		Walk(n.Value, visit)
	case lg.ChanType:
		Walk(n.Value, visit)
	case lg.DeclStmt:
		Walk(n.Decl, visit)
	case lg.LabeledStmt:
		Walk(n.Label, visit)
		Walk(n.Stmt, visit)
	case lg.ExprStmt:
		Walk(n.Operand, visit)
	case lg.SendStmt:
		Walk(n.Chan, visit)
		Walk(n.Value, visit)
	case lg.IncDecStmt:
		Walk(n.Operand, visit)
	case lg.AssignStmt:
		for _, child := range Items(n.Lhs) {
			Walk(child, visit)
		}
		for _, child := range Items(n.Rhs) {
			Walk(child, visit)
		}
	case lg.GoStmt:
		Walk(n.Call, visit)
	case lg.DeferStmt:
		Walk(n.Call, visit)
	case lg.ReturnStmt:
		for _, child := range Items(n.Results) {
			Walk(child, visit)
		}
	case lg.BranchStmt:
		Walk(n.Label, visit)
	case lg.BlockStmt:
		for _, child := range Items(n.List) {
			Walk(child, visit)
		}
	case lg.IfStmt:
		Walk(n.Init, visit)
		Walk(n.Cond, visit)
		Walk(n.Body, visit)
		Walk(n.Else, visit)
	case lg.CaseClause:
		for _, child := range Items(n.List) {
			Walk(child, visit)
		}
		for _, child := range Items(n.Body) {
			Walk(child, visit)
		}
	case lg.SwitchStmt:
		Walk(n.Init, visit)
		Walk(n.Tag, visit)
		Walk(n.Body, visit)
	case lg.TypeSwitchStmt:
		Walk(n.Init, visit)
		Walk(n.Assign, visit)
		Walk(n.Body, visit)
	case lg.CommClause:
		Walk(n.Comm, visit)
		for _, child := range Items(n.Body) {
			Walk(child, visit)
		}
	case lg.SelectStmt:
		Walk(n.Body, visit)
	case lg.ForStmt:
		Walk(n.Init, visit)
		Walk(n.Cond, visit)
		Walk(n.Post, visit)
		Walk(n.Body, visit)
	case lg.RangeStmt:
		Walk(n.Key, visit)
		Walk(n.Value, visit)
		Walk(n.Operand, visit)
		Walk(n.Body, visit)
	case lg.ImportSpec:
		Walk(n.Doc, visit)
		Walk(n.Name, visit)
		Walk(n.Path, visit)
		Walk(n.Comment, visit)
	case lg.ValueSpec:
		Walk(n.Doc, visit)
		for _, child := range Items(n.Names) {
			Walk(child, visit)
		}
		Walk(n.TypeSyntax, visit)
		for _, child := range Items(n.Values) {
			Walk(child, visit)
		}
		Walk(n.Comment, visit)
	case lg.TypeSpec:
		Walk(n.Doc, visit)
		Walk(n.Name, visit)
		Walk(n.TypeParams, visit)
		Walk(n.TypeSyntax, visit)
		Walk(n.Comment, visit)
	case lg.GenDecl:
		Walk(n.Doc, visit)
		for _, child := range Items(n.Specs) {
			Walk(child, visit)
		}
	case lg.FuncDecl:
		Walk(n.Doc, visit)
		Walk(n.Recv, visit)
		Walk(n.Name, visit)
		Walk(n.TypeSyntax, visit)
		Walk(n.Body, visit)
	case lg.File:
		Walk(n.Doc, visit)
		Walk(n.Name, visit)
		for _, child := range Items(n.Decls) {
			Walk(child, visit)
		}
		for _, child := range Items(n.Comments) {
			Walk(child, visit)
		}
	case lg.UnsupportedSyntax:
		for _, child := range Items(n.Children) {
			Walk(child, visit)
		}
	}
}
