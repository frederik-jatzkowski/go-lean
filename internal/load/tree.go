package load

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"path/filepath"
	"reflect"

	corebuild "github.com/frederik-jatzkowski/go-lean/internal/core/build"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
	"golang.org/x/tools/go/packages"
)

type syntaxLoader struct {
	pkg       *packages.Package
	generated *ast.File
	objectID  func(types.Object) uint
	typeID    func(types.Type) uint
	typeCache *loadedTypeCache
}

func readNodes[N ast.Node](l syntaxLoader, nodes []N) lean.List[loadedgo.Node] {
	var list lean.List[loadedgo.Node]
	for i := len(nodes) - 1; i >= 0; i-- {
		list = lean.Cons(l.read(nodes[i]), list)
	}
	return list
}

func (l syntaxLoader) offset(pos token.Pos) uint {
	if !pos.IsValid() {
		return 0
	}
	return uint(l.pkg.Fset.PositionFor(pos, false).Offset) + 1
}

func (l syntaxLoader) read(root ast.Node) loadedgo.Node {
	if root == nil {
		return loadedgo.MakeMissing()
	}
	valueOf := reflect.ValueOf(root)
	if valueOf.Kind() == reflect.Pointer && valueOf.IsNil() {
		return loadedgo.MakeMissing()
	}
	start := l.pkg.Fset.PositionFor(root.Pos(), false)
	end := l.pkg.Fset.PositionFor(root.End(), false)
	path := start.Filename
	if absolute, err := filepath.Abs(path); err == nil {
		path = absolute
	}
	span := lean.Some(corebuild.SourceSpan{Path: path, Start: uint(start.Offset), End: uint(end.Offset), Line: uint(start.Line), Column: uint(start.Column)})
	info := l.pkg.TypesInfo
	var typ types.Type
	var value types.TypeAndValue
	if expr, ok := root.(ast.Expr); ok {
		typ = info.TypeOf(expr)
		value = info.Types[expr]
	}
	switch n := root.(type) {
	case *ast.Comment:
		return loadedgo.NewNodeComment(loadedgo.Comment{
			Span:  span,
			Slash: l.offset(n.Slash),
			Text:  n.Text,
		})
	case *ast.CommentGroup:
		return loadedgo.NewNodeCommentGroup(loadedgo.CommentGroup{
			Span: span,
			List: readNodes(l, n.List),
		})
	case *ast.Field:
		return loadedgo.NewNodeField(loadedgo.Field{
			Span:           span,
			Doc:            l.read(n.Doc),
			Names:          readNodes(l, n.Names),
			TypeSyntax:     l.read(n.Type),
			Tag:            l.read(n.Tag),
			Comment:        l.read(n.Comment),
			ImplicitObject: l.objectID(info.Implicits[n]),
		})
	case *ast.FieldList:
		return loadedgo.NewNodeFieldList(loadedgo.FieldList{
			Span:    span,
			Opening: l.offset(n.Opening),
			List:    readNodes(l, n.List),
			Closing: l.offset(n.Closing),
		})
	case *ast.BadExpr:
		return loadedgo.NewNodeBadExpr(loadedgo.BadExpr{
			Span:     span,
			From:     l.offset(n.From),
			To:       l.offset(n.To),
			Type:     l.readType(typ),
			Constant: constantValue(value.Value),
			IsType:   value.IsType(),
		})
	case *ast.Ident:
		return loadedgo.NewNodeIdent(loadedgo.Ident{
			Span:             span,
			NamePos:          l.offset(n.NamePos),
			Name:             n.Name,
			Type:             l.readType(typ),
			Constant:         constantValue(value.Value),
			IsType:           value.IsType(),
			Object:           l.objectID(info.ObjectOf(n)),
			Definition:       info.Defs[n] != nil,
			TypeArguments:    l.readTypeList(info.Instances[n].TypeArgs),
			InstantiatedType: l.readType(info.Instances[n].Type),
		})
	case *ast.Ellipsis:
		return loadedgo.NewNodeEllipsis(loadedgo.Ellipsis{
			Span:        span,
			EllipsisPos: l.offset(n.Ellipsis),
			Elt:         l.read(n.Elt),
			Type:        l.readType(typ),
			Constant:    constantValue(value.Value),
			IsType:      value.IsType(),
		})
	case *ast.BasicLit:
		return loadedgo.NewNodeBasicLit(loadedgo.BasicLit{
			Span:     span,
			ValuePos: l.offset(n.ValuePos),
			ValueEnd: l.offset(n.ValueEnd),
			Kind:     n.Kind.String(),
			Text:     n.Value,
			Type:     l.readType(typ),
			Constant: constantValue(value.Value),
			IsType:   value.IsType(),
		})
	case *ast.FuncLit:
		return loadedgo.NewNodeFuncLit(loadedgo.FuncLit{
			Span:       span,
			TypeSyntax: l.read(n.Type),
			Body:       l.read(n.Body),
			Type:       l.readType(typ),
			Constant:   constantValue(value.Value),
			IsType:     value.IsType(),
		})
	case *ast.CompositeLit:
		return loadedgo.NewNodeCompositeLit(loadedgo.CompositeLit{
			Span:       span,
			TypeSyntax: l.read(n.Type),
			Lbrace:     l.offset(n.Lbrace),
			Elts:       readNodes(l, n.Elts),
			Rbrace:     l.offset(n.Rbrace),
			Type:       l.readType(typ),
			Constant:   constantValue(value.Value),
			IsType:     value.IsType(),
		})
	case *ast.ParenExpr:
		return loadedgo.NewNodeParenExpr(loadedgo.ParenExpr{
			Span:     span,
			Lparen:   l.offset(n.Lparen),
			Operand:  l.read(n.X),
			Rparen:   l.offset(n.Rparen),
			Type:     l.readType(typ),
			Constant: constantValue(value.Value),
			IsType:   value.IsType(),
		})
	case *ast.SelectorExpr:
		return loadedgo.NewNodeSelectorExpr(loadedgo.SelectorExpr{
			Span:      span,
			Base:      l.read(n.X),
			Selector:  l.read(n.Sel),
			Type:      l.readType(typ),
			Constant:  constantValue(value.Value),
			IsType:    value.IsType(),
			Object:    l.objectID(info.Uses[n.Sel]),
			Selection: l.readSelection(info.Selections[n]),
		})
	case *ast.IndexExpr:
		return loadedgo.NewNodeIndexExpr(loadedgo.IndexExpr{
			Span:     span,
			Operand:  l.read(n.X),
			Lbrack:   l.offset(n.Lbrack),
			Index:    l.read(n.Index),
			Rbrack:   l.offset(n.Rbrack),
			Type:     l.readType(typ),
			Constant: constantValue(value.Value),
			IsType:   value.IsType(),
		})
	case *ast.IndexListExpr:
		return loadedgo.NewNodeIndexListExpr(loadedgo.IndexListExpr{
			Span:     span,
			Operand:  l.read(n.X),
			Lbrack:   l.offset(n.Lbrack),
			Indices:  readNodes(l, n.Indices),
			Rbrack:   l.offset(n.Rbrack),
			Type:     l.readType(typ),
			Constant: constantValue(value.Value),
			IsType:   value.IsType(),
		})
	case *ast.SliceExpr:
		return loadedgo.NewNodeSliceExpr(loadedgo.SliceExpr{
			Span:     span,
			Operand:  l.read(n.X),
			Lbrack:   l.offset(n.Lbrack),
			Low:      l.read(n.Low),
			High:     l.read(n.High),
			Max:      l.read(n.Max),
			Slice3:   n.Slice3,
			Rbrack:   l.offset(n.Rbrack),
			Type:     l.readType(typ),
			Constant: constantValue(value.Value),
			IsType:   value.IsType(),
		})
	case *ast.TypeAssertExpr:
		return loadedgo.NewNodeTypeAssertExpr(loadedgo.TypeAssertExpr{
			Span:       span,
			Operand:    l.read(n.X),
			Lparen:     l.offset(n.Lparen),
			TypeSyntax: l.read(n.Type),
			Rparen:     l.offset(n.Rparen),
			Type:       l.readType(typ),
			Constant:   constantValue(value.Value),
			IsType:     value.IsType(),
		})
	case *ast.CallExpr:
		return loadedgo.NewNodeCallExpr(loadedgo.CallExpr{
			Span:        span,
			Fun:         l.read(n.Fun),
			Lparen:      l.offset(n.Lparen),
			Args:        readNodes(l, n.Args),
			EllipsisPos: l.offset(n.Ellipsis),
			Rparen:      l.offset(n.Rparen),
			Type:        l.readType(typ),
			Constant:    constantValue(value.Value),
			IsType:      value.IsType(),
		})
	case *ast.StarExpr:
		return loadedgo.NewNodeStarExpr(loadedgo.StarExpr{
			Span:     span,
			Star:     l.offset(n.Star),
			Operand:  l.read(n.X),
			Type:     l.readType(typ),
			Constant: constantValue(value.Value),
			IsType:   value.IsType(),
		})
	case *ast.UnaryExpr:
		return loadedgo.NewNodeUnaryExpr(loadedgo.UnaryExpr{
			Span:        span,
			OperatorPos: l.offset(n.OpPos),
			Operator:    n.Op.String(),
			Operand:     l.read(n.X),
			Type:        l.readType(typ),
			Constant:    constantValue(value.Value),
			IsType:      value.IsType(),
		})
	case *ast.BinaryExpr:
		return loadedgo.NewNodeBinaryExpr(loadedgo.BinaryExpr{
			Span:        span,
			Left:        l.read(n.X),
			OperatorPos: l.offset(n.OpPos),
			Operator:    n.Op.String(),
			Right:       l.read(n.Y),
			Type:        l.readType(typ),
			Constant:    constantValue(value.Value),
			IsType:      value.IsType(),
		})
	case *ast.KeyValueExpr:
		return loadedgo.NewNodeKeyValueExpr(loadedgo.KeyValueExpr{
			Span:     span,
			Key:      l.read(n.Key),
			Colon:    l.offset(n.Colon),
			Value:    l.read(n.Value),
			Type:     l.readType(typ),
			Constant: constantValue(value.Value),
			IsType:   value.IsType(),
		})
	case *ast.ArrayType:
		return loadedgo.NewNodeArrayType(loadedgo.ArrayType{
			Span:     span,
			Lbrack:   l.offset(n.Lbrack),
			Len:      l.read(n.Len),
			Elt:      l.read(n.Elt),
			Type:     l.readType(typ),
			Constant: constantValue(value.Value),
			IsType:   value.IsType(),
		})
	case *ast.StructType:
		return loadedgo.NewNodeStructType(loadedgo.StructType{
			Span:       span,
			Struct:     l.offset(n.Struct),
			Fields:     l.read(n.Fields),
			Incomplete: n.Incomplete,
			Type:       l.readType(typ),
			Constant:   constantValue(value.Value),
			IsType:     value.IsType(),
		})
	case *ast.FuncType:
		return loadedgo.NewNodeFuncType(loadedgo.FuncType{
			Span:       span,
			Func:       l.offset(n.Func),
			TypeParams: l.read(n.TypeParams),
			Params:     l.read(n.Params),
			Results:    l.read(n.Results),
			Type:       l.readType(typ),
			Constant:   constantValue(value.Value),
			IsType:     value.IsType(),
		})
	case *ast.InterfaceType:
		return loadedgo.NewNodeInterfaceType(loadedgo.InterfaceType{
			Span:       span,
			Interface:  l.offset(n.Interface),
			Methods:    l.read(n.Methods),
			Incomplete: n.Incomplete,
			Type:       l.readType(typ),
			Constant:   constantValue(value.Value),
			IsType:     value.IsType(),
		})
	case *ast.MapType:
		return loadedgo.NewNodeMapType(loadedgo.MapType{
			Span:     span,
			Map:      l.offset(n.Map),
			Key:      l.read(n.Key),
			Value:    l.read(n.Value),
			Type:     l.readType(typ),
			Constant: constantValue(value.Value),
			IsType:   value.IsType(),
		})
	case *ast.ChanType:
		return loadedgo.NewNodeChanType(loadedgo.ChanType{
			Span:     span,
			Begin:    l.offset(n.Begin),
			Arrow:    l.offset(n.Arrow),
			Dir:      uint(n.Dir),
			Value:    l.read(n.Value),
			Type:     l.readType(typ),
			Constant: constantValue(value.Value),
			IsType:   value.IsType(),
		})
	case *ast.BadStmt:
		return loadedgo.NewNodeBadStmt(loadedgo.BadStmt{
			Span: span,
			From: l.offset(n.From),
			To:   l.offset(n.To),
		})
	case *ast.DeclStmt:
		return loadedgo.NewNodeDeclStmt(loadedgo.DeclStmt{
			Span: span,
			Decl: l.read(n.Decl),
		})
	case *ast.EmptyStmt:
		return loadedgo.NewNodeEmptyStmt(loadedgo.EmptyStmt{
			Span:      span,
			Semicolon: l.offset(n.Semicolon),
			Implicit:  n.Implicit,
		})
	case *ast.LabeledStmt:
		return loadedgo.NewNodeLabeledStmt(loadedgo.LabeledStmt{
			Span:  span,
			Label: l.read(n.Label),
			Colon: l.offset(n.Colon),
			Stmt:  l.read(n.Stmt),
		})
	case *ast.ExprStmt:
		return loadedgo.NewNodeExprStmt(loadedgo.ExprStmt{
			Span:    span,
			Operand: l.read(n.X),
		})
	case *ast.SendStmt:
		return loadedgo.NewNodeSendStmt(loadedgo.SendStmt{
			Span:  span,
			Chan:  l.read(n.Chan),
			Arrow: l.offset(n.Arrow),
			Value: l.read(n.Value),
		})
	case *ast.IncDecStmt:
		return loadedgo.NewNodeIncDecStmt(loadedgo.IncDecStmt{
			Span:    span,
			Operand: l.read(n.X),
			TokPos:  l.offset(n.TokPos),
			Tok:     n.Tok.String(),
		})
	case *ast.AssignStmt:
		return loadedgo.NewNodeAssignStmt(loadedgo.AssignStmt{
			Span:       span,
			Lhs:        readNodes(l, n.Lhs),
			TokPos:     l.offset(n.TokPos),
			Tok:        n.Tok.String(),
			Rhs:        readNodes(l, n.Rhs),
			Short:      n.Tok == token.DEFINE,
			Individual: len(n.Lhs) == len(n.Rhs),
		})
	case *ast.GoStmt:
		return loadedgo.NewNodeGoStmt(loadedgo.GoStmt{
			Span: span,
			Go:   l.offset(n.Go),
			Call: l.read(n.Call),
		})
	case *ast.DeferStmt:
		return loadedgo.NewNodeDeferStmt(loadedgo.DeferStmt{
			Span:  span,
			Defer: l.offset(n.Defer),
			Call:  l.read(n.Call),
		})
	case *ast.ReturnStmt:
		return loadedgo.NewNodeReturnStmt(loadedgo.ReturnStmt{
			Span:    span,
			Return:  l.offset(n.Return),
			Results: readNodes(l, n.Results),
		})
	case *ast.BranchStmt:
		return loadedgo.NewNodeBranchStmt(loadedgo.BranchStmt{
			Span:   span,
			TokPos: l.offset(n.TokPos),
			Tok:    n.Tok.String(),
			Label:  l.read(n.Label),
		})
	case *ast.BlockStmt:
		return loadedgo.NewNodeBlockStmt(loadedgo.BlockStmt{
			Span:   span,
			Lbrace: l.offset(n.Lbrace),
			List:   readNodes(l, n.List),
			Rbrace: l.offset(n.Rbrace),
		})
	case *ast.IfStmt:
		return loadedgo.NewNodeIfStmt(loadedgo.IfStmt{
			Span:           span,
			If:             l.offset(n.If),
			Init:           l.read(n.Init),
			Cond:           l.read(n.Cond),
			Body:           l.read(n.Body),
			Else:           l.read(n.Else),
			HasInitializer: n.Init != nil,
		})
	case *ast.CaseClause:
		return loadedgo.NewNodeCaseClause(loadedgo.CaseClause{
			Span:           span,
			Case:           l.offset(n.Case),
			List:           readNodes(l, n.List),
			Colon:          l.offset(n.Colon),
			Body:           readNodes(l, n.Body),
			ImplicitObject: l.objectID(info.Implicits[n]),
		})
	case *ast.SwitchStmt:
		return loadedgo.NewNodeSwitchStmt(loadedgo.SwitchStmt{
			Span:   span,
			Switch: l.offset(n.Switch),
			Init:   l.read(n.Init),
			Tag:    l.read(n.Tag),
			Body:   l.read(n.Body),
		})
	case *ast.TypeSwitchStmt:
		return loadedgo.NewNodeTypeSwitchStmt(loadedgo.TypeSwitchStmt{
			Span:   span,
			Switch: l.offset(n.Switch),
			Init:   l.read(n.Init),
			Assign: l.read(n.Assign),
			Body:   l.read(n.Body),
		})
	case *ast.CommClause:
		return loadedgo.NewNodeCommClause(loadedgo.CommClause{
			Span:  span,
			Case:  l.offset(n.Case),
			Comm:  l.read(n.Comm),
			Colon: l.offset(n.Colon),
			Body:  readNodes(l, n.Body),
		})
	case *ast.SelectStmt:
		return loadedgo.NewNodeSelectStmt(loadedgo.SelectStmt{
			Span:   span,
			Select: l.offset(n.Select),
			Body:   l.read(n.Body),
		})
	case *ast.ForStmt:
		return loadedgo.NewNodeForStmt(loadedgo.ForStmt{
			Span: span,
			For:  l.offset(n.For),
			Init: l.read(n.Init),
			Cond: l.read(n.Cond),
			Post: l.read(n.Post),
			Body: l.read(n.Body),
		})
	case *ast.RangeStmt:
		return loadedgo.NewNodeRangeStmt(loadedgo.RangeStmt{
			Span:    span,
			For:     l.offset(n.For),
			Key:     l.read(n.Key),
			Value:   l.read(n.Value),
			TokPos:  l.offset(n.TokPos),
			Tok:     n.Tok.String(),
			Range:   l.offset(n.Range),
			Operand: l.read(n.X),
			Body:    l.read(n.Body),
		})
	case *ast.ImportSpec:
		return loadedgo.NewNodeImportSpec(loadedgo.ImportSpec{
			Span:           span,
			Doc:            l.read(n.Doc),
			Name:           l.read(n.Name),
			Path:           l.read(n.Path),
			Comment:        l.read(n.Comment),
			EndPos:         l.offset(n.EndPos),
			ImplicitObject: l.objectID(info.Implicits[n]),
		})
	case *ast.ValueSpec:
		return loadedgo.NewNodeValueSpec(loadedgo.ValueSpec{
			Span:       span,
			Doc:        l.read(n.Doc),
			Names:      readNodes(l, n.Names),
			TypeSyntax: l.read(n.Type),
			Values:     readNodes(l, n.Values),
			Comment:    l.read(n.Comment),
		})
	case *ast.TypeSpec:
		return loadedgo.NewNodeTypeSpec(loadedgo.TypeSpec{
			Span:       span,
			Doc:        l.read(n.Doc),
			Name:       l.read(n.Name),
			TypeParams: l.read(n.TypeParams),
			Assign:     l.offset(n.Assign),
			TypeSyntax: l.read(n.Type),
			Comment:    l.read(n.Comment),
		})
	case *ast.BadDecl:
		return loadedgo.NewNodeBadDecl(loadedgo.BadDecl{
			Span: span,
			From: l.offset(n.From),
			To:   l.offset(n.To),
		})
	case *ast.GenDecl:
		return loadedgo.NewNodeGenDecl(loadedgo.GenDecl{
			Span:   span,
			Doc:    l.read(n.Doc),
			TokPos: l.offset(n.TokPos),
			Tok:    n.Tok.String(),
			Lparen: l.offset(n.Lparen),
			Specs:  readNodes(l, n.Specs),
			Rparen: l.offset(n.Rparen),
		})
	case *ast.FuncDecl:
		fn, _ := info.Defs[n.Name].(*types.Func)
		sig := fn.Signature()
		typ := fn.Type()
		return loadedgo.NewNodeFuncDecl(loadedgo.FuncDecl{
			Span:          span,
			Doc:           l.read(n.Doc),
			Recv:          l.read(n.Recv),
			Name:          l.read(n.Name),
			TypeSyntax:    l.read(n.Type),
			Body:          l.read(n.Body),
			Type:          l.readType(typ),
			Object:        l.objectID(fn),
			Generic:       sig.TypeParams().Len() != 0,
			Variadic:      sig.Variadic(),
			HasBody:       n.Body != nil,
			HasReceiver:   sig.Recv() != nil,
			ValueReceiver: valueReceiver(sig.Recv()),
			ResultCount:   uint(sig.Results().Len()),
			NamedResult:   sig.Results().Len() == 1 && sig.Results().At(0).Name() != "",
		})
	case *ast.File:
		return loadedgo.NewNodeFile(loadedgo.File{
			Span:      span,
			Doc:       l.read(n.Doc),
			Package:   l.offset(n.Package),
			Name:      l.read(n.Name),
			Decls:     readNodes(l, n.Decls),
			FileStart: l.offset(n.FileStart),
			FileEnd:   l.offset(n.FileEnd),
			Comments:  readNodes(l, n.Comments),
			GoVersion: n.GoVersion,
			Generated: n == l.generated,
		})
	case *ast.Directive:
		return loadedgo.NewNodeDirective(loadedgo.Directive{
			Span: span,
			Tool: n.Tool, Name: n.Name, Args: n.Args, Slash: l.offset(n.Slash), ArgsPos: l.offset(n.ArgsPos),
		})
	default:
		return loadedgo.MakeUnsupportedSyntax(span, fmt.Sprintf("%T", root), readNodes(l, unknownChildren(valueOf)))
	}
}

// unknownChildren keeps syntax children visible when Go adds a node kind.
func unknownChildren(value reflect.Value) []ast.Node {
	value = reflect.Indirect(value)
	if value.Kind() != reflect.Struct {
		return nil
	}
	nodeType := reflect.TypeFor[ast.Node]()
	var children []ast.Node
	for i := range value.NumField() {
		field := value.Field(i)
		if !field.CanInterface() {
			continue
		}
		if field.Type().Implements(nodeType) {
			if child, ok := field.Interface().(ast.Node); ok {
				children = append(children, child)
			}
		} else if field.Kind() == reflect.Slice && field.Type().Elem().Implements(nodeType) {
			for j := range field.Len() {
				if child, ok := field.Index(j).Interface().(ast.Node); ok {
					children = append(children, child)
				}
			}
		}
	}
	return children
}
