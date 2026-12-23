package load

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"path/filepath"

	corebuild "github.com/frederik-jatzkowski/go-lean/internal/core/build"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/filter/model"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/supportedgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
	"golang.org/x/tools/go/packages"
)

func nodeList(nodes []loadedgo.Node) lean.List[loadedgo.Node] {
	var list lean.List[loadedgo.Node]
	for i := len(nodes) - 1; i >= 0; i-- {
		list = lean.Cons(nodes[i], list)
	}
	return list
}

type syntaxLoader struct {
	pkg      *packages.Package
	objectID func(types.Object) supportedgo.ObjectID
	typeID   func(types.Type) filtermodel.TypeID
}

func (l syntaxLoader) read(root ast.Node) loadedgo.Node {
	var children []loadedgo.Node
	ast.Inspect(root, func(node ast.Node) bool {
		if node == root {
			return true
		}
		if node != nil {
			children = append(children, l.read(node))
		}
		return false
	})
	start := l.pkg.Fset.PositionFor(root.Pos(), false)
	end := l.pkg.Fset.PositionFor(root.End(), false)
	path := start.Filename
	if absolute, err := filepath.Abs(path); err == nil {
		path = absolute
	}
	span := corebuild.SourceSpan{Path: path, Start: uint(start.Offset), End: uint(end.Offset), Line: uint(start.Line), Column: uint(start.Column)}
	nodes := nodeList(children)
	var facts loadedgo.SyntaxFacts
	info := l.pkg.TypesInfo
	if expr, ok := root.(ast.Expr); ok {
		facts.Type = uint(l.typeID(info.TypeOf(expr)))
	}
	switch node := root.(type) {
	case *ast.Ident:
		facts.Object = uint(l.objectID(info.ObjectOf(node)))
	case *ast.SelectorExpr:
		facts.Object = uint(l.objectID(info.Uses[node.Sel]))
	}

	switch node := root.(type) {
	case *ast.FuncDecl:
		if function, ok := info.Defs[node.Name].(*types.Func); ok {
			signature := function.Signature()
			facts.Object = uint(l.objectID(function))
			facts.Type = uint(l.typeID(signature))
			receiver := signature.Recv()
			var valueReceiver bool
			if receiver != nil {
				named, ok := types.Unalias(receiver.Type()).(*types.Named)
				valueReceiver = ok && !types.IsInterface(named)
			}
			results := signature.Results()
			signatureFacts := loadedgo.SignatureFacts{
				Generic: signature.TypeParams().Len() != 0, Variadic: signature.Variadic(),
				HasBody: node.Body != nil, HasReceiver: receiver != nil, ValueReceiver: valueReceiver,
				Results: uint(results.Len()), NamedResult: results.Len() == 1 && results.At(0).Name() != "",
			}
			return loadedgo.MakeFunction(span, facts, signatureFacts, nodes)
		}
		return loadedgo.MakeSyntax(span, facts, "*ast.FuncDecl", nodes)
	case *ast.ForStmt, *ast.RangeStmt:
		return loadedgo.MakeLoop(span, facts, nodes)
	case *ast.IfStmt:
		return loadedgo.MakeIf(span, facts, node.Init != nil, nodes)
	case *ast.BranchStmt, *ast.DeferStmt, *ast.EmptyStmt, *ast.GoStmt,
		*ast.IncDecStmt, *ast.LabeledStmt, *ast.SelectStmt, *ast.SendStmt, *ast.SwitchStmt:
		return loadedgo.MakeUnsupportedStatement(span, facts, fmt.Sprintf("%T", root), nodes)
	case *ast.AssignStmt:
		return loadedgo.MakeAssignment(span, facts, node.Tok == token.DEFINE, len(node.Lhs) == len(node.Rhs), nodes)
	// These Go 1.26 nodes have no dedicated collecting rule. Keep their
	// children and let context-sensitive analysis decide what is admissible.
	case *ast.ArrayType, *ast.BasicLit, *ast.BinaryExpr, *ast.BlockStmt,
		*ast.CallExpr, *ast.CaseClause, *ast.ChanType, *ast.CommClause,
		*ast.Comment, *ast.CommentGroup, *ast.CompositeLit, *ast.DeclStmt,
		*ast.Directive, *ast.Ellipsis, *ast.ExprStmt,
		*ast.Field, *ast.FieldList, *ast.File, *ast.FuncLit, *ast.FuncType,
		*ast.GenDecl, *ast.Ident, *ast.ImportSpec, *ast.IndexExpr,
		*ast.IndexListExpr, *ast.InterfaceType, *ast.KeyValueExpr, *ast.MapType,
		*ast.ParenExpr, *ast.ReturnStmt, *ast.SelectorExpr, *ast.SliceExpr,
		*ast.StarExpr, *ast.StructType, *ast.TypeAssertExpr, *ast.TypeSpec,
		*ast.TypeSwitchStmt, *ast.UnaryExpr, *ast.ValueSpec:
		return loadedgo.MakeSyntax(span, facts, fmt.Sprintf("%T", root), nodes)
	default:
		return loadedgo.MakeUnsupportedSyntax(span, facts, fmt.Sprintf("%T", root), nodes)
	}
}
