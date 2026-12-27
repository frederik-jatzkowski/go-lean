//go:build gosetta

package filtering

import (
	model "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/filtering/model"
	lg "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	tg "github.com/frederik-jatzkowski/go-lean/internal/core/middle/filteredgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
	"github.com/frederik-jatzkowski/gosetta/pkg/gosetta"
)

func Spec() *gosetta.LowerSpec {
	f := gosetta.IR().LoweringFactory[model.Context](lg.Spec(), tg.Spec())
	fromProgram := f.For[lg.Program]()
	fromPackage := f.For[lg.Package]()
	fromObject := f.For[lg.Object]()
	fromFunctionMetadata := f.For[lg.FunctionMetadata]()
	fromProposition := f.For[lg.Proposition]()
	fromAbstractCallee := f.For[lg.AbstractCallee]()
	fromText := f.For[lg.Text]()
	fromIdentity := f.For[lg.Identity]()
	fromConstant := f.For[lg.Constant]()
	fromSelection := f.For[lg.Selection]()
	fromMissingType := f.For[lg.MissingType]()
	fromRecursiveType := f.For[lg.RecursiveType]()
	fromResolvedType := f.For[lg.ResolvedType]()
	fromTypeMember := f.For[lg.TypeMember]()
	fromUnionTerm := f.For[lg.UnionTerm]()
	fromMissing := f.For[lg.Missing]()
	fromComment := f.For[lg.Comment]()
	fromCommentGroup := f.For[lg.CommentGroup]()
	fromField := f.For[lg.Field]()
	fromFieldList := f.For[lg.FieldList]()
	fromBadExpr := f.For[lg.BadExpr]()
	fromIdent := f.For[lg.Ident]()
	fromEllipsis := f.For[lg.Ellipsis]()
	fromBasicLit := f.For[lg.BasicLit]()
	fromFuncLit := f.For[lg.FuncLit]()
	fromCompositeLit := f.For[lg.CompositeLit]()
	fromParenExpr := f.For[lg.ParenExpr]()
	fromSelectorExpr := f.For[lg.SelectorExpr]()
	fromIndexExpr := f.For[lg.IndexExpr]()
	fromIndexListExpr := f.For[lg.IndexListExpr]()
	fromSliceExpr := f.For[lg.SliceExpr]()
	fromTypeAssertExpr := f.For[lg.TypeAssertExpr]()
	fromCallExpr := f.For[lg.CallExpr]()
	fromStarExpr := f.For[lg.StarExpr]()
	fromUnaryExpr := f.For[lg.UnaryExpr]()
	fromBinaryExpr := f.For[lg.BinaryExpr]()
	fromKeyValueExpr := f.For[lg.KeyValueExpr]()
	fromArrayType := f.For[lg.ArrayType]()
	fromStructType := f.For[lg.StructType]()
	fromFuncType := f.For[lg.FuncType]()
	fromInterfaceType := f.For[lg.InterfaceType]()
	fromMapType := f.For[lg.MapType]()
	fromChanType := f.For[lg.ChanType]()
	fromBadStmt := f.For[lg.BadStmt]()
	fromDeclStmt := f.For[lg.DeclStmt]()
	fromEmptyStmt := f.For[lg.EmptyStmt]()
	fromLabeledStmt := f.For[lg.LabeledStmt]()
	fromExprStmt := f.For[lg.ExprStmt]()
	fromSendStmt := f.For[lg.SendStmt]()
	fromIncDecStmt := f.For[lg.IncDecStmt]()
	fromAssignStmt := f.For[lg.AssignStmt]()
	fromGoStmt := f.For[lg.GoStmt]()
	fromDeferStmt := f.For[lg.DeferStmt]()
	fromReturnStmt := f.For[lg.ReturnStmt]()
	fromBranchStmt := f.For[lg.BranchStmt]()
	fromBlockStmt := f.For[lg.BlockStmt]()
	fromIfStmt := f.For[lg.IfStmt]()
	fromCaseClause := f.For[lg.CaseClause]()
	fromSwitchStmt := f.For[lg.SwitchStmt]()
	fromTypeSwitchStmt := f.For[lg.TypeSwitchStmt]()
	fromCommClause := f.For[lg.CommClause]()
	fromSelectStmt := f.For[lg.SelectStmt]()
	fromForStmt := f.For[lg.ForStmt]()
	fromRangeStmt := f.For[lg.RangeStmt]()
	fromImportSpec := f.For[lg.ImportSpec]()
	fromValueSpec := f.For[lg.ValueSpec]()
	fromTypeSpec := f.For[lg.TypeSpec]()
	fromBadDecl := f.For[lg.BadDecl]()
	fromGenDecl := f.For[lg.GenDecl]()
	fromFuncDecl := f.For[lg.FuncDecl]()
	fromFile := f.For[lg.File]()
	fromDirective := f.For[lg.Directive]()
	fromUnsupportedSyntax := f.For[lg.UnsupportedSyntax]()
	return f.Pass(model.Initial,
		fromProgram.Build(tg.MakeProgram, fromProgram.Child[lean.List[tg.Package]](lg.Program.UsePackages)),
		fromPackage.Call(model.LowerPackage,
			fromPackage.Field(lg.Package.UsePath), fromPackage.Field(lg.Package.UseName), fromPackage.Field(lg.Package.UseWordBits),
			fromPackage.WithContext(fromPackage.Child[lean.List[model.Fragment]](lg.Package.UseFiles), model.InPackage),
			fromPackage.Field(lg.Package.UseLaws), fromPackage.Field(lg.Package.UseLeanImports), fromPackage.Field(lg.Package.UseModelImports)),
		fromMissingType.Compute(model.LowerEmptyType),
		fromRecursiveType.Compute(model.LowerCycleType),
		fromUnionTerm.Compute(model.LowerUnionType),
		fromTypeMember.Call(model.LowerMember, fromTypeMember.Field(lg.TypeMember.UseObject), fromTypeMember.Field(lg.TypeMember.UseName), fromTypeMember.Child[model.TypeFragment](lg.TypeMember.UseType)),
		fromResolvedType.Call(model.LowerType,
			fromResolvedType.Field(lg.ResolvedType.UseKind), fromResolvedType.Field(lg.ResolvedType.UseBasic), fromResolvedType.Field(lg.ResolvedType.UseObject),
			fromResolvedType.Child[model.TypeFragment](lg.ResolvedType.UseUnderlying), fromResolvedType.Child[lean.List[model.TypeFragment]](lg.ResolvedType.UseArguments),
			fromResolvedType.Child[model.TypeFragment](lg.ResolvedType.UseReceiver), fromResolvedType.Child[lean.List[model.TypeFragment]](lg.ResolvedType.UseFields),
			fromResolvedType.Child[lean.List[model.TypeFragment]](lg.ResolvedType.UseParameters), fromResolvedType.Child[lean.List[model.TypeFragment]](lg.ResolvedType.UseResults)),
		fromObject.Compute(model.MetadataObject),
		fromFunctionMetadata.Compute(model.MetadataFunctionMetadata),
		fromProposition.Compute(model.MetadataProposition),
		fromAbstractCallee.Compute(model.MetadataAbstractCallee),
		fromText.Compute(model.MetadataText),
		fromIdentity.Compute(model.MetadataIdentity),
		fromConstant.Compute(model.MetadataConstant),
		fromSelection.Compute(model.MetadataSelection),
		fromMissing.Compute(model.LowerSkipMissing),
		fromComment.Compute(model.LowerSkipComment),
		fromCommentGroup.Compute(model.LowerSkipCommentGroup),
		fromField.Compute(model.LowerSkipField),
		fromFieldList.Compute(model.LowerSkipFieldList),
		fromBadExpr.Compute(model.LowerRejectBadExpr),
		fromIdent.Call(model.LowerIdentifier, fromIdent.Field(lg.Ident.UseObject), fromIdent.Field(lg.Ident.UseName), fromIdent.Child[model.TypeFragment](lg.Ident.UseType), fromIdent.Field(lg.Ident.UseIsType)),
		fromEllipsis.Compute(model.LowerSkipEllipsis),
		fromBasicLit.Call(model.LowerLiteral, fromBasicLit.Child[model.TypeFragment](lg.BasicLit.UseType), fromBasicLit.Field(lg.BasicLit.UseConstant)),
		fromFuncLit.Compute(model.LowerRejectFuncLit),
		fromCompositeLit.Call(model.LowerComposite, fromCompositeLit.Child[model.TypeFragment](lg.CompositeLit.UseType), fromCompositeLit.Child[lean.List[model.Fragment]](lg.CompositeLit.UseElts)),
		fromParenExpr.Child[model.Fragment](lg.ParenExpr.UseOperand),
		fromSelectorExpr.Call(model.LowerSelect, fromSelectorExpr.Field(lg.SelectorExpr.UseObject), fromSelectorExpr.Child[model.TypeFragment](lg.SelectorExpr.UseType), fromSelectorExpr.Field(lg.SelectorExpr.UseSelection), fromSelectorExpr.Child[model.Fragment](lg.SelectorExpr.UseBase), fromSelectorExpr.Field(lg.SelectorExpr.UseIsType), fromSelectorExpr.Field(lg.SelectorExpr.UseConstant)),
		fromIndexExpr.Child[model.Fragment](lg.IndexExpr.UseOperand),
		fromIndexListExpr.Child[model.Fragment](lg.IndexListExpr.UseOperand),
		fromSliceExpr.Compute(model.LowerRejectSliceExpr),
		fromTypeAssertExpr.Child[model.Fragment](lg.TypeAssertExpr.UseOperand),
		fromCallExpr.Call(model.LowerCall, fromCallExpr.Child[model.TypeFragment](lg.CallExpr.UseType), fromCallExpr.Field(lg.CallExpr.UseConstant), fromCallExpr.Child[model.Fragment](lg.CallExpr.UseFun), fromCallExpr.Child[lean.List[model.Fragment]](lg.CallExpr.UseArgs)),
		fromStarExpr.Compute(model.LowerSkipStarExpr),
		fromUnaryExpr.Call(model.LowerUnary, fromUnaryExpr.Field(lg.UnaryExpr.UseOperator), fromUnaryExpr.Child[model.TypeFragment](lg.UnaryExpr.UseType), fromUnaryExpr.Field(lg.UnaryExpr.UseConstant), fromUnaryExpr.Child[model.Fragment](lg.UnaryExpr.UseOperand)),
		fromBinaryExpr.Call(model.LowerBinary, fromBinaryExpr.Field(lg.BinaryExpr.UseOperator), fromBinaryExpr.Child[model.TypeFragment](lg.BinaryExpr.UseType), fromBinaryExpr.Field(lg.BinaryExpr.UseConstant), fromBinaryExpr.Child[model.Fragment](lg.BinaryExpr.UseLeft), fromBinaryExpr.Child[model.Fragment](lg.BinaryExpr.UseRight)),
		fromKeyValueExpr.Call(model.LowerKeyed, fromKeyValueExpr.Child[model.Fragment](lg.KeyValueExpr.UseKey), fromKeyValueExpr.Child[model.Fragment](lg.KeyValueExpr.UseValue)),
		fromArrayType.Compute(model.LowerSkipArrayType),
		fromStructType.Compute(model.LowerSkipStructType),
		fromFuncType.Compute(model.LowerSkipFuncType),
		fromInterfaceType.Compute(model.LowerSkipInterfaceType),
		fromMapType.Compute(model.LowerSkipMapType),
		fromChanType.Compute(model.LowerSkipChanType),
		fromBadStmt.Compute(model.LowerRejectBadStmt),
		fromDeclStmt.Child[model.Fragment](lg.DeclStmt.UseDecl),
		fromEmptyStmt.Compute(model.LowerRejectEmptyStmt),
		fromLabeledStmt.Compute(model.LowerRejectLabeledStmt),
		fromExprStmt.Child[model.Fragment](lg.ExprStmt.UseOperand),
		fromSendStmt.Compute(model.LowerRejectSendStmt),
		fromIncDecStmt.Compute(model.LowerRejectIncDecStmt),
		fromAssignStmt.Call(model.LowerBind, fromAssignStmt.Child[lean.List[model.Fragment]](lg.AssignStmt.UseLhs), fromAssignStmt.Child[lean.List[model.Fragment]](lg.AssignStmt.UseRhs)),
		fromGoStmt.Compute(model.LowerRejectGoStmt),
		fromDeferStmt.Compute(model.LowerRejectDeferStmt),
		fromReturnStmt.Call(model.LowerReturn, fromReturnStmt.Child[lean.List[model.Fragment]](lg.ReturnStmt.UseResults)),
		fromBranchStmt.Compute(model.LowerRejectBranchStmt),
		fromBlockStmt.Call(model.LowerGroup, fromBlockStmt.Child[lean.List[model.Fragment]](lg.BlockStmt.UseList)),
		fromIfStmt.Call(model.LowerIf, fromIfStmt.Child[model.Fragment](lg.IfStmt.UseCond), fromIfStmt.Child[model.Fragment](lg.IfStmt.UseBody), fromIfStmt.Child[model.Fragment](lg.IfStmt.UseElse)),
		fromCaseClause.Call(model.LowerArm, fromCaseClause.Child[lean.List[model.Fragment]](lg.CaseClause.UseList), fromCaseClause.Field(lg.CaseClause.UseImplicitObject), fromCaseClause.Child[lean.List[model.Fragment]](lg.CaseClause.UseBody)),
		fromSwitchStmt.Compute(model.LowerRejectSwitchStmt),
		fromTypeSwitchStmt.Call(model.LowerMatch, fromTypeSwitchStmt.Child[model.Fragment](lg.TypeSwitchStmt.UseAssign), fromTypeSwitchStmt.Child[model.Fragment](lg.TypeSwitchStmt.UseBody)),
		fromCommClause.Compute(model.LowerRejectCommClause),
		fromSelectStmt.Compute(model.LowerRejectSelectStmt),
		fromForStmt.Compute(model.LowerRejectForStmt),
		fromRangeStmt.Compute(model.LowerRejectRangeStmt),
		fromImportSpec.Compute(model.LowerSkipImportSpec),
		fromValueSpec.Call(model.LowerValue, fromValueSpec.Child[lean.List[model.Fragment]](lg.ValueSpec.UseNames), fromValueSpec.Child[lean.List[model.Fragment]](lg.ValueSpec.UseValues)),
		fromTypeSpec.Call(model.LowerDeclareType, fromTypeSpec.Child[model.Fragment](lg.TypeSpec.UseName)),
		fromBadDecl.Compute(model.LowerRejectBadDecl),
		fromGenDecl.Call(model.LowerGroup, fromGenDecl.Child[lean.List[model.Fragment]](lg.GenDecl.UseSpecs)),
		fromFuncDecl.Call(model.LowerFunction, fromFuncDecl.Field(lg.FuncDecl.UseSpan), fromFuncDecl.Field(lg.FuncDecl.UseObject), fromFuncDecl.Child[model.TypeFragment](lg.FuncDecl.UseType), fromFuncDecl.Field(lg.FuncDecl.UseHasReceiver), fromFuncDecl.Child[lean.List[model.TypeFragment]](lg.FuncDecl.UseContractTypes), fromFuncDecl.WithContext(fromFuncDecl.Child[model.Fragment](lg.FuncDecl.UseBody), model.InFunction)),
		fromFile.Call(model.LowerGroup, fromFile.Child[lean.List[model.Fragment]](lg.File.UseDecls)),
		fromDirective.Compute(model.LowerSkipDirective),
		fromUnsupportedSyntax.Compute(model.LowerRejectUnsupportedSyntax),
	)
}
