//go:build gosetta

package normalize

import (
	cg "github.com/frederik-jatzkowski/go-lean/internal/core/middle/corego"
	fg "github.com/frederik-jatzkowski/go-lean/internal/core/middle/filteredgo"
	model "github.com/frederik-jatzkowski/go-lean/internal/core/middle/normalize/model"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
	"github.com/frederik-jatzkowski/gosetta/pkg/gosetta"
)

func Spec() *gosetta.LowerSpec {
	f := gosetta.IR().LoweringFactory[model.Context](fg.Spec(), cg.Spec())
	fromProgram := f.For[fg.Program]()
	fromPackage := f.For[fg.Package]()
	fromText := f.For[fg.Text]()
	fromSymbol := f.For[fg.Symbol]()
	fromVariantRef := f.For[fg.VariantRef]()
	fromFoldStep := f.For[fg.FoldStep]()
	fromVariant := f.For[fg.Variant]()
	fromField := f.For[fg.Field]()
	fromProposition := f.For[fg.Proposition]()
	fromContract := f.For[fg.Contract]()
	fromDiscard := f.For[fg.Discard]()
	fromLocalBinder := f.For[fg.LocalBinder]()
	fromParameter := f.For[fg.Parameter]()
	fromBindingInitializer := f.For[fg.BindingInitializer]()
	fromAlias := f.For[fg.Alias]()
	fromScalarDefinition := f.For[fg.ScalarDefinition]()
	fromRecord := f.For[fg.Record]()
	fromEnum := f.For[fg.Enum]()
	fromConstant := f.For[fg.Constant]()
	fromFunction := f.For[fg.Function]()
	fromValueMethod := f.For[fg.ValueMethod]()
	fromBoolType := f.For[fg.BoolType]()
	fromStringType := f.For[fg.StringType]()
	fromInt8Type := f.For[fg.Int8Type]()
	fromInt16Type := f.For[fg.Int16Type]()
	fromInt32Type := f.For[fg.Int32Type]()
	fromInt64Type := f.For[fg.Int64Type]()
	fromUint8Type := f.For[fg.Uint8Type]()
	fromUint16Type := f.For[fg.Uint16Type]()
	fromUint32Type := f.For[fg.Uint32Type]()
	fromUint64Type := f.For[fg.Uint64Type]()
	fromByteArrayType := f.For[fg.ByteArrayType]()
	fromBitVecType := f.For[fg.BitVecType]()
	fromNamedType := f.For[fg.NamedType]()
	fromArrayType := f.For[fg.ArrayType]()
	fromOrderedMapType := f.For[fg.OrderedMapType]()
	fromOrderedSetType := f.For[fg.OrderedSetType]()
	fromBoxType := f.For[fg.BoxType]()
	fromOptionType := f.For[fg.OptionType]()
	fromListType := f.For[fg.ListType]()
	fromFoldControlType := f.For[fg.FoldControlType]()
	fromResultType := f.For[fg.ResultType]()
	fromBoolValue := f.For[fg.BoolValue]()
	fromStringValue := f.For[fg.StringValue]()
	fromSignedValue := f.For[fg.SignedValue]()
	fromUnsignedValue := f.For[fg.UnsignedValue]()
	fromReturn := f.For[fg.Return]()
	fromBind := f.For[fg.Bind]()
	fromIf := f.For[fg.If]()
	fromMatchEnum := f.For[fg.MatchEnum]()
	fromEnumArm := f.For[fg.EnumArm]()
	fromBooleanLiteral := f.For[fg.BooleanLiteral]()
	fromStringLiteral := f.For[fg.StringLiteral]()
	fromSignedLiteral := f.For[fg.SignedLiteral]()
	fromUnsignedLiteral := f.For[fg.UnsignedLiteral]()
	fromLocalRef := f.For[fg.LocalRef]()
	fromConstantRef := f.For[fg.ConstantRef]()
	fromZero := f.For[fg.Zero]()
	fromReadField := f.For[fg.ReadField]()
	fromRecordLiteral := f.For[fg.RecordLiteral]()
	fromConstructVariant := f.For[fg.ConstructVariant]()
	fromCallFunction := f.For[fg.CallFunction]()
	fromCallMethod := f.For[fg.CallMethod]()
	fromCallContract := f.For[fg.CallContract]()
	fromAdd := f.For[fg.Add]()
	fromSubtract := f.For[fg.Subtract]()
	fromEqual := f.For[fg.Equal]()
	fromNotEqual := f.For[fg.NotEqual]()
	fromLess := f.For[fg.Less]()
	fromLessEqual := f.For[fg.LessEqual]()
	fromGreater := f.For[fg.Greater]()
	fromGreaterEqual := f.For[fg.GreaterEqual]()
	fromAnd := f.For[fg.And]()
	fromOr := f.For[fg.Or]()
	fromNot := f.For[fg.Not]()
	fromNewBox := f.For[fg.NewBox]()
	fromBoxIsSome := f.For[fg.BoxIsSome]()
	fromBoxGet := f.For[fg.BoxGet]()
	fromSome := f.For[fg.Some]()
	fromNone := f.For[fg.None]()
	fromOptionIsSome := f.For[fg.OptionIsSome]()
	fromOptionUnwrapOr := f.For[fg.OptionUnwrapOr]()
	fromListNil := f.For[fg.ListNil]()
	fromListCons := f.For[fg.ListCons]()
	fromListIsEmpty := f.For[fg.ListIsEmpty]()
	fromArrayPush := f.For[fg.ArrayPush]()
	fromArrayPop := f.For[fg.ArrayPop]()
	fromArrayGet := f.For[fg.ArrayGet]()
	fromArraySet := f.For[fg.ArraySet]()
	fromArraySize := f.For[fg.ArraySize]()
	fromByteArrayPush := f.For[fg.ByteArrayPush]()
	fromByteArrayGet := f.For[fg.ByteArrayGet]()
	fromByteArraySet := f.For[fg.ByteArraySet]()
	fromByteArraySize := f.For[fg.ByteArraySize]()
	fromByteArrayExtract := f.For[fg.ByteArrayExtract]()
	fromMapFind := f.For[fg.MapFind]()
	fromMapContains := f.For[fg.MapContains]()
	fromMapInsert := f.For[fg.MapInsert]()
	fromMapErase := f.For[fg.MapErase]()
	fromSetContains := f.For[fg.SetContains]()
	fromSetInsert := f.For[fg.SetInsert]()
	fromSetErase := f.For[fg.SetErase]()
	fromNewBitVec := f.For[fg.NewBitVec]()
	fromBitVecGet := f.For[fg.BitVecGet]()
	fromBitVecSet := f.For[fg.BitVecSet]()
	fromBitVecWidth := f.For[fg.BitVecWidth]()
	fromBitVecToUint64 := f.For[fg.BitVecToUint64]()
	fromOk := f.For[fg.Ok]()
	fromErr := f.For[fg.Err]()
	fromResultIsOk := f.For[fg.ResultIsOk]()
	fromResultIsErr := f.For[fg.ResultIsErr]()
	fromResultValue := f.For[fg.ResultValue]()
	fromResultError := f.For[fg.ResultError]()
	fromMakeFoldControl := f.For[fg.MakeFoldControl]()
	fromFoldN := f.For[fg.FoldN]()
	fromFoldNUntil := f.For[fg.FoldNUntil]()
	fromFoldList := f.For[fg.FoldList]()
	fromFoldListUntil := f.For[fg.FoldListUntil]()
	return f.Pass(model.Initialize,
		fromProgram.Build(cg.MakeProgram, fromProgram.Child[lean.List[cg.Package]](fg.Program.UsePackages)),
		fromPackage.Build(cg.MakePackage, fromPackage.Field(fg.Package.UsePath), fromPackage.Field(fg.Package.UseName), fromPackage.Field(fg.Package.UseWordBits), fromPackage.Child[lean.List[cg.Text]](fg.Package.UseImports), fromPackage.Child[lean.List[cg.Text]](fg.Package.UseLeanImports), fromPackage.Child[lean.List[cg.Declaration]](fg.Package.UseDeclarations), fromPackage.Child[lean.List[cg.Proposition]](fg.Package.UseLaws)),
		fromText.Compute(model.Text),
		fromSymbol.Compute(model.Symbol),
		fromVariantRef.Build(cg.MakeVariantRef, fromVariantRef.Child[cg.Symbol](fg.VariantRef.UseEnum), fromVariantRef.Field(fg.VariantRef.UseName)),
		fromFoldStep.Build(cg.MakeFoldStep, fromFoldStep.Child[cg.Symbol](fg.FoldStep.UseCallee), fromFoldStep.Field(fg.FoldStep.UseAbstract)),
		fromVariant.Build(cg.MakeVariant, fromVariant.Field(fg.Variant.UseName), fromVariant.Child[cg.Type](fg.Variant.UsePayload)),
		fromField.Build(cg.MakeField, fromField.Field(fg.Field.UseName), fromField.Child[cg.Type](fg.Field.UseType)),
		fromProposition.Compute(model.Proposition),
		fromContract.Build(cg.MakeContract, fromContract.Child[cg.Symbol](fg.Contract.UseCallee), fromContract.Child[lean.List[cg.Type]](fg.Contract.UseParameters), fromContract.Child[cg.Type](fg.Contract.UseResult), fromContract.Child[lean.List[cg.Proposition]](fg.Contract.UseAssumptions)),
		fromDiscard.Compute(model.Discard),
		fromLocalBinder.Build(cg.MakeLocalBinder, fromLocalBinder.Field(fg.LocalBinder.UseID), fromLocalBinder.Field(fg.LocalBinder.UseName)),
		fromParameter.Build(cg.MakeParameter, fromParameter.Child[cg.Binder](fg.Parameter.UseBinder), fromParameter.Child[cg.Type](fg.Parameter.UseType)),
		fromBindingInitializer.Build(cg.MakeBindingInitializer, fromBindingInitializer.Child[cg.Binder](fg.BindingInitializer.UseBinder), fromBindingInitializer.Child[cg.Type](fg.BindingInitializer.UseType), fromBindingInitializer.Child[cg.Expr](fg.BindingInitializer.UseValue)),
		fromAlias.Build(cg.MakeAlias, fromAlias.Child[cg.Symbol](fg.Alias.UseSymbol), fromAlias.Child[cg.Type](fg.Alias.UseTarget)),
		fromScalarDefinition.Build(cg.MakeScalarDefinition, fromScalarDefinition.Child[cg.Symbol](fg.ScalarDefinition.UseSymbol), fromScalarDefinition.Child[cg.Type](fg.ScalarDefinition.UseType)),
		fromRecord.Build(cg.MakeRecord, fromRecord.Child[cg.Symbol](fg.Record.UseSymbol), fromRecord.Child[lean.List[cg.Field]](fg.Record.UseFields)),
		fromEnum.Build(cg.MakeEnum, fromEnum.Child[cg.Symbol](fg.Enum.UseSymbol), fromEnum.Child[lean.List[cg.Variant]](fg.Enum.UseVariants), fromEnum.Child[cg.VariantRef](fg.Enum.UseDefault)),
		fromConstant.Build(cg.MakeConstant, fromConstant.Child[cg.Symbol](fg.Constant.UseSymbol), fromConstant.Child[cg.ScalarValue](fg.Constant.UseValue), fromConstant.Child[cg.Type](fg.Constant.UseType)),
		fromFunction.Call(model.Function, fromFunction.Field(fg.Function.UseSpan), fromFunction.Child[cg.Symbol](fg.Function.UseSymbol), fromFunction.Child[lean.List[cg.Parameter]](fg.Function.UseParameters), fromFunction.Child[cg.Type](fg.Function.UseResult), fromFunction.Field(fg.Function.UseExport), fromFunction.Field(fg.Function.UseTermination), fromFunction.Child[lean.List[cg.Contract]](fg.Function.UseContracts), fromFunction.Child[lean.List[cg.Proposition]](fg.Function.UseLaws), fromFunction.Child[lean.List[cg.Term]](fg.Function.UseBody)),
		fromValueMethod.Call(model.Method, fromValueMethod.Field(fg.ValueMethod.UseSpan), fromValueMethod.Child[cg.Symbol](fg.ValueMethod.UseSymbol), fromValueMethod.Child[cg.Parameter](fg.ValueMethod.UseReceiver), fromValueMethod.Child[lean.List[cg.Parameter]](fg.ValueMethod.UseParameters), fromValueMethod.Child[cg.Type](fg.ValueMethod.UseResult), fromValueMethod.Field(fg.ValueMethod.UseExport), fromValueMethod.Field(fg.ValueMethod.UseTermination), fromValueMethod.Child[lean.List[cg.Contract]](fg.ValueMethod.UseContracts), fromValueMethod.Child[lean.List[cg.Proposition]](fg.ValueMethod.UseLaws), fromValueMethod.Child[lean.List[cg.Term]](fg.ValueMethod.UseBody)),
		fromBoolType.Build(cg.MakeBoolType),
		fromStringType.Build(cg.MakeStringType),
		fromInt8Type.Build(cg.MakeInt8Type),
		fromInt16Type.Build(cg.MakeInt16Type),
		fromInt32Type.Build(cg.MakeInt32Type),
		fromInt64Type.Build(cg.MakeInt64Type),
		fromUint8Type.Build(cg.MakeUint8Type),
		fromUint16Type.Build(cg.MakeUint16Type),
		fromUint32Type.Build(cg.MakeUint32Type),
		fromUint64Type.Build(cg.MakeUint64Type),
		fromByteArrayType.Build(cg.MakeByteArrayType),
		fromBitVecType.Build(cg.MakeBitVecType),
		fromNamedType.Build(cg.MakeNamedType, fromNamedType.Child[cg.Symbol](fg.NamedType.UseSymbol)),
		fromArrayType.Build(cg.MakeArrayType, fromArrayType.Child[cg.Type](fg.ArrayType.UseElement)),
		fromOrderedMapType.Build(cg.MakeOrderedMapType, fromOrderedMapType.Child[cg.Type](fg.OrderedMapType.UseKey), fromOrderedMapType.Child[cg.Type](fg.OrderedMapType.UseValue)),
		fromOrderedSetType.Build(cg.MakeOrderedSetType, fromOrderedSetType.Child[cg.Type](fg.OrderedSetType.UseElement)),
		fromBoxType.Build(cg.MakeBoxType, fromBoxType.Child[cg.Type](fg.BoxType.UseElement)),
		fromOptionType.Build(cg.MakeOptionType, fromOptionType.Child[cg.Type](fg.OptionType.UseElement)),
		fromListType.Build(cg.MakeListType, fromListType.Child[cg.Type](fg.ListType.UseElement)),
		fromFoldControlType.Build(cg.MakeFoldControlType, fromFoldControlType.Child[cg.Type](fg.FoldControlType.UseState)),
		fromResultType.Build(cg.MakeResultType, fromResultType.Child[cg.Type](fg.ResultType.UseOk), fromResultType.Child[cg.Type](fg.ResultType.UseError)),
		fromBoolValue.Compute(model.BoolValue),
		fromStringValue.Build(cg.MakeStringValue, fromStringValue.Field(fg.StringValue.UseValue)),
		fromSignedValue.Build(cg.MakeSignedValue, fromSignedValue.Field(fg.SignedValue.UseValue)),
		fromUnsignedValue.Build(cg.MakeUnsignedValue, fromUnsignedValue.Field(fg.UnsignedValue.UseValue)),
		fromReturn.Build(cg.MakeReturned, fromReturn.Child[cg.Expr](fg.Return.UseValue)),
		fromBind.Call(model.Bind, fromBind.Child[lean.List[cg.BindingInitializer]](fg.Bind.UseInitializers)),
		fromIf.Call(model.If, fromIf.Child[cg.Expr](fg.If.UseCondition), fromIf.Child[lean.List[cg.Term]](fg.If.UseThen), fromIf.Child[lean.List[cg.Term]](fg.If.UseElse)),
		fromMatchEnum.Call(model.Match, fromMatchEnum.Child[cg.Expr](fg.MatchEnum.UseValue), fromMatchEnum.Child[lean.List[cg.Term]](fg.MatchEnum.UseArms)),
		fromEnumArm.Call(model.Arm, fromEnumArm.Child[cg.VariantRef](fg.EnumArm.UseVariant), fromEnumArm.Child[cg.Binder](fg.EnumArm.UsePayload), fromEnumArm.Child[lean.List[cg.Term]](fg.EnumArm.UseBody)),
		fromBooleanLiteral.Build(cg.MakeBooleanLiteral, fromBooleanLiteral.Field(fg.BooleanLiteral.UseValue)),
		fromStringLiteral.Build(cg.MakeStringLiteral, fromStringLiteral.Field(fg.StringLiteral.UseValue)),
		fromSignedLiteral.Build(cg.MakeSignedLiteral, fromSignedLiteral.Child[cg.Type](fg.SignedLiteral.UseType), fromSignedLiteral.Field(fg.SignedLiteral.UseValue)),
		fromUnsignedLiteral.Build(cg.MakeUnsignedLiteral, fromUnsignedLiteral.Child[cg.Type](fg.UnsignedLiteral.UseType), fromUnsignedLiteral.Field(fg.UnsignedLiteral.UseValue)),
		fromLocalRef.Build(cg.MakeLocalRef, fromLocalRef.Child[cg.Type](fg.LocalRef.UseType), fromLocalRef.Field(fg.LocalRef.UseBinding)),
		fromConstantRef.Build(cg.MakeConstantRef, fromConstantRef.Child[cg.Type](fg.ConstantRef.UseType), fromConstantRef.Child[cg.Symbol](fg.ConstantRef.UseSymbol)),
		fromZero.Build(cg.MakeZero, fromZero.Child[cg.Type](fg.Zero.UseType)),
		fromReadField.Build(cg.MakeReadField, fromReadField.Child[cg.Type](fg.ReadField.UseType), fromReadField.Child[cg.Expr](fg.ReadField.UseRecord), fromReadField.Field(fg.ReadField.UseField)),
		fromRecordLiteral.Build(cg.MakeRecordLiteral, fromRecordLiteral.Child[cg.Type](fg.RecordLiteral.UseType), fromRecordLiteral.Child[lean.List[cg.Expr]](fg.RecordLiteral.UseValues)),
		fromConstructVariant.Build(cg.MakeConstructVariant, fromConstructVariant.Child[cg.VariantRef](fg.ConstructVariant.UseVariant), fromConstructVariant.Child[cg.Expr](fg.ConstructVariant.UsePayload)),
		fromCallFunction.Build(cg.MakeCallFunction, fromCallFunction.Child[cg.Type](fg.CallFunction.UseType), fromCallFunction.Child[cg.Symbol](fg.CallFunction.UseFunction), fromCallFunction.Child[lean.List[cg.Expr]](fg.CallFunction.UseArguments)),
		fromCallMethod.Call(model.CallMethod, fromCallMethod.Child[cg.Type](fg.CallMethod.UseType), fromCallMethod.Child[cg.Symbol](fg.CallMethod.UseMethod), fromCallMethod.Child[cg.Expr](fg.CallMethod.UseReceiver), fromCallMethod.Child[lean.List[cg.Expr]](fg.CallMethod.UseArguments)),
		fromCallContract.Build(cg.MakeCallContract, fromCallContract.Child[cg.Type](fg.CallContract.UseType), fromCallContract.Child[cg.Symbol](fg.CallContract.UseCallee), fromCallContract.Child[lean.List[cg.Expr]](fg.CallContract.UseArguments)),
		fromAdd.Build(cg.MakeAdd, fromAdd.Child[cg.Type](fg.Add.UseType), fromAdd.Child[cg.Expr](fg.Add.UseLeft), fromAdd.Child[cg.Expr](fg.Add.UseRight)),
		fromSubtract.Build(cg.MakeSubtract, fromSubtract.Child[cg.Type](fg.Subtract.UseType), fromSubtract.Child[cg.Expr](fg.Subtract.UseLeft), fromSubtract.Child[cg.Expr](fg.Subtract.UseRight)),
		fromEqual.Build(cg.MakeEqual, fromEqual.Child[cg.Expr](fg.Equal.UseLeft), fromEqual.Child[cg.Expr](fg.Equal.UseRight)),
		fromNotEqual.Build(cg.MakeNotEqual, fromNotEqual.Child[cg.Expr](fg.NotEqual.UseLeft), fromNotEqual.Child[cg.Expr](fg.NotEqual.UseRight)),
		fromLess.Build(cg.MakeLess, fromLess.Child[cg.Expr](fg.Less.UseLeft), fromLess.Child[cg.Expr](fg.Less.UseRight)),
		fromLessEqual.Build(cg.MakeLessEqual, fromLessEqual.Child[cg.Expr](fg.LessEqual.UseLeft), fromLessEqual.Child[cg.Expr](fg.LessEqual.UseRight)),
		fromGreater.Build(cg.MakeGreater, fromGreater.Child[cg.Expr](fg.Greater.UseLeft), fromGreater.Child[cg.Expr](fg.Greater.UseRight)),
		fromGreaterEqual.Build(cg.MakeGreaterEqual, fromGreaterEqual.Child[cg.Expr](fg.GreaterEqual.UseLeft), fromGreaterEqual.Child[cg.Expr](fg.GreaterEqual.UseRight)),
		fromAnd.Build(cg.MakeAnd, fromAnd.Child[cg.Expr](fg.And.UseLeft), fromAnd.Child[cg.Expr](fg.And.UseRight)),
		fromOr.Build(cg.MakeOr, fromOr.Child[cg.Expr](fg.Or.UseLeft), fromOr.Child[cg.Expr](fg.Or.UseRight)),
		fromNot.Build(cg.MakeNot, fromNot.Child[cg.Expr](fg.Not.UseOperand)),
		fromNewBox.Build(cg.MakeNewBox, fromNewBox.Child[cg.Type](fg.NewBox.UseType), fromNewBox.Child[cg.Expr](fg.NewBox.UseValue)),
		fromBoxIsSome.Build(cg.MakeBoxIsSome, fromBoxIsSome.Child[cg.Expr](fg.BoxIsSome.UseBox)),
		fromBoxGet.Build(cg.MakeBoxGet, fromBoxGet.Child[cg.Type](fg.BoxGet.UseType), fromBoxGet.Child[cg.Expr](fg.BoxGet.UseBox)),
		fromSome.Build(cg.MakeSome, fromSome.Child[cg.Type](fg.Some.UseType), fromSome.Child[cg.Expr](fg.Some.UseValue)),
		fromNone.Build(cg.MakeNone, fromNone.Child[cg.Type](fg.None.UseType)),
		fromOptionIsSome.Build(cg.MakeOptionIsSome, fromOptionIsSome.Child[cg.Expr](fg.OptionIsSome.UseOption)),
		fromOptionUnwrapOr.Build(cg.MakeOptionUnwrapOr, fromOptionUnwrapOr.Child[cg.Type](fg.OptionUnwrapOr.UseType), fromOptionUnwrapOr.Child[cg.Expr](fg.OptionUnwrapOr.UseOption), fromOptionUnwrapOr.Child[cg.Expr](fg.OptionUnwrapOr.UseFallback)),
		fromListNil.Build(cg.MakeListNil, fromListNil.Child[cg.Type](fg.ListNil.UseType)),
		fromListCons.Build(cg.MakeListCons, fromListCons.Child[cg.Type](fg.ListCons.UseType), fromListCons.Child[cg.Expr](fg.ListCons.UseHead), fromListCons.Child[cg.Expr](fg.ListCons.UseTail)),
		fromListIsEmpty.Build(cg.MakeListIsEmpty, fromListIsEmpty.Child[cg.Expr](fg.ListIsEmpty.UseItems)),
		fromArrayPush.Build(cg.MakeArrayPush, fromArrayPush.Child[cg.Type](fg.ArrayPush.UseType), fromArrayPush.Child[cg.Expr](fg.ArrayPush.UseArray), fromArrayPush.Child[cg.Expr](fg.ArrayPush.UseValue)),
		fromArrayPop.Build(cg.MakeArrayPop, fromArrayPop.Child[cg.Type](fg.ArrayPop.UseType), fromArrayPop.Child[cg.Expr](fg.ArrayPop.UseArray)),
		fromArrayGet.Build(cg.MakeArrayGet, fromArrayGet.Child[cg.Type](fg.ArrayGet.UseType), fromArrayGet.Child[cg.Expr](fg.ArrayGet.UseArray), fromArrayGet.Child[cg.Expr](fg.ArrayGet.UseIndex)),
		fromArraySet.Build(cg.MakeArraySet, fromArraySet.Child[cg.Type](fg.ArraySet.UseType), fromArraySet.Child[cg.Expr](fg.ArraySet.UseArray), fromArraySet.Child[cg.Expr](fg.ArraySet.UseIndex), fromArraySet.Child[cg.Expr](fg.ArraySet.UseValue)),
		fromArraySize.Build(cg.MakeArraySize, fromArraySize.Child[cg.Type](fg.ArraySize.UseType), fromArraySize.Child[cg.Expr](fg.ArraySize.UseArray)),
		fromByteArrayPush.Build(cg.MakeByteArrayPush, fromByteArrayPush.Child[cg.Type](fg.ByteArrayPush.UseType), fromByteArrayPush.Child[cg.Expr](fg.ByteArrayPush.UseBytes), fromByteArrayPush.Child[cg.Expr](fg.ByteArrayPush.UseValue)),
		fromByteArrayGet.Build(cg.MakeByteArrayGet, fromByteArrayGet.Child[cg.Type](fg.ByteArrayGet.UseType), fromByteArrayGet.Child[cg.Expr](fg.ByteArrayGet.UseBytes), fromByteArrayGet.Child[cg.Expr](fg.ByteArrayGet.UseIndex)),
		fromByteArraySet.Build(cg.MakeByteArraySet, fromByteArraySet.Child[cg.Type](fg.ByteArraySet.UseType), fromByteArraySet.Child[cg.Expr](fg.ByteArraySet.UseBytes), fromByteArraySet.Child[cg.Expr](fg.ByteArraySet.UseIndex), fromByteArraySet.Child[cg.Expr](fg.ByteArraySet.UseValue)),
		fromByteArraySize.Build(cg.MakeByteArraySize, fromByteArraySize.Child[cg.Type](fg.ByteArraySize.UseType), fromByteArraySize.Child[cg.Expr](fg.ByteArraySize.UseBytes)),
		fromByteArrayExtract.Build(cg.MakeByteArrayExtract, fromByteArrayExtract.Child[cg.Type](fg.ByteArrayExtract.UseType), fromByteArrayExtract.Child[cg.Expr](fg.ByteArrayExtract.UseBytes), fromByteArrayExtract.Child[cg.Expr](fg.ByteArrayExtract.UseStart), fromByteArrayExtract.Child[cg.Expr](fg.ByteArrayExtract.UseEnd)),
		fromMapFind.Build(cg.MakeMapFind, fromMapFind.Child[cg.Type](fg.MapFind.UseType), fromMapFind.Child[cg.Expr](fg.MapFind.UseMap), fromMapFind.Child[cg.Expr](fg.MapFind.UseKey)),
		fromMapContains.Build(cg.MakeMapContains, fromMapContains.Child[cg.Expr](fg.MapContains.UseMap), fromMapContains.Child[cg.Expr](fg.MapContains.UseKey)),
		fromMapInsert.Build(cg.MakeMapInsert, fromMapInsert.Child[cg.Type](fg.MapInsert.UseType), fromMapInsert.Child[cg.Expr](fg.MapInsert.UseMap), fromMapInsert.Child[cg.Expr](fg.MapInsert.UseKey), fromMapInsert.Child[cg.Expr](fg.MapInsert.UseValue)),
		fromMapErase.Build(cg.MakeMapErase, fromMapErase.Child[cg.Type](fg.MapErase.UseType), fromMapErase.Child[cg.Expr](fg.MapErase.UseMap), fromMapErase.Child[cg.Expr](fg.MapErase.UseKey)),
		fromSetContains.Build(cg.MakeSetContains, fromSetContains.Child[cg.Expr](fg.SetContains.UseSet), fromSetContains.Child[cg.Expr](fg.SetContains.UseValue)),
		fromSetInsert.Build(cg.MakeSetInsert, fromSetInsert.Child[cg.Type](fg.SetInsert.UseType), fromSetInsert.Child[cg.Expr](fg.SetInsert.UseSet), fromSetInsert.Child[cg.Expr](fg.SetInsert.UseValue)),
		fromSetErase.Build(cg.MakeSetErase, fromSetErase.Child[cg.Type](fg.SetErase.UseType), fromSetErase.Child[cg.Expr](fg.SetErase.UseSet), fromSetErase.Child[cg.Expr](fg.SetErase.UseValue)),
		fromNewBitVec.Build(cg.MakeNewBitVec, fromNewBitVec.Child[cg.Type](fg.NewBitVec.UseType), fromNewBitVec.Child[cg.Expr](fg.NewBitVec.UseWidth), fromNewBitVec.Child[cg.Expr](fg.NewBitVec.UseValue)),
		fromBitVecGet.Build(cg.MakeBitVecGet, fromBitVecGet.Child[cg.Type](fg.BitVecGet.UseType), fromBitVecGet.Child[cg.Expr](fg.BitVecGet.UseBits), fromBitVecGet.Child[cg.Expr](fg.BitVecGet.UseIndex)),
		fromBitVecSet.Build(cg.MakeBitVecSet, fromBitVecSet.Child[cg.Type](fg.BitVecSet.UseType), fromBitVecSet.Child[cg.Expr](fg.BitVecSet.UseBits), fromBitVecSet.Child[cg.Expr](fg.BitVecSet.UseIndex), fromBitVecSet.Child[cg.Expr](fg.BitVecSet.UseValue)),
		fromBitVecWidth.Build(cg.MakeBitVecWidth, fromBitVecWidth.Child[cg.Type](fg.BitVecWidth.UseType), fromBitVecWidth.Child[cg.Expr](fg.BitVecWidth.UseBits)),
		fromBitVecToUint64.Build(cg.MakeBitVecToUint64, fromBitVecToUint64.Child[cg.Expr](fg.BitVecToUint64.UseBits)),
		fromOk.Build(cg.MakeOk, fromOk.Child[cg.Type](fg.Ok.UseType), fromOk.Child[cg.Expr](fg.Ok.UseValue)),
		fromErr.Build(cg.MakeErr, fromErr.Child[cg.Type](fg.Err.UseType), fromErr.Child[cg.Expr](fg.Err.UseFailure)),
		fromResultIsOk.Build(cg.MakeResultIsOk, fromResultIsOk.Child[cg.Expr](fg.ResultIsOk.UseResult)),
		fromResultIsErr.Build(cg.MakeResultIsErr, fromResultIsErr.Child[cg.Expr](fg.ResultIsErr.UseResult)),
		fromResultValue.Build(cg.MakeResultValue, fromResultValue.Child[cg.Type](fg.ResultValue.UseType), fromResultValue.Child[cg.Expr](fg.ResultValue.UseResult)),
		fromResultError.Build(cg.MakeResultError, fromResultError.Child[cg.Type](fg.ResultError.UseType), fromResultError.Child[cg.Expr](fg.ResultError.UseResult)),
		fromMakeFoldControl.Build(cg.MakeMakeFoldControl, fromMakeFoldControl.Child[cg.Type](fg.MakeFoldControl.UseType), fromMakeFoldControl.Child[cg.Expr](fg.MakeFoldControl.UseState), fromMakeFoldControl.Child[cg.Expr](fg.MakeFoldControl.UseStop)),
		fromFoldN.Build(cg.MakeFoldN, fromFoldN.Child[cg.Type](fg.FoldN.UseType), fromFoldN.Child[cg.Expr](fg.FoldN.UseCount), fromFoldN.Child[cg.Expr](fg.FoldN.UseInitial), fromFoldN.Child[cg.FoldStep](fg.FoldN.UseStep)),
		fromFoldNUntil.Build(cg.MakeFoldNUntil, fromFoldNUntil.Child[cg.Type](fg.FoldNUntil.UseType), fromFoldNUntil.Child[cg.Expr](fg.FoldNUntil.UseCount), fromFoldNUntil.Child[cg.Expr](fg.FoldNUntil.UseInitial), fromFoldNUntil.Child[cg.FoldStep](fg.FoldNUntil.UseStep)),
		fromFoldList.Build(cg.MakeFoldList, fromFoldList.Child[cg.Type](fg.FoldList.UseType), fromFoldList.Child[cg.Expr](fg.FoldList.UseItems), fromFoldList.Child[cg.Expr](fg.FoldList.UseInitial), fromFoldList.Child[cg.FoldStep](fg.FoldList.UseStep)),
		fromFoldListUntil.Build(cg.MakeFoldListUntil, fromFoldListUntil.Child[cg.Type](fg.FoldListUntil.UseType), fromFoldListUntil.Child[cg.Expr](fg.FoldListUntil.UseItems), fromFoldListUntil.Child[cg.Expr](fg.FoldListUntil.UseInitial), fromFoldListUntil.Child[cg.FoldStep](fg.FoldListUntil.UseStep)),
	)
}
