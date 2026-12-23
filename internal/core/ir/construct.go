package ir

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/supportedgo"

	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

func primitiveExpr(value Primitive) Expr {
	return NewExprPrimitiveExpr(PrimitiveExpr{Primitive: value})
}

//golean:export
func NewEmptyValueExpr(t Type) Expr {
	return primitiveExpr(NewPrimitiveEmptyValue(EmptyValue{Type: t}))
}

// PrimitiveFromOperation constructs a primitive expression from its resolved
// operation, type, arguments, and Box.Get zero fallback.
//
//golean:export
func PrimitiveFromOperation(op supportedgo.PrimitiveOp, t Type, args lean.Array[Expr], fallback Expr) Expr {
	first := args.Get(0).UnwrapOr(Expr{})
	second := args.Get(1).UnwrapOr(Expr{})
	third := args.Get(2).UnwrapOr(Expr{})
	if op == supportedgo.OpMakeSome {
		return primitiveExpr(NewPrimitiveMakeSome(MakeSome{Value: first}))
	}
	if op == supportedgo.OpMakeNone {
		return primitiveExpr(NewPrimitiveMakeNone(MakeNone{Type: t}))
	}
	if op == supportedgo.OpListNil {
		return primitiveExpr(NewPrimitiveListNil(ListNil{Type: t}))
	}
	if op == supportedgo.OpListCons {
		return primitiveExpr(NewPrimitiveListCons(ListCons{Head: first, Tail: second}))
	}
	if op == supportedgo.OpListIsEmpty {
		return primitiveExpr(NewPrimitiveListIsEmpty(ListIsEmpty{Items: first}))
	}
	if op == supportedgo.OpOptionIsSome {
		return primitiveExpr(NewPrimitiveOptionIsSome(OptionIsSome{Option: first}))
	}
	if op == supportedgo.OpOptionUnwrapOr {
		return primitiveExpr(NewPrimitiveOptionUnwrapOr(OptionUnwrapOr{Option: first, Fallback: second}))
	}
	if op == supportedgo.OpMakeOk {
		return resultOkExpr(t, first)
	}
	if op == supportedgo.OpMakeErr {
		return primitiveExpr(NewPrimitiveMakeErr(MakeErr{Type: t, Failure: first}))
	}
	if op == supportedgo.OpResultIsOk {
		return primitiveExpr(NewPrimitiveResultIsOk(ResultIsOk{Result: first}))
	}
	if op == supportedgo.OpResultIsErr {
		return primitiveExpr(NewPrimitiveResultIsErr(ResultIsErr{Result: first}))
	}
	if op == supportedgo.OpResultValue {
		return primitiveExpr(NewPrimitiveResultValue(ResultValue{Result: first}))
	}
	if op == supportedgo.OpResultError {
		return primitiveExpr(NewPrimitiveResultError(ResultError{Result: first}))
	}
	if op == supportedgo.OpBoxRead {
		return primitiveExpr(NewPrimitiveBoxRead(BoxRead{Box: first, Fallback: fallback}))
	}
	if op == supportedgo.OpArrayPush {
		return primitiveExpr(NewPrimitiveArrayPush(ArrayPush{Array: first, Value: second}))
	}
	if op == supportedgo.OpByteArrayPush {
		return primitiveExpr(NewPrimitiveByteArrayPush(ByteArrayPush{Bytes: first, Value: second}))
	}
	if op == supportedgo.OpArrayPop {
		return primitiveExpr(NewPrimitiveArrayPop(ArrayPop{Array: first}))
	}
	if op == supportedgo.OpArrayGet {
		return primitiveExpr(NewPrimitiveArrayGet(ArrayGet{Array: first, Index: second}))
	}
	if op == supportedgo.OpByteArrayGet {
		return primitiveExpr(NewPrimitiveByteArrayGet(ByteArrayGet{Bytes: first, Index: second}))
	}
	if op == supportedgo.OpBitVecGet {
		return primitiveExpr(NewPrimitiveBitVecGet(BitVecGet{Bits: first, Index: second}))
	}
	if op == supportedgo.OpArraySet {
		return primitiveExpr(NewPrimitiveArraySet(ArraySet{Array: first, Index: second, Value: third}))
	}
	if op == supportedgo.OpByteArraySet {
		return primitiveExpr(NewPrimitiveByteArraySet(ByteArraySet{Bytes: first, Index: second, Value: third}))
	}
	if op == supportedgo.OpBitVecSet {
		return primitiveExpr(NewPrimitiveBitVecSet(BitVecSet{Type: t, Bits: first, Index: second, Value: third}))
	}
	if op == supportedgo.OpCollectionSize {
		return primitiveExpr(NewPrimitiveCollectionSize(CollectionSize{Collection: first}))
	}
	if op == supportedgo.OpByteArrayExtract {
		return primitiveExpr(NewPrimitiveByteArrayExtract(ByteArrayExtract{Bytes: first, Start: second, End: third}))
	}
	if op == supportedgo.OpMapFind {
		return primitiveExpr(NewPrimitiveMapFind(MapFind{Map: first, Key: second}))
	}
	if op == supportedgo.OpMapContains {
		return primitiveExpr(NewPrimitiveMapContains(MapContains{Map: first, Key: second}))
	}
	if op == supportedgo.OpMapInsert {
		return primitiveExpr(NewPrimitiveMapInsert(MapInsert{Map: first, Key: second, Value: third}))
	}
	if op == supportedgo.OpMapErase {
		return primitiveExpr(NewPrimitiveMapErase(MapErase{Map: first, Key: second}))
	}
	if op == supportedgo.OpSetContains {
		return primitiveExpr(NewPrimitiveSetContains(SetContains{Set: first, Key: second}))
	}
	if op == supportedgo.OpSetInsert {
		return primitiveExpr(NewPrimitiveSetInsert(SetInsert{Set: first, Key: second}))
	}
	if op == supportedgo.OpSetErase {
		return primitiveExpr(NewPrimitiveSetErase(SetErase{Set: first, Key: second}))
	}
	if op == supportedgo.OpMakeBitVec {
		return primitiveExpr(NewPrimitiveMakeBitVec(MakeBitVec{Width: first, Value: second}))
	}
	if op == supportedgo.OpBitVecWidth {
		return primitiveExpr(NewPrimitiveBitVecWidth(BitVecWidth{Bits: first}))
	}
	if op == supportedgo.OpBitVecToUint64 {
		return primitiveExpr(NewPrimitiveBitVecToUint64(BitVecToUint64{Bits: first}))
	}
	return Expr{}
}

func resultOkExpr(t Type, value Expr) Expr {
	return primitiveExpr(NewPrimitiveMakeOk(MakeOk{Type: t, Value: value}))
}

// ScalarFromLoaded constructs the IR type for a supported Go scalar.
//
//golean:export
func ScalarFromLoaded(s supportedgo.ScalarKind) Type {
	if s == supportedgo.ScalarBool {
		return NewTypeScalarType(ScalarType{Scalar: Bool})
	}
	if s == supportedgo.ScalarString {
		return NewTypeScalarType(ScalarType{Scalar: String})
	}
	if s == supportedgo.ScalarInt8 {
		return NewTypeScalarType(ScalarType{Scalar: Int8})
	}
	if s == supportedgo.ScalarInt16 {
		return NewTypeScalarType(ScalarType{Scalar: Int16})
	}
	if s == supportedgo.ScalarInt32 {
		return NewTypeScalarType(ScalarType{Scalar: Int32})
	}
	if s == supportedgo.ScalarInt64 {
		return NewTypeScalarType(ScalarType{Scalar: Int64})
	}
	if s == supportedgo.ScalarUInt8 {
		return NewTypeScalarType(ScalarType{Scalar: UInt8})
	}
	if s == supportedgo.ScalarUInt16 {
		return NewTypeScalarType(ScalarType{Scalar: UInt16})
	}
	if s == supportedgo.ScalarUInt32 {
		return NewTypeScalarType(ScalarType{Scalar: UInt32})
	}
	if s == supportedgo.ScalarUInt64 {
		return NewTypeScalarType(ScalarType{Scalar: UInt64})
	}
	return Type{}
}

// FoldFromOperation builds an IR fold with a resolved direct or abstract step.
//
//golean:export
func FoldFromOperation(kind FoldKind, input Expr, seed Expr, symbol Symbol, abstract bool) Expr {
	step := foldStep(symbol, abstract)
	if kind == FoldN {
		return foldExpr(NewFoldCountFold(CountFold{Count: input, Initial: seed, Step: step}))
	}
	if kind == FoldNUntil {
		return foldExpr(NewFoldCountUntilFold(CountUntilFold{Count: input, Initial: seed, Step: step}))
	}
	if kind == FoldList {
		return foldExpr(NewFoldListFold(ListFold{Items: input, Initial: seed, Step: step}))
	}
	if kind == FoldListUntil {
		return foldExpr(NewFoldListUntilFold(ListUntilFold{Items: input, Initial: seed, Step: step}))
	}
	return Expr{}
}

func foldStep(symbol Symbol, abstract bool) FoldStep {
	if abstract {
		return NewFoldStepAbstractStep(AbstractStep{Target: symbol})
	}
	return NewFoldStepDirectStep(DirectStep{Target: symbol})
}

func foldExpr(f Fold) Expr {
	return NewExprFoldExpr(FoldExpr{Fold: f})
}

// CuratedTypeFromArguments constructs a collection or other curated Go type.
// Each argument is the already-resolved IR type in the corresponding position.
//
//golean:export
func CuratedTypeFromArguments(kind supportedgo.CuratedType, first Type, second Type) Type {
	if kind == supportedgo.CuratedArray {
		return NewTypeArrayType(ArrayType{Element: first})
	}
	if kind == supportedgo.CuratedBytes {
		return NewTypeByteArrayType(ByteArrayType{})
	}
	if kind == supportedgo.CuratedMap {
		return NewTypeMapType(MapType{Key: first, Value: second})
	}
	if kind == supportedgo.CuratedSet {
		return NewTypeSetType(SetType{Key: first})
	}
	if kind == supportedgo.CuratedOption {
		return NewTypeOptionType(OptionType{Element: first})
	}
	if kind == supportedgo.CuratedBitVec {
		return NewTypeBitVecType(BitVecType{})
	}
	if kind == supportedgo.CuratedList {
		return NewTypeListType(ListType{Element: first})
	}
	if kind == supportedgo.CuratedFoldControl {
		return NewTypeFoldControlType(FoldControlType{Element: first})
	}
	if kind == supportedgo.CuratedBox {
		return NewTypeBoxType(BoxType{Element: first})
	}
	if kind == supportedgo.CuratedResult {
		return NewTypeResultType(ResultType{Value: first, Failure: second})
	}
	return Type{}
}

type recursiveGroupBuild struct {
	Declarations lean.Array[Declaration]
	Members      lean.List[MutualMember]
}

func prependRecursiveMember(index uint, state recursiveGroupBuild) recursiveGroupBuild {
	item := state.Declarations.Get(state.Declarations.Size() - 1 - index).UnwrapOr(Declaration{})
	switch declaration := item.Case().(type) {
	case Struct:
		member := NewMutualMemberMutualRecord(MutualRecord{Record: declaration})
		return recursiveGroupBuild{Declarations: state.Declarations, Members: lean.Cons(member, state.Members)}
	case Enum:
		member := NewMutualMemberMutualEnum(MutualEnum{Enum: declaration})
		return recursiveGroupBuild{Declarations: state.Declarations, Members: lean.Cons(member, state.Members)}
	case MissingDeclaration:
		return state
	case Mutual:
		return state
	case TypeAlias:
		return state
	case NamedConstant:
		return state
	case Function:
		return state
	case Contract:
		return state
	}
	return state
}

// RecursiveGroupFromDeclarations builds the declaration for a validated
// component, keeping its member order.
//
//golean:export
func RecursiveGroupFromDeclarations(declarations lean.Array[Declaration]) Declaration {
	if declarations.Size() <= 1 {
		return declarations.Get(0).UnwrapOr(Declaration{})
	}
	initial := recursiveGroupBuild{Declarations: declarations, Members: lean.List[MutualMember]{}}
	group := lean.FoldN(declarations.Size(), initial, prependRecursiveMember)
	return NewDeclarationMutual(Mutual{Types: group.Members})
}
