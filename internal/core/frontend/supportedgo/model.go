// Package supportedgo contains the data produced by successful Go subset checking.
//
//golean:generate:enum CheckedDeclaration { MissingDeclaration default, NamedTypeDeclaration, MutualTypeDeclaration, AliasDeclaration, ConstantDeclaration, FunctionDeclaration, CheckedContractDeclaration }
package supportedgo

import "github.com/frederik-jatzkowski/go-lean/pkg/lean"

// Program contains only the packages, symbols, and traversal limits needed by Lean lowering.
type Program struct {
	Symbols    lean.Array[Symbol]
	TypeCount  uint
	Packages   lean.Array[CheckedPackage]
	NamedTypes lean.OrderedMap[ObjectID, CheckedTypeDeclaration]
}

type Symbol struct {
	Package, Name, ModelName, ConstantValue string
}

type CheckedPackage struct {
	Path, Name, Dir      string
	WordBits             int
	Imports, LeanImports lean.Array[string]
	Declarations         lean.Array[CheckedDeclaration]
	Laws                 lean.Array[CheckedLaw]
	Folds                FoldFlavor
}

//golean:export
func (p Program) ObjectOrMissing(id ObjectID) Symbol {
	missing := Symbol{Package: "", Name: "", ModelName: "", ConstantValue: ""}
	return p.Symbols.Get(uint(id)).UnwrapOr(missing)
}

type ObjectID uint

type Proposition struct {
	Name, Lean string
}

type CheckedType struct {
	Kind          TypeShapeKind
	Scalar        ScalarKind
	Curated       CuratedType
	Object        ObjectID
	First, Second lean.Box[CheckedType]
}

type CheckedField struct {
	Name string
	Type CheckedType
}

type CheckedTypeDeclaration struct {
	Kind    TypeShapeKind
	Object  ObjectID
	Fields  lean.List[CheckedField]
	Default int
	SelfBox bool
}

type CheckedContract struct {
	Params lean.Array[CheckedType]
	Result CheckedType
}

type CheckedExpr struct {
	Kind      CheckedExprKind
	Type      CheckedType
	Object    ObjectID
	Name      string
	Operation uint8
	Abstract  bool
	Arguments lean.Array[CheckedExprID]
	Binding   int
	Cases     lean.Array[CheckedMatchCase]
}

type CheckedMatchCase struct {
	Variant string
	Binding int
	Value   CheckedExprID
}

type PrimitiveOp uint8

const (
	OpMakeSome PrimitiveOp = iota + 1
	OpMakeNone
	OpListNil
	OpListCons
	OpListIsEmpty
	OpOptionIsSome
	OpOptionUnwrapOr
	OpBoxRead
	OpArrayPush
	OpByteArrayPush
	OpArrayPop
	OpArrayGet
	OpByteArrayGet
	OpBitVecGet
	OpArraySet
	OpByteArraySet
	OpBitVecSet
	OpCollectionSize
	OpByteArrayExtract
	OpMapFind
	OpMapContains
	OpMapInsert
	OpMapErase
	OpSetContains
	OpSetInsert
	OpSetErase
	OpMakeBitVec
	OpBitVecWidth
	OpBitVecToUint64
	OpMakeOk
	OpMakeErr
	OpResultIsOk
	OpResultIsErr
	OpResultValue
	OpResultError
)

type ScalarKind uint8

const (
	NotScalar ScalarKind = iota
	ScalarBool
	ScalarString
	ScalarInt8
	ScalarInt16
	ScalarInt32
	ScalarInt64
	ScalarUInt8
	ScalarUInt16
	ScalarUInt32
	ScalarUInt64
)

type TypeShapeKind uint8

const (
	UnsupportedShape TypeShapeKind = iota
	ScalarShape
	CuratedShape
	EnumShape
	RecordShape
)

type CuratedType uint8

const (
	UnknownCuratedType CuratedType = iota
	CuratedArray
	CuratedBytes
	CuratedMap
	CuratedSet
	CuratedBox
	CuratedOption
	CuratedBitVec
	CuratedList
	CuratedFoldControl
	CuratedResult
)

type CheckedExprKind uint8

const (
	CheckedConstant CheckedExprKind = iota + 1
	CheckedLocal
	CheckedUnary
	CheckedBinary
	CheckedSelector
	CheckedComposite
	CheckedEmpty
	CheckedZero
	CheckedConstructor
	CheckedPrimitive
	CheckedCall
	CheckedIf
	CheckedLet
	CheckedJoin
	CheckedJump
	CheckedMatch
)

type FoldFlavor uint8

const (
	CheckedFoldN FoldFlavor = 1 << iota
	CheckedFoldNUntil
	CheckedFoldList
	CheckedFoldListUntil
)

type CheckedExprID uint

type MissingDeclaration struct{}
type NamedTypeDeclaration struct{ Object ObjectID }
type MutualTypeDeclaration struct{ Group lean.Array[ObjectID] }
type AliasDeclaration struct {
	Object ObjectID
	Type   CheckedType
}
type ConstantDeclaration struct {
	Object ObjectID
	Type   CheckedType
}
type FunctionDeclaration struct {
	Object   ObjectID
	Function CheckedFunction
}

//golean:export
func (d CheckedDeclaration) NamedTypeObject() ObjectID {
	switch value := d.Case().(type) {
	case NamedTypeDeclaration:
		return value.Object
	case MissingDeclaration:
		return 0
	case MutualTypeDeclaration:
		return 0
	case AliasDeclaration:
		return 0
	case ConstantDeclaration:
		return 0
	case FunctionDeclaration:
		return 0
	case CheckedContractDeclaration:
		return 0
	}
	return 0
}

type CheckedParameter struct {
	Type    CheckedType
	Binding int
	Name    string
	Unused  bool
}

type CheckedFunction struct {
	Body        lean.Array[CheckedExpr]
	Root        CheckedExprID
	Result      CheckedType
	Params      lean.Array[CheckedParameter]
	Contracts   lean.Array[ObjectID]
	Termination string
}

type CheckedContractDeclaration struct {
	Caller, Callee ObjectID
	Assumptions    lean.Array[Proposition]
	Signature      CheckedContract
}

type CheckedLaw struct {
	Proposition Proposition
	Caller      ObjectID
	Contracts   lean.Array[ObjectID]
}
