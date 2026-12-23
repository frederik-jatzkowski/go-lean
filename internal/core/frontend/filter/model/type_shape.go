package filtermodel

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/supportedgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

type TypeShape struct {
	Kind       supportedgo.TypeShapeKind
	Scalar     supportedgo.ScalarKind
	Curated    supportedgo.CuratedType
	Object     supportedgo.ObjectID
	Arguments  lean.Array[TypeID]
	Fields     lean.Array[supportedgo.ObjectID]
	Diagnostic Diagnostic
}

func classifyCuratedType(name string) supportedgo.CuratedType {
	if name == "Array" {
		return supportedgo.CuratedArray
	}
	if name == "ByteArray" {
		return supportedgo.CuratedBytes
	}
	if name == "OrderedMap" {
		return supportedgo.CuratedMap
	}
	if name == "OrderedSet" {
		return supportedgo.CuratedSet
	}
	if name == "Box" {
		return supportedgo.CuratedBox
	}
	if name == "Option" {
		return supportedgo.CuratedOption
	}
	if name == "BitVec" {
		return supportedgo.CuratedBitVec
	}
	if name == "List" {
		return supportedgo.CuratedList
	}
	if name == "FoldControl" {
		return supportedgo.CuratedFoldControl
	}
	if name == "Result" {
		return supportedgo.CuratedResult
	}
	return supportedgo.UnknownCuratedType
}

func unsupportedShape(issue Diagnostic) TypeShape {
	return TypeShape{Kind: supportedgo.UnsupportedShape, Scalar: supportedgo.NotScalar, Curated: supportedgo.UnknownCuratedType, Object: 0,
		Arguments: lean.Array[TypeID]{}, Fields: lean.Array[supportedgo.ObjectID]{}, Diagnostic: issue}
}

func scalarShape(t Type, wordBits int, pos string) TypeShape {
	scalar := t.Scalar(wordBits)
	if scalar == supportedgo.NotScalar {
		return unsupportedShape(Diagnostic{Code: UnsupportedScalarType, Pos: pos, Detail: t.Display})
	}
	return TypeShape{Kind: supportedgo.ScalarShape, Scalar: scalar, Curated: supportedgo.UnknownCuratedType, Object: 0,
		Arguments: lean.Array[TypeID]{}, Fields: lean.Array[supportedgo.ObjectID]{}, Diagnostic: validDiagnostic()}
}

// ClassifyType resolves aliases and checks the outer type before its
// children or dependencies are visited.
//
//golean:export
func (p Program) ClassifyType(id TypeID, wordBits int, pos string) TypeShape {
	original := p.LookupType(id).UnwrapOr(emptyLoadedType())
	declared := p.LookupObject(original.Object).UnwrapOr(emptyLoadedObject())
	if declared.Issue != "" {
		return unsupportedShape(Diagnostic{Code: LoadedTypeIssue, Pos: "", Detail: declared.Issue})
	}
	t := p.Unalias(id)
	if t.Kind == BasicType {
		return scalarShape(t, wordBits, pos)
	}
	if t.Kind == NamedType {
		return p.classifyNamed(original.Display, t, wordBits, pos)
	}
	return unsupportedShape(Diagnostic{Code: UnsupportedGoType, Pos: pos, Detail: original.Display})
}

func (p Program) classifyNamed(display string, t Type, wordBits int, pos string) TypeShape {
	obj := p.LookupObject(t.Object).UnwrapOr(emptyLoadedObject())
	if obj.Issue != "" {
		return unsupportedShape(Diagnostic{Code: LoadedTypeIssue, Pos: "", Detail: obj.Issue})
	}
	if obj.Package == Curated {
		kind := classifyCuratedType(obj.Name)
		if kind != supportedgo.UnknownCuratedType {
			return TypeShape{Kind: supportedgo.CuratedShape, Scalar: supportedgo.NotScalar, Curated: kind, Object: t.Object,
				Arguments: t.Args, Fields: lean.Array[supportedgo.ObjectID]{}, Diagnostic: validDiagnostic()}
		}
		return unsupportedShape(Diagnostic{Code: UnsupportedGoType, Pos: pos, Detail: display})
	}
	if t.Generic {
		return unsupportedShape(Diagnostic{Code: UnsupportedGoType, Pos: pos, Detail: display})
	}
	if obj.Enum.IsSome() {
		return TypeShape{Kind: supportedgo.EnumShape, Scalar: supportedgo.NotScalar, Curated: supportedgo.UnknownCuratedType, Object: t.Object,
			Arguments: lean.Array[TypeID]{}, Fields: lean.Array[supportedgo.ObjectID]{}, Diagnostic: validDiagnostic()}
	}
	underlying := p.LookupType(t.Underlying).UnwrapOr(emptyLoadedType())
	if underlying.Kind == BasicType {
		return scalarShape(underlying, wordBits, pos)
	}
	if underlying.Kind == StructType && t.PackageScope {
		return TypeShape{Kind: supportedgo.RecordShape, Scalar: supportedgo.NotScalar, Curated: supportedgo.UnknownCuratedType, Object: t.Object,
			Arguments: lean.Array[TypeID]{}, Fields: underlying.Fields, Diagnostic: validDiagnostic()}
	}
	return unsupportedShape(Diagnostic{Code: UnsupportedGoType, Pos: pos, Detail: display})
}

// ValidateField checks the Go field shape required for a modeled record.
//
//golean:export
func (o Object) ValidateField() Diagnostic {
	if o.Embedded || o.Name == "_" {
		return Diagnostic{Code: UnsupportedRecordField, Pos: o.Pos, Detail: ""}
	}
	return validDiagnostic()
}
