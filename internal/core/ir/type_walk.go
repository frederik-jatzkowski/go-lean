package ir

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/supportedgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

// TypeFromChecked constructs an IR type without making subset decisions.
//
//golean:export
//golean:termination:by sizeOf t
func TypeFromChecked(source supportedgo.Program, t supportedgo.CheckedType) Type {
	if t.Kind == supportedgo.ScalarShape {
		return ScalarFromLoaded(t.Scalar)
	}
	if t.Kind == supportedgo.CuratedShape {
		if t.First.IsSome() {
			if t.Second.IsSome() {
				return CuratedTypeFromArguments(t.Curated, TypeFromChecked(source, t.First.Get()), TypeFromChecked(source, t.Second.Get()))
			}
		}
		return Type{}
	}
	obj := source.ObjectOrMissing(t.Object)
	symbol := Symbol{Package: obj.Package, Name: obj.Name}
	if t.Kind == supportedgo.RecordShape {
		return NewTypeRecordType(RecordType{Symbol: symbol})
	}
	if t.Kind == supportedgo.EnumShape {
		return NewTypeEnumTypeRef(EnumTypeRef{Symbol: symbol})
	}
	return Type{}
}

type checkedFields struct {
	Source supportedgo.Program
	Fields lean.List[Field]
}

func lowerCheckedField(field supportedgo.CheckedField, state checkedFields) checkedFields {
	value := Field{Name: field.Name, Type: TypeFromChecked(state.Source, field.Type)}
	return checkedFields{Source: state.Source, Fields: lean.Cons(value, state.Fields)}
}

func prependCheckedField(field Field, fields lean.List[Field]) lean.List[Field] {
	return lean.Cons(field, fields)
}

// DeclarationFromCheckedType materializes a validated named type declaration.
//
//golean:export
func DeclarationFromCheckedType(source supportedgo.Program, checked supportedgo.CheckedTypeDeclaration) Declaration {
	obj := source.ObjectOrMissing(checked.Object)
	symbol := Symbol{Package: obj.Package, Name: obj.Name}
	reversed := lean.FoldList(checked.Fields, checkedFields{Source: source, Fields: lean.List[Field]{}}, lowerCheckedField)
	fields := lean.FoldList(reversed.Fields, lean.List[Field]{}, prependCheckedField)
	if checked.Kind == supportedgo.EnumShape {
		return NewDeclarationEnum(Enum{Symbol: symbol, Variants: fields, Default: checked.Default})
	}
	return NewDeclarationStruct(Struct{Symbol: symbol, Fields: fields, Recursive: checked.SelfBox})
}
