package sourcefacts

import lg "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"

func (index Index) SupportsSignature(typ lg.GoType) bool {
	t, ok := typ.Case().(lg.ResolvedType)
	if !ok || t.Kind != "signature" || t.Generic || t.Variadic {
		return false
	}
	if receiver, ok := t.Receiver.Case().(lg.TypeMember); ok && !index.SupportsType(receiver.Type, false) {
		return false
	}
	for _, p := range Items(t.Parameters) {
		if !index.SupportsType(p, false) {
			return false
		}
	}
	outputs := Items(t.Results)
	return len(outputs) == 1 && index.SupportsType(outputs[0], false)
}

func (index Index) SupportsType(typ lg.GoType, record bool) bool {
	switch t := typ.Case().(type) {
	case lg.TypeMember:
		return !t.Embedded && index.SupportsType(t.Type, false)
	case lg.RecursiveType:
		return index.Types[t.Identity] != 0
	case lg.ResolvedType:
		switch t.Kind {
		case "basic":
			switch t.Basic {
			case "bool", "string", "int", "uint", "int8", "int16", "int32", "int64", "uint8", "uint16", "uint32", "uint64",
				"untyped bool", "untyped string", "untyped int", "untyped rune":
				return true
			}
		case "named", "alias":
			object := index.Objects[t.Object]
			if object.Package == CuratedPackage {
				switch object.Name {
				case "Array", "ByteArray", "OrderedMap", "OrderedSet", "Box", "Option", "BitVec", "List", "FoldControl", "Result":
					for _, arg := range Items(t.Arguments) {
						if !index.SupportsType(arg, false) {
							return false
						}
					}
					return true
				}
				return false
			}
			if t.Kind == "alias" {
				return !t.Generic && index.SupportsType(t.Underlying, record)
			}
			if index.Objects[t.Object].HasEnum {
				return true
			}
			return t.PackageScope && !t.Generic && index.SupportsType(t.Underlying, true)
		case "struct":
			if !record {
				return false
			}
			for _, field := range Items(t.Fields) {
				if !index.SupportsType(field, false) {
					return false
				}
			}
			return true
		}
	}
	return false
}
