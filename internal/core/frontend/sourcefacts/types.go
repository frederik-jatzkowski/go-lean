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
	return index.supportsType(typ, record, map[uint]bool{})
}

func (index Index) supportsType(typ lg.GoType, record bool, active map[uint]bool) bool {
	switch t := typ.Case().(type) {
	case lg.TypeMember:
		return !t.Embedded && index.supportsType(t.Type, false, active)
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
						if !index.supportsType(arg, false, active) {
							return false
						}
					}
					return true
				}
				return false
			}
			if t.Kind == "alias" {
				return !t.Generic && index.supportsType(t.Underlying, record, active)
			}
			if index.Objects[t.Object].HasEnum {
				return true
			}
			if !t.PackageScope || t.Generic {
				return false
			}
			// Validate the declaration's type expansion, which starts at the named
			// record rather than a container that happens to refer to it.
			canonical, ok := object.Type.Case().(lg.ResolvedType)
			if !ok || canonical.Kind != "named" {
				return false
			}
			if active[t.Object] {
				return true
			}
			active[t.Object] = true
			valid := index.supportsType(canonical.Underlying, true, active)
			delete(active, t.Object)
			return valid
		case "struct":
			if !record {
				return false
			}
			for _, field := range Items(t.Fields) {
				if !index.supportsType(field, false, active) {
					return false
				}
			}
			return true
		}
	}
	return false
}
