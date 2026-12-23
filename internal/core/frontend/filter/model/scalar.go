package filtermodel

import "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/supportedgo"

// AllowsIdentityConversion reports whether two underlying basic types are
// the same supported scalar, independent of the target word width.
//
//golean:export
func (t Type) AllowsIdentityConversion(source Type) bool {
	return t.Kind == BasicType && source.Kind == BasicType &&
		t.Basic == source.Basic && t.Scalar(64) != supportedgo.NotScalar
}

// Scalar classifies basic types at the modeled Go target's word width.
//
//golean:export
func (t Type) Scalar(wordBits int) supportedgo.ScalarKind {
	if t.Basic == "bool" || t.Basic == "untyped bool" {
		return supportedgo.ScalarBool
	}
	if t.Basic == "string" || t.Basic == "untyped string" {
		return supportedgo.ScalarString
	}
	if t.Basic == "int8" {
		return supportedgo.ScalarInt8
	}
	if t.Basic == "int16" {
		return supportedgo.ScalarInt16
	}
	if t.Basic == "int32" || t.Basic == "untyped rune" {
		return supportedgo.ScalarInt32
	}
	if t.Basic == "int64" {
		return supportedgo.ScalarInt64
	}
	if t.Basic == "uint8" {
		return supportedgo.ScalarUInt8
	}
	if t.Basic == "uint16" {
		return supportedgo.ScalarUInt16
	}
	if t.Basic == "uint32" {
		return supportedgo.ScalarUInt32
	}
	if t.Basic == "uint64" {
		return supportedgo.ScalarUInt64
	}
	if t.Basic == "int" || t.Basic == "untyped int" {
		if wordBits == 32 {
			return supportedgo.ScalarInt32
		}
		return supportedgo.ScalarInt64
	}
	if t.Basic == "uint" {
		if wordBits == 32 {
			return supportedgo.ScalarUInt32
		}
		return supportedgo.ScalarUInt64
	}
	return supportedgo.NotScalar
}

func integerWidth(s supportedgo.ScalarKind) int {
	if s == supportedgo.ScalarInt8 || s == supportedgo.ScalarUInt8 {
		return 8
	}
	if s == supportedgo.ScalarInt16 || s == supportedgo.ScalarUInt16 {
		return 16
	}
	if s == supportedgo.ScalarInt32 || s == supportedgo.ScalarUInt32 {
		return 32
	}
	if s == supportedgo.ScalarInt64 || s == supportedgo.ScalarUInt64 {
		return 64
	}
	return 0
}

// FitsScalar checks the range of an integer constant at the classified width.
//
//golean:export
func (c Constant) FitsScalar(kind supportedgo.ScalarKind) bool {
	if !c.Integer {
		return true
	}
	width := integerWidth(kind)
	if width == 0 {
		return false
	}
	if kind >= supportedgo.ScalarUInt8 {
		return !c.Negative && c.MagnitudeBits <= width
	}
	return c.SignedBits <= width
}
