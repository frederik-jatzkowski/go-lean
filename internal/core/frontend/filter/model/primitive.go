package filtermodel

import "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/supportedgo"

// CuratedConstructor identifies an allowed package-level constructor.
//
//golean:export
func CuratedConstructor(name string) supportedgo.PrimitiveOp {
	if name == "NewBox" {
		return supportedgo.OpMakeSome
	}
	if name == "Some" {
		return supportedgo.OpMakeSome
	}
	if name == "None" {
		return supportedgo.OpMakeNone
	}
	if name == "Nil" {
		return supportedgo.OpListNil
	}
	if name == "Cons" {
		return supportedgo.OpListCons
	}
	if name == "NewBitVec" {
		return supportedgo.OpMakeBitVec
	}
	if name == "Ok" {
		return supportedgo.OpMakeOk
	}
	if name == "Err" {
		return supportedgo.OpMakeErr
	}
	return 0
}

// CuratedMethod identifies an allowed method on a curated receiver type.
//
//golean:export
func CuratedMethod(receiver string, name string) supportedgo.PrimitiveOp {
	if receiver == "Array" {
		if name == "Push" {
			return supportedgo.OpArrayPush
		}
		if name == "Pop" {
			return supportedgo.OpArrayPop
		}
		if name == "Get" {
			return supportedgo.OpArrayGet
		}
		if name == "Set" {
			return supportedgo.OpArraySet
		}
		if name == "Size" {
			return supportedgo.OpCollectionSize
		}
	}
	if receiver == "ByteArray" {
		if name == "Push" {
			return supportedgo.OpByteArrayPush
		}
		if name == "Get" {
			return supportedgo.OpByteArrayGet
		}
		if name == "Set" {
			return supportedgo.OpByteArraySet
		}
		if name == "Size" {
			return supportedgo.OpCollectionSize
		}
		if name == "Extract" {
			return supportedgo.OpByteArrayExtract
		}
	}
	if receiver == "OrderedMap" {
		if name == "Find" {
			return supportedgo.OpMapFind
		}
		if name == "Contains" {
			return supportedgo.OpMapContains
		}
		if name == "Insert" {
			return supportedgo.OpMapInsert
		}
		if name == "Erase" {
			return supportedgo.OpMapErase
		}
	}
	if receiver == "OrderedSet" {
		if name == "Contains" {
			return supportedgo.OpSetContains
		}
		if name == "Insert" {
			return supportedgo.OpSetInsert
		}
		if name == "Erase" {
			return supportedgo.OpSetErase
		}
	}
	if receiver == "Box" {
		if name == "IsSome" {
			return supportedgo.OpOptionIsSome
		}
		if name == "Get" {
			return supportedgo.OpBoxRead
		}
	}
	if receiver == "Option" {
		if name == "IsSome" {
			return supportedgo.OpOptionIsSome
		}
		if name == "UnwrapOr" {
			return supportedgo.OpOptionUnwrapOr
		}
	}
	if receiver == "Result" {
		if name == "IsOk" {
			return supportedgo.OpResultIsOk
		}
		if name == "IsErr" {
			return supportedgo.OpResultIsErr
		}
		if name == "Value" {
			return supportedgo.OpResultValue
		}
		if name == "Error" {
			return supportedgo.OpResultError
		}
	}
	if receiver == "List" {
		if name == "IsEmpty" {
			return supportedgo.OpListIsEmpty
		}
	}
	if receiver == "BitVec" {
		if name == "Get" {
			return supportedgo.OpBitVecGet
		}
		if name == "Set" {
			return supportedgo.OpBitVecSet
		}
		if name == "Width" {
			return supportedgo.OpBitVecWidth
		}
		if name == "ToUint64" {
			return supportedgo.OpBitVecToUint64
		}
	}
	return 0
}
