package loaded

import "github.com/frederik-jatzkowski/go-lean/pkg/lean"

type RecursiveEdgeKind uint8

const (
	UnsupportedRecursiveContainer RecursiveEdgeKind = iota
	DirectRecursiveEdge
	EnumContainerRecursiveEdge
)

// CheckedTypeEdge is a named reference found in a checked declaration.
type CheckedTypeEdge struct {
	Target ObjectID
	Kind   RecursiveEdgeKind
}

// CheckedTypeEdges walks a checked field type in recursion-diagnostic order.
//
//golean:export
func CheckedTypeEdges(t CheckedType) lean.List[CheckedTypeEdge] {
	return checkedTypeEdges(t, DirectRecursiveEdge, lean.List[CheckedTypeEdge]{})
}

func recursiveContainerArgument(container CuratedType, argument CheckedType, field RecursiveEdgeKind) RecursiveEdgeKind {
	if field != DirectRecursiveEdge || (argument.Kind != RecordShape && argument.Kind != EnumShape) {
		return UnsupportedRecursiveContainer
	}
	if container == CuratedBox {
		return DirectRecursiveEdge
	}
	if container == CuratedList || container == CuratedArray || container == CuratedOption ||
		container == CuratedFoldControl || container == CuratedResult {
		return EnumContainerRecursiveEdge
	}
	return UnsupportedRecursiveContainer
}

//golean:termination:by sizeOf t
func checkedTypeEdges(t CheckedType, kind RecursiveEdgeKind, tail lean.List[CheckedTypeEdge]) lean.List[CheckedTypeEdge] {
	if t.Kind == RecordShape || t.Kind == EnumShape {
		return lean.Cons(CheckedTypeEdge{Target: t.Object, Kind: kind}, tail)
	}
	if t.Kind != CuratedShape {
		return tail
	}
	if t.First.IsSome() {
		first := t.First.Get()
		firstKind := recursiveContainerArgument(t.Curated, first, kind)
		if t.Curated == CuratedMap || t.Curated == CuratedResult {
			if t.Second.IsSome() {
				firstEdges := checkedTypeEdges(first, firstKind, tail)
				second := t.Second.Get()
				secondKind := recursiveContainerArgument(t.Curated, second, kind)
				return checkedTypeEdges(second, secondKind, firstEdges)
			}
		}
		return checkedTypeEdges(first, firstKind, tail)
	}
	return tail
}
