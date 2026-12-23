package filtermodel

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/supportedgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

type RecursiveEdgeKind uint8

const (
	UnsupportedRecursiveContainer RecursiveEdgeKind = iota
	DirectRecursiveEdge
	EnumContainerRecursiveEdge
)

// CheckedTypeEdge is a named reference found in a checked declaration.
type CheckedTypeEdge struct {
	Target supportedgo.ObjectID
	Kind   RecursiveEdgeKind
}

// CheckedTypeEdges walks a checked field type in recursion-diagnostic order.
//
//golean:export
func CheckedTypeEdges(t supportedgo.CheckedType) lean.List[CheckedTypeEdge] {
	return checkedTypeEdges(t, DirectRecursiveEdge, lean.List[CheckedTypeEdge]{})
}

func recursiveContainerArgument(container supportedgo.CuratedType, argument supportedgo.CheckedType, field RecursiveEdgeKind) RecursiveEdgeKind {
	if field != DirectRecursiveEdge || (argument.Kind != supportedgo.RecordShape && argument.Kind != supportedgo.EnumShape) {
		return UnsupportedRecursiveContainer
	}
	if container == supportedgo.CuratedBox {
		return DirectRecursiveEdge
	}
	if container == supportedgo.CuratedList || container == supportedgo.CuratedArray || container == supportedgo.CuratedOption ||
		container == supportedgo.CuratedFoldControl || container == supportedgo.CuratedResult {
		return EnumContainerRecursiveEdge
	}
	return UnsupportedRecursiveContainer
}

//golean:termination:by sizeOf t
func checkedTypeEdges(t supportedgo.CheckedType, kind RecursiveEdgeKind, tail lean.List[CheckedTypeEdge]) lean.List[CheckedTypeEdge] {
	if t.Kind == supportedgo.RecordShape || t.Kind == supportedgo.EnumShape {
		return lean.Cons(CheckedTypeEdge{Target: t.Object, Kind: kind}, tail)
	}
	if t.Kind != supportedgo.CuratedShape {
		return tail
	}
	if t.First.IsSome() {
		first := t.First.Get()
		firstKind := recursiveContainerArgument(t.Curated, first, kind)
		if t.Curated == supportedgo.CuratedMap || t.Curated == supportedgo.CuratedResult {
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
