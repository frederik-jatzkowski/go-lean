package dependencycheckmodel

import (
	lg "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	sf "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/sourcefacts"
)

type typeEdge struct {
	target     uint
	containers int
	container  string
}

func (c *checker) typeEdges(t lg.GoType, depth int, container string, edges *[]typeEdge) {
	switch v := t.Case().(type) {
	case lg.TypeMember:
		c.typeEdges(v.Type, depth, container, edges)
	case lg.RecursiveType:
		if id := c.index.Types[v.Identity]; id != 0 {
			*edges = append(*edges, typeEdge{id, depth, container})
		}
	case lg.ResolvedType:
		switch v.Kind {
		case "alias":
			c.typeEdges(v.Underlying, depth, container, edges)
		case "struct":
			for _, field := range sf.Items(v.Fields) {
				c.typeEdges(field, depth, container, edges)
			}
		case "named":
			object := c.index.Objects[v.Object]
			if object.Package == sf.CuratedPackage {
				for _, argument := range sf.Items(v.Arguments) {
					c.typeEdges(argument, depth+1, object.Name, edges)
				}
			} else if v.Object != 0 {
				*edges = append(*edges, typeEdge{v.Object, depth, container})
			}
		}
	}
}

func (c *checker) checkTypeGroups(types []uint) {
	graph := make(map[uint][]typeEdge, len(types))
	for _, id := range types {
		object := c.index.Objects[id]
		if object.HasEnum {
			for _, target := range sf.Items(object.EnumPayloads) {
				graph[id] = append(graph[id], typeEdge{target: target.Value})
			}
		} else if t, ok := object.Type.Case().(lg.ResolvedType); ok {
			var edges []typeEdge
			c.typeEdges(t.Underlying, 0, "", &edges)
			graph[id] = edges
		}
	}
	targets := make(map[uint][]uint, len(graph))
	for id, edges := range graph {
		for _, edge := range edges {
			targets[id] = append(targets[id], edge.target)
		}
	}
	for _, group := range components(types, targets) {
		members := map[uint]bool{}
		for _, id := range group {
			members[id] = true
		}
		for _, id := range group {
			for _, edge := range graph[id] {
				if members[edge.target] && !validRecursiveEdge(edge) {
					c.reject("recursive_type_edge", "unsupported container in recursive type "+c.index.Objects[id].Name, sf.Span(c.index.Declarations[id]))
				}
			}
		}
	}
}

// validRecursiveEdge accepts references that Lean's inductive types support.
// Go itself rejects groups without indirection.
func validRecursiveEdge(edge typeEdge) bool {
	if edge.containers == 0 {
		return true
	}
	if edge.containers != 1 {
		return false
	}
	switch edge.container {
	case "Box", "Array", "List", "Option", "FoldControl", "Result":
		return true
	}
	return false
}

// components visits declaration dependencies in input order.
func components(ids []uint, graph map[uint][]uint) [][]uint {
	var groups [][]uint
	var stack []uint
	type state struct {
		number, low int
		active      bool
	}
	states := map[uint]state{}
	known := make(map[uint]bool, len(ids))
	for _, id := range ids {
		known[id] = true
	}
	count := 0
	var visit func(uint)
	visit = func(id uint) {
		count++
		node := state{number: count, low: count, active: true}
		states[id] = node
		stack = append(stack, id)
		for _, next := range graph[id] {
			if !known[next] {
				continue
			}
			target := states[next]
			if target.number == 0 {
				visit(next)
				node.low = min(node.low, states[next].low)
			} else if target.active {
				node.low = min(node.low, target.number)
			}
		}
		states[id] = node
		if node.low != node.number {
			return
		}
		var members []uint
		for len(stack) != 0 {
			last := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			item := states[last]
			item.active = false
			states[last] = item
			members = append(members, last)
			if last == id {
				break
			}
		}
		groups = append(groups, members)
	}
	for _, id := range ids {
		if states[id].number == 0 {
			visit(id)
		}
	}
	return groups
}
