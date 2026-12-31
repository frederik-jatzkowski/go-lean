package selectionmodel

import (
	lg "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	sf "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/sourcefacts"
)

// hideOpaque removes the bodies of opaque functions. It also removes unmarked
// declarations that are only used by those bodies, so that they can be any Go.
func hideOpaque(files []lg.Node, objects map[uint]lg.Object) []lg.Node {
	declarations := map[uint]lg.Node{}
	methods := map[uint][]uint{}
	var opaque []uint
	forEachDeclaration(files, func(node lg.Node) {
		for _, id := range sf.IDs(node) {
			declarations[id] = node
			if objects[id].Function.Opaque {
				opaque = append(opaque, id)
			}
		}
		if fn, ok := node.Case().(lg.FuncDecl); ok && fn.HasReceiver {
			sf.Walk(fn.Recv, func(node lg.Node) bool {
				if name, ok := node.Case().(lg.Ident); ok && objects[name.Object].Kind == "type" {
					methods[name.Object] = append(methods[name.Object], fn.Object)
				}
				return true
			})
		}
	})
	if len(opaque) == 0 {
		return files
	}

	// Methods of a type belong to it, even if no opaque body calls them.
	hidden := map[uint]bool{}
	for _, id := range opaque {
		fn := declarations[id].Case().(lg.FuncDecl)
		reach(fn.Body, declarations, methods, hidden)
	}
	for _, id := range opaque {
		declarations[id] = withoutOpaqueBody(declarations[id], objects)
	}
	visible := map[uint]bool{}
	for id, node := range declarations {
		if !hidden[id] || objects[id].Function.Selected {
			visible[id] = true
			reach(node, declarations, nil, visible)
		}
	}

	keep := func(node lg.Node) bool {
		ids := sf.IDs(node)
		for _, id := range ids {
			if visible[id] {
				return true
			}
		}
		return len(ids) == 0
	}
	var result []lg.Node
	for _, node := range files {
		file, ok := node.Case().(lg.File)
		if !ok {
			result = append(result, node)
			continue
		}
		var kept []lg.Node
		for _, node := range sf.Items(file.Decls) {
			if group, ok := node.Case().(lg.GenDecl); ok {
				var specs []lg.Node
				for _, spec := range sf.Items(group.Specs) {
					if keep(spec) {
						specs = append(specs, spec)
					}
				}
				group.Specs = sf.List(specs)
				kept = append(kept, lg.NewNodeGenDecl(group))
			} else if keep(node) {
				kept = append(kept, withoutOpaqueBody(node, objects))
			}
		}
		file.Decls = sf.List(kept)
		result = append(result, lg.NewNodeFile(file))
	}
	return result
}

func forEachDeclaration(files []lg.Node, visit func(lg.Node)) {
	for _, node := range files {
		file, ok := node.Case().(lg.File)
		if !ok {
			continue
		}
		for _, node := range sf.Items(file.Decls) {
			if group, ok := node.Case().(lg.GenDecl); ok {
				for _, spec := range sf.Items(group.Specs) {
					visit(spec)
				}
			} else {
				visit(node)
			}
		}
	}
}

// reach marks the package declarations that a node uses, directly or not.
func reach(node lg.Node, declarations map[uint]lg.Node, methods map[uint][]uint, seen map[uint]bool) {
	var visit func(uint)
	walk := func(node lg.Node) {
		sf.Walk(node, func(node lg.Node) bool {
			switch n := node.Case().(type) {
			case lg.Ident:
				visit(n.Object)
			case lg.SelectorExpr:
				visit(n.Object)
			}
			return true
		})
	}
	visit = func(id uint) {
		declaration, ok := declarations[id]
		if !ok || seen[id] {
			return
		}
		seen[id] = true
		walk(declaration)
		for _, method := range methods[id] {
			visit(method)
		}
	}
	walk(node)
}

func withoutOpaqueBody(node lg.Node, objects map[uint]lg.Object) lg.Node {
	fn, ok := node.Case().(lg.FuncDecl)
	if !ok || !objects[fn.Object].Function.Opaque {
		return node
	}
	fn.Body = lg.MakeMissing()
	return lg.NewNodeFuncDecl(fn)
}
