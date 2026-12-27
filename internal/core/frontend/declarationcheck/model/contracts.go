package declarationcheckmodel

import (
	lg "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	sf "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/sourcefacts"
)

func (c *checker) contractUses(caller lg.Object, declaration lg.FuncDecl) {
	if caller.Function.Abstract.IsEmpty() {
		return
	}
	if caller.Function.Laws.IsEmpty() {
		c.reject("unverified_contract_root", "abstract dependencies require a verified caller", declaration.Span)
	}
	used := map[uint]bool{}
	sf.Walk(declaration.Body, func(node lg.Node) bool {
		if call, ok := node.Case().(lg.CallExpr); ok {
			used[c.index.ConcreteCallTarget(call)] = true
		}
		return true
	})
	seen := map[uint]bool{}
	for _, target := range sf.Items(caller.Function.Abstract) {
		object := c.index.Objects[target.Object]
		signature, ok := object.Type.Case().(lg.ResolvedType)
		if object.Kind != "function" || target.Object == declaration.Object || !ok || sf.HasReceiver(signature) || !c.index.SupportsSignature(object.Type) {
			c.reject("contract_target", "invalid abstract target "+target.Name, declaration.Span)
		}
		if seen[target.Object] {
			c.reject("duplicate_contract", "duplicate abstract target "+target.Name, declaration.Span)
		} else if !used[target.Object] {
			c.reject("unused_contract", "unused abstract target "+target.Name, declaration.Span)
		}
		seen[target.Object] = true
	}
}
