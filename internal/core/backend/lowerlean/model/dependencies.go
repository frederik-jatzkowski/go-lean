package lowerleanmodel

import (
	"fmt"
	"sort"

	cg "github.com/frederik-jatzkowski/go-lean/internal/core/middle/corego"
)

func symbol(d cg.Declaration) cg.Symbol {
	switch v := d.Case().(type) {
	case cg.Alias:
		return v.Symbol
	case cg.ScalarDefinition:
		return v.Symbol
	case cg.Record:
		return v.Symbol
	case cg.Enum:
		return v.Symbol
	case cg.Constant:
		return v.Symbol
	case cg.Function:
		return v.Symbol
	}
	panic("unknown declaration")
}

func references(d cg.Declaration, visit func(cg.Symbol)) {
	switch v := d.Case().(type) {
	case cg.Alias:
		typeReferences(v.Target, visit)
	case cg.ScalarDefinition:
		typeReferences(v.Type, visit)
	case cg.Record:
		for _, f := range list(v.Fields) {
			typeReferences(f.Type, visit)
		}
	case cg.Enum:
		for _, item := range list(v.Variants) {
			typeReferences(item.Payload, visit)
		}
	case cg.Constant:
		typeReferences(v.Type, visit)
	case cg.Function:
		typeReferences(v.Result, visit)
		for _, p := range list(v.Parameters) {
			typeReferences(p.Type, visit)
		}
		for _, contract := range list(v.Contracts) {
			typeReferences(contract.Result, visit)
			for _, p := range list(contract.Parameters) {
				typeReferences(p, visit)
			}
		}
		termReferences(v.UseBody(), visit)
	}
}

func termReferences(t cg.Term, visit func(cg.Symbol)) {
	expr := func(e cg.Expr) { exprReferences(e, visit) }
	recur := func(t cg.Term) { termReferences(t, visit) }
	switch v := t.Case().(type) {
	case cg.Returned:
		expr(v.Value)
	case cg.Let:
		for _, b := range list(v.Initializers) {
			typeReferences(b.Type, visit)
			expr(b.Value)
		}
		recur(v.UseBody())
	case cg.Branch:
		expr(v.Condition)
		recur(v.UseThen())
		recur(v.UseElse())
		recur(v.UseNext())
	case cg.Match:
		expr(v.Value)
		recur(v.UseArms())
		recur(v.UseNext())
	case cg.Arm:
		visit(v.Variant.Enum)
		recur(v.UseBody())
		recur(v.UseNext())
	}
}

// order returns strongly connected components in dependency-first order.
// Source order breaks ties between otherwise available components.
func order(decls []cg.Declaration, all map[cg.Symbol]cg.Declaration) ([][]int, []string, error) {
	indices := make(map[cg.Symbol]int, len(decls))
	for i, d := range decls {
		indices[symbol(d)] = i
	}
	edges := make([][]int, len(decls))
	var imports []string
	imported := map[string]bool{}
	for i, d := range decls {
		seen := map[int]bool{}
		var missing *cg.Symbol
		references(d, func(ref cg.Symbol) {
			if ref.Name == "" {
				return
			}
			if j, ok := indices[ref]; ok {
				if !seen[j] {
					edges[i] = append(edges[i], j)
					seen[j] = true
				}
			} else if _, ok := all[ref]; !ok {
				missing = &ref
			} else if !imported[ref.Package] {
				imported[ref.Package] = true
				imports = append(imports, ref.Package)
			}
		})
		if missing != nil {
			return nil, nil, fmt.Errorf("%s: unresolved declaration %s.%s", symbol(d).Name, missing.Package, missing.Name)
		}
		sort.Ints(edges[i])
	}
	var stack []int
	index, low := make([]int, len(decls)), make([]int, len(decls))
	onStack := make([]bool, len(decls))
	var groups [][]int
	next := 1
	var visit func(int)
	visit = func(v int) {
		index[v], low[v] = next, next
		next++
		stack = append(stack, v)
		onStack[v] = true
		for _, w := range edges[v] {
			if index[w] == 0 {
				visit(w)
				low[v] = min(low[v], low[w])
			} else if onStack[w] {
				low[v] = min(low[v], index[w])
			}
		}
		if low[v] != index[v] {
			return
		}
		var group []int
		for {
			n := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			onStack[n] = false
			group = append(group, n)
			if n == v {
				break
			}
		}
		sort.Ints(group)
		groups = append(groups, group)
	}
	for i := range decls {
		if index[i] == 0 {
			visit(i)
		}
	}
	return scheduleGroups(groups, edges), imports, nil
}

func scheduleGroups(groups [][]int, edges [][]int) [][]int {
	sort.Slice(groups, func(i, j int) bool { return groups[i][0] < groups[j][0] })
	owner := make([]int, len(edges))
	for i, group := range groups {
		for _, member := range group {
			owner[member] = i
		}
	}
	waiting := make([]int, len(groups))
	dependents := make([][]int, len(groups))
	for i, group := range groups {
		seen := map[int]bool{}
		for _, member := range group {
			for _, dependency := range edges[member] {
				parent := owner[dependency]
				if parent != i && !seen[parent] {
					dependents[parent] = append(dependents[parent], i)
					waiting[i]++
					seen[parent] = true
				}
			}
		}
	}
	order := make([][]int, 0, len(groups))
	for len(order) < len(groups) {
		for i, remaining := range waiting {
			if remaining == 0 {
				order = append(order, groups[i])
				waiting[i] = -1
				for _, dependent := range dependents[i] {
					waiting[dependent]--
				}
				break
			}
		}
	}
	return order
}

func typeReferences(x cg.Type, visit func(cg.Symbol)) {
	switch v := x.Case().(type) {
	case cg.NamedType:
		visit(v.Symbol)
	case cg.ArrayType:
		typeReferences(v.UseElement(), visit)
	case cg.OrderedMapType:
		typeReferences(v.UseKey(), visit)
		typeReferences(v.UseValue(), visit)
	case cg.OrderedSetType:
		typeReferences(v.UseElement(), visit)
	case cg.BoxType:
		typeReferences(v.UseElement(), visit)
	case cg.OptionType:
		typeReferences(v.UseElement(), visit)
	case cg.ListType:
		typeReferences(v.UseElement(), visit)
	case cg.FoldControlType:
		typeReferences(v.UseState(), visit)
	case cg.ResultType:
		typeReferences(v.UseOk(), visit)
		typeReferences(v.UseError(), visit)
	}
}

func exprReferences(x cg.Expr, visit func(cg.Symbol)) {
	switch v := x.Case().(type) {
	case cg.SignedLiteral:
		typeReferences(v.Type, visit)
	case cg.UnsignedLiteral:
		typeReferences(v.Type, visit)
	case cg.LocalRef:
		typeReferences(v.Type, visit)
	case cg.ConstantRef:
		typeReferences(v.Type, visit)
		visit(v.Symbol)
	case cg.Zero:
		typeReferences(v.Type, visit)
	case cg.ReadField:
		typeReferences(v.Type, visit)
		exprReferences(v.UseRecord(), visit)
	case cg.RecordLiteral:
		typeReferences(v.Type, visit)
		for _, item := range list(v.Values) {
			exprReferences(item, visit)
		}
	case cg.ConstructVariant:
		visit(v.Variant.Enum)
		exprReferences(v.UsePayload(), visit)
	case cg.CallFunction:
		typeReferences(v.Type, visit)
		visit(v.Function)
		for _, item := range list(v.Arguments) {
			exprReferences(item, visit)
		}
	case cg.CallContract:
		typeReferences(v.Type, visit)
		for _, item := range list(v.Arguments) {
			exprReferences(item, visit)
		}
	case cg.Add:
		typeReferences(v.Type, visit)
		exprReferences(v.UseLeft(), visit)
		exprReferences(v.UseRight(), visit)
	case cg.Subtract:
		typeReferences(v.Type, visit)
		exprReferences(v.UseLeft(), visit)
		exprReferences(v.UseRight(), visit)
	case cg.Equal:
		exprReferences(v.UseLeft(), visit)
		exprReferences(v.UseRight(), visit)
	case cg.NotEqual:
		exprReferences(v.UseLeft(), visit)
		exprReferences(v.UseRight(), visit)
	case cg.Less:
		exprReferences(v.UseLeft(), visit)
		exprReferences(v.UseRight(), visit)
	case cg.LessEqual:
		exprReferences(v.UseLeft(), visit)
		exprReferences(v.UseRight(), visit)
	case cg.Greater:
		exprReferences(v.UseLeft(), visit)
		exprReferences(v.UseRight(), visit)
	case cg.GreaterEqual:
		exprReferences(v.UseLeft(), visit)
		exprReferences(v.UseRight(), visit)
	case cg.And:
		exprReferences(v.UseLeft(), visit)
		exprReferences(v.UseRight(), visit)
	case cg.Or:
		exprReferences(v.UseLeft(), visit)
		exprReferences(v.UseRight(), visit)
	case cg.Not:
		exprReferences(v.UseOperand(), visit)
	case cg.NewBox:
		typeReferences(v.Type, visit)
		exprReferences(v.UseValue(), visit)
	case cg.BoxIsSome:
		exprReferences(v.UseBox(), visit)
	case cg.BoxGet:
		typeReferences(v.Type, visit)
		exprReferences(v.UseBox(), visit)
	case cg.Some:
		typeReferences(v.Type, visit)
		exprReferences(v.UseValue(), visit)
	case cg.None:
		typeReferences(v.Type, visit)
	case cg.OptionIsSome:
		exprReferences(v.UseOption(), visit)
	case cg.OptionUnwrapOr:
		typeReferences(v.Type, visit)
		exprReferences(v.UseOption(), visit)
		exprReferences(v.UseFallback(), visit)
	case cg.ListNil:
		typeReferences(v.Type, visit)
	case cg.ListCons:
		typeReferences(v.Type, visit)
		exprReferences(v.UseHead(), visit)
		exprReferences(v.UseTail(), visit)
	case cg.ListIsEmpty:
		exprReferences(v.UseItems(), visit)
	case cg.ArrayPush:
		typeReferences(v.Type, visit)
		exprReferences(v.UseArray(), visit)
		exprReferences(v.UseValue(), visit)
	case cg.ArrayPop:
		typeReferences(v.Type, visit)
		exprReferences(v.UseArray(), visit)
	case cg.ArrayGet:
		typeReferences(v.Type, visit)
		exprReferences(v.UseArray(), visit)
		exprReferences(v.UseIndex(), visit)
	case cg.ArraySet:
		typeReferences(v.Type, visit)
		exprReferences(v.UseArray(), visit)
		exprReferences(v.UseIndex(), visit)
		exprReferences(v.UseValue(), visit)
	case cg.ArraySize:
		typeReferences(v.Type, visit)
		exprReferences(v.UseArray(), visit)
	case cg.ByteArrayPush:
		typeReferences(v.Type, visit)
		exprReferences(v.UseBytes(), visit)
		exprReferences(v.UseValue(), visit)
	case cg.ByteArrayGet:
		typeReferences(v.Type, visit)
		exprReferences(v.UseBytes(), visit)
		exprReferences(v.UseIndex(), visit)
	case cg.ByteArraySet:
		typeReferences(v.Type, visit)
		exprReferences(v.UseBytes(), visit)
		exprReferences(v.UseIndex(), visit)
		exprReferences(v.UseValue(), visit)
	case cg.ByteArraySize:
		typeReferences(v.Type, visit)
		exprReferences(v.UseBytes(), visit)
	case cg.ByteArrayExtract:
		typeReferences(v.Type, visit)
		exprReferences(v.UseBytes(), visit)
		exprReferences(v.UseStart(), visit)
		exprReferences(v.UseEnd(), visit)
	case cg.MapFind:
		typeReferences(v.Type, visit)
		exprReferences(v.UseMap(), visit)
		exprReferences(v.UseKey(), visit)
	case cg.MapContains:
		exprReferences(v.UseMap(), visit)
		exprReferences(v.UseKey(), visit)
	case cg.MapInsert:
		typeReferences(v.Type, visit)
		exprReferences(v.UseMap(), visit)
		exprReferences(v.UseKey(), visit)
		exprReferences(v.UseValue(), visit)
	case cg.MapErase:
		typeReferences(v.Type, visit)
		exprReferences(v.UseMap(), visit)
		exprReferences(v.UseKey(), visit)
	case cg.SetContains:
		exprReferences(v.UseSet(), visit)
		exprReferences(v.UseValue(), visit)
	case cg.SetInsert:
		typeReferences(v.Type, visit)
		exprReferences(v.UseSet(), visit)
		exprReferences(v.UseValue(), visit)
	case cg.SetErase:
		typeReferences(v.Type, visit)
		exprReferences(v.UseSet(), visit)
		exprReferences(v.UseValue(), visit)
	case cg.NewBitVec:
		typeReferences(v.Type, visit)
		exprReferences(v.UseWidth(), visit)
		exprReferences(v.UseValue(), visit)
	case cg.BitVecGet:
		typeReferences(v.Type, visit)
		exprReferences(v.UseBits(), visit)
		exprReferences(v.UseIndex(), visit)
	case cg.BitVecSet:
		typeReferences(v.Type, visit)
		exprReferences(v.UseBits(), visit)
		exprReferences(v.UseIndex(), visit)
		exprReferences(v.UseValue(), visit)
	case cg.BitVecWidth:
		typeReferences(v.Type, visit)
		exprReferences(v.UseBits(), visit)
	case cg.BitVecToUint64:
		exprReferences(v.UseBits(), visit)
	case cg.Ok:
		typeReferences(v.Type, visit)
		exprReferences(v.UseValue(), visit)
	case cg.Err:
		typeReferences(v.Type, visit)
		exprReferences(v.UseFailure(), visit)
	case cg.ResultIsOk:
		exprReferences(v.UseResult(), visit)
	case cg.ResultIsErr:
		exprReferences(v.UseResult(), visit)
	case cg.ResultValue:
		typeReferences(v.Type, visit)
		exprReferences(v.UseResult(), visit)
	case cg.ResultError:
		typeReferences(v.Type, visit)
		exprReferences(v.UseResult(), visit)
	case cg.MakeFoldControl:
		typeReferences(v.Type, visit)
		exprReferences(v.UseState(), visit)
		exprReferences(v.UseStop(), visit)
	case cg.FoldN:
		typeReferences(v.Type, visit)
		exprReferences(v.UseCount(), visit)
		exprReferences(v.UseInitial(), visit)
		if !v.Step.Abstract {
			visit(v.Step.Callee)
		}
	case cg.FoldNUntil:
		typeReferences(v.Type, visit)
		exprReferences(v.UseCount(), visit)
		exprReferences(v.UseInitial(), visit)
		if !v.Step.Abstract {
			visit(v.Step.Callee)
		}
	case cg.FoldList:
		typeReferences(v.Type, visit)
		exprReferences(v.UseItems(), visit)
		exprReferences(v.UseInitial(), visit)
		if !v.Step.Abstract {
			visit(v.Step.Callee)
		}
	case cg.FoldListUntil:
		typeReferences(v.Type, visit)
		exprReferences(v.UseItems(), visit)
		exprReferences(v.UseInitial(), visit)
		if !v.Step.Abstract {
			visit(v.Step.Callee)
		}
	}
}
