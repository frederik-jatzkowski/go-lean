package checkedfiltering

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/middle/filteredgo"
	lg "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/loadedgo"
	checked "github.com/frederik-jatzkowski/go-lean/internal/core/frontend/supportedgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

func attachMetadata(program filteredgo.Program, metadata map[string]checked.CheckedPackage, source lean.List[lg.Object]) filteredgo.Program {
	objects := make(map[checked.ObjectID]lg.Object)
	for _, o := range collect(source) {
		objects[checked.ObjectID(o.Identity)] = o
	}
	packages := collect(program.Packages)
	for i, p := range packages {
		detail := metadata[p.Path]
		var imports []filteredgo.Text
		for j := range detail.Imports.Size() {
			imports = append(imports, filteredgo.MakeText(detail.Imports.Get(j).UnwrapOr("")))
		}
		p.Imports = list(imports)
		var leanImports []filteredgo.Text
		for j := range detail.LeanImports.Size() {
			leanImports = append(leanImports, filteredgo.MakeText(detail.LeanImports.Get(j).UnwrapOr("")))
		}
		p.LeanImports = list(leanImports)
		contracts := make(map[filteredgo.Symbol][]filteredgo.Contract)
		for j := range detail.Declarations.Size() {
			declaration := detail.Declarations.Get(j).UnwrapOr(checked.CheckedDeclaration{})
			c, ok := declaration.Case().(checked.CheckedContractDeclaration)
			if !ok {
				continue
			}
			target := objects[c.Callee]
			var assumptions []filteredgo.Proposition
			for k := range c.Assumptions.Size() {
				p := c.Assumptions.Get(k).UnwrapOr(checked.Proposition{})
				assumptions = append(assumptions, filteredgo.MakeProposition(p.Name, p.Lean))
			}
			var params []filteredgo.Type
			for k := range c.Signature.Params.Size() {
				params = append(params, contractType(c.Signature.Params.Get(k).UnwrapOr(checked.CheckedType{}), objects))
			}
			caller := objects[c.Caller]
			s := filteredgo.MakeSymbol(caller.Package, caller.Name, receiverName(caller, objects))
			contracts[s] = append(contracts[s], filteredgo.MakeContract(
				filteredgo.MakeSymbol(target.Package, target.Name, ""), list(params),
				contractType(c.Signature.Result, objects), list(assumptions)))
		}
		declarations := collect(p.Declarations)
		for j, declaration := range declarations {
			switch d := declaration.Case().(type) {
			case filteredgo.Function:
				d.Contracts = list(contracts[d.Symbol])
				declarations[j] = filteredgo.NewDeclarationFunction(d)
			case filteredgo.ValueMethod:
				d.Contracts = list(contracts[d.Symbol])
				declarations[j] = filteredgo.NewDeclarationValueMethod(d)
			}
		}
		p.Declarations = list(declarations)
		packages[i] = p
	}
	return filteredgo.MakeProgram(list(packages))
}

func receiverName(o lg.Object, objects map[checked.ObjectID]lg.Object) string {
	if signature, ok := o.Type.Case().(lg.ResolvedType); ok {
		if receiver, ok := signature.Receiver.Case().(lg.TypeMember); ok {
			if t, ok := receiver.Type.Case().(lg.ResolvedType); ok {
				return objects[checked.ObjectID(t.Object)].Name
			}
		}
	}
	return ""
}

func contractType(t checked.CheckedType, objects map[checked.ObjectID]lg.Object) filteredgo.Type {
	if t.Kind == checked.RecordShape || t.Kind == checked.EnumShape {
		o := objects[t.Object]
		return filteredgo.MakeNamedType(filteredgo.MakeSymbol(o.Package, o.Name, ""))
	}
	if t.Kind == checked.CuratedShape {
		a, b := contractType(t.First.Get(), objects), contractType(t.Second.Get(), objects)
		switch t.Curated {
		case checked.CuratedArray:
			return filteredgo.MakeArrayType(a)
		case checked.CuratedBytes:
			return filteredgo.MakeByteArrayType()
		case checked.CuratedMap:
			return filteredgo.MakeOrderedMapType(a, b)
		case checked.CuratedSet:
			return filteredgo.MakeOrderedSetType(a)
		case checked.CuratedBox:
			return filteredgo.MakeBoxType(a)
		case checked.CuratedOption:
			return filteredgo.MakeOptionType(a)
		case checked.CuratedBitVec:
			return filteredgo.MakeBitVecType()
		case checked.CuratedList:
			return filteredgo.MakeListType(a)
		case checked.CuratedFoldControl:
			return filteredgo.MakeFoldControlType(a)
		case checked.CuratedResult:
			return filteredgo.MakeResultType(a, b)
		}
	}
	switch t.Scalar {
	case checked.ScalarString:
		return filteredgo.MakeStringType()
	case checked.ScalarInt8:
		return filteredgo.MakeInt8Type()
	case checked.ScalarInt16:
		return filteredgo.MakeInt16Type()
	case checked.ScalarInt32:
		return filteredgo.MakeInt32Type()
	case checked.ScalarInt64:
		return filteredgo.MakeInt64Type()
	case checked.ScalarUInt8:
		return filteredgo.MakeUint8Type()
	case checked.ScalarUInt16:
		return filteredgo.MakeUint16Type()
	case checked.ScalarUInt32:
		return filteredgo.MakeUint32Type()
	case checked.ScalarUInt64:
		return filteredgo.MakeUint64Type()
	default:
		return filteredgo.MakeBoolType()
	}
}
