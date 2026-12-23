package filtermodel

import (
	"github.com/frederik-jatzkowski/go-lean/internal/core/frontend/supportedgo"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

// CheckedExpr records the operation and operand identities established by
// checking. Operands are one-based indices into the expression's checked nodes.

func recipe(kind supportedgo.CheckedExprKind, t supportedgo.CheckedType, object supportedgo.ObjectID, name string, operation uint8, abstract bool, arguments lean.Array[supportedgo.CheckedExprID]) supportedgo.CheckedExpr {
	return supportedgo.CheckedExpr{Kind: kind, Type: t, Object: object, Name: name, Operation: operation, Abstract: abstract, Arguments: arguments, Binding: 0, Cases: lean.Array[supportedgo.CheckedMatchCase]{}}
}

func expressionOperands(first supportedgo.CheckedExprID, second supportedgo.CheckedExprID, two bool) lean.Array[supportedgo.CheckedExprID] {
	firstOnly := lean.Array[supportedgo.CheckedExprID]{}.Push(first)
	if two {
		return firstOnly.Push(second)
	}
	return firstOnly
}

type CheckedLetBinding struct {
	Binding int
	Value   supportedgo.CheckedExprID
}

func controlRecipe(kind supportedgo.CheckedExprKind, binding int, args lean.Array[supportedgo.CheckedExprID], cases lean.Array[supportedgo.CheckedMatchCase]) supportedgo.CheckedExpr {
	return supportedgo.CheckedExpr{Kind: kind, Type: noCheckedType(), Object: 0, Name: "", Operation: 0, Abstract: false,
		Arguments: args, Binding: binding, Cases: cases}
}
