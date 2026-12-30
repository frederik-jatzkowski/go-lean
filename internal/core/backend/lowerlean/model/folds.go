package lowerleanmodel

import (
	lm "github.com/frederik-jatzkowski/go-lean/internal/core/backend/leanmodel"
)

// helperDefinitions returns the declarations that generated bodies rely on.
func (c *context) helperDefinitions() []lm.Command {
	helpers := c.foldDefinitions()
	if c.optionSize {
		helpers = append(helpers, lm.MakeOptionSize())
	}
	return helpers
}

func (c *context) foldDefinitions() []lm.Command {
	var definitions []lm.Command
	for _, name := range []string{"count", "countUntil", "list", "listUntil"} {
		if c.folds[name] {
			definitions = append(definitions, c.foldDefinition(name))
		}
		if c.memberFolds[name] {
			definitions = append(definitions, lm.MakeMemberFold(name == "listUntil"))
		}
	}
	if len(definitions) == 0 {
		return nil
	}
	return []lm.Command{lm.MakeNamespace(local("fold"), seq(definitions...))}
}

func (c *context) foldDefinition(name string) lm.Command {
	stateType, itemType := bare("S"), bare("T")
	state, n, index, step, items := bare("state"), bare("n"), bare("index"), bare("step"), bare("items")
	stateParam := lm.MakeBinder(state, stateType)
	params := []lm.Term{lm.MakeBinder(stateType, bare("Type"))}
	until := name == "countUntil" || name == "listUntil"
	resultType := stateType
	if until {
		resultType = call("Prod", stateType, global("Bool"))
	}
	count := name == "count" || name == "countUntil"
	emptyResult := state
	if until {
		emptyResult = tuple(state, lm.MakeBoolLiteral(false))
	}
	next := bare("next")
	var body lm.Term
	if count {
		word := global(c.word)
		params = append(params, lm.MakeBinder(step, arrow(resultType, word, stateType)), lm.MakeBinder(n, global("Nat")), lm.MakeBinder(index, word), stateParam)
		recur := app(bare(name), step, n, lm.MakeInfix("+", index, number(1)), next)
		if until {
			recur = lm.MakeIf(project(next, "2"), next, app(bare(name), step, n, lm.MakeInfix("+", index, number(1)), project(next, "1")))
		}
		body = lm.MakeMatch(n, seq(
			lm.MakeArm(number(0), emptyResult),
			lm.MakeArm(call("Nat.succ", n), lm.MakeLet(next, app(step, index, state), recur))))
	} else {
		params = append([]lm.Term{lm.MakeBinder(itemType, bare("Type"))}, params...)
		params = append(params, lm.MakeBinder(step, arrow(resultType, itemType, stateType)), lm.MakeBinder(items, call("List", itemType)), stateParam)
		item := bare("item")
		if until {
			recur := app(bare(name), step, items, project(next, "1"))
			body = lm.MakeMatch(items, seq(
				lm.MakeArm(lm.MakeListLiteral(seq[lm.Term]()), emptyResult),
				lm.MakeArm(call("List.cons", item, items), lm.MakeLet(next, app(step, item, state), lm.MakeIf(project(next, "2"), next, recur)))))
		} else {
			body = call("List.foldl", lm.MakeLambda(seq(state, item), app(step, item, state)), state, items)
		}
	}
	// Implicit type parameters keep the helper usable in proof statements.
	if count {
		params[0] = lm.MakeImplicitBinder(stateType, bare("Type"))
	} else {
		params[0] = lm.MakeImplicitBinder(itemType, bare("Type"))
		params[1] = lm.MakeImplicitBinder(stateType, bare("Type"))
	}
	return lm.MakeDefinition(lm.MakeName(false, seq(literal(name))), seq(params...), resultType, body, lm.MakeAbsent())
}
