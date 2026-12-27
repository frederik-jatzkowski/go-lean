package frontend

import (
	"fmt"
	"maps"
	"text/scanner"

	"github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/ir"
)

func sequence(first, second ir.Stmt) ir.Stmt {
	if _, ok := first.Case().(ir.StmtSkip); ok {
		return second
	}
	if _, ok := second.Case().(ir.StmtSkip); ok {
		return first
	}
	return ir.NewStmtStmtSeq(ir.StmtSeq{First: first, Second: second})
}

func store(addr, value ir.Expr) ir.Stmt {
	return ir.NewStmtStmtStore(ir.StmtStore{Address: addr, Value: value})
}

func assign(dst ir.ID, value ir.Expr) ir.Stmt {
	return ir.NewStmtStmtAssign(ir.StmtAssign{Dst: dst, Value: value})
}

func (p *parser) assignment(dst expression) ir.Stmt {
	if dst.array || dst.name == "" && !dst.memory {
		p.fail("assignment requires an assignable expression")
	}
	if p.current().kind == scanner.Ident && p.tokens[p.at+1].text == "(" {
		return p.call(dst)
	}
	value := p.expr(1)
	if dst.pointer != value.pointer {
		p.fail("assignment requires compatible scalar or pointer types")
	}
	if dst.memory {
		return store(dst.address, value.code)
	}
	return assign(ir.ID(dst.name), value.code)
}

func (p *parser) call(dst expression) ir.Stmt {
	name := p.ident()
	f, ok := p.functions[name]
	if !ok {
		p.fail("unknown function %q", name)
	}
	if dst.pointer {
		p.fail("call result must be assigned to a scalar")
	}
	p.expect("(")
	var args []ir.Expr
	for i, param := range f.params {
		if i != 0 {
			p.expect(",")
		}
		arg := p.expr(1)
		if param.pointer != arg.pointer {
			p.fail("argument %d to %q has the wrong type", i+1, name)
		}
		args = append(args, arg.code)
	}
	p.expect(")")
	id := ir.ID(dst.name)
	if dst.memory {
		id = ir.ID(fmt.Sprintf("@call%d", len(p.slots)))
		p.slots = append(p.slots, id)
	}
	call := ir.NewStmtStmtCall(ir.StmtCall{Dst: id, Func: f.id, Args: list(args)})
	if dst.memory {
		return sequence(call, store(dst.address, variable(id)))
	}
	return call
}

func (p *parser) declaration() ir.Stmt {
	b := p.bind(p.declarator(true), false)
	var init ir.Stmt
	if p.accept("=") {
		init = p.assignment(bindingExpr(b))
	}
	p.expect(";")
	return init
}

func (p *parser) compound() ir.Stmt {
	saved := p.locals
	p.locals = maps.Clone(saved)
	var body ir.Stmt
	for !p.accept("}") {
		if p.current().text == "long" {
			body = sequence(body, p.declaration())
		} else {
			body = sequence(body, p.statement())
		}
	}
	p.locals = saved
	return body
}

func (p *parser) condition() ir.Expr {
	p.expect("(")
	condition := p.scalar(p.expr(1))
	p.expect(")")
	return condition
}

func (p *parser) statement() ir.Stmt {
	switch {
	case p.accept("{"):
		return p.compound()
	case p.accept(";"):
		return ir.Stmt{}
	case p.accept("if"):
		condition := p.condition()
		yes := p.statement()
		var no ir.Stmt
		if p.accept("else") {
			no = p.statement()
		}
		return ir.NewStmtStmtIf(ir.StmtIf{Condition: condition, Yes: yes, No: no})
	case p.accept("while"):
		condition := p.condition()
		p.loops++
		body := p.statement()
		p.loops--
		return ir.NewStmtStmtWhile(ir.StmtWhile{Condition: condition, Body: body})
	case p.accept("break"):
		if p.loops == 0 {
			p.fail("break outside a loop")
		}
		p.expect(";")
		return ir.NewStmtStmtBreak(ir.StmtBreak{})
	case p.accept("return"):
		value := p.scalar(p.expr(1))
		p.expect(";")
		return ir.NewStmtStmtReturn(ir.StmtReturn{Value: value})
	default:
		dst := p.unary()
		p.expect("=")
		stmt := p.assignment(dst)
		p.expect(";")
		return stmt
	}
}
