package frontend

import (
	"github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/ir"
	"text/scanner"
)

type expression struct {
	code    ir.Expr
	address ir.Expr
	name    string
	pointer bool
	array   bool
	memory  bool
}

func integer(n uint64) ir.Expr {
	return ir.NewExprExprInt(ir.ExprInt{Word: n})
}

func variable(name ir.ID) ir.Expr {
	return ir.NewExprExprVar(ir.ExprVar{Name: name})
}

func address(name ir.ID) ir.Expr {
	return ir.NewExprExprAddr(ir.ExprAddr{Base: name})
}

func load(addr ir.Expr) ir.Expr {
	return ir.NewExprExprLoad(ir.ExprLoad{Address: addr})
}

func bin(op ir.Binop, left, right ir.Expr) ir.Expr {
	return ir.NewExprExprBin(ir.ExprBin{Op: op, Left: left, Right: right})
}

func scalarAddress(addr ir.Expr) expression {
	return expression{code: load(addr), address: addr, memory: true}
}

func bindingExpr(b binding) expression {
	id := ir.ID(b.name)
	if b.array != 0 {
		return expression{code: address(id), pointer: true, array: true}
	}
	if b.object {
		return scalarAddress(address(id))
	}
	return expression{code: variable(id), name: b.name, pointer: b.pointer}
}

func (p *parser) primary() expression {
	if p.accept("(") {
		value := p.expr(1)
		p.expect(")")
		return value
	}
	if p.current().kind == scanner.Int {
		return expression{code: integer(p.number())}
	}
	name := p.ident()
	b, ok := p.locals[name]
	if !ok {
		p.fail("unknown local %q", name)
	}
	return bindingExpr(b)
}

func (p *parser) postfix() expression {
	value := p.primary()
	for p.accept("[") {
		index := p.expr(1)
		p.expect("]")
		if !value.pointer || index.pointer {
			p.fail("subscript requires a pointer and a scalar index")
		}
		addr := ir.NewExprExprOffset(ir.ExprOffset{
			Base: value.code, Displacement: bin(ir.Mul, index.code, integer(8)),
		})
		value = scalarAddress(addr)
	}
	return value
}

func (p *parser) unary() expression {
	if p.accept("&") {
		value := p.postfix()
		if !value.memory {
			p.fail("address requires a scalar object or array element")
		}
		return expression{code: value.address, pointer: true}
	}
	if p.accept("*") {
		value := p.unary()
		if !value.pointer {
			p.fail("dereference requires a pointer")
		}
		return scalarAddress(value.code)
	}
	if p.accept("-") {
		return expression{code: bin(ir.Sub, integer(0), p.scalar(p.unary()))}
	}
	if p.accept("!") {
		return expression{code: bin(ir.Eq, p.scalar(p.unary()), integer(0))}
	}
	return p.postfix()
}

type binaryOp struct {
	op                 ir.Binop
	precedence, tokens int
	reverse            bool
}

func (p *parser) operator() binaryOp {
	t := p.current()
	next := p.tokens[min(p.at+1, len(p.tokens)-1)]
	pair := t.pos.Offset+len(t.text) == next.pos.Offset && next.text == "="
	switch t.text {
	case "=":
		if pair {
			return binaryOp{ir.Eq, 1, 2, false}
		}
	case "!":
		if pair {
			return binaryOp{ir.Ne, 1, 2, false}
		}
	case "<", ">":
		op, count := ir.LtS, 1
		if pair {
			op, count = ir.LeS, 2
		}
		return binaryOp{op, 2, count, t.text == ">"}
	case "+":
		return binaryOp{ir.Add, 3, 1, false}
	case "-":
		return binaryOp{ir.Sub, 3, 1, false}
	case "*":
		return binaryOp{ir.Mul, 4, 1, false}
	case "/":
		return binaryOp{ir.DivS, 4, 1, false}
	case "%":
		return binaryOp{ir.RemS, 4, 1, false}
	}
	return binaryOp{}
}

func (p *parser) scalar(e expression) ir.Expr {
	if e.pointer {
		p.fail("expected a scalar expression")
	}
	return e.code
}

func (p *parser) expr(precedence int) expression {
	left := p.unary()
	for {
		op := p.operator()
		if op.precedence < precedence {
			return left
		}
		p.at += op.tokens
		l, r := p.scalar(left), p.scalar(p.expr(op.precedence+1))
		if op.reverse {
			l, r = r, l
		}
		left = expression{code: bin(op.op, l, r)}
	}
}
