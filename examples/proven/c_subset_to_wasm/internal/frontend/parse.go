package frontend

import (
	"fmt"
	"strconv"
	"strings"
	"text/scanner"

	"github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/ir"
	"github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/ir/adapter"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

type token struct {
	text string
	kind rune
	pos  scanner.Position
}

type parseError struct{ error }

type parser struct {
	tokens       []token
	at           int
	functions    map[string]function
	locals       map[string]binding
	declared     map[string]bool
	slots        []ir.ID
	objects      []ir.Object
	addressTaken map[string]bool
	loops        int
}

type binding struct {
	name    string
	pointer bool
	array   uint64
	object  bool
}

type function struct {
	id         ir.ID
	name       string
	params     []binding
	start, end int
}

func lex(source string) []token {
	var scan scanner.Scanner
	scan.Init(strings.NewReader(source))
	scan.Mode = scanner.ScanIdents | scanner.ScanInts | scanner.ScanComments | scanner.SkipComments
	scan.Error = func(s *scanner.Scanner, message string) {
		panic(parseError{fmt.Errorf("%s: %s", s.Pos(), message)})
	}
	var result []token
	for kind := scan.Scan(); ; kind = scan.Scan() {
		result = append(result, token{text: scan.TokenText(), kind: kind, pos: scan.Position})
		if kind == scanner.EOF {
			return result
		}
	}
}

func (p *parser) current() token { return p.tokens[p.at] }

func (p *parser) fail(format string, args ...any) {
	panic(parseError{fmt.Errorf("%s: %s", p.current().pos, fmt.Sprintf(format, args...))})
}

func (p *parser) accept(text string) bool {
	if p.current().kind == scanner.EOF || p.current().text != text {
		return false
	}
	p.at++
	return true
}

func (p *parser) expect(text string) {
	if !p.accept(text) {
		p.fail("expected %q, got %q", text, p.current().text)
	}
}

func (p *parser) ident() string {
	t := p.current()
	switch t.text {
	case "long", "void", "if", "else", "while", "break", "return":
		p.fail("expected identifier, got %q", t.text)
	}
	if t.kind != scanner.Ident {
		p.fail("expected identifier, got %q", t.text)
	}
	p.at++
	return t.text
}

func (p *parser) number() uint64 {
	t := p.current()
	n, err := strconv.ParseUint(t.text, 10, 63)
	if t.kind != scanner.Int || err != nil || len(t.text) > 1 && t.text[0] == '0' {
		p.fail("expected a signed decimal C literal, got %q", t.text)
	}
	p.at++
	return n
}

func (p *parser) longLong() {
	p.expect("long")
	p.expect("long")
}

func (p *parser) declarator(allowArray bool) binding {
	p.longLong()
	pointer := p.accept("*")
	b := binding{name: p.ident(), pointer: pointer}
	if allowArray && !pointer && p.accept("[") {
		b.array = p.number()
		if b.array == 0 || b.array > 536870911 {
			p.fail("array size must be in [1, 536870911]")
		}
		p.expect("]")
	}
	return b
}

func (p *parser) headers() []function {
	var ordered []function
	for p.current().kind != scanner.EOF {
		p.longLong()
		name := p.ident()
		if _, ok := p.functions[name]; ok {
			p.fail("duplicate function %q", name)
		}
		p.expect("(")
		var params []binding
		if p.accept("void") {
			p.expect(")")
		} else if !p.accept(")") {
			for {
				params = append(params, p.declarator(false))
				if !p.accept(",") {
					break
				}
			}
			p.expect(")")
		}
		start := p.at
		p.expect("{")
		for depth := 1; depth != 0; {
			if p.accept("{") {
				depth++
			} else if p.accept("}") {
				depth--
			} else if p.current().kind == scanner.EOF {
				p.fail("unterminated function body")
			} else {
				p.at++
			}
		}
		f := function{id: adapter.PositionalID(uint64(len(ordered))), name: name, params: params, start: start, end: p.at}
		ordered = append(ordered, f)
		p.functions[name] = f
	}
	return ordered
}

func list[T any](items []T) lean.List[T] {
	result := lean.Nil[T]()
	for i := len(items) - 1; i >= 0; i-- {
		result = lean.Cons(items[i], result)
	}
	return result
}

func (p *parser) bind(b binding, parameter bool) binding {
	if p.declared[b.name] {
		p.fail("duplicate local or parameter %q", b.name)
	}
	b.object = b.array != 0 || p.addressTaken[b.name]
	if b.object {
		if b.pointer {
			p.fail("address-taken pointer %q is outside this C subset", b.name)
		}
		size := max(b.array, 1)
		p.objects = append(p.objects, ir.Object{Name: ir.ID(b.name), Bytes: 8 * size})
	} else if !parameter {
		p.slots = append(p.slots, ir.ID(b.name))
	}
	p.locals[b.name] = b
	p.declared[b.name] = true
	return b
}

func (p *parser) body(f function) ir.Function {
	p.at = f.start
	p.locals = make(map[string]binding)
	p.declared = make(map[string]bool)
	p.addressTaken = make(map[string]bool)
	p.slots, p.objects = nil, nil
	for i := f.start; i+1 < f.end; i++ {
		if p.tokens[i].text == "&" && p.tokens[i+1].kind == scanner.Ident && p.tokens[i+2].text != "[" {
			p.addressTaken[p.tokens[i+1].text] = true
		}
	}
	var params []ir.ID
	var initial ir.Stmt
	for _, param := range f.params {
		b := p.bind(param, true)
		id := ir.ID(b.name)
		params = append(params, id)
		if b.object {
			initial = sequence(initial, store(address(id), variable(id)))
		}
	}
	body := p.statement()
	return ir.Function{Params: list(params), Locals: list(p.slots), Objects: list(p.objects), Body: sequence(initial, body)}
}

// Parse translates a closed C subset with long long scalars, local arrays
// and scalar addresses, pointer parameters and locals, decimal literals, direct calls, if/else,
// while, break, and return. Declarations do not shadow names. Calls occur
// as whole assignment right-hand sides or initializers.
func Parse(source, entry string) (result ir.Program, err error) {
	defer func() {
		if failure := recover(); failure != nil {
			if parsed, ok := failure.(parseError); ok {
				err = parsed.error
			} else {
				panic(failure)
			}
		}
	}()
	p := parser{tokens: lex(source), functions: make(map[string]function)}
	functions := p.headers()
	selected, ok := p.functions[entry]
	if !ok {
		return ir.Program{}, fmt.Errorf("unknown C entry %q", entry)
	}
	for _, param := range selected.params {
		if param.pointer {
			return ir.Program{}, fmt.Errorf("C entry %q must take only integer parameters", entry)
		}
	}
	lowered := make([]ir.Function, 0, len(functions))
	for _, f := range functions {
		lowered = append(lowered, p.body(f))
	}
	return ir.Program{Functions: list(lowered), Entry: selected.id}, nil
}
