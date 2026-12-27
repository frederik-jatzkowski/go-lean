package backend

import (
	"fmt"
	"unicode/utf8"

	"github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/cminor2wasm"
	"github.com/frederik-jatzkowski/go-lean/pkg/lean"
)

type bytes struct {
	data []byte
	err  error
}

func (b *bytes) add(values ...byte) { b.data = append(b.data, values...) }

func (b *bytes) unsigned(value uint64) {
	for value >= 128 {
		b.add(byte(value) | 0x80)
		value >>= 7
	}
	b.add(byte(value))
}

func (b *bytes) signed(value int64) {
	for {
		next := byte(value) & 0x7f
		value >>= 7
		if (value == 0 && next&0x40 == 0) || (value == -1 && next&0x40 != 0) {
			b.add(next)
			return
		}
		b.add(next | 0x80)
	}
}

func (b *bytes) vector(data []byte) {
	b.unsigned(uint64(len(data)))
	b.add(data...)
}

func (b *bytes) section(id byte, body []byte) {
	b.add(id)
	b.vector(body)
}

func values[T any](items lean.List[T]) []T {
	return lean.FoldList(items, []T(nil), func(item T, all []T) []T { return append(all, item) })
}

func (b *bytes) valueType(ty cminor2wasm.Type) {
	switch ty {
	case cminor2wasm.I32:
		b.add(0x7f)
	case cminor2wasm.I64:
		b.add(0x7e)
	default:
		b.err = fmt.Errorf("invalid Wasm value type %d", ty)
	}
}

func (b *bytes) signature(f cminor2wasm.Function) {
	b.add(0x60)
	params := values(f.Params)
	b.unsigned(uint64(len(params)))
	for _, ty := range params {
		b.valueType(ty)
	}
	if f.Result.IsSome() {
		b.add(1)
		b.valueType(f.Result.UnwrapOr(cminor2wasm.I32))
	} else {
		b.add(0)
	}
}

func (b *bytes) function(f cminor2wasm.Function) {
	var body bytes
	locals := values(f.Locals)
	body.unsigned(uint64(len(locals)))
	for _, ty := range locals {
		body.add(1)
		body.valueType(ty)
	}
	body.code(f.Body)
	body.add(0x0b)
	if body.err != nil {
		b.err = body.err
		return
	}
	b.vector(body.data)
}

func (b *bytes) code(code cminor2wasm.Code) {
	switch c := code.Case().(type) {
	case cminor2wasm.Empty:
	case cminor2wasm.Sequence:
		b.code(c.First)
		b.code(c.Second)
	case cminor2wasm.Block:
		b.add(0x02, 0x40)
		b.code(c.Body)
		b.add(0x0b)
	case cminor2wasm.Loop:
		b.add(0x03, 0x40)
		b.code(c.Body)
		b.add(0x0b)
	case cminor2wasm.If:
		b.add(0x04, 0x40)
		b.code(c.Yes)
		b.add(0x05)
		b.code(c.No)
		b.add(0x0b)
	case cminor2wasm.Instruction:
		b.instruction(c)
	}
}

// Binary instructions are ordered by ir.Binop.
var i32Binary = [...]byte{0x6a, 0x6b, 0x6c, 0x6d, 0x6e, 0x6f, 0x70, 0x46, 0x47, 0x48, 0x49, 0x4c, 0x4d}
var i64Binary = [...]byte{0x7c, 0x7d, 0x7e, 0x7f, 0x80, 0x81, 0x82, 0x51, 0x52, 0x53, 0x54, 0x57, 0x58}

func (b *bytes) width(ty cminor2wasm.Type, i32, i64 byte) {
	if ty == cminor2wasm.I32 {
		b.add(i32)
	} else if ty == cminor2wasm.I64 {
		b.add(i64)
	} else {
		b.err = fmt.Errorf("invalid Wasm value type %d", ty)
	}
}

func (b *bytes) instruction(c cminor2wasm.Instruction) {
	switch c.Op {
	case cminor2wasm.Unreachable:
		b.add(0x00)
	case cminor2wasm.Const:
		b.width(c.Type, 0x41, 0x42)
		if c.Type == cminor2wasm.I32 {
			b.signed(int64(int32(c.Arg)))
		} else {
			b.signed(int64(c.Arg))
		}
	case cminor2wasm.Binary:
		if int(c.Binop) >= len(i32Binary) {
			b.err = fmt.Errorf("invalid Wasm binary operation %d", c.Binop)
			return
		}
		b.width(c.Type, i32Binary[c.Binop], i64Binary[c.Binop])
	case cminor2wasm.Eqz:
		b.width(c.Type, 0x45, 0x50)
	case cminor2wasm.Wrap:
		b.add(0xa7)
	case cminor2wasm.Extend:
		b.add(0xad)
	case cminor2wasm.Load, cminor2wasm.Store:
		if c.Op == cminor2wasm.Load {
			b.width(c.Type, 0x28, 0x29)
		} else {
			b.width(c.Type, 0x36, 0x37)
		}
		b.add(0) // alignment exponent: allow arbitrary byte alignment
		b.unsigned(c.Arg)
	case cminor2wasm.LocalGet, cminor2wasm.LocalSet, cminor2wasm.LocalTee, cminor2wasm.GlobalGet, cminor2wasm.GlobalSet:
		b.add(0x20 + byte(c.Op-cminor2wasm.LocalGet))
		b.unsigned(c.Arg)
	case cminor2wasm.Branch, cminor2wasm.BranchIf:
		b.add(0x0c + byte(c.Op-cminor2wasm.Branch))
		b.unsigned(c.Arg)
	case cminor2wasm.Call:
		b.add(0x10)
		b.unsigned(c.Arg)
	case cminor2wasm.Return:
		b.add(0x0f)
	default:
		b.err = fmt.Errorf("invalid Wasm instruction %d", c.Op)
	}
}

// Encode writes the closed WebAssembly MVP module emitted by the modeled pass.
func Encode(p cminor2wasm.Program) ([]byte, error) {
	functions := values(p.Functions)
	if !utf8.ValidString(p.ExportName) || p.ExportIndex >= uint64(len(functions)) || p.MemoryPages > 65536 {
		return nil, fmt.Errorf("invalid Wasm module export or memory")
	}
	var types, refs, memory, exports, bodies bytes
	types.unsigned(uint64(len(functions)))
	refs.unsigned(uint64(len(functions)))
	bodies.unsigned(uint64(len(functions)))
	for index, f := range functions {
		types.signature(f)
		refs.unsigned(uint64(index))
		bodies.function(f)
	}
	if types.err != nil {
		return nil, types.err
	}
	if bodies.err != nil {
		return nil, bodies.err
	}
	memory.add(1, 0)
	memory.unsigned(p.MemoryPages)
	exports.add(1)
	exports.vector([]byte(p.ExportName))
	exports.add(0) // function export
	exports.unsigned(p.ExportIndex)
	module := bytes{data: []byte{0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00}}
	module.section(1, types.data)
	module.section(3, refs.data)
	module.section(5, memory.data)
	module.section(6, []byte{1, 0x7f, 1, 0x41, 0, 0x0b}) // mutable i32 $sp = 0
	module.section(7, exports.data)
	module.section(10, bodies.data)
	return module.data, nil
}
