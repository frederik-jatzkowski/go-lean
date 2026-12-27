package adapter

import "github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/ir"

// PositionalID encodes a natural ID as a minimal little-endian byte string.
// It is used by ordinary Go adapters when functions are in declaration order.
func PositionalID(index uint64) ir.ID {
	var bytes [8]byte
	n := 0
	for index != 0 {
		bytes[n] = byte(index)
		index >>= 8
		n++
	}
	return ir.ID(bytes[:n])
}
