package lean

import (
	"fmt"
	"testing"
)

var sizes = []int{10, 100, 1000, 10000}

// scattered returns 0 to n-1 in a fixed but irregular order.
func scattered(n int) []uint64 {
	keys := make([]uint64, n)
	for i := range keys {
		keys[i] = uint64(i) * 7919 % uint64(n)
	}
	return keys
}

func benchmark(b *testing.B, name string, run func(b *testing.B, n int)) {
	for _, n := range sizes {
		b.Run(fmt.Sprintf("%s/%d", name, n), func(b *testing.B) {
			b.ReportAllocs()
			run(b, n)
			b.ReportMetric(float64(b.Elapsed().Nanoseconds())/float64(b.N*n), "ns/item")
		})
	}
}

func BenchmarkOrderedMap(b *testing.B) {
	build := func(keys []uint64) OrderedMap[uint64, uint64] {
		var m OrderedMap[uint64, uint64]
		for _, key := range keys {
			m = m.Insert(key, key)
		}
		return m
	}
	benchmark(b, "insert ascending", func(b *testing.B, n int) {
		for b.Loop() {
			var m OrderedMap[uint64, uint64]
			for key := range uint64(n) {
				m = m.Insert(key, key)
			}
		}
	})
	benchmark(b, "insert scattered", func(b *testing.B, n int) {
		keys := scattered(n)
		for b.Loop() {
			build(keys)
		}
	})
	benchmark(b, "find", func(b *testing.B, n int) {
		keys := scattered(n)
		m := build(keys)
		for b.Loop() {
			for _, key := range keys {
				if !m.Find(key).IsSome() {
					b.Fatal(key)
				}
			}
		}
	})
	benchmark(b, "find string", func(b *testing.B, n int) {
		var m OrderedMap[string, int]
		names := make([]string, n)
		for i, key := range scattered(n) {
			names[i] = fmt.Sprintf("module.function%d", key)
			m = m.Insert(names[i], i)
		}
		for b.Loop() {
			for _, name := range names {
				if !m.Find(name).IsSome() {
					b.Fatal(name)
				}
			}
		}
	})
	benchmark(b, "erase", func(b *testing.B, n int) {
		keys := scattered(n)
		m := build(keys)
		for b.Loop() {
			rest := m
			for _, key := range keys {
				rest = rest.Erase(key)
			}
		}
	})
}

func BenchmarkArray(b *testing.B) {
	build := func(n int) Array[uint64] {
		var a Array[uint64]
		for i := range uint64(n) {
			a = a.Push(i)
		}
		return a
	}
	benchmark(b, "push", func(b *testing.B, n int) {
		for b.Loop() {
			build(n)
		}
	})
	benchmark(b, "get", func(b *testing.B, n int) {
		a := build(n)
		for b.Loop() {
			for i := range uint(n) {
				if a.Get(i).Get() != uint64(i) {
					b.Fatal(i)
				}
			}
		}
	})
	benchmark(b, "set", func(b *testing.B, n int) {
		a := build(n)
		for b.Loop() {
			changed := a
			for i := range uint(n) {
				changed = changed.Set(i, 1)
			}
		}
	})
}

func BenchmarkByteArray(b *testing.B) {
	benchmark(b, "push", func(b *testing.B, n int) {
		for b.Loop() {
			var a ByteArray
			for range n {
				a = a.Push(1)
			}
		}
	})
	benchmark(b, "get", func(b *testing.B, n int) {
		a := ByteArrayFromBytes(make([]byte, n))
		for b.Loop() {
			for i := range uint(n) {
				if a.Get(i).Get() != 0 {
					b.Fatal(i)
				}
			}
		}
	})
}
