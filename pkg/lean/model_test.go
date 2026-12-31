package lean

import (
	"maps"
	"math/rand/v2"
	"reflect"
	"slices"
	"testing"
)

// version is a collection with the contents that it must have.
type version[C, M any] struct {
	collection C
	model      M
}

// testModel applies random updates to random earlier versions, and checks at the
// end that no version was changed by later updates.
func testModel[C, M any](t *testing.T, update func(*rand.Rand, C, M) (C, M), check func(C, M) bool) {
	t.Helper()
	random := rand.New(rand.NewPCG(1, 2))
	versions := make([]version[C, M], 1)
	for range 5000 {
		from := versions[len(versions)-1]
		if random.IntN(10) == 0 {
			from = versions[random.IntN(len(versions))]
		}
		collection, model := update(random, from.collection, from.model)
		versions = append(versions, version[C, M]{collection, model})
	}
	for i, v := range versions {
		if !check(v.collection, v.model) {
			t.Fatalf("version %d is %v, want %v", i, v.collection, v.model)
		}
	}
}

func TestArrayModel(t *testing.T) {
	// The sizes cross the borders at which the tree gets another level.
	for _, start := range []int{0, blockSize, 2 * blockSize, blockSize*blockSize + blockSize} {
		testModel(t, func(random *rand.Rand, a Array[int], model []int) (Array[int], []int) {
			if len(model) < start/2 {
				model = random.Perm(start)
				return ArrayFromSlice(model), model
			}
			value, index := random.Int(), random.IntN(len(model)+2)
			switch random.IntN(5) {
			case 0, 1:
				return a.Push(value), append(slices.Clone(model), value)
			case 2, 3:
				return a.Pop(), model[:max(0, len(model)-1)]
			}
			model = slices.Clone(model)
			if index < len(model) {
				model[index] = value
			}
			return a.Set(uint(index), value), model
		}, func(a Array[int], model []int) bool {
			for i, value := range model {
				if a.Get(uint(i)) != Some(value) {
					return false
				}
			}
			return a.Size() == uint(len(model)) && !a.Get(a.Size()).IsSome() &&
				slices.Equal(a.ToSlice(), model) && reflect.DeepEqual(a, ArrayFromSlice(model))
		})
	}
}

// Growing and shrinking pass every size, with equal structures on both ways.
func TestArraySizes(t *testing.T) {
	const most = blockSize*blockSize*2 + 3*blockSize
	values := make([]int, most)
	var grown Array[int]
	for i := range values {
		values[i] = i
		grown = grown.Push(i)
	}
	shrunk := grown
	for size := most; size >= 0; size-- {
		if shrunk.Size() != uint(size) || size > 0 && shrunk.Get(uint(size-1)) != Some(size-1) {
			t.Fatalf("wrong array of size %d", size)
		}
		if size%blockSize <= 1 && !reflect.DeepEqual(shrunk, ArrayFromSlice(values[:size])) {
			t.Fatalf("the structure for size %d depends on its history", size)
		}
		shrunk = shrunk.Pop()
	}
	if !slices.Equal(grown.ToSlice(), values) {
		t.Fatal("shrinking changed the original")
	}
}

func TestOrderedMapModel(t *testing.T) {
	testModel(t, func(random *rand.Rand, m OrderedMap[int, int], model map[int]int) (OrderedMap[int, int], map[int]int) {
		key, value := random.IntN(300)-150, random.Int()
		model = maps.Clone(model)
		if random.IntN(3) == 0 {
			delete(model, key)
			return m.Erase(key), model
		}
		if model == nil {
			model = map[int]int{}
		}
		model[key] = value
		return m.Insert(key, value), model
	}, func(m OrderedMap[int, int], model map[int]int) bool {
		var rebuilt OrderedMap[int, int]
		var set OrderedSet[int]
		for key, value := range model {
			rebuilt, set = rebuilt.Insert(key, value), set.Insert(key)
		}
		for key := -151; key <= 151; key++ {
			value, found := model[key]
			got := m.Find(key)
			if m.Contains(key) != found || got.IsSome() != found || got.Get() != value {
				return false
			}
		}
		return maps.Equal(m.ToMap(), model) && reflect.DeepEqual(m, rebuilt) &&
			slices.Equal(set.ToSlice(), slices.Sorted(maps.Keys(model)))
	})
}

// Lookup stays fast for keys in ascending order, the worst case of a plain tree.
func TestOrderedMapBalance(t *testing.T) {
	var m OrderedMap[int, int]
	for key := range 10000 {
		m = m.Insert(key, key)
	}
	var depth func(*mapNode[int, int]) int
	depth = func(n *mapNode[int, int]) int {
		if n == nil {
			return 0
		}
		return 1 + max(depth(n.left), depth(n.right))
	}
	// About 30 is typical. More than 80 is practically impossible.
	if got := depth(m.root); got > 80 {
		t.Errorf("the tree has %d levels", got)
	}
}

func TestExtractModel(t *testing.T) {
	bytes := make([]byte, 100)
	for i := range bytes {
		bytes[i] = byte(i)
	}
	array := ByteArrayFromBytes(bytes)
	for start := range uint(102) {
		for end := range uint(102) {
			want := bytes[min(start, end, 100):min(end, 100)]
			if !slices.Equal(array.Extract(start, end).ToBytes(), want) {
				t.Fatalf("wrong bytes from %d to %d", start, end)
			}
		}
	}
}
