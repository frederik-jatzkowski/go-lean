package lean

import "hash/maphash"

// OrderedKey constrains ordered map and set keys to strings and integers.
type OrderedKey interface {
	~string | ~int | ~int8 | ~int16 | ~int32 | ~int64 |
		~uint | ~uint8 | ~uint16 | ~uint32 | ~uint64
}

// OrderedMap models Lean's Std.TreeMap with Go's natural key ordering.
// The zero value is empty. Lookup, insertion and erasure take logarithmic time.
//
// It is a treap: a search tree by key and a heap by priority. A priority is the
// hash of a key, which keeps the tree balanced for any order of insertions. The
// shape depends only on the keys, so reflect.DeepEqual works for maps.
type OrderedMap[K OrderedKey, V any] struct {
	// Without this field, == would compile and compare the root pointers.
	_    [0]func()
	root *mapNode[K, V]
}

type mapNode[K OrderedKey, V any] struct {
	key         K
	value       V
	priority    uint64
	left, right *mapNode[K, V]
}

var prioritySeed = maphash.MakeSeed()

// Find returns the value at key, or None if the key is absent.
func (m OrderedMap[K, V]) Find(key K) Option[V] {
	if node := m.root.find(key); node != nil {
		return Some(node.value)
	}
	return None[V]()
}

// Contains reports whether key is present.
func (m OrderedMap[K, V]) Contains(key K) bool {
	return m.root.find(key) != nil
}

func (n *mapNode[K, V]) find(key K) *mapNode[K, V] {
	for n != nil && n.key != key {
		if key < n.key {
			n = n.left
		} else {
			n = n.right
		}
	}
	return n
}

// Insert associates value with key, replacing any previous value for that key.
func (m OrderedMap[K, V]) Insert(key K, value V) OrderedMap[K, V] {
	return OrderedMap[K, V]{root: m.root.insert(&mapNode[K, V]{
		key: key, value: value, priority: maphash.Comparable(prioritySeed, key),
	})}
}

// insert returns a tree with entry, which must be a new node.
func (n *mapNode[K, V]) insert(entry *mapNode[K, V]) *mapNode[K, V] {
	switch {
	case n == nil:
		return entry
	case n.key == entry.key:
		entry.left, entry.right = n.left, n.right
		return entry
	case entry.above(n):
		entry.left, entry.right = n.split(entry.key)
		return entry
	}
	result := *n
	if entry.key < n.key {
		result.left = n.left.insert(entry)
	} else {
		result.right = n.right.insert(entry)
	}
	return &result
}

// above reports whether n belongs above other. Keys decide between equal priorities.
func (n *mapNode[K, V]) above(other *mapNode[K, V]) bool {
	return n.priority > other.priority || n.priority == other.priority && n.key < other.key
}

// split returns the entries before and after key, which must be absent.
func (n *mapNode[K, V]) split(key K) (before, after *mapNode[K, V]) {
	if n == nil {
		return nil, nil
	}
	result := *n
	if n.key < key {
		result.right, after = n.right.split(key)
		return &result, after
	}
	before, result.left = n.left.split(key)
	return before, &result
}

// Erase removes key. An absent key leaves m unchanged.
func (m OrderedMap[K, V]) Erase(key K) OrderedMap[K, V] {
	if !m.Contains(key) {
		return m
	}
	return OrderedMap[K, V]{root: m.root.erase(key)}
}

// erase removes key, which must be present.
func (n *mapNode[K, V]) erase(key K) *mapNode[K, V] {
	if n.key == key {
		return join(n.left, n.right)
	}
	result := *n
	if key < n.key {
		result.left = n.left.erase(key)
	} else {
		result.right = n.right.erase(key)
	}
	return &result
}

// join combines two trees. All keys of before must be less than those of after.
func join[K OrderedKey, V any](before, after *mapNode[K, V]) *mapNode[K, V] {
	switch {
	case before == nil:
		return after
	case after == nil:
		return before
	case before.above(after):
		result := *before
		result.right = join(before.right, after)
		return &result
	}
	result := *after
	result.left = join(before, after.left)
	return &result
}

// each visits the entries in ascending order of their keys.
func (n *mapNode[K, V]) each(visit func(key K, value V)) {
	if n != nil {
		n.left.each(visit)
		visit(n.key, n.value)
		n.right.each(visit)
	}
}

// ToMap copies the entries into a Go map at the Go boundary.
func (m OrderedMap[K, V]) ToMap() map[K]V {
	entries := map[K]V{}
	m.root.each(func(key K, value V) { entries[key] = value })
	return entries
}

// OrderedSet models Lean's Std.TreeSet with Go's natural key ordering.
// The zero value is empty. Lookup, insertion and erasure take logarithmic time.
type OrderedSet[K OrderedKey] struct {
	keys OrderedMap[K, struct{}]
}

// Contains reports whether key is in the set.
func (s OrderedSet[K]) Contains(key K) bool {
	return s.keys.Contains(key)
}

// Insert adds key. A key already in the set leaves s unchanged.
func (s OrderedSet[K]) Insert(key K) OrderedSet[K] {
	if s.Contains(key) {
		return s
	}
	return OrderedSet[K]{keys: s.keys.Insert(key, struct{}{})}
}

// Erase removes key. An absent key leaves s unchanged.
func (s OrderedSet[K]) Erase(key K) OrderedSet[K] {
	return OrderedSet[K]{keys: s.keys.Erase(key)}
}

// ToSlice copies the keys in ascending order at the Go boundary.
func (s OrderedSet[K]) ToSlice() []K {
	var keys []K
	s.keys.root.each(func(key K, _ struct{}) { keys = append(keys, key) })
	return keys
}
