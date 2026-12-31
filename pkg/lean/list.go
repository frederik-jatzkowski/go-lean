package lean

// List models Lean's List as a persistent singly linked list.
// The zero value is empty.
type List[T any] struct {
	node *listNode[T]
}

type listNode[T any] struct {
	head T
	tail List[T]
}

// Nil constructs the empty list.
func Nil[T any]() List[T] {
	return List[T]{}
}

// Cons prepends head to tail in constant time.
func Cons[T any](head T, tail List[T]) List[T] {
	return List[T]{node: &listNode[T]{head: head, tail: tail}}
}

// ListFromSlice copies values at the Go boundary.
func ListFromSlice[T any](values []T) List[T] {
	var list List[T]
	for i := len(values) - 1; i >= 0; i-- {
		list = Cons(values[i], list)
	}
	return list
}

// IsEmpty reports whether the list is empty, like Lean's List.isEmpty.
func (l List[T]) IsEmpty() bool {
	return l.node == nil
}

// ToSlice copies the elements at the Go boundary.
func (l List[T]) ToSlice() []T {
	var values []T
	for node := l.node; node != nil; node = node.tail.node {
		values = append(values, node.head)
	}
	return values
}
