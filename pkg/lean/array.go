package lean

// Array models Lean's Array. The zero value is empty.
//
// Updates copy a few blocks and share all others with the original. The time of
// Get, Push, Pop and Set therefore hardly depends on the size.
type Array[T any] struct {
	size uint
	// tail has the last 1 to blockSize elements. It is nil if the array is empty.
	tail []T
	// root has all elements before the tail, in full blocks. Its shape depends only
	// on the size, so reflect.DeepEqual works for arrays.
	root *arrayNode[T]
	// shift is the number of index bits below those that select a child of root. It
	// is zero if root is a block.
	shift uint
}

// arrayNode is either a block with elements or an inner node with children.
type arrayNode[T any] struct {
	items    []T
	children []*arrayNode[T]
}

const (
	blockBits = 5
	blockSize = 1 << blockBits
	blockMask = blockSize - 1
)

// ArrayFromSlice copies values at the Go boundary.
func ArrayFromSlice[T any](values []T) Array[T] {
	var a Array[T]
	for len(values) > blockSize {
		a = a.pushBlock(append([]T(nil), values[:blockSize]...))
		values = values[blockSize:]
	}
	a.tail = append([]T(nil), values...)
	a.size += uint(len(values))
	return a
}

// Push returns an array with value appended.
func (a Array[T]) Push(value T) Array[T] {
	if len(a.tail) == blockSize {
		a.size -= blockSize
		a = a.pushBlock(a.tail)
		a.tail = nil
	}
	tail := make([]T, len(a.tail)+1)
	copy(tail, a.tail)
	tail[len(a.tail)] = value
	a.tail = tail
	a.size++
	return a
}

// pushBlock adds a full block to the tree. The size must not include the tail.
func (a Array[T]) pushBlock(items []T) Array[T] {
	block := &arrayNode[T]{items: items}
	switch {
	case a.root == nil:
		a.root = block
	case a.size == blockSize<<a.shift:
		a.shift += blockBits
		root := &arrayNode[T]{children: []*arrayNode[T]{a.root}}
		a.root = root.push(a.shift, a.size, block)
	default:
		a.root = a.root.push(a.shift, a.size, block)
	}
	a.size += blockSize
	return a
}

// push adds block at index, which is the first free one. n is nil if the block
// needs a new node.
func (n *arrayNode[T]) push(shift, index uint, block *arrayNode[T]) *arrayNode[T] {
	if shift == 0 {
		return block
	}
	var old []*arrayNode[T]
	if n != nil {
		old = n.children
	}
	position := index >> shift & blockMask
	children := make([]*arrayNode[T], position+1)
	copy(children, old)
	children[position] = children[position].push(shift-blockBits, index, block)
	return &arrayNode[T]{children: children}
}

// Pop drops the last element. An empty array stays empty.
func (a Array[T]) Pop() Array[T] {
	if a.size <= 1 {
		return Array[T]{}
	}
	a.size--
	if len(a.tail) > 1 {
		a.tail = a.tail[:len(a.tail)-1]
		return a
	}
	a.root, a.tail = a.root.pop()
	for a.root != nil && len(a.root.children) == 1 {
		a.root = a.root.children[0]
		a.shift -= blockBits
	}
	return a
}

// pop removes the last block and returns its elements. The node is nil if nothing
// is left.
func (n *arrayNode[T]) pop() (*arrayNode[T], []T) {
	if n.children == nil {
		return nil, n.items
	}
	last := len(n.children) - 1
	child, items := n.children[last].pop()
	if child == nil {
		if last == 0 {
			return nil, items
		}
		return &arrayNode[T]{children: n.children[:last]}, items
	}
	children := append([]*arrayNode[T](nil), n.children...)
	children[last] = child
	return &arrayNode[T]{children: children}, items
}

// Get returns the element at index, or None if index is out of bounds.
func (a Array[T]) Get(index uint) Option[T] {
	if index >= a.size {
		return None[T]()
	}
	if start := a.size - uint(len(a.tail)); index >= start {
		return Some(a.tail[index-start])
	}
	node := a.root
	for shift := a.shift; shift > 0; shift -= blockBits {
		node = node.children[index>>shift&blockMask]
	}
	return Some(node.items[index&blockMask])
}

// Set replaces the element at index. An out-of-bounds index leaves a unchanged.
func (a Array[T]) Set(index uint, value T) Array[T] {
	if index >= a.size {
		return a
	}
	if start := a.size - uint(len(a.tail)); index >= start {
		a.tail = append([]T(nil), a.tail...)
		a.tail[index-start] = value
		return a
	}
	a.root = a.root.set(a.shift, index, value)
	return a
}

func (n *arrayNode[T]) set(shift, index uint, value T) *arrayNode[T] {
	if shift == 0 {
		items := append([]T(nil), n.items...)
		items[index&blockMask] = value
		return &arrayNode[T]{items: items}
	}
	children := append([]*arrayNode[T](nil), n.children...)
	position := index >> shift & blockMask
	children[position] = children[position].set(shift-blockBits, index, value)
	return &arrayNode[T]{children: children}
}

// Size returns the number of elements.
func (a Array[T]) Size() uint {
	return a.size
}

// ToSlice copies the elements at the Go boundary.
func (a Array[T]) ToSlice() []T {
	return append(a.root.appendTo(make([]T, 0, a.size)), a.tail...)
}

func (n *arrayNode[T]) appendTo(items []T) []T {
	if n == nil {
		return items
	}
	items = append(items, n.items...)
	for _, child := range n.children {
		items = child.appendTo(items)
	}
	return items
}
