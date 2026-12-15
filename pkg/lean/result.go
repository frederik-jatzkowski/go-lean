package lean

// Result models Lean's Except E T. The zero value is Ok with a zero T.
type Result[T, E any] struct {
	value   T
	failure E
	failed  bool
}

// Ok constructs a successful result containing value.
func Ok[T, E any](value T) Result[T, E] {
	return Result[T, E]{value: value}
}

// Err constructs a failed result containing failure.
func Err[T, E any](failure E) Result[T, E] {
	return Result[T, E]{failure: failure, failed: true}
}

// IsOk reports whether the result succeeded.
func (r Result[T, E]) IsOk() bool {
	return !r.failed
}

// IsErr reports whether the result failed.
func (r Result[T, E]) IsErr() bool {
	return r.failed
}

// Value returns the successful payload, or None on failure.
func (r Result[T, E]) Value() Option[T] {
	if r.failed {
		return None[T]()
	}
	return Some(r.value)
}

// Error returns the failure payload, or None on success.
func (r Result[T, E]) Error() Option[E] {
	if r.failed {
		return Some(r.failure)
	}
	return None[E]()
}
