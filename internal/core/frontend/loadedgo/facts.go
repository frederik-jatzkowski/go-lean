package loadedgo

// SyntaxFacts references the resolved object and type tables assigned by the Go loader.
// Zero denotes an occurrence without a corresponding object or type.
type SyntaxFacts struct {
	Object, Type uint
}

// SignatureFacts describes independent signature restrictions.
type SignatureFacts struct {
	Generic, Variadic, HasBody, HasReceiver, ValueReceiver, NamedResult bool
	Results                                                             uint
}
