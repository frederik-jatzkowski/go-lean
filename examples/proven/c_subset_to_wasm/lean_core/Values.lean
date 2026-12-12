import Init.Data.BitVec

namespace Core

abbrev Word := BitVec 64
abbrev BlockID := Nat
abbrev Offset := Nat

inductive Value where
  | Vint (word : Word)
  | Vptr (block : BlockID) (offset : Offset)
  | Vundef
  deriving DecidableEq, Repr

end Core
