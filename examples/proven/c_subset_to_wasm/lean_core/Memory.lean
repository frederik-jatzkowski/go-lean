import Std.Data.TreeMap
import lean_core.Values

namespace Core

/-- Immutable block storage indexed by block ID and byte offset. -/
structure Mem where
  private mk ::
  nextBlock : BlockID
  blocks : Std.TreeMap BlockID ByteArray

namespace Mem

def empty : Mem := ⟨0, ∅⟩

/-- Allocate a zero-filled block and return its ID with the new memory. -/
@[irreducible] def alloc (mem : Mem) (size : Nat) : BlockID × Mem :=
  (mem.nextBlock, ⟨mem.nextBlock + 1,
    mem.blocks.insert mem.nextBlock ⟨Array.replicate size 0⟩⟩)

/-- Read one byte. Missing blocks and out-of-bounds offsets return `none`. -/
@[irreducible] def load (mem : Mem) (block : BlockID) (offset : Offset) : Option UInt8 := do
  let bytes ← mem.blocks[block]?
  bytes[offset]?

/-- Write one byte. Missing blocks and out-of-bounds offsets return `none`. -/
@[irreducible] def store (mem : Mem) (block : BlockID) (offset : Offset)
    (byte : UInt8) : Option Mem := do
  let bytes ← mem.blocks[block]?
  if offset < bytes.size then
    some { mem with blocks := mem.blocks.insert block (bytes.set! offset byte) }
  else
    none

theorem load_store_same {mem updated : Mem} {block : BlockID} {offset : Offset}
    {byte : UInt8} (stored : mem.store block offset byte = some updated) :
    updated.load block offset = some byte := by
  unfold store at stored
  cases lookup : mem.blocks[block]? with
  | none => simp [lookup] at stored
  | some bytes =>
    by_cases inBounds : offset < bytes.size
    · simp [lookup, inBounds] at stored
      subst updated
      simp [load, getElem?_def, inBounds]
    · simp [lookup, inBounds] at stored

theorem load_store_other {mem updated : Mem} {block otherBlock : BlockID}
    {offset otherOffset : Offset} {byte : UInt8}
    (stored : mem.store block offset byte = some updated)
    (different : otherBlock ≠ block ∨ otherOffset ≠ offset) :
    updated.load otherBlock otherOffset = mem.load otherBlock otherOffset := by
  unfold store at stored
  cases lookup : mem.blocks[block]? with
  | none => simp [lookup] at stored
  | some bytes =>
    by_cases inBounds : offset < bytes.size
    · simp [lookup, inBounds] at stored
      subst updated
      by_cases sameBlock : otherBlock = block
      · subst otherBlock
        have differentOffset : offset ≠ otherOffset := Ne.symm (different.resolve_left (fun h => h rfl))
        by_cases otherInBounds : otherOffset < bytes.size
        · simp [load, lookup, getElem?_def, differentOffset, otherInBounds]
        · simp [load, lookup, getElem?_def, otherInBounds]
      · have differentKey : compare block otherBlock ≠ .eq := by
          intro equal
          exact sameBlock (Std.LawfulEqCmp.eq_of_compare equal).symm
        simp [load, Std.TreeMap.getElem?_insert, differentKey]
    · simp [lookup, inBounds] at stored

end Mem
end Core
