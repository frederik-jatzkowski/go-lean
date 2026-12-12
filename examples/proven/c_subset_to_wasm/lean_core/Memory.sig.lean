import lean_core.MemoryLemmas

namespace Core

-- Values and addresses.
#check (Word : Type)
#check (BlockID : Type)
#check (Offset : Type)
#check (Value : Type)
#check (Value.Vint : Word → Value)
#check (Value.Vptr : BlockID → Offset → Value)
#check (Value.Vundef : Value)

-- Public signatures for byte-addressed block memory.
#check (Mem : Type)
#check (Mem.empty : Mem)
#check (Mem.alloc : Mem → Nat → BlockID × Mem)
#check (Mem.load : Mem → BlockID → Offset → Option UInt8)
#check (Mem.store : Mem → BlockID → Offset → UInt8 → Option Mem)

#check (Mem.load_store_same :
  ∀ {mem updated : Mem} {block : BlockID} {offset : Offset} {byte : UInt8},
    mem.store block offset byte = some updated →
    updated.load block offset = some byte)

#check (Mem.load_store_other :
  ∀ {mem updated : Mem} {block otherBlock : BlockID}
    {offset otherOffset : Offset} {byte : UInt8},
    mem.store block offset byte = some updated →
    (otherBlock ≠ block ∨ otherOffset ≠ offset) →
    updated.load otherBlock otherOffset = mem.load otherBlock otherOffset)

-- Allocation and bounds facts used by the pass proofs.
#check (Mem.blockSize : Mem → BlockID → Option Nat)
#check (Mem.WellFormed : Mem → Prop)
#check Mem.empty_wellFormed
#check Mem.alloc_wellFormed
#check Mem.alloc_fresh
#check Mem.alloc_blockSize_same
#check Mem.alloc_blockSize_other
#check Mem.alloc_load_same
#check Mem.alloc_load_other
#check Mem.exists_load_iff
#check Mem.exists_store_iff
#check Mem.store_blockSize
#check Mem.store_wellFormed

end Core
