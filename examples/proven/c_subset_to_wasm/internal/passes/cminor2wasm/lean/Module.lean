import internal.passes.cminor2wasm.lean.Bridge

namespace CminorToWasm

open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/cminor2wasm»
open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/ir» (TargetFunction)

abbrev FunctionTable := Std.TreeMap (List UInt8) «signature»

private theorem count_parameters (ids : List (List UInt8)) (initial : UInt64) :
    «fold».list «countID» ids initial = initial + UInt64.ofNat ids.length := by
  induction ids generalizing initial with
  | nil => simp [«fold».list]
  | cons id ids ih =>
    simp only [«fold».list, List.foldl_cons, List.length_cons] at *
    rw [ih]
    simp [«countID», UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_comm (1 : UInt64)]

private def indexFrom (ids : Array (List UInt8)) (start : Nat)
    (table : FunctionTable) (functions : List TargetFunction) : «functionIndex» :=
  «fold».list «indexFunction» functions
    ⟨ids, UInt64.ofNat start, UInt64.ofNat (start + 1), table⟩

private theorem index_cons {ids start table f fs}
    (small : start < 2 ^ 64) (key : ids[start]? = some (ClightToCminor.encodeId start)) :
    indexFrom ids start table (f :: fs) =
      indexFrom ids (start + 1)
        (table.insert (ClightToCminor.encodeId start)
          ⟨UInt64.ofNat (start + 1), UInt64.ofNat f.«field:Params».length⟩) fs := by
  simp only [indexFrom, «fold».list, List.foldl_cons, «indexFunction»]
  have nextNat : (UInt64.ofNat start).toNat = start := by simp [Nat.mod_eq_of_lt small]
  rw [nextNat, key]
  have count := count_parameters f.«field:Params» 0
  simp only [«fold».list, UInt64.zero_add] at count
  rw [count]
  simp [UInt64.ofNat_add]

private theorem index_positional (ids : Array (List UInt8)) (start : Nat)
    (table : FunctionTable) (fs : List TargetFunction)
    (bound : start + fs.length < 2 ^ 64)
    (keys : ∀ i, start ≤ i → i < start + fs.length → ids[i]? = some (ClightToCminor.encodeId i)) :
    let result := indexFrom ids start table fs
    result.«field:Next» = UInt64.ofNat (start + fs.length) ∧
    ∀ id, result.«field:Functions».get? (ClightToCminor.encodeId id) =
      if id < start then table.get? (ClightToCminor.encodeId id)
      else
        match fs[id - start]? with
        | some f => some ⟨UInt64.ofNat (id + 1), UInt64.ofNat f.«field:Params».length⟩
        | none => table.get? (ClightToCminor.encodeId id) := by
  induction fs generalizing start table with
  | nil => simp [indexFrom, «fold».list]
  | cons f fs ih =>
    have nextTotal : start + 1 + fs.length = start + (f :: fs).length := by simp; omega
    rw [index_cons (by simp at bound; omega) (keys start (by omega) (by simp))]
    obtain ⟨next, lookup⟩ := ih (start + 1) _ (nextTotal ▸ bound)
      (fun i lower upper => keys i (by omega) (nextTotal ▸ upper))
    refine ⟨next.trans (congrArg UInt64.ofNat nextTotal), ?_⟩
    intro id
    rw [lookup]
    have compareNe (h : id ≠ start) :
        compare (ClightToCminor.encodeId start) (ClightToCminor.encodeId id) ≠ .eq := by
      intro eq
      exact h (ClightToCminor.encode_id_injective (Std.LawfulEqCmp.eq_of_compare eq).symm)
    by_cases earlier : id < start
    · simp [earlier, show id < start + 1 by omega, Std.TreeMap.getElem?_insert, compareNe (by omega)]
    by_cases equal : id = start
    · subst id
      simp
    have later : ¬id < start + 1 := by omega
    have subtraction : id - start = (id - (start + 1)) + 1 := by omega
    simp [earlier, later, subtraction, Std.TreeMap.getElem?_insert, compareNe equal]

private theorem prepend_functions (fs tail : List «Function») :
    «fold».list «prependFunction» fs tail = fs.reverse ++ tail := by
  induction fs generalizing tail with
  | nil => rfl
  | cons f fs ih =>
    simp [«fold».list, «prependFunction», List.append_assoc]

private theorem compile_functions (fs : List TargetFunction) (table : FunctionTable)
    (budget : UInt64) (tail : List «Function») :
    «fold».list «compileFunction» fs ⟨table, budget, tail⟩ =
      ⟨table, budget, (fs.map (fun f => «emitFunction» f table budget)).reverse ++ tail⟩ := by
  induction fs generalizing tail with
  | nil => rfl
  | cons f fs ih =>
    simp [«fold».list, «compileFunction», List.foldl_cons] at *
    rw [ih]

set_option backward.isDefEq.respectTransparency false in
/-- Real accepted lowering emits the helper followed by the positional source functions.
Its table resolves exactly the same positional function names as the source machine. -/
theorem lower_shape (source : Cminor.Program) (budget : Nat) (name : String)
    (budgetBound : budget < 2 ^ 32) (functionBound : source.functions.length + 1 < 2 ^ 32)
    {entry : Cminor.Function} (entryFound : source.functions[source.entry]? = some entry) :
    ∃ target table,
      lower budget name source = some target ∧
      target.functions =
        decodeFunction «clearFrame» :: source.functions.map (fun f =>
          decodeFunction («emitFunction» (IR.encodeFunction f) table (UInt64.ofNat budget))) ∧
      target.exports = [⟨name, source.entry + 1⟩] ∧
      target.globals = [⟨.i32 0, true⟩] ∧
      target.memory = some ⟨(«pages» (UInt64.ofNat budget)).toNat, ByteArray.empty⟩ ∧
      ∀ id, table.get? (ClightToCminor.encodeId id) =
        source.functions[id]?.map (fun f =>
          ⟨UInt64.ofNat (id + 1), UInt64.ofNat f.params.length⟩) := by
  let ids := (List.range source.functions.length).toArray.map ClightToCminor.encodeId
  have indexed := index_positional ids 0 (∅ : FunctionTable)
    (source.functions.map IR.encodeFunction) (by simp; omega) (by
      intro i _ small
      simp only [Nat.zero_add, List.length_map] at small
      simp [ids, small])
  let table := (indexFrom ids 0 ∅ (source.functions.map IR.encodeFunction)).«field:Functions»
  obtain ⟨next, lookup⟩ := indexed
  have resolve (id : Nat) : table.get? (ClightToCminor.encodeId id) =
      source.functions[id]?.map (fun f =>
        ⟨UInt64.ofNat (id + 1), UInt64.ofNat f.params.length⟩) := by
    have lookupId := lookup id
    simp only [Nat.not_lt_zero, ite_false, Nat.sub_zero, List.getElem?_map] at lookupId
    change (indexFrom ids 0 ∅ (source.functions.map IR.encodeFunction)).«field:Functions».get? _ = _
    rw [lookupId]
    cases source.functions[id]? <;> simp [IR.encodeFunction]
  have budgetFits : ¬UInt64.ofNat budget > 4294967295 := by
    change ¬(4294967295 : UInt64) < UInt64.ofNat budget
    rw [UInt64.lt_iff_toNat_lt]
    simp [Nat.mod_eq_of_lt (show budget < 2 ^ 64 by omega)]
    omega
  have entrySmall : source.entry + 1 < 2 ^ 64 := by
    have := List.getElem?_eq_some_iff.mp entryFound
    obtain ⟨h, _⟩ := this
    exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (Nat.lt_of_succ_lt functionBound))
      (by decide : 2 ^ 32 < 2 ^ 64)
  have nextEq : UInt64.ofNat ids.size =
      (indexFrom ids 0 ∅ (source.functions.map IR.encodeFunction)).«field:Next» := by
    rw [next]
    simp [ids]
  have entryResolved := resolve source.entry
  rw [entryFound] at entryResolved
  let target : Wasm.Program :=
    ⟨decodeFunction «clearFrame» :: source.functions.map (fun f =>
      decodeFunction («emitFunction» (IR.encodeFunction f) table (UInt64.ofNat budget))),
      [⟨name, source.entry + 1⟩], [⟨.i32 0, true⟩],
      some ⟨(«pages» (UInt64.ofNat budget)).toNat, ByteArray.empty⟩⟩
  refine ⟨target, table, ?_, rfl, rfl, rfl, rfl, resolve⟩
  · unfold lower
    rw [ite_eq_left budgetBound]
    change Option.map decode («Lower» (IR.encode source) ids (UInt64.ofNat budget) _) = _
    unfold «Lower»
    simp only [budgetFits, decide_false, Bool.false_eq_true, ite_false]
    let index := indexFrom ids 0 ∅ (source.functions.map IR.encodeFunction)
    change Option.map decode
      (if decide (UInt64.ofNat ids.size ≠ index.«field:Next») then none else
        if !(table.get? (ClightToCminor.encodeId source.entry)).isSome then none else _) = _
    have same : UInt64.ofNat ids.size = index.«field:Next» := nextEq
    simp only [same, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    rw [entryResolved]
    simp [compile_functions, prepend_functions, decode, List.map_map, target]
    refine ⟨?_, ?_, ?_⟩
    · change (source.functions.map IR.encodeFunction).map
        (fun f => decodeFunction («emitFunction» f table (UInt64.ofNat budget))) = _
      simp [List.map_map, Function.comp_def]
    · change String.fromUTF8! name.toByteArray = name
      simp [String.fromUTF8!, name.isValidUTF8]
    · change ((table.get? (ClightToCminor.encodeId source.entry)).getD ⟨0, 0⟩).«field:Index».toNat = _
      rw [entryResolved]
      simp [Nat.mod_eq_of_lt entrySmall]

end CminorToWasm
