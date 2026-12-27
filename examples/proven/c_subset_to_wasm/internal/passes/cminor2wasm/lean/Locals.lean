import internal.passes.cminor2wasm.lean.Bridge

namespace CminorToWasm

open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/cminor2wasm»

theorem layout_types (ids : List (List UInt8)) (initial : «localLayout») :
    («fold».list «addLocal» ids initial).«field:Types» =
      List.replicate ids.length I64 ++ initial.«field:Types» := by
  induction ids generalizing initial with
  | nil => rfl
  | cons id ids ih =>
    simp only [«fold».list, List.foldl_cons, List.length_cons] at *
    rw [ih]
    simp [«addLocal», I64, List.replicate_succ', List.append_assoc]

theorem layout_next (ids : List (List UInt8)) (initial : «localLayout») :
    («fold».list «addLocal» ids initial).«field:Next» =
      initial.«field:Next» + UInt64.ofNat ids.length := by
  induction ids generalizing initial with
  | nil => simp [«fold».list]
  | cons id ids ih =>
    simp only [«fold».list, List.foldl_cons, List.length_cons] at *
    rw [ih]
    simp [«addLocal», UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_comm (1 : UInt64)]

private theorem prepend_replicate (len : Nat) (tail : List UInt8) :
    «fold».list «prependType» (List.replicate len (1 : UInt8)) tail = List.replicate len 1 ++ tail := by
  induction len generalizing tail with
  | zero => rfl
  | succ len ih =>
    simp only [«fold».list, List.replicate_succ, List.foldl_cons, «prependType»] at *
    rw [ih]
    change List.replicate len (1 : UInt8) ++ ([1] ++ tail) = (1 :: List.replicate len 1) ++ tail
    rw [← List.append_assoc, ← List.replicate_succ', List.replicate_succ]

/-- Every emitted function uses one i64 per source name and one saved i32 stack base. -/
theorem emitted_signature (f : Cminor.Function) (table : Std.TreeMap (List UInt8) «signature»)
    (budget : UInt64) :
    let code := decodeFunction («emitFunction» (IR.encodeFunction f) table budget)
    code.params = List.replicate f.params.length .i64 ∧
    code.locals = List.replicate f.locals.length .i64 ++ [.i32] ∧
    code.result = some .i64 := by
  simp only [«emitFunction», IR.encodeFunction]
  split <;> simp [decodeFunction, layout_types, prepend_replicate, decodeType, I64, I32]

private theorem layout_other (ids : List (List UInt8)) (initial : «localLayout»)
    (key : List UInt8) (absent : key ∉ ids) :
    («fold».list «addLocal» ids initial).«field:Names».get? key = initial.«field:Names».get? key := by
  induction ids generalizing initial with
  | nil => rfl
  | cons id ids ih =>
    simp only [List.mem_cons, not_or] at absent
    simp only [«fold».list, List.foldl_cons] at *
    rw [ih _ absent.2]
    have unequal : compare id key ≠ .eq := by
      intro comparison
      exact absent.1 (Std.LawfulEqCmp.eq_of_compare comparison).symm
    simp [«addLocal», Std.TreeMap.getElem?_insert, unequal]

private theorem layout_lookup (ids : List (List UInt8)) (initial : «localLayout»)
    (distinct : ids.Nodup) {index : Nat} {key : List UInt8}
    (lookup : ids[index]? = some key) :
    («fold».list «addLocal» ids initial).«field:Names».get? key =
      some (initial.«field:Next» + UInt64.ofNat index) := by
  induction ids generalizing initial index with
  | nil => simp at lookup
  | cons id ids ih =>
    simp only [List.nodup_cons] at distinct
    cases index with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at lookup
      subst id
      change («fold».list «addLocal» ids («addLocal» key initial)).«field:Names».get? key = _
      rw [layout_other _ _ _ distinct.1]
      simp [«addLocal»]
    | succ index =>
      change («fold».list «addLocal» ids («addLocal» id initial)).«field:Names».get? key = _
      rw [ih («addLocal» id initial) distinct.2 lookup]
      simp [«addLocal», UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_comm (1 : UInt64)]

private def initialLayout : «localLayout» := ⟨∅, 0, []⟩

private def functionLayout (f : Cminor.Function) : «localLayout» :=
  let params := «fold».list «addLocal» (f.params.map ClightToCminor.encodeId) initialLayout
  «fold».list «addLocal» (f.locals.map ClightToCminor.encodeId)
    ⟨params.«field:Names», params.«field:Next», []⟩

def functionContext (f : Cminor.Function) (table : Std.TreeMap (List UInt8) «signature») : «context» :=
  let layout := functionLayout f
  ⟨layout.«field:Names», [], layout.«field:Next», table⟩

private theorem layout_irrelevant_types (ids : List (List UInt8)) (layout : «localLayout»)
    (types : List UInt8) :
    («fold».list «addLocal» ids { layout with «field:Types» := types }).«field:Names» =
      («fold».list «addLocal» ids layout).«field:Names» := by
  induction ids generalizing layout types with
  | nil => rfl
  | cons id ids ih =>
    change («fold».list «addLocal» ids
      { «addLocal» id layout with «field:Types» := I64 :: types }).«field:Names» =
        («fold».list «addLocal» ids («addLocal» id layout)).«field:Names»
    exact ih _ _

private theorem encoded_nodup (names : List Nat) (distinct : names.Nodup) :
    (names.map ClightToCminor.encodeId).Nodup := by
  induction names with
  | nil => exact List.nodup_nil
  | cons name names ih =>
    rw [List.nodup_cons] at distinct
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih distinct.2⟩
    intro member
    obtain ⟨found, foundMem, encoded⟩ := List.mem_map.mp member
    exact distinct.1 (ClightToCminor.encode_id_injective encoded ▸ foundMem)

theorem function_local_index (f : Cminor.Function) (table : Std.TreeMap (List UInt8) «signature»)
    (distinct : (f.params ++ f.locals).Nodup) {index name : Nat}
    (lookup : (f.params ++ f.locals)[index]? = some name) :
    (functionContext f table).«field:Locals».get? (ClightToCminor.encodeId name) =
      some (UInt64.ofNat index) := by
  have encodedDistinct : ((f.params ++ f.locals).map ClightToCminor.encodeId).Nodup :=
    encoded_nodup _ distinct
  have encodedLookup : ((f.params ++ f.locals).map ClightToCminor.encodeId)[index]? =
      some (ClightToCminor.encodeId name) := by rw [List.getElem?_map, lookup]; rfl
  have atIndex := layout_lookup _ initialLayout encodedDistinct encodedLookup
  simp only [List.map_append, «fold».list, List.foldl_append, initialLayout, UInt64.zero_add] at atIndex
  have layoutEq := layout_irrelevant_types (f.locals.map ClightToCminor.encodeId)
    («fold».list «addLocal» (f.params.map ClightToCminor.encodeId) initialLayout) []
  change («fold».list «addLocal» (f.locals.map ClightToCminor.encodeId)
        { «fold».list «addLocal» (f.params.map ClightToCminor.encodeId) initialLayout with «field:Types» := [] }
      ).«field:Names».get? (ClightToCminor.encodeId name) = _
  rw [layoutEq]
  exact atIndex

theorem function_base_local (f : Cminor.Function) (table : Std.TreeMap (List UInt8) «signature») :
    (functionContext f table).«field:StackBase» = UInt64.ofNat (f.params.length + f.locals.length) := by
  simp [functionContext, functionLayout, layout_next, initialLayout, UInt64.ofNat_add]

theorem emitted_body {f : Cminor.Function} (table : Std.TreeMap (List UInt8) «signature»)
    (budget : UInt64) (fits : UInt64.ofNat (min f.stackSize (2 ^ 32)) ≤ budget) :
    (decodeFunction («emitFunction» (IR.encodeFunction f) table budget)).body =
      decodeCode («growFrame» (functionContext f table).«field:StackBase»
        (UInt64.ofNat (min f.stackSize (2 ^ 32))) budget) ++
      decodeCode («emitStmt» (IR.encodeStmt f.body) (functionContext f table)) ++ [.plain .unreachable] := by
  unfold «emitFunction» IR.encodeFunction
  have accepted : ¬UInt64.ofNat (min f.stackSize (2 ^ 32)) > budget := UInt64.not_lt.mpr fits
  simp only [accepted, decide_false, Bool.false_eq_true, ite_false, decodeFunction, «seq3», «seq», decodeCode]
  rfl

end CminorToWasm
