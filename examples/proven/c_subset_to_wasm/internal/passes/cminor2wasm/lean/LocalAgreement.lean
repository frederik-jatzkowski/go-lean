import internal.passes.cminor2wasm.lean.Locals
import internal.passes.cminor2wasm.lean.Arguments
import internal.passes.cminor2wasm.lean.Control

namespace CminorToWasm

open Core Imp
open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/cminor2wasm»

/-- Cminor environment slots retain declaration order and hold i64
representations. One additional i32 slot holds the frame base. -/
structure LocalsMatch (bases : Bases) (fn : Cminor.Function) (env : Env)
    (locals : List Wasm.Value) (base : BitVec 32) : Prop where
  names : env.map Prod.fst = fn.params ++ fn.locals
  distinct : (fn.params ++ fn.locals).Nodup
  length : locals.length = env.length + 1
  base_value : locals[env.length]? = some (.i32 base)
  values : ∀ (i : Nat) (entry : Id × Value), env[i]? = some entry →
    ∃ repr, locals[i]? = some repr ∧ Represents bases entry.2 repr

private theorem represents_i64 {bases src target} (represented : Represents bases src target) :
    target.ty = .i64 := by
  cases represented <;> rfl

private theorem env_get_slot {env : Env} {id : Id} {value : Value}
    (read : Imp.get env id = some value) :
    ∃ i : Nat, env[i]? = some (id, value) := by
  obtain ⟨entry, found, result⟩ := Option.map_eq_some_iff.mp read
  have name : entry.1 = id := by simpa using List.find?_some found
  have member : entry ∈ env := List.mem_of_find?_eq_some found
  obtain ⟨i, bound, selected⟩ := List.mem_iff_getElem.mp member
  refine ⟨i, ?_⟩
  rw [getElem?_pos env i bound, selected]
  exact congrArg some (Prod.ext name result)

theorem locals_lookup {bases fn env locals base id value}
    (related : LocalsMatch bases fn env locals base)
    (count : fn.params.length + fn.locals.length + 1 < 2 ^ 32)
    (read : Imp.get env id = some value) (table : Std.TreeMap (List UInt8) «signature») :
    ∃ index repr, (functionContext fn table).«field:Locals»[ClightToCminor.encodeId id]? = some index ∧
      locals[index.toNat]? = some repr ∧ Represents bases value repr := by
  obtain ⟨i, selected⟩ := env_get_slot read
  have name : (fn.params ++ fn.locals)[i]? = some id := by
    rw [← related.names, List.getElem?_map, selected]
    rfl
  have iBound := (List.getElem?_eq_some_iff.mp name).choose
  simp only [List.length_append] at iBound
  have iSmall : i < 2 ^ 64 := by omega
  obtain ⟨repr, readTarget, represented⟩ := related.values i _ selected
  exact ⟨UInt64.ofNat i, repr, function_local_index fn table related.distinct name,
    by simpa [Nat.mod_eq_of_lt iSmall] using readTarget, represented⟩

theorem locals_saved_base {bases fn env locals base}
    (related : LocalsMatch bases fn env locals base)
    (count : fn.params.length + fn.locals.length + 1 < 2 ^ 32)
    (table : Std.TreeMap (List UInt8) «signature») :
    locals[(functionContext fn table).«field:StackBase».toNat]? = some (.i32 base) := by
  have envLength : env.length = fn.params.length + fn.locals.length := by
    simpa using congrArg List.length related.names
  rw [function_base_local]
  have small : fn.params.length + fn.locals.length < 2 ^ 64 := by omega
  simpa [envLength, Nat.mod_eq_of_lt small] using related.base_value

theorem set_locals_match {bases fn env locals base id value repr next}
    (related : LocalsMatch bases fn env locals base)
    (count : fn.params.length + fn.locals.length + 1 < 2 ^ 32)
    (set : Imp.set env id value = some next) (represented : Represents bases value repr)
    (table : Std.TreeMap (List UInt8) «signature») :
    ∃ index locals', (functionContext fn table).«field:Locals»[ClightToCminor.encodeId id]? = some index ∧
      Wasm.changeLocal locals index.toNat repr = some locals' ∧ LocalsMatch bases fn next locals' base := by
  obtain ⟨old, read, hnext⟩ := Option.bind_eq_some_iff.mp set
  cases hnext
  obtain ⟨i, selected⟩ := env_get_slot read
  let replaced := fun entry : Id × Value => if entry.1 == id then (id, value) else entry
  have name : (fn.params ++ fn.locals)[i]? = some id := by
    rw [← related.names, List.getElem?_map, selected]
    rfl
  have iBound : i < env.length := (List.getElem?_eq_some_iff.mp selected).choose
  have iSmall : i < 2 ^ 64 := by
    have length := congrArg List.length related.names
    simp only [List.length_map, List.length_append] at length
    omega
  have natIndex : (UInt64.ofNat i).toNat = i := by simp [Nat.mod_eq_of_lt iSmall]
  obtain ⟨before, readTarget, beforeRep⟩ := related.values i _ selected
  refine ⟨UInt64.ofNat i, locals.set i repr, function_local_index fn table related.distinct name, ?_, ?_⟩
  · simp [Wasm.changeLocal, natIndex, readTarget, represents_i64 beforeRep, represents_i64 represented]
  · have sameName (entry : Id × Value) : (replaced entry).1 = entry.1 := by
      by_cases eq : entry.1 = id <;> simp [replaced, eq]
    have names : (env.map replaced).map Prod.fst = env.map Prod.fst := by
      rw [List.map_map]
      exact List.map_congr_left (fun entry _ => sameName entry)
    have len : (env.map replaced).length = env.length := List.length_map _
    have iInLocals : i < locals.length := by rw [related.length]; omega
    refine ⟨names.trans related.names, related.distinct, by simpa using related.length, ?_, ?_⟩
    · rw [len]
      rw [List.getElem?_set_ne (Nat.ne_of_lt iBound), related.base_value]
    · intro j entry found
      rw [List.getElem?_map] at found
      obtain ⟨original, atEnv, mapped⟩ := Option.map_eq_some_iff.mp found
      change replaced original = entry at mapped
      subst entry
      by_cases sameIndex : i = j
      · subst j
        rw [atEnv] at selected
        cases selected
        exact ⟨repr, by simp [iInLocals], by simpa [replaced] using represented⟩
      · have otherName : original.1 ≠ id := by
          intro equalName
          have jName : (fn.params ++ fn.locals)[j]? = some id := by
            rw [← related.names, List.getElem?_map, atEnv]
            simp [equalName]
          exact sameIndex ((List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp name).choose related.distinct).mp (name.trans jName.symm))
        obtain ⟨other, target, originalRep⟩ := related.values j original atEnv
        exact ⟨other, by rw [List.getElem?_set_ne sameIndex, target],
          by simpa [replaced, otherName] using originalRep⟩

private theorem eraseDups_nodup (names : List Nat) : names.eraseDups.Nodup := by
  cases names with
  | nil => simp
  | cons name names =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, eraseDups_nodup _⟩
    simp
termination_by names.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem bindLocals_shape {fn : Cminor.Function} {args : List Value} {env : Env}
    (bound : Imp.bindLocals fn.params fn.locals args = some env) :
    fn.params.length = args.length ∧ (fn.params ++ fn.locals).Nodup ∧
      env = fn.params.zip args ++ fn.locals.map (·, Core.Value.Vundef) := by
  unfold Imp.bindLocals at bound
  split at bound
  · next valid =>
    obtain ⟨arity, distinct⟩ := Bool.and_eq_true_iff.mp valid
    have eq : (fn.params ++ fn.locals).eraseDups = fn.params ++ fn.locals := by simpa using distinct
    exact ⟨by simpa using arity, eq ▸ eraseDups_nodup _, (Option.some.inj bound).symm⟩
  · contradiction

private theorem represents_get {bases values reprs} (args : RepresentsArgs bases values reprs)
    {i : Nat} {value : Value} (found : values[i]? = some value) :
    ∃ repr, reprs[i]? = some repr ∧ Represents bases value repr := by
  induction args generalizing i with
  | nil => simp at found
  | cons head tail ih =>
    cases i with
    | zero =>
      cases found
      exact ⟨_, rfl, head⟩
    | succ i =>
      exact ih found

theorem bindLocals_match {bases fn args env reprs}
    (bound : Imp.bindLocals fn.params fn.locals args = some env)
    (argsMatch : RepresentsArgs bases args reprs) (base : BitVec 32) :
    LocalsMatch bases fn env
      (reprs ++ List.replicate fn.locals.length (.i64 0) ++ [.i32 base]) base := by
  obtain ⟨arity, distinct, rfl⟩ := bindLocals_shape bound
  have zipLen : (fn.params.zip args).length = fn.params.length := by simp [arity]
  have targetArity : reprs.length = fn.params.length := argsMatch.length.trans arity.symm
  have envLen : (fn.params.zip args ++ fn.locals.map (·, Core.Value.Vundef)).length =
      (reprs ++ List.replicate fn.locals.length (Wasm.Value.i64 0)).length := by simp [zipLen, targetArity]
  refine ⟨?_, distinct, ?_, ?_, ?_⟩
  · simp [List.map_fst_zip, arity, List.map_map, Function.comp_def]
  · simp [zipLen, targetArity, Nat.add_assoc]
  · rw [envLen, List.getElem?_append_right (Nat.le_refl _)]
    simp
  · intro i entry found
    have inRange := (List.getElem?_eq_some_iff.mp found).choose
    rw [envLen] at inRange
    rw [List.getElem?_append_left inRange]
    by_cases inParams : i < fn.params.length
    · have inZip : i < (fn.params.zip args).length := by simpa [zipLen] using inParams
      rw [List.getElem?_append_left inZip] at found
      obtain ⟨_, arg⟩ := List.getElem?_zip_eq_some.mp found
      obtain ⟨repr, read, represented⟩ := represents_get argsMatch arg
      rw [List.getElem?_append_left (by simpa [targetArity] using inParams)]
      exact ⟨repr, read, represented⟩
    · rw [List.getElem?_append_right (by simpa [zipLen] using Nat.le_of_not_gt inParams),
        List.getElem?_map] at found
      obtain ⟨name, _, mapped⟩ := Option.map_eq_some_iff.mp found
      subst entry
      rw [List.getElem?_append_right (by simpa [targetArity] using Nat.le_of_not_gt inParams)]
      have localRange : i - reprs.length < fn.locals.length := by
        simp only [List.length_append, List.length_replicate] at inRange
        omega
      refine ⟨.i64 0, ?_, .undef⟩
      simp [localRange]

end CminorToWasm
