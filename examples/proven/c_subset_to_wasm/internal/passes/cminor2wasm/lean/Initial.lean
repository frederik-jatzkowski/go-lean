import internal.passes.cminor2wasm.lean.Module
import internal.passes.cminor2wasm.lean.Pages
import internal.passes.cminor2wasm.lean.Locals
import lean_core.Contracts.CminorToWasm

namespace CminorToWasm

open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/cminor2wasm»

private theorem map_i64_types (args : List Core.Word) :
    (args.map Wasm.Value.i64).map Wasm.Value.ty = List.replicate args.length Wasm.Ty.i64 := by
  induction args <;> simp [List.replicate_succ, Wasm.Value.ty, *]

/-- Every admissible Cminor invocation lowers to an initial Wasm host invocation. -/
theorem lower_initial {budget : Nat} {name : String} {source : Cminor.Program}
    {args : List Core.Word} {start : Cminor.State}
    (budgetBound : budget < 2 ^ 32) (bounds : Contracts.Wasm32Representable source)
    (initial : Cminor.initial source args = some start) :
    ∃ target f next, lower budget name source = some target ∧
      Wasm.exportedFunction target name = some f ∧ f.result = some .i64 ∧
      Wasm.hostInvoke target name (args.map Wasm.Value.i64) = some next := by
  unfold Cminor.initial at initial
  cases found : source.functions[source.entry]? with
  | none => simp [found] at initial
  | some entry =>
    have arity : entry.params.length = args.length := by
      cases bound : Imp.bindLocals entry.params entry.locals (args.map Core.Value.Vint) with
      | none => simp [found, Cminor.enter, bound] at initial
      | some env =>
        unfold Imp.bindLocals at bound
        split at bound
        · next valid =>
          simpa using (Bool.and_eq_true_iff.mp valid).1
        · contradiction
    obtain ⟨target, table, lowered, functions, exports, _, memory, _⟩ :=
      lower_shape source budget name budgetBound bounds.1 found
    let f := decodeFunction («emitFunction» (IR.encodeFunction entry) table (UInt64.ofNat budget))
    have indexed : target.functions[source.entry + 1]? = some f := by
      simp [functions, found, f]
    have exported : Wasm.exportedFunction target name = some f := by
      have inRange : source.entry + 1 < target.functions.length := (List.getElem?_eq_some_iff.mp indexed).choose
      have singleton : [name].eraseDups = [name] := rfl
      simp [Wasm.exportedFunction, exports, inRange, singleton]
      simpa [inRange] using indexed
    obtain ⟨params, _, result⟩ := emitted_signature entry table (UInt64.ofNat budget)
    have typed : (args.map Wasm.Value.i64).map Wasm.Value.ty = f.params := by
      rw [map_i64_types]
      exact (params.trans (congrArg (fun n => List.replicate n Wasm.Ty.i64) arity)).symm
    obtain ⟨bytes, instantiated, _, _⟩ := pages_initialStore target (UInt64.ofNat budget)
      (by simp [Nat.mod_eq_of_lt (show budget < 2 ^ 64 by omega)]; omega) memory
    let frame : Wasm.Frame :=
      ⟨args.map Wasm.Value.i64 ++ f.locals.map (·.int 0), [], f.body,
        [⟨f.result, [], [], none⟩], f.result⟩
    refine ⟨target, f, .run frame [] ⟨target.globals, some bytes⟩, lowered, exported, result, ?_⟩
    simp [Wasm.hostInvoke, Wasm.enter, exported, typed, instantiated, frame]

end CminorToWasm
