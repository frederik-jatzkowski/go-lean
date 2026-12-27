import internal.passes.cminor2wasm.lean.SimulationRel

namespace CminorToWasm

open Core Imp
open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/cminor2wasm»

theorem local_progress {p q table budget src tgt cs ts mem bytes frames base prior fn kinds tail}
    (m : ModuleMatch p q table budget)
    (callers : CallersMatch p table cs ts frames base prior)
    (fresh : prior src.stackBlock = none)
    (frame : FrameMatch p table (extendBases prior src.stackBlock base) src tgt base fn kinds tail)
    (code : tgt.code = stmtCode (functionContext fn table) kinds src.code ++ tail)
    (memory : LiveMemory (extendBases prior src.stackBlock base)
      (frames ++ [(src.stackBlock, src.stackBytes)]) (base + src.stackBytes) budget mem bytes)
    (bounded : base + src.stackBytes ≤ budget)
    {next nextMem} (moved : Cminor.Step p (.run src cs mem) [] (.run next cs nextMem)) :
    WasmProgress p q table budget (rank src.code src.kont)
      (.run next cs nextMem) (.run tgt ts (runtimeStore (base + src.stackBytes) bytes)) := by
  let ctx := functionContext fn table
  let st := runtimeStore (base + src.stackBytes) bytes
  have limits := m.representable.2 fn frame.member
  have baseSmall := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) bounded) m.budget_small
  have agree := frame.expressions m baseSmall memory.agrees memory.wasmSize (base + src.stackBytes)
  have oldFrame : tgt = controlFrame tgt (stmtCode ctx kinds src.code ++ tail) tgt.labels := by
    cases tgt
    simp [controlFrame] at *
    exact ⟨frame.stack, code⟩
  have sameCode : Wasm.State.run tgt ts st =
      exprState tgt ts st (stmtCode ctx kinds src.code ++ tail) [] := congrArg (fun f => Wasm.State.run f ts st) oldFrame
  cases moved with
  | assign evaluated set =>
    rename_i e v dst env f
    obtain ⟨repr, represented, iter⟩ := expression_runs (p := q) agree e evaluated
      (variableSet (withLabels ctx kinds) dst ++ tail) []
    obtain ⟨index, locals, resolved, changed, updated⟩ :=
      set_locals_match frame.localValues limits.1 set represented table
    let dest := { tgt with locals := locals, code := tail, stack := [] }
    have setStep := set_runs (p := q) (ctx := withLabels ctx kinds) (f := tgt) (cs := ts)
      (st := st) resolved changed tail
    have starts : Wasm.State.run tgt ts st =
        exprState tgt ts st (exprCode (withLabels ctx kinds) e ++ variableSet (withLabels ctx kinds) dst ++ tail) [] := by
      simpa [assign_code] using sameCode
    refine .inl ⟨rank .skip f.kont, .run dest ts st, ?_, ?_⟩
    · have productive : Positive (Wasm.Step q) (exprState tgt ts st
          (exprCode (withLabels ctx kinds) e ++ (variableSet (withLabels ctx kinds) dst ++ tail)) [])
          [] (.run dest ts st) := by
        apply positive_of_ne (append_runs iter (.next setStep (.refl _)))
        intro equal
        have eq := congrArg (fun s => match s with | .run f _ _ => f.code.length | _ => 0) equal
        have slot : variableSet (withLabels ctx kinds) dst = [.plain (.localSet index.toNat)] :=
          variableSet_found resolved
        simp [exprState, slot] at eq
        omega
      change Positive (Wasm.Step q) (.run tgt ts st) [] _
      rw [starts, List.append_assoc]
      exact productive
    · refine .run (src := {f with env, code := .skip}) (tgt := dest) callers fresh
        ⟨frame.member, frame.stackSize, updated, frame.control, ?_, rfl, frame.result⟩ ?_ memory
      · exact Nat.le_trans (Nat.le_add_right _ _) frame.room
      · simp [dest, stmtCode_skip]
  | store addrEval valueEval stored =>
    rename_i a addr e val f
    cases addr with
    | Vint | Vundef => simp [storeWord] at stored
    | Vptr block offset =>
      cases val with
      | Vptr | Vundef => simp [storeWord] at stored
      | Vint word =>
        obtain ⟨new, size, bytesAgree, runs⟩ := store_runs (p := q) agree memory.layout memory.sizes
          (bytes := bytes) rfl (Nat.le_trans bounded memory.capacity) a e addrEval valueEval stored tail []
        let dest := { tgt with code := tail, stack := [] }
        refine .inl ⟨rank .skip f.kont, .run dest ts (runtimeStore (base + f.stackBytes) new), ?_, ?_⟩
        · rw [sameCode]
          apply positive_of_ne runs
          intro equal
          have eq := congrArg (fun s => match s with | .run f _ _ => f.code.length | _ => 0) equal
          simp [exprState, stmtCode_store] at eq
          omega
        · have written := storeBytes_shape (count := 8) stored
          exact .run (src := {f with code := .skip}) (tgt := dest) callers fresh
            ⟨frame.member, frame.stackSize, frame.localValues, frame.control,
              Nat.le_trans (Nat.le_add_right _ _) frame.room, rfl, frame.result⟩
            (by simp [dest, stmtCode_skip])
            ⟨written.2 memory.wf, memory.layout, frameSizes_store memory.sizes stored, bytesAgree,
              size.symm ▸ memory.capacity, size.symm ▸ memory.wasmSize, size.symm ▸ memory.aligned⟩
  | seq =>
    rename_i first second f
    refine .inr ⟨_, rank_sequence first second f.kont, .run (src := {f with code := first, kont := .seq second :: f.kont}) (tgt := tgt) (fn := fn) (kinds := kinds) (tail := stmtCode ctx kinds second ++ tail) callers fresh ?_ ?_ memory⟩
    · refine ⟨frame.member, frame.stackSize, frame.localValues, .seq frame.control ?_, ?_, frame.stack, frame.result⟩
      · exact Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) _) frame.room
      · exact Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) _) frame.room
    · simpa only [stmtCode_seq, List.append_assoc] using code
  | next =>
    rename_i block f
    obtain ⟨kinds', tail', labels', control, room, progress⟩ := continuation_resume frame.control
      (Resume.sequence (next := block)) (Nat.le_trans (Nat.le_add_right _ _) frame.room) q tgt ts st
    let dest := controlFrame tgt (stmtCode ctx kinds' block ++ tail') labels'
    have made : Canonical p table budget (rank block _) (.run {f with code := block} cs mem) (.run dest ts st) :=
      .run (src := {f with code := block}) (tgt := dest) callers fresh ⟨frame.member, frame.stackSize, frame.localValues, control, room, rfl, frame.result⟩ rfl memory
    rw [stmtCode_skip] at sameCode
    rcases progress with ran | ⟨same, decreases⟩
    · exact .inl ⟨_, _, sameCode.symm ▸ ran, made⟩
    · exact .inr ⟨_, decreases, (congrArg (fun f => Wasm.State.run f ts st) same).trans sameCode.symm ▸ made⟩

  | ifTrue condition =>
    rename_i c yes no f
    let dest := Wasm.inLabel { tgt with stack := [] } none (stmtCode ctx (false :: kinds) yes) tail none
    have ran : Runs (Wasm.Step q) (exprState tgt ts st (stmtCode ctx kinds (.ite c yes no) ++ tail) []) []
        (.run dest ts st) := conditional_runs (p := q) agree c yes no condition tail []
    have different : exprState tgt ts st (stmtCode ctx kinds (.ite c yes no) ++ tail) [] ≠ .run dest ts st := by
      intro eq
      have count := congrArg (fun s => match s with | .run f _ _ => f.labels.length | _ => 0) eq
      simp [exprState, dest, Wasm.inLabel] at count
    refine .inl ⟨rank yes f.kont, .run dest ts st, sameCode.symm ▸ positive_of_ne ran different, ?_⟩
    refine .run (src := {f with code := yes}) (tgt := dest) (kinds := false :: kinds) (tail := []) callers fresh
      ⟨frame.member, frame.stackSize, frame.localValues, .conditional frame.control, ?_, rfl, frame.result⟩
      (by simp [dest, Wasm.inLabel, ctx]) memory
    have room := frame.room
    simp only [Contracts.wasmLabelDepth] at room
    have branch := Nat.le_max_left (Contracts.wasmLabelDepth yes) (Contracts.wasmLabelDepth no)
    simp only [List.length_cons]
    omega
  | ifFalse condition =>
    rename_i c yes no f
    let dest := Wasm.inLabel { tgt with stack := [] } none (stmtCode ctx (false :: kinds) no) tail none
    have ran : Runs (Wasm.Step q) (exprState tgt ts st (stmtCode ctx kinds (.ite c yes no) ++ tail) []) []
        (.run dest ts st) := conditional_runs (p := q) agree c yes no condition tail []
    have different : exprState tgt ts st (stmtCode ctx kinds (.ite c yes no) ++ tail) [] ≠ .run dest ts st := by
      intro eq
      have count := congrArg (fun s => match s with | .run f _ _ => f.labels.length | _ => 0) eq
      simp [exprState, dest, Wasm.inLabel] at count
    refine .inl ⟨rank no f.kont, .run dest ts st, sameCode.symm ▸ positive_of_ne ran different, ?_⟩
    refine .run (src := {f with code := no}) (tgt := dest) (kinds := false :: kinds) (tail := []) callers fresh
      ⟨frame.member, frame.stackSize, frame.localValues, .conditional frame.control, ?_, rfl, frame.result⟩
      (by simp [dest, Wasm.inLabel, ctx]) memory
    have room := frame.room
    simp only [Contracts.wasmLabelDepth] at room
    have branch := Nat.le_max_right (Contracts.wasmLabelDepth yes) (Contracts.wasmLabelDepth no)
    simp only [List.length_cons]
    omega

  | block =>
    rename_i body f
    have ran := block_runs q tgt ts st ctx kinds body tail tgt.labels
    let dest := controlFrame tgt (stmtCode ctx (true :: kinds) body) (⟨none, tail, [], none⟩ :: tgt.labels)
    refine .inl ⟨rank body (.block :: f.kont), .run dest ts st,
      ⟨[], [], _, sameCode.symm ▸ ran, .refl _, rfl⟩, ?_⟩
    refine .run (src := {f with code := body, kont := .block :: f.kont})
      (tgt := dest) (kinds := true :: kinds) (tail := []) callers fresh
      ⟨frame.member, frame.stackSize, frame.localValues, .block frame.control, ?_, rfl, frame.result⟩
      (by simp [dest, controlFrame, ctx]) memory
    simpa [Contracts.wasmLabelDepth, Nat.add_assoc] using frame.room
  | loop =>
    rename_i body f
    have ran := loop_runs q tgt ts st ctx kinds body tail tgt.labels
    let inner := stmtCode ctx (false :: kinds) body ++ [.br 0]
    let dest := controlFrame tgt inner (⟨none, tail, [], some inner⟩ :: tgt.labels)
    have room : kinds.length + 1 + Contracts.wasmLabelDepth body ≤ Contracts.wasmLabelDepth fn.body := by
      simpa [Contracts.wasmLabelDepth, Nat.add_assoc] using frame.room
    refine .inl ⟨rank body (.loop body :: f.kont), .run dest ts st,
      ⟨[], [], _, sameCode.symm ▸ ran, .refl _, rfl⟩, ?_⟩
    exact .run (src := {f with code := body, kont := .loop body :: f.kont})
      (tgt := dest) callers fresh
      ⟨frame.member, frame.stackSize, frame.localValues, .loop frame.control room, room, rfl, frame.result⟩
      rfl memory


  | endBlock =>
    rename_i f
    obtain ⟨kinds', tail', labels', control, room, progress⟩ := continuation_resume frame.control
      Resume.block (Nat.le_trans (Nat.le_add_right _ _) frame.room) q tgt ts st
    let dest := controlFrame tgt (stmtCode ctx kinds' .skip ++ tail') labels'
    have made : Canonical p table budget (rank .skip f.kont) (.run {f with code := .skip} cs mem) (.run dest ts st) :=
      .run (src := {f with code := .skip}) (tgt := dest) callers fresh
        ⟨frame.member, frame.stackSize, frame.localValues, control, room, rfl, frame.result⟩ rfl memory
    rw [stmtCode_skip] at sameCode
    rcases progress with ran | ⟨same, decreases⟩
    · exact .inl ⟨_, _, sameCode.symm ▸ ran, made⟩
    · exact .inr ⟨_, decreases, (congrArg (fun f => Wasm.State.run f ts st) same).trans sameCode.symm ▸ made⟩
  | «repeat» =>
    rename_i body f
    obtain ⟨kinds', tail', labels', control, room, progress⟩ := continuation_resume frame.control
      Resume.repeatLoop (Nat.le_trans (Nat.le_add_right _ _) frame.room) q tgt ts st
    let dest := controlFrame tgt (stmtCode ctx kinds' body ++ tail') labels'
    have made : Canonical p table budget (rank body (.loop body :: f.kont))
        (.run {f with code := body, kont := .loop body :: f.kont} cs mem) (.run dest ts st) :=
      .run (src := {f with code := body, kont := .loop body :: f.kont}) (tgt := dest) callers fresh
        ⟨frame.member, frame.stackSize, frame.localValues, control, room, rfl, frame.result⟩ rfl memory
    rw [stmtCode_skip] at sameCode
    rcases progress with ran | ⟨same, decreases⟩
    · exact .inl ⟨_, _, sameCode.symm ▸ ran, made⟩
    · exact .inr ⟨_, decreases, (congrArg (fun f => Wasm.State.run f ts st) same).trans sameCode.symm ▸ made⟩
  | exit exited =>
    rename_i depth kont f
    obtain ⟨index, kinds', tail', labels', target, control, shorter, branch⟩ :=
      continuation_exit frame.control exited
    have bound : kinds.length < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) frame.room) (Nat.lt_of_succ_lt limits.2)
    rw [stmtCode_exit ctx kinds target bound] at sameCode
    let dest := controlFrame tgt tail' labels'
    refine .inl ⟨rank .skip kont, .run dest ts st,
      ⟨[], [], _, sameCode.symm ▸ Wasm.Step.br (f := {tgt with stack := []}) (branch tgt), .refl _, rfl⟩, ?_⟩
    refine .run (src := {f with code := .skip, kont}) (tgt := dest) callers fresh
      ⟨frame.member, frame.stackSize, frame.localValues, control,
        Nat.le_trans shorter (Nat.le_trans (Nat.le_add_right _ _) frame.room), rfl, frame.result⟩
      (by simp [dest, controlFrame, stmtCode_skip]) memory

end CminorToWasm
