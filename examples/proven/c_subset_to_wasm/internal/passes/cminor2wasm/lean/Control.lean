import internal.passes.cminor2wasm.lean.FrameClear
import internal.passes.cminor2wasm.lean.Labels
import lean_core.Contracts.CminorToWasm

namespace CminorToWasm

open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/cminor2wasm»

def withLabels (ctx : «context») (kinds : List Bool) : «context» :=
  { ctx with «field:Labels» := kinds }

def stmtCode (ctx : «context») (kinds : List Bool) (stmt : Cminor.Stmt) : List Wasm.Instr :=
  decodeCode («emitStmt» (IR.encodeStmt stmt) (withLabels ctx kinds))

/-- Source sequencing contributes code, while blocks and loops contribute
labels. A lowered conditional contributes a label only in Wasm. -/
inductive Continuation (ctx : «context») (cap : Nat) :
    List Cminor.Kont → List Bool → List Wasm.Instr → List Wasm.Label → Prop where
  | entry :
    Continuation ctx cap [] [] [.plain .unreachable] [⟨some .i64, [], [], none⟩]
  | seq {kont kinds next tail labels} : Continuation ctx cap kont kinds tail labels →
    kinds.length + Contracts.wasmLabelDepth next ≤ cap →
    Continuation ctx cap (.seq next :: kont) kinds (stmtCode ctx kinds next ++ tail) labels
  | block {kont kinds tail labels} : Continuation ctx cap kont kinds tail labels →
    Continuation ctx cap (.block :: kont) (true :: kinds) [] (⟨none, tail, [], none⟩ :: labels)
  | loop {kont kinds body tail labels} : Continuation ctx cap kont kinds tail labels →
    kinds.length + 1 + Contracts.wasmLabelDepth body ≤ cap →
    Continuation ctx cap (.loop body :: kont) (false :: kinds) [.br 0]
      (⟨none, tail, [], some (stmtCode ctx (false :: kinds) body ++ [.br 0])⟩ :: labels)
  | conditional {kont kinds tail labels} : Continuation ctx cap kont kinds tail labels →
    Continuation ctx cap kont (false :: kinds) [] (⟨none, tail, [], none⟩ :: labels)

def statementRank : Cminor.Stmt → Nat
  | .seq first next => statementRank first + statementRank next + 2
  | _ => 0

def continuationRank : List Cminor.Kont → Nat
  | .seq next :: kont => statementRank next + 1 + continuationRank kont
  | _ :: kont => continuationRank kont
  | [] => 0

def rank (stmt : Cminor.Stmt) (kont : List Cminor.Kont) : Nat :=
  statementRank stmt + continuationRank kont

theorem rank_sequence (first next : Cminor.Stmt) (kont : List Cminor.Kont) :
    rank first (.seq next :: kont) < rank (.seq first next) kont := by
  simp [rank, statementRank, continuationRank]
  omega

theorem rank_next (next : Cminor.Stmt) (kont : List Cminor.Kont) :
    rank next kont < rank .skip (.seq next :: kont) := by
  simp [rank, statementRank, continuationRank]

theorem stmtCode_seq (ctx : «context») (kinds : List Bool) (first next : Cminor.Stmt) :
    stmtCode ctx kinds (.seq first next) = stmtCode ctx kinds first ++ stmtCode ctx kinds next := by
  simp only [stmtCode, IR.encodeStmt]
  rw [«emitStmt».eq_def]
  rfl

theorem stmtCode_skip (ctx : «context») (kinds : List Bool) :
    stmtCode ctx kinds .skip = [] := by
  simp only [stmtCode, IR.encodeStmt]
  rw [«emitStmt».eq_def]
  rfl

theorem stmtCode_block (ctx : «context») (kinds : List Bool) (body : Cminor.Stmt) :
    stmtCode ctx kinds (.block body) = [.block none (stmtCode ctx (true :: kinds) body)] := by
  simp only [stmtCode, IR.encodeStmt]
  rw [«emitStmt».eq_def]
  rfl

theorem stmtCode_loop (ctx : «context») (kinds : List Bool) (body : Cminor.Stmt) :
    stmtCode ctx kinds (.loop body) = [.loop none (stmtCode ctx (false :: kinds) body ++ [.br 0])] := by
  simp only [stmtCode, IR.encodeStmt]
  rw [«emitStmt».eq_def]
  rfl

theorem stmtCode_exit (ctx : «context») (kinds : List Bool) {depth index : Nat}
    (target : ExitTarget kinds depth index) (bound : kinds.length < 2 ^ 32) :
    stmtCode ctx kinds (.exit depth) = [.br index] := by
  have within := Nat.lt_of_le_of_lt (exitTarget_inBounds target).1 (exitTarget_inBounds target).2
  have limit : min depth (2 ^ 64 - 1) = depth := by omega
  simp only [stmtCode, IR.encodeStmt]
  rw [«emitStmt».eq_def]
  change decodeCode («emitExit» (UInt64.ofNat (min depth (2 ^ 64 - 1))) kinds) = _
  rw [limit]
  exact emitExit_correct target bound

theorem continuation_exit {ctx kont kinds tail labels depth next}
    (continuation : Continuation ctx cap kont kinds tail labels)
    (exit : Cminor.exitTo kont depth = some next) :
    ∃ index nextKinds nextTail nextLabels,
      ExitTarget kinds depth index ∧ Continuation ctx cap next nextKinds nextTail nextLabels ∧
      nextKinds.length ≤ kinds.length ∧
      ∀ f : Wasm.Frame, Wasm.branch { f with stack := [], labels := labels } index =
        some { f with stack := [], code := nextTail, labels := nextLabels } := by
  induction continuation generalizing depth next with
  | entry => simp [Cminor.exitTo] at exit
  | seq h _ ih =>
    simp only [Cminor.exitTo] at exit
    exact ih exit
  | @block kont kinds tail labels h ih =>
    cases depth with
    | zero =>
      simp only [Cminor.exitTo, Option.some.injEq] at exit
      subst next
      exact ⟨0, kinds, tail, labels, .here, h, by simp, fun _ => rfl⟩
    | succ depth =>
      simp only [Cminor.exitTo] at exit
      obtain ⟨index, nextKinds, nextTail, nextLabels, target, after, shorter, branch⟩ := ih exit
      refine ⟨index + 1, nextKinds, nextTail, nextLabels, .throughBlock target, after, by simp; omega, ?_⟩
      intro f
      simpa only [Wasm.branch, List.getElem?_cons_succ, List.drop_succ_cons, Wasm.followLabel] using branch f
  | loop h _ ih =>
    simp only [Cminor.exitTo] at exit
    obtain ⟨index, nextKinds, nextTail, nextLabels, target, after, shorter, branch⟩ := ih exit
    refine ⟨index + 1, nextKinds, nextTail, nextLabels, .throughOther target, after, by simp; omega, ?_⟩
    intro f
    simpa only [Wasm.branch, List.getElem?_cons_succ, List.drop_succ_cons, Wasm.followLabel] using branch f
  | conditional h ih =>
    obtain ⟨index, nextKinds, nextTail, nextLabels, target, after, shorter, branch⟩ := ih exit
    refine ⟨index + 1, nextKinds, nextTail, nextLabels, .throughOther target, after, by simp; omega, ?_⟩
    intro f
    simpa only [Wasm.branch, List.getElem?_cons_succ, List.drop_succ_cons, Wasm.followLabel] using branch f

def controlFrame (f : Wasm.Frame) (code : List Wasm.Instr) (labels : List Wasm.Label) : Wasm.Frame :=
  { f with code, labels, stack := [] }

inductive Resume : List Cminor.Kont → Cminor.Stmt → List Cminor.Kont → Prop where
  | sequence : Resume (.seq next :: kont) next kont
  | block : Resume (.block :: kont) .skip kont
  | repeatLoop : Resume (.loop body :: kont) body (.loop body :: kont)

theorem continuation_resume {ctx kont kinds tail labels stmt next}
    (continuation : Continuation ctx cap kont kinds tail labels) (resume : Resume kont stmt next)
    (room : kinds.length ≤ cap)
    (p : Wasm.Program) (f : Wasm.Frame) (cs : List Wasm.Frame) (st : Wasm.Store) :
    ∃ nextKinds nextTail nextLabels,
      Continuation ctx cap next nextKinds nextTail nextLabels ∧
      nextKinds.length + Contracts.wasmLabelDepth stmt ≤ cap ∧
      let before := controlFrame f tail labels
      let after := controlFrame f (stmtCode ctx nextKinds stmt ++ nextTail) nextLabels
      Imp.Positive (Wasm.Step p) (.run before cs st) [] (.run after cs st) ∨
      (after = before ∧ rank stmt next < rank .skip kont) := by
  induction continuation generalizing stmt next with
  | entry => cases resume
  | @seq kont kinds first tail labels continuation firstRoom ih =>
    cases resume
    exact ⟨kinds, tail, labels, continuation, firstRoom, .inr ⟨rfl, rank_next first kont⟩⟩
  | @block kont kinds tail labels continuation ih =>
    cases resume
    refine ⟨kinds, tail, labels, continuation, by simpa [Contracts.wasmLabelDepth] using (Nat.le_trans (Nat.le_succ kinds.length) room), .inl ?_⟩
    rw [stmtCode_skip]
    exact ⟨[], [], _, Wasm.Step.endLabel (f := {f with stack := []}) (values := []) rfl, .refl _, rfl⟩
  | @loop kont kinds body tail labels continuation loopRoom ih =>
    cases resume
    refine ⟨false :: kinds, [.br 0], _, .loop continuation loopRoom, by simpa using loopRoom, .inl ?_⟩
    exact ⟨[], [], _, Wasm.Step.br (f := controlFrame f [.br 0] _) rfl, .refl _, rfl⟩
  | @conditional kont kinds tail labels continuation ih =>
    obtain ⟨nextKinds, nextTail, nextLabels, related, nextRoom, progress⟩ := ih resume (by simp at room; omega)
    refine ⟨nextKinds, nextTail, nextLabels, related, nextRoom, .inl ?_⟩
    refine ⟨[], [], .run (controlFrame f tail labels) cs st,
      Wasm.Step.endLabel (f := {f with stack := []}) (values := []) rfl, ?_, rfl⟩
    rcases progress with ⟨t₁, t₂, intermediate, step, rest, empty⟩ | ⟨same, _⟩
    · rw [empty]
      exact .next step rest
    · rw [same]
      exact .refl _

theorem block_runs (p : Wasm.Program) (f : Wasm.Frame) (cs : List Wasm.Frame) (st : Wasm.Store)
    (ctx : «context») (kinds : List Bool) (body : Cminor.Stmt)
    (tail : List Wasm.Instr) (labels : List Wasm.Label) :
    Wasm.Step p
      (.run (controlFrame f (stmtCode ctx kinds (.block body) ++ tail) labels) cs st) []
      (.run (controlFrame f (stmtCode ctx (true :: kinds) body) (⟨none, tail, [], none⟩ :: labels)) cs st) := by
  rw [stmtCode_block]
  exact Wasm.Step.block (f := controlFrame f [] labels)

theorem loop_runs (p : Wasm.Program) (f : Wasm.Frame) (cs : List Wasm.Frame) (st : Wasm.Store)
    (ctx : «context») (kinds : List Bool) (body : Cminor.Stmt)
    (tail : List Wasm.Instr) (labels : List Wasm.Label) :
    let inner := stmtCode ctx (false :: kinds) body ++ [.br 0]
    Wasm.Step p
      (.run (controlFrame f (stmtCode ctx kinds (.loop body) ++ tail) labels) cs st) []
      (.run (controlFrame f inner (⟨none, tail, [], some inner⟩ :: labels)) cs st) := by
  rw [stmtCode_loop]
  exact Wasm.Step.loop (f := controlFrame f [] labels)

end CminorToWasm
