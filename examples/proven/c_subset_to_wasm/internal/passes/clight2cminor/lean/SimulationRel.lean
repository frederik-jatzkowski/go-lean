import internal.passes.clight2cminor.lean.Frames
import lean_core.Contracts.ClightToCminor
import lean_core.SimulationLemmas

namespace ClightToCminor

open Core Imp
open GoLean.«github.com/frederik-jatzkowski/go-lean/examples/proven/c_subset_to_wasm/internal/passes/clight2cminor» (frameLayout)

inductive ControlRel (l : frameLayout) :
    Clight.Stmt → List Clight.Kont → Cminor.Stmt → List Cminor.Kont → Prop where
  | normal (s k) : ControlRel l s k (compiledStmt l s) (compiledKont l k)
  | testing (c body k) :
    ControlRel l (.while c body) k (loopTest l c body)
      (.loop (loopTest l c body) :: .block :: compiledKont l k)

theorem ControlRel.view {l s k t j} (h : ControlRel l s k t j) :
    (t = compiledStmt l s ∧ j = compiledKont l k) ∨
      ∃ c body, s = .while c body ∧ t = loopTest l c body ∧
        j = .loop (loopTest l c body) :: .block :: compiledKont l k := by
  cases h with
  | normal => exact .inl ⟨rfl, rfl⟩
  | testing => exact .inr ⟨_, _, rfl, rfl, rfl⟩
def FrameRel (rs : List Region) (f : Clight.Activation) (g : Cminor.Activation) : Prop :=
  ∃ data : FrameData rs f g,
    ControlRel (layout data.objects) f.code f.kont g.code g.kont

def CallerRel (rs : List Region) (f : Clight.Caller) (g : Cminor.Caller) : Prop :=
  f.dst = g.dst ∧ FrameRel rs f.frame g.frame

inductive Match : Clight.State → Cminor.State → Prop where
  | run {rs f g cs ds m n} : MemoryRel rs m n → FrameRel rs f g →
    ListRel (CallerRel rs) cs ds → Match (.run f cs m) (.run g ds n)
  | done (word : Word) (m n : Mem) : Match (.done word m) (.done word n)

theorem frame_mono {rs qs f g} (sub : ∀ r ∈ rs, r ∈ qs) (h : FrameRel rs f g) :
    FrameRel qs f g := by
  obtain ⟨data, ctrl⟩ := h
  exact ⟨data.mono sub, ctrl⟩

theorem caller_mono {rs qs cs ds} (sub : ∀ r ∈ rs, r ∈ qs)
    (h : ListRel (CallerRel rs) cs ds) : ListRel (CallerRel qs) cs ds :=
  h.mono (fun _ _ hp => ⟨hp.1, frame_mono sub hp.2⟩)

theorem caller_bytes {rs cs ds} (h : ListRel (CallerRel rs) cs ds) :
    (cs.map (·.frame.stackBytes)).sum = (ds.map (·.frame.stackBytes)).sum := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [h.2.choose.bytes, ih]

theorem match_usage {s t} (h : Match s t) : Clight.stackUsage s = Cminor.stackUsage t := by
  cases h with
  | run _ act callers => simp [Clight.stackUsage, Cminor.stackUsage, act.choose.bytes, caller_bytes callers]
  | done => rfl

/-- A nonempty silent path whose proper prefixes remain within the stack budget. -/
abbrev Path (p : Cminor.Program) (budget : Nat) :=
  GuardedPath (Cminor.Step p) (fun t => Cminor.stackUsage t ≤ budget)

theorem Path.positive {p budget t u} (h : Path p budget t u) : Positive (Cminor.Step p) t [] u := by
  induction h with
  | one _ step => exact ⟨[], [], _, step, .refl _, rfl⟩
  | more _ step _ ih =>
    obtain ⟨_, _, _, first, rest, eq⟩ := ih
    exact ⟨[], [], _, step, eq ▸ Runs.next first rest, rfl⟩

theorem evalCondition_rel {rs : List Region} {m n : Mem} {f : Clight.Activation} {g : Cminor.Activation}
    (mem : MemoryRel rs m n) (data : FrameData rs f g) (e : Clight.Expr) {b : Bool}
    (he : evalCondition (Clight.eval m f e) = some b) :
    evalCondition (Cminor.eval n g (compiledExpr (layout data.objects) e)) = some b := by
  obtain ⟨v, hv, hb⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨w, hw, hrel⟩ := eval_rel mem data.env data.addressRel e hv
  cases hrel with
  | undef => simp at hb
  | ptr _ _ => simp at hb
  | int word => simpa [evalCondition, hw] using hb

theorem evalInt_rel {rs : List Region} {m n : Mem} {f : Clight.Activation} {g : Cminor.Activation}
    (mem : MemoryRel rs m n) (data : FrameData rs f g) (e : Clight.Expr) {word : Word}
    (he : Clight.eval m f e = some (.Vint word)) :
    Cminor.eval n g (compiledExpr (layout data.objects) e) = some (.Vint word) := by
  obtain ⟨w, hw, hrel⟩ := eval_rel mem data.env data.addressRel e he
  cases hrel
  exact hw

end ClightToCminor
