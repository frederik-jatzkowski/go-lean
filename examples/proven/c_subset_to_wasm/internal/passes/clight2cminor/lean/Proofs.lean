import internal.passes.clight2cminor.lean.SimulationStep
import internal.passes.clight2cminor.lean.Target

namespace ClightToCminor

open Core Imp

private theorem matchingArguments (words : List Word) :
    ListRel (ValueRel []) (words.map Value.Vint) (words.map Value.Vint) := by
  induction words with
  | nil => exact .nil
  | cons w _ ih => exact .cons (.int w) ih

private theorem emptyMemory : MemoryRel [] Mem.empty Mem.empty :=
  ⟨Mem.empty_wellFormed, Mem.empty_wellFormed, by simp, by simp, by simp, by simp, by simp⟩

theorem initial_match (p : Clight.Program) (args : List Word) {s}
    (initial : Clight.initial p args = some s) (fits : Clight.stackUsage s < 2 ^ 64) :
    ∃ t, Cminor.initial (compiledProgram p) args = some t ∧ Match s t := by
  unfold Clight.initial at initial
  obtain ⟨callee, fn, rest⟩ := Option.bind_eq_some_iff.mp initial
  obtain ⟨⟨frame, memory⟩, entered, eq⟩ := Option.bind_eq_some_iff.mp rest
  have eqs : Clight.State.run frame [] memory = s := Option.some.inj eq
  subst s
  have frameFits : frame.stackBytes < 2 ^ 64 := by
    simpa [Clight.stackUsage] using fits
  obtain ⟨frame', memory', qs, hentry, _, mem, data, _, hcode, hsk, htk⟩ :=
    enter_rel emptyMemory callee (matchingArguments args) entered frameFits
  refine ⟨.run frame' [] memory', ?_, .run mem ⟨data, ?_⟩ .nil⟩
  · have lookup := function_lookup p fn
    change (compiledProgram p).functions[(compiledProgram p).entry]? = some _ at lookup
    simp [Cminor.initial, lookup, hentry]
  · rw [hcode, hsk, htk]
    exact .normal _ _

/-- Related states agree on the live stack usage and inherit the source invocation's budget. -/
def relate (budget : Nat) (p : Clight.Program) (_ : Cminor.Program) (_ : Nat)
    (s : Clight.State) (t : Cminor.State) : Prop :=
  Match s t ∧ Bounded (Clight.Step p) Clight.stackUsage budget s

theorem bounded_step {p : Clight.Program} {budget s s'} (step : Clight.Step p s [] s')
    (bound : Bounded (Clight.Step p) Clight.stackUsage budget s) :
    Bounded (Clight.Step p) Clight.stackUsage budget s' := by
  intro trace u runs
  exact bound trace u (Runs.next step runs)

theorem match_result {s t word} (h : Match s t) (result : Clight.Result s word) :
    Cminor.Result t word := by
  cases h with
  | run => cases result
  | done =>
    cases result
    exact .returned

theorem step_path (p : Clight.Program) {budget : Nat} (limit : budget < 2 ^ 64)
    {s s' : Clight.State} {t : Cminor.State}
    (related : relate budget p (compiledProgram p) 0 s t)
    (step : Clight.Step p s [] s') :
    ∃ t', Path (compiledProgram p) budget t t' ∧
      relate budget p (compiledProgram p) 0 s' t' := by
  have next := bounded_step step related.2
  obtain ⟨t', path, aligned⟩ := step_match p limit related.1 step
    (related.2 [] s (.refl s)) (next [] s' (.refl s'))
  exact ⟨t', path, aligned, next⟩

theorem simulation (p : Clight.Program) {budget : Nat} (limit : budget < 2 ^ 64) :
    Contracts.Simulation (Clight.Step p) Clight.Result
      (Cminor.Step (compiledProgram p)) Cminor.Result
      (relate budget p (compiledProgram p)) := by
  constructor
  · intro i s s' t trace rel step
    have silent : trace = [] := by cases step <;> rfl
    subst trace
    obtain ⟨t', path, aligned⟩ := step_path p limit rel step
    exact .inl ⟨0, t', path.positive, aligned⟩
  · intro i s t value rel result
    exact ⟨t, .refl t, match_result rel.1 result⟩

/-- The generated lowering preserves safe executions and their live stack budget. -/
theorem correct {budget : Nat} (limit : budget < 2 ^ 64) :
    Contracts.ClightToCminor budget lower (relate budget) := by
  intro p args s starts safe bounded
  have within : Clight.stackUsage s ≤ budget := bounded [] s (.refl s)
  obtain ⟨t, startsTarget, aligned⟩ := initial_match p args starts (Nat.lt_of_le_of_lt within limit)
  have everyTarget := safe_guarded_target (source := Clight.Step p) (target := Cminor.Step (compiledProgram p))
    (sourceResult := Clight.Result) (targetResult := Cminor.Result)
    (relate := Match) (good := fun t => Cminor.stackUsage t ≤ budget)
    safe (fun first second => (target_deterministic first second).2)
    (fun result _ step => target_terminal result step)
    (fun reached matched => match_usage matched ▸ bounded [] _ reached)
    match_result
    (fun reached nextReached matched step =>
      step_match p limit matched step (bounded [] _ reached) (bounded [] _ nextReached))
    aligned
  refine ⟨compiledProgram p, t, 0, ?_, startsTarget,
    (fun trace target reached => (everyTarget trace target reached).2),
    (fun trace target reached => (everyTarget trace target reached).1),
    ⟨aligned, bounded⟩, simulation p limit⟩
  exact lower_program p

end ClightToCminor
