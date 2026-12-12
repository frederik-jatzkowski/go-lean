import lean_core.Contracts.CheckedCompiler

namespace MainTheorem

open Imp

private def wasmNext (p : Wasm.Program) : Wasm.State → Option Wasm.State
  | .run f cs st =>
    match f.code with
    | .plain op :: tail =>
      match Wasm.prim op f.locals st f.stack with
      | some (.ok (stack, locals, st')) => some (.run {f with code := tail, stack, locals} cs st')
      | some (.error reason) => some (.trapped reason)
      | none => none
    | .block result body :: tail => some (.run (Wasm.inLabel f result body tail none) cs st)
    | .loop result body :: tail => some (.run (Wasm.inLabel f result body tail (some body)) cs st)
    | .ite result yes no :: tail =>
      match f.stack with
      | .i32 c :: rest =>
        some (.run (Wasm.inLabel {f with stack := rest} result (if c = 0 then no else yes) tail none) cs st)
      | _ => none
    | .br depth :: _ => (Wasm.branch f depth).map (fun target => .run target cs st)
    | .brIf depth :: tail =>
      match f.stack with
      | .i32 c :: rest =>
        if c = 0 then some (.run {f with code := tail, stack := rest} cs st)
        else (Wasm.branch {f with stack := rest} depth).map (fun target => .run target cs st)
      | _ => none
    | .call i :: tail => (Wasm.invoke p i f.stack).map (fun (callee, rest) =>
        .run callee ({f with code := tail, stack := rest} :: cs) st)
    | .ret :: _ => (Wasm.resultStack f.result f.stack).map (fun values => Wasm.finish values cs st)
    | [] =>
      match f.labels with
      | l :: outer => (Wasm.exactResult l.result f.stack).map (fun values =>
          .run (Wasm.followLabel f l outer values) cs st)
      | [] => (Wasm.exactResult f.result f.stack).map (fun values => Wasm.finish values cs st)
  | _ => none

private theorem wasmNext_step {p s t trace}
    (moved : Wasm.Step p s trace t) : wasmNext p s = some t := by
  cases moved <;> simp_all [wasmNext, Wasm.inLabel, Wasm.branch, Wasm.followLabel]

private theorem wasm_deterministic {p s t u}
    (first : Wasm.Step p s [] t) (second : Wasm.Step p s [] u) : t = u :=
  Option.some.inj ((wasmNext_step first).symm.trans (wasmNext_step second))

private theorem silent (trace : Trace) : trace = [] := by
  cases trace with
  | nil => rfl
  | cons event _ => cases event

private theorem next_silent {step : S → Trace → S → Prop}
    (moved : step s [] t) (rest : Runs step t [] u) : Runs step s [] u :=
  .next moved rest

private theorem append_silent {step : S → Trace → S → Prop}
    (path : Runs step s [] t) (rest : Runs step t [] u) : Runs step s [] u := by
  have append : ∀ {s t left}, Runs step s left t →
      Runs step t [] u → Runs step s (left ++ []) u := by
    intro s t left path
    induction path with
    | refl => exact id
    | next moved _ ih =>
      intro rest
      simpa only [List.append_assoc] using Runs.next moved (ih rest)
  exact append path rest

private theorem positive_run {step : S → Trace → S → Prop}
    (path : Positive step s [] t) : Runs step s [] t := by
  obtain ⟨first, rest, _, moved, continued, _⟩ := path
  rw [silent first] at moved
  rw [silent rest] at continued
  exact next_silent moved continued

private theorem positive_append {step : S → Trace → S → Prop}
    (path : Positive step s [] t) (rest : Runs step t [] u) : Positive step s [] u := by
  obtain ⟨first, tail, _, moved, continued, _⟩ := path
  rw [silent first] at moved
  rw [silent tail] at continued
  exact ⟨[], [], _, moved, append_silent continued rest, rfl⟩

private theorem lift_runs {source : S → Trace → S → Prop} {sourceResult : S → Core.Word → Prop}
    {target : T → Trace → T → Prop} {targetResult : T → Core.Word → Prop}
    {relate : Nat → S → T → Prop}
    (simulation : Contracts.Simulation source sourceResult target targetResult relate)
    (path : Runs source s trace s') (matched : relate i s t) :
    ∃ j t', relate j s' t' ∧ (Positive target t [] t' ∨ (t' = t ∧ j ≤ i)) := by
  induction path generalizing i t with
  | refl => exact ⟨i, t, matched, .inr ⟨rfl, Nat.le_refl i⟩⟩
  | @next s tr mid rest s' moved _ ih =>
    rw [silent tr] at moved
    rcases simulation.step matched moved with ⟨j, next, positive, aligned⟩ | ⟨_, j, smaller, aligned⟩
    · obtain ⟨k, last, lastMatch, executed | ⟨rfl, _⟩⟩ := ih aligned
      · exact ⟨k, last, lastMatch, .inl (positive_append positive (positive_run executed))⟩
      · exact ⟨k, _, lastMatch, .inl positive⟩
    · obtain ⟨k, last, lastMatch, executed | ⟨rfl, le⟩⟩ := ih aligned
      · exact ⟨k, last, lastMatch, .inl executed⟩
      · exact ⟨k, _, lastMatch, .inr ⟨rfl, Nat.le_trans le (Nat.le_of_lt smaller)⟩⟩

private theorem lift_positive {source : S → Trace → S → Prop} {sourceResult : S → Core.Word → Prop}
    {target : T → Trace → T → Prop} {targetResult : T → Core.Word → Prop}
    {relate : Nat → S → T → Prop}
    (simulation : Contracts.Simulation source sourceResult target targetResult relate)
    (path : Positive source s [] s') (matched : relate i s t) :
    (∃ j t', relate j s' t' ∧ Positive target t [] t') ∨ (∃ j, j < i ∧ relate j s' t) := by
  obtain ⟨trace, _, _, moved, continued, _⟩ := path
  rw [silent trace] at moved
  rcases simulation.step matched moved with ⟨j, next, positive, aligned⟩ | ⟨_, j, smaller, aligned⟩
  · obtain ⟨k, last, lastMatch, executed | ⟨rfl, _⟩⟩ := lift_runs simulation continued aligned
    · exact .inl ⟨k, last, lastMatch, positive_append positive (positive_run executed)⟩
    · exact .inl ⟨k, _, lastMatch, positive⟩
  · obtain ⟨k, last, lastMatch, executed | ⟨rfl, le⟩⟩ := lift_runs simulation continued aligned
    · exact .inl ⟨k, last, lastMatch, executed⟩
    · exact .inr ⟨k, Nat.lt_of_le_of_lt le smaller, lastMatch⟩

/-- Decreasing the second pass rank takes precedence over decreasing the first
pass rank, since a positive intermediate path may reset the first pass rank. -/
abbrev Rank := Nat × Nat
abbrev RankLt : Rank → Rank → Prop := Prod.Lex (· < ·) (· < ·)

structure ForwardSimulation (source : S → Trace → S → Prop) (sourceResult : S → Core.Word → Prop)
    (target : T → Trace → T → Prop) (targetResult : T → Core.Word → Prop)
    (relate : Rank → S → T → Prop) : Prop where
  step : ∀ {rank s s' t trace}, relate rank s t → source s trace s' →
    (∃ rank' t', Positive target t trace t' ∧ relate rank' s' t') ∨
    (trace = [] ∧ ∃ rank', RankLt rank' rank ∧ relate rank' s' t)
  result : ∀ {rank s t value}, relate rank s t → sourceResult s value →
    ∃ t', Runs target t [] t' ∧ targetResult t' value

def Compose (first : Nat → S → M → Prop) (second : Nat → M → T → Prop)
    (rank : Rank) (s : S) (t : T) : Prop :=
  ∃ middle, first rank.2 s middle ∧ second rank.1 middle t

theorem compose_simulations
    {source : S → Trace → S → Prop} {sourceResult : S → Core.Word → Prop}
    {middle : M → Trace → M → Prop} {middleResult : M → Core.Word → Prop}
    {target : T → Trace → T → Prop} {targetResult : T → Core.Word → Prop}
    {first : Nat → S → M → Prop} {second : Nat → M → T → Prop}
    (lowerFirst : Contracts.Simulation source sourceResult middle middleResult first)
    (lowerSecond : Contracts.Simulation middle middleResult target targetResult second) :
    ForwardSimulation source sourceResult target targetResult (Compose first second) := by
  constructor
  · rintro ⟨j, i⟩ s s' t trace ⟨m, sm, mt⟩ moved
    rw [silent trace] at moved ⊢
    -- All transitions in this model are silent.
    rcases lowerFirst.step sm moved with ⟨i', m', positive, sm'⟩ | ⟨_, i', decrease, sm'⟩
    · rcases lift_positive lowerSecond positive mt with ⟨j', t', mt', path⟩ | ⟨j', decrease, mt'⟩
      · exact .inl ⟨(j', i'), t', path, m', sm', mt'⟩
      · exact .inr ⟨rfl, (j', i'), .left _ _ decrease, m', sm', mt'⟩
    · exact .inr ⟨rfl, (j, i'), .right _ decrease, m, sm', mt⟩
  · rintro rank s t value ⟨m, sm, mt⟩ returned
    obtain ⟨m', path, valueAtMiddle⟩ := lowerFirst.result sm returned
    obtain ⟨_, t', mt', ran | ⟨rfl, _⟩⟩ := lift_runs lowerSecond path mt
    · obtain ⟨last, tail, valueAtTarget⟩ := lowerSecond.result mt' valueAtMiddle
      exact ⟨last, append_silent (positive_run ran) tail, valueAtTarget⟩
    · exact lowerSecond.result mt' valueAtMiddle

private theorem view_runs {step : S → Trace → S → Prop} (path : Runs step s trace t) :
    s = t ∨ ∃ next, step s [] next ∧ Runs step next [] t := by
  cases path with
  | refl => exact .inl rfl
  | @next _ movedTrace next restTrace _ moved rest =>
    rw [silent movedTrace] at moved
    rw [silent restTrace] at rest
    exact .inr ⟨next, moved, rest⟩

private theorem wasm_terminal {p s t value} (returned : Wasm.Result s value) :
    ¬ Wasm.Step p s [] t := by
  intro moved
  cases returned
  cases moved

/-- A finite return consists of a silent execution ending at an integer result. -/
def Returns (step : S → Trace → S → Prop) (result : S → Core.Word → Prop)
    (start : S) (word : Core.Word) : Prop :=
  ∃ final, Runs step start [] final ∧ result final word

private theorem forward_returns
    {source : S → Trace → S → Prop} {sourceResult : S → Core.Word → Prop}
    {target : T → Trace → T → Prop} {targetResult : T → Core.Word → Prop}
    {relate : Rank → S → T → Prop}
    (sim : ForwardSimulation source sourceResult target targetResult relate)
    (matched : relate rank s t) (returned : Returns source sourceResult s word) :
    Returns target targetResult t word := by
  obtain ⟨final, path, value⟩ := returned
  generalize ([] : Trace) = trace at path
  induction path generalizing rank t with
  | refl => exact sim.result matched value
  | @next s trace mid rest final moved _ ih =>
    rw [silent trace] at moved
    rcases sim.step matched moved with ⟨_, _, ran, aligned⟩ | ⟨_, _, _, aligned⟩
    · obtain ⟨last, tail, result⟩ := ih aligned value
      exact ⟨last, append_silent (positive_run ran) tail, result⟩
    · exact ih aligned value

/-- A target state may be in the middle of replaying a source step or return. -/
private def Pending (source : S → Trace → S → Prop) (sourceResult : S → Core.Word → Prop)
    (target : T → Trace → T → Prop) (targetResult : T → Core.Word → Prop)
    (relate : Rank → S → T → Prop) (start : S) (t : T) : Prop :=
  ∃ s final, Runs source start [] s ∧ Runs target t [] final ∧
    ((∃ rank, relate rank s final) ∨ ∃ word, sourceResult s word ∧ targetResult final word)

private theorem classify_reachable
    {source : S → Trace → S → Prop} {sourceResult : S → Core.Word → Prop}
    {relate : Rank → S → Wasm.State → Prop}
    (sim : ForwardSimulation source sourceResult (Wasm.Step p) Wasm.Result relate)
    (safe : Safe source sourceResult start)
    (initial : relate initialRank start initialTarget) :
    ∀ {t trace}, Runs (Wasm.Step p) initialTarget trace t →
      (∃ word, Returns source sourceResult start word ∧ Wasm.Result t word) ∨
      ∃ next, Wasm.Step p t [] next := by
  let pending := Pending source sourceResult (Wasm.Step p) Wasm.Result relate start
  have align : ∀ rank s t, Runs source start [] s → relate rank s t →
      (∃ word, Returns source sourceResult start word ∧ Wasm.Result t word) ∨
      ∃ next, Wasm.Step p t [] next ∧ pending next := by
    intro rank
    induction rank using (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction with
    | h rank ih =>
      intro s t reached matched
      rcases safe [] s reached with ⟨word, returned⟩ | ⟨trace, s', moved⟩
      · obtain ⟨final, path, targetReturn⟩ := sim.result matched returned
        rcases view_runs path with rfl | ⟨next, step, rest⟩
        · exact .inl ⟨word, ⟨s, reached, returned⟩, targetReturn⟩
        · exact .inr ⟨next, step, s, final, reached, rest, .inr ⟨word, returned, targetReturn⟩⟩
      · rw [silent trace] at moved
        have reached' := append_silent reached (next_silent moved (.refl s'))
        rcases sim.step matched moved with ⟨j, final, ran, matched'⟩ | ⟨_, j, smaller, matched'⟩
        · obtain ⟨first, tail, next, step, rest, _⟩ := ran
          rw [silent first] at step
          rw [silent tail] at rest
          exact .inr ⟨next, step, s', final, reached', rest, .inl ⟨j, matched'⟩⟩
        · exact ih j smaller s' t reached' matched'
  have classify : ∀ t, pending t →
      (∃ word, Returns source sourceResult start word ∧ Wasm.Result t word) ∨
      ∃ next, Wasm.Step p t [] next ∧ pending next := by
    intro t h
    obtain ⟨s, final, reached, path, endState⟩ := h
    rcases view_runs path with rfl | ⟨next, step, rest⟩
    · rcases endState with ⟨rank, matched⟩ | ⟨word, result, targetResult⟩
      · exact align rank s t reached matched
      · exact .inl ⟨word, ⟨s, reached, result⟩, targetResult⟩
    · exact .inr ⟨next, step, s, final, reached, rest, endState⟩
  have preserve : ∀ {t trace u}, Runs (Wasm.Step p) t trace u → pending t → pending u := by
    intro t trace u path
    induction path with
    | refl => exact id
    | @next t trace u _ _ moved _ ih =>
      intro h
      rw [silent trace] at moved
      rcases classify t h with ⟨_, _, result⟩ | ⟨next, step, ready⟩
      · exact (wasm_terminal result moved).elim
      · have eq := wasm_deterministic step moved
        exact ih (eq ▸ ready)
  intro t trace path
  have h := preserve path ⟨start, initialTarget, .refl _, .refl _, .inl ⟨initialRank, initial⟩⟩
  rcases classify t h with returned | ⟨next, moved, _⟩
  · exact .inl returned
  · exact .inr ⟨next, moved⟩

/-- Divergence is an infinite sequence of silent small steps. -/
def Diverges (step : S → Trace → S → Prop) (start : S) : Prop :=
  ∃ execution : Nat → S, execution 0 = start ∧
    ∀ n, step (execution n) [] (execution (n + 1))

inductive Behavior where
  | returns (word : Core.Word)
  | diverges
  | stuck

def Behaves (step : S → Trace → S → Prop) (result : S → Core.Word → Prop) (start : S) :
    Behavior → Prop
  | .returns word => Returns step result start word
  | .diverges => Diverges step start
  | .stuck => ∃ final, Runs step start [] final ∧
      (∀ word, ¬ result final word) ∧ (∀ trace next, ¬ step final trace next)

private theorem diverges_of_no_return {step : S → Trace → S → Prop} {result : S → Core.Word → Prop}
    (safe : Safe step result start) (noReturn : ∀ word, ¬ Returns step result start word) :
    Diverges step start := by
  let Reachable := {s // Runs step start [] s}
  have successor (x : Reachable) : ∃ y : Reachable, step x.val [] y.val := by
    rcases safe [] x.val x.property with ⟨word, returned⟩ | ⟨trace, y, moved⟩
    · exact (noReturn word ⟨x.val, x.property, returned⟩).elim
    · rw [silent trace] at moved
      exact ⟨⟨y, append_silent x.property (next_silent moved (.refl y))⟩, moved⟩
  let execution : Nat → Reachable := Nat.rec ⟨start, .refl start⟩
    (fun _ x => Classical.choose (successor x))
  exact ⟨fun n => (execution n).val, rfl, fun n => Classical.choose_spec (successor (execution n))⟩

private theorem wasm_return_excludes_divergence
    (returned : Returns (Wasm.Step p) Wasm.Result start word)
    (diverges : Diverges (Wasm.Step p) start) : False := by
  obtain ⟨final, path, result⟩ := returned
  obtain ⟨execution, starts, eachStep⟩ := diverges
  have align : ∀ {s trace}, Runs (Wasm.Step p) s trace final →
      ∀ n, execution n = s → False := by
    intro s trace steps
    clear path
    induction steps with
    | refl =>
      intro n eq
      exact wasm_terminal result (eq ▸ eachStep n)
    | @next s trace mid _ _ moved _ ih =>
      intro n eq
      rw [silent trace, ← eq] at moved
      exact ih result (n + 1) (wasm_deterministic (eachStep n) moved)
  exact align path 0 starts

private theorem backward_behaviors
    {source : S → Trace → S → Prop} {sourceResult : S → Core.Word → Prop}
    {relate : Rank → S → Wasm.State → Prop}
    (sim : ForwardSimulation source sourceResult (Wasm.Step p) Wasm.Result relate)
    (safe : Safe source sourceResult start)
    (initial : relate initialRank start initialTarget)
    (behavior : Behavior) (targetBehavior : Behaves (Wasm.Step p) Wasm.Result initialTarget behavior) :
    Behaves source sourceResult start behavior := by
  have classify {t trace} (path : Runs (Wasm.Step p) initialTarget trace t) := classify_reachable sim safe initial path
  cases behavior with
  | returns word =>
    obtain ⟨final, path, result⟩ := targetBehavior
    rcases classify path with ⟨value, returned, targetResult⟩ | ⟨next, moved⟩
    · cases result
      cases targetResult
      exact returned
    · exact (wasm_terminal result moved).elim
  | diverges =>
    apply diverges_of_no_return safe
    intro word returned
    exact wasm_return_excludes_divergence (forward_returns sim initial returned) targetBehavior
  | stuck =>
    obtain ⟨final, path, noResult, noStep⟩ := targetBehavior
    rcases classify path with ⟨word, _, result⟩ | ⟨next, moved⟩
    · exact (noResult word result).elim
    · exact (noStep [] next moved).elim

open Contracts.CheckedCompiler in
/-- Compose the two modeled Go lowerings. -/
def lower (budget : Nat) (exportName : String) (p : Clight.Program) : Option Wasm.Program :=
  (lowerClight p).bind (lowerCminor budget exportName)

open Contracts.CheckedCompiler in
/-- The selected Clight entry and its named Wasm export share a forward simulation.
The Wasm invocation can only exhibit a return or divergence admitted by the
Clight invocation. The index bound is stated on the actual Cminor output. -/
theorem end_to_end_correct {budget : Nat} {exportName : String} {p : Clight.Program}
    {args : List Core.Word} {start : Clight.State}
    (fits : budget < 2 ^ 32)
    (starts : Clight.initial p args = some start)
    (safe : Safe (Clight.Step p) Clight.Result start)
    (bounded : Bounded (Clight.Step p) Clight.stackUsage budget start)
    (representable : ∀ middle, lowerClight p = some middle → Contracts.Wasm32Representable middle) :
    ∃ (target : Wasm.Program) (f : Wasm.Function) (next : Wasm.State)
      (rank : Rank) (relate : Rank → Clight.State → Wasm.State → Prop),
      lower budget exportName p = some target ∧
      Wasm.exportedFunction target exportName = some f ∧ f.result = some .i64 ∧
      Wasm.hostInvoke target exportName (args.map Wasm.Value.i64) = some next ∧
      relate rank start next ∧
      ForwardSimulation (Clight.Step p) Clight.Result (Wasm.Step target) Wasm.Result relate ∧
      ∀ behavior, Behaves (Wasm.Step target) Wasm.Result next behavior →
        Behaves (Clight.Step p) Clight.Result start behavior := by
  have fits64 : budget < 2 ^ 64 := Nat.lt_trans fits (by decide)
  obtain ⟨middle, entry, i, compiledFirst, enters, safeMiddle, boundMiddle, firstMatch, firstSim⟩ :=
    clight_correct fits64 p args start starts safe bounded
  obtain ⟨target, f, next, j, compiledSecond, exported, result, invokes, secondMatch, secondSim⟩ :=
    (wasm_correct budget exportName fits).2 middle args entry enters
      (representable middle compiledFirst) safeMiddle boundMiddle
  have compiled : lower budget exportName p = some target := by
    unfold lower
    rw [compiledFirst]
    exact compiledSecond
  have aligned : Compose (clightRelation budget p middle) (wasmRelation budget middle target)
      (j, i) start next := ⟨entry, firstMatch, secondMatch⟩
  have sim := compose_simulations firstSim secondSim
  exact ⟨target, f, next, (j, i), _, compiled, exported, result, invokes, aligned, sim,
    backward_behaviors sim safe aligned⟩

end MainTheorem

#print axioms MainTheorem.end_to_end_correct
