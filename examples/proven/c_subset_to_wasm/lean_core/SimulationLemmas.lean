import internal.passes.clight2cminor.lean.Spec

namespace Imp

variable {S : Type}

theorem trace_empty (trace : Trace) : trace = [] := by
  cases trace with
  | nil => rfl
  | cons event _ => cases event

theorem Runs.append {step : S → Trace → S → Prop} {s m t : S} {left right : Trace}
    (first : Runs step s left m) (rest : Runs step m right t) :
    Runs step s (left ++ right) t := by
  induction first with
  | refl => exact rest
  | next moved _ ih => simpa [List.append_assoc] using Runs.next moved (ih rest)

/-- A nonempty silent path whose proper prefixes satisfy a state invariant. -/
inductive GuardedPath (step : S → Trace → S → Prop) (good : S → Prop) : S → S → Prop where
  | one : good s → step s [] t → GuardedPath step good s t
  | more : good s → step s [] m → GuardedPath step good m t → GuardedPath step good s t

/-- A positive simulation transfers safety and a path invariant to a
deterministic target whose return states are terminal. -/
theorem safe_guarded_target {T : Type}
    {source : S → Trace → S → Prop} {sourceResult : S → Core.Word → Prop}
    {target : T → Trace → T → Prop} {targetResult : T → Core.Word → Prop}
    {relate : S → T → Prop} {good : T → Prop} {s₀ : S} {t₀ : T}
    (safeSource : Safe source sourceResult s₀)
    (det : ∀ {x y z}, target x [] y → target x [] z → y = z)
    (terminal : ∀ {s value}, targetResult s value → ∀ next, ¬ target s [] next)
    (goodRelated : ∀ {s t}, Runs source s₀ [] s → relate s t → good t)
    (resultMatch : ∀ {s t value}, relate s t → sourceResult s value → targetResult t value)
    (simulate : ∀ {s s' t}, Runs source s₀ [] s → Runs source s₀ [] s' → relate s t → source s [] s' →
      ∃ t', GuardedPath target good t t' ∧ relate s' t')
    (initial : relate s₀ t₀) :
    ∀ trace t, Runs target t₀ trace t →
      good t ∧ ((∃ value, targetResult t value) ∨ ∃ trace next, target t trace next) := by
  let inFlight (t : T) := ∃ s, Runs source s₀ [] s ∧
    (relate s t ∨ ∃ u, GuardedPath target good t u ∧ relate s u)
  have advancePath : ∀ {s t u v}, Runs source s₀ [] s → relate s u →
      GuardedPath target good t u → target t [] v → inFlight v := by
    intro s t u v reachable matched path moved
    cases path with
    | one _ first =>
      have eq := det first moved
      exact eq ▸ ⟨s, reachable, Or.inl matched⟩
    | more _ first rest =>
      have eq := det first moved
      exact eq ▸ ⟨s, reachable, Or.inr ⟨u, rest, matched⟩⟩
  have advance : ∀ {t tr u}, inFlight t → target t tr u → inFlight u := by
    intro t tr u intermediate moved
    rw [trace_empty tr] at moved
    obtain ⟨s, reached, matched | ⟨_, path, matched⟩⟩ := intermediate
    · rcases safeSource [] s reached with ⟨value, result⟩ | ⟨tr, s', movedSource⟩
      · exact (terminal (resultMatch matched result) u moved).elim
      · rw [trace_empty tr] at movedSource
        have reached' : Runs source s₀ [] s' := reached.append (.next movedSource (.refl _))
        obtain ⟨_, path, matched'⟩ := simulate reached reached' matched movedSource
        exact advancePath reached' matched' path moved
    · exact advancePath reached matched path moved
  have allReached : ∀ {t tr u}, Runs target t tr u → inFlight t → inFlight u := by
    intro t tr u path
    induction path with
    | refl => exact id
    | next moved _ ih => exact fun h => ih (advance h moved)
  have pathProgress : ∀ {t u}, GuardedPath target good t u → good t ∧ (∃ tr next, target t tr next) := by
    intro t u path
    cases path with
    | one valid moved | more valid moved _ => exact ⟨valid, [], _, moved⟩
  intro trace t reached
  obtain ⟨s, sourceReached, matched | ⟨_, path, _⟩⟩ := allReached reached ⟨s₀, .refl _, Or.inl initial⟩
  · refine ⟨goodRelated sourceReached matched, ?_⟩
    rcases safeSource [] s sourceReached with ⟨value, result⟩ | ⟨tr, s', moved⟩
    · exact Or.inl ⟨value, resultMatch matched result⟩
    · rw [trace_empty tr] at moved
      have reached' : Runs source s₀ [] s' := sourceReached.append (.next moved (.refl _))
      obtain ⟨_, path, _⟩ := simulate sourceReached reached' matched moved
      exact Or.inr (pathProgress path).2
  · exact ⟨(pathProgress path).1, Or.inr (pathProgress path).2⟩

end Imp
