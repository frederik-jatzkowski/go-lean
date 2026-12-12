import internal.passes.clight2cminor.lean.Allocation

namespace ClightToCminor

open Core Imp

theorem evalArgs_rel {rs : List Region} {m n : Mem} {f : Clight.Activation} {g : Cminor.Activation}
    {l} (mem : MemoryRel rs m n) (env : EnvRel rs f.env g.env)
    (addresses : AddressRel rs l f g) (args : List Clight.Expr) {values : List Value}
    (evals : args.mapM (Clight.eval m f) = some values) :
    ∃ ws, (args.map (compiledExpr l)).mapM (Cminor.eval n g) = some ws ∧
      ListRel (ValueRel rs) values ws := by
  induction args generalizing values with
  | nil =>
    cases evals
    exact ⟨[], rfl, .nil⟩
  | cons e es ih =>
    rw [List.mapM_cons] at evals
    obtain ⟨v, hv, rest⟩ := Option.bind_eq_some_iff.mp evals
    obtain ⟨vs, hvs, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨w, hw, hwv⟩ := eval_rel mem env addresses e hv
    obtain ⟨ws, hws, hrel⟩ := ih hvs
    refine ⟨w :: ws, ?_, .cons hwv hrel⟩
    rw [List.map_cons, List.mapM_cons]
    exact Option.bind_eq_some_iff.mpr ⟨w, hw, Option.bind_eq_some_iff.mpr ⟨ws, hws, rfl⟩⟩

private theorem argumentLengths {rs : List Region} {vs ws}
    (h : ListRel (ValueRel rs) vs ws) : vs.length = ws.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem zipArgs_rel {rs : List Region} {vs ws} (h : ListRel (ValueRel rs) vs ws)
    (ids : List Id) : EnvRel rs (ids.zip vs) (ids.zip ws) := by
  induction h generalizing ids with
  | nil =>
    cases ids <;> exact .nil
  | cons val _ ih =>
    cases ids with
    | nil => exact .nil
    | cons id ids => exact .cons ⟨rfl, val⟩ (ih ids)

private theorem addLocals_rel {rs : List Region} {env other : Env} (h : EnvRel rs env other)
    (locals : List Id) :
    EnvRel rs (env ++ locals.map (·, .Vundef)) (other ++ locals.map (·, .Vundef)) := by
  induction h with
  | nil =>
    induction locals with
    | nil => exact .nil
    | cons id ids ih => exact .cons ⟨rfl, .undef⟩ ih
  | cons he _ ih => exact .cons he ih

private theorem bindLocals_rel {rs : List Region} {vs ws} (h : ListRel (ValueRel rs) vs ws)
    {params locals ρ} (bound : bindLocals params locals vs = some ρ) :
    ∃ σ, bindLocals params locals ws = some σ ∧ EnvRel rs ρ σ := by
  unfold bindLocals at bound ⊢
  rw [← argumentLengths h]
  split at bound <;> rename_i test
  · rw [ite_eq_left test]
    cases bound
    exact ⟨_, rfl, addLocals_rel (zipArgs_rel h params) locals⟩
  · simp at bound

def compiledProgram (p : Clight.Program) : Cminor.Program :=
  ⟨p.functions.map compiledFunction, p.entry⟩

theorem function_lookup (p : Clight.Program) {id : Id} {f : Clight.Function} (h : p.functions[id]? = some f) :
    (compiledProgram p).functions[id]? = some (compiledFunction f) := by
  simp [compiledProgram, h]

structure FrameValues (rs : List Region) (ρ σ : Env) (bindings : List (Id × BlockID))
    (target : BlockID) (sourceBytes targetBytes : Nat) where
  objects : List (Id × Nat)
  env : EnvRel rs ρ σ
  addresses : ObjectsRel rs target 0 objects bindings
  bytes : sourceBytes = targetBytes
  layoutBound : frameBytes objects < 2 ^ 64

abbrev FrameData (rs : List Region) (f : Clight.Activation) (g : Cminor.Activation) :=
  FrameValues rs f.env g.env f.objects g.stackBlock f.stackBytes g.stackBytes

theorem FrameValues.addressRel {rs f g} (h : FrameData rs f g) :
    AddressRel rs (layout h.objects) f g := by
  intro id block found
  obtain ⟨r, hr, hs, ht, hoff⟩ := h.addresses id block found
  have lookup := layout_get h.objects id h.layoutBound
  rw [hoff] at lookup
  refine ⟨r, hr, hs, ht, ?_⟩
  rw [Std.TreeMap.get?_eq_getElem?]
  cases hopt : (layout h.objects).«field:Offsets»[encodeId id]? <;> simp_all

def FrameValues.mono {rs qs f g} (sub : ∀ r ∈ rs, r ∈ qs) (h : FrameData rs f g) :
    FrameData qs f g :=
  ⟨h.objects, ListRel.mono (fun _ _ hp => ⟨hp.1, ValueRel.mono sub hp.2⟩) h.env,
    h.addresses.mono sub, h.bytes, h.layoutBound⟩

theorem enter_rel {rs : List Region} {m n : Mem} (memory : MemoryRel rs m n)
    (func : Clight.Function) {vs ws : List Value} (args : ListRel (ValueRel rs) vs ws)
    {f m'} (entered : Clight.enter func vs m = some (f, m')) (bound : f.stackBytes < 2 ^ 64) :
    ∃ g n' qs, Cminor.enter (compiledFunction func) ws n = some (g, n') ∧
      (∀ r ∈ rs, r ∈ qs) ∧ MemoryRel qs m' n' ∧ ∃ data : FrameData qs f g,
      f.code = func.body ∧ g.code = compiledStmt (layout data.objects) f.code ∧
      f.kont = [] ∧ g.kont = [] := by
  unfold Clight.enter at entered
  obtain ⟨ρ, hρ, assist⟩ := Option.bind_eq_some_iff.mp entered
  dsimp only at assist
  split at assist <;> rename_i dup
  · simp at assist
  · cases assist
    have size_eq := layout_size func.objects bound
    obtain ⟨σ, hσ, env⟩ := bindLocals_rel args hρ
    obtain ⟨qs, sub, mem, objs⟩ := alloc_frame memory func.objects
    let g : Cminor.Activation := ⟨σ, (n.alloc (frameBytes func.objects)).fst,
      frameBytes func.objects, compiledStmt (layout func.objects) func.body, []⟩
    refine ⟨g, _, qs, ?_, sub, mem, ?_⟩
    · simp [Cminor.enter, compiledFunction, hσ, size_eq, g]
    · refine ⟨⟨func.objects, ?_, objs, rfl, bound⟩, rfl, rfl, rfl, rfl⟩
      exact ListRel.mono (fun _ _ hp => ⟨hp.1, ValueRel.mono sub hp.2⟩) env

end ClightToCminor
