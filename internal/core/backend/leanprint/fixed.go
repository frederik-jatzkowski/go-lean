package leanprint

const audit = `private def auditGoProof (companion proof law : Lean.Name) : Lean.Elab.Command.CommandElabM Unit := do
  let env ← Lean.getEnv
  let some owner := env.getModuleIdx? companion | throwError "missing proof module {companion}"
  unless env.getModuleIdxFor? proof == some owner do
    throwError "required proof {proof} must be declared in {companion}"
  let some (.thmInfo info) := env.find? proof | throwError "required proof {proof} must be a theorem"
  let sameType ← Lean.Elab.Command.liftTermElabM (Lean.Meta.isDefEq info.type (Lean.mkConst law))
  unless sameType do
    throwError "required proof {proof} must prove the declared law {law}"
  for axiomName in ← Lean.collectAxioms proof do
    unless [` + "\x60propext, \x60Quot.sound, \x60Classical.choice" + `].contains axiomName do
      throwError "required proof {proof} depends on unapproved axiom {axiomName}"
`

const decreasing = `decreasing_by
  all_goals simp_wf
  all_goals first
    | solve_by_elim
    | (try simp_all); omega
    | simp_all [UInt8.toNat_sub, UInt16.toNat_sub, UInt32.toNat_sub, UInt64.toNat_sub,
        UInt8.lt_iff_toNat_lt, UInt16.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt,
        UInt8.le_iff_toNat_le, UInt16.le_iff_toNat_le, UInt32.le_iff_toNat_le, UInt64.le_iff_toNat_le,
        ← UInt8.toNat_inj, ← UInt16.toNat_inj, ← UInt32.toNat_inj, ← UInt64.toNat_inj] <;> omega
    | grind [→ _root_.List.sizeOf_lt_of_mem]
    | fail "go-lean could not prove that the recursive call decreases its termination measure"
`

const memberFold = `
def listIn {T : Type} {S : Type} (items : _root_.List T) (step : (item : T) → item ∈ items → S → S) (state : S) : S :=
  match items with
  | [] => state
  | item :: rest => listIn rest (fun next member => step next (_root_.List.mem_cons_of_mem _ member)) (step item _root_.List.mem_cons_self state)

/-- Dropping the membership proofs yields the ordinary fold. -/
theorem listIn_eq {T : Type} {S : Type} (items : _root_.List T) (step : T → S → S) (state : S) :
    listIn items (fun item _ state => step item state) state = list step items state := by
  induction items generalizing state with
  | nil => rfl
  | cons item rest ih => simp only [listIn, ih]; rfl
`

const memberFoldUntil = `
def listUntilIn {T : Type} {S : Type} (items : _root_.List T) (step : (item : T) → item ∈ items → S → S × _root_.Bool) (state : S) : S × _root_.Bool :=
  match items with
  | [] => (state, false)
  | item :: rest =>
    let next := step item _root_.List.mem_cons_self state
    if next.2 then next else listUntilIn rest (fun next member => step next (_root_.List.mem_cons_of_mem _ member)) next.1

/-- Dropping the membership proofs yields the ordinary fold. -/
theorem listUntilIn_eq {T : Type} {S : Type} (items : _root_.List T) (step : T → S → S × _root_.Bool) (state : S) :
    listUntilIn items (fun item _ state => step item state) state = listUntil step items state := by
  induction items generalizing state with
  | nil => rfl
  | cons item rest ih => simp only [listUntilIn, listUntil, ih]
`

const optionSize = `
theorem «option_size» {T : Type} [SizeOf T] (value : _root_.Option T) (fallback : T)
    (present : value.isSome = true) : sizeOf (value.getD fallback) < sizeOf value := by
  cases value <;> simp_all <;> omega
local grind_pattern «option_size» => value.getD fallback
`
