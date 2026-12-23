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
    | grind
    | fail "go-lean could not prove that the recursive call decreases its termination measure"
`
