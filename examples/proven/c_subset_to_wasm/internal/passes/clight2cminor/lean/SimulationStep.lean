import internal.passes.clight2cminor.lean.SimulationRel

namespace ClightToCminor

open Core Imp

/-- Every source step is matched by a positive target path within the budget. -/
theorem step_match (p : Clight.Program) {budget : Nat} (limit : budget < 2 ^ 64)
    {s s' : Clight.State} {t : Cminor.State}
    (matchState : Match s t) (step : Clight.Step p s [] s')
    (bound : Clight.stackUsage s ≤ budget) (nextBound : Clight.stackUsage s' ≤ budget) :
    ∃ t', Path (compiledProgram p) budget t t' ∧ Match s' t' := by
  have within : Cminor.stackUsage t ≤ budget := match_usage matchState ▸ bound
  cases matchState with
  | done => cases step
  | @run rs f g cs ds m n memory current callers =>
    obtain ⟨data, ctrl⟩ := current
    cases g with
    | mk σ block bytes code kont =>
    let target (k : List Cminor.Kont) : Cminor.Activation := ⟨σ, block, bytes, .skip, k⟩
    cases step with
    | @assign _ e _ dst ρ _ f he hs =>
      dsimp only [FrameData] at data
      dsimp only at ctrl
      have ⟨eq, eqk⟩ := ctrl.view.resolve_right (by rintro ⟨_, _, h, _, _⟩; cases h)
      subst code
      subst kont
      simp only [compiledStmt_assign]
      obtain ⟨w, hw, val⟩ := eval_rel memory data.env (FrameValues.addressRel (g := target []) data) e he
      obtain ⟨σ', hσ, env⟩ := set_rel data.env val hs
      refine ⟨_, .one within (.assign (f := target (compiledKont (layout data.objects) f.kont)) hw hσ),
        .run memory ?_ callers⟩
      exact ⟨{data with env := env}, by simpa using ControlRel.normal (l := layout data.objects) .skip f.kont⟩
    | @store _ a _ e _ _ _ f ha he hs =>
      dsimp only [FrameData] at data
      dsimp only at ctrl
      have ⟨eq, eqk⟩ := ctrl.view.resolve_right (by rintro ⟨_, _, h, _, _⟩; cases h)
      subst code
      subst kont
      simp only [compiledStmt_store]
      obtain ⟨wa, hwa, hpa⟩ := eval_rel memory data.env (FrameValues.addressRel (g := target []) data) a ha
      obtain ⟨we, hwe, hpe⟩ := eval_rel memory data.env (FrameValues.addressRel (g := target []) data) e he
      obtain ⟨n', hwrite, mem⟩ := storeWord_rel memory hpa hpe hs
      refine ⟨_, .one within (.store (f := target (compiledKont (layout data.objects) f.kont)) hwa hwe hwrite),
        .run mem ?_ callers⟩
      exact ⟨data, by simpa using ControlRel.normal (l := layout data.objects) .skip f.kont⟩
    | @seq a b _ _ f =>
      dsimp only [FrameData] at data
      dsimp only at ctrl
      have ⟨eq, eqk⟩ := ctrl.view.resolve_right (by rintro ⟨_, _, h, _, _⟩; cases h)
      subst code
      subst kont
      simp only [compiledStmt_seq]
      exact ⟨_, .one within (.seq (f := target (compiledKont (layout data.objects) f.kont))),
        .run memory ⟨data, .normal _ _⟩ callers⟩
    | @next next _ _ f =>
      dsimp only [FrameData] at data
      dsimp only at ctrl
      have ⟨eq, eqk⟩ := ctrl.view.resolve_right (by rintro ⟨_, _, h, _, _⟩; cases h)
      subst code
      subst kont
      simp only [compiledStmt_skip, compiledKont]
      exact ⟨_, .one within (.next (f := target (compiledKont (layout data.objects) f.kont))),
        .run memory ⟨data, .normal _ _⟩ callers⟩
    | @ifTrue _ c yes no _ f he =>
      dsimp only [FrameData] at data
      dsimp only at ctrl
      have ⟨eq, eqk⟩ := ctrl.view.resolve_right (by rintro ⟨_, _, h, _, _⟩; cases h)
      subst code
      subst kont
      simp only [compiledStmt_if]
      exact ⟨_, .one within (.ifTrue (f := target (compiledKont (layout data.objects) f.kont))
        (evalCondition_rel (g := target []) memory data c he)),
        .run memory ⟨data, .normal _ _⟩ callers⟩
    | @ifFalse _ c yes no _ f he =>
      dsimp only [FrameData] at data
      dsimp only at ctrl
      have ⟨eq, eqk⟩ := ctrl.view.resolve_right (by rintro ⟨_, _, h, _, _⟩; cases h)
      subst code
      subst kont
      simp only [compiledStmt_if]
      exact ⟨_, .one within (.ifFalse (f := target (compiledKont (layout data.objects) f.kont))
        (evalCondition_rel (g := target []) memory data c he)),
        .run memory ⟨data, .normal _ _⟩ callers⟩
    | @whileTrue _ c body _ f he =>
      dsimp only [FrameData] at data
      dsimp only at ctrl
      rcases ctrl.view with ⟨eq, eqk⟩ | ⟨c2, b2, eqs, eq, eqk⟩
      · subst code
        subst kont
        simp only [compiledStmt_while]
        let k := compiledKont (layout data.objects) f.kont
        let test := loopTest (layout data.objects) c body
        have htest := evalCondition_rel (g := target []) memory data c he
        refine ⟨_, .more within (.block (f := target k))
          (.more within (.loop (f := target (.block :: k)))
            (.one within (.ifTrue (f := target (.loop test :: .block :: k)) htest))), ?_⟩
        exact .run memory ⟨data, .normal _ _⟩ callers
      · cases eqs
        subst code
        subst kont
        let k := Cminor.Kont.loop (loopTest (layout data.objects) c body) ::
          .block :: compiledKont (layout data.objects) f.kont
        have htest := evalCondition_rel (g := target []) memory data c he
        refine ⟨_, .one within (.ifTrue (f := target k) htest), ?_⟩
        exact .run memory ⟨data, .normal _ _⟩ callers
    | @whileFalse _ c body _ f he =>
      dsimp only [FrameData] at data
      dsimp only at ctrl
      rcases ctrl.view with ⟨eq, eqk⟩ | ⟨c2, b2, eqs, eq, eqk⟩
      · subst code
        subst kont
        simp only [compiledStmt_while]
        let k := compiledKont (layout data.objects) f.kont
        let test := loopTest (layout data.objects) c body
        have htest := evalCondition_rel (g := target []) memory data c he
        refine ⟨_, .more within (.block (f := target k))
          (.more within (.loop (f := target (.block :: k)))
            (.more within (.ifFalse (f := target (.loop test :: .block :: k)) htest)
              (.one within (.exit (f := target (.loop test :: .block :: k)) (k := k) rfl)))),
          .run memory ?_ callers⟩
        exact ⟨data, by simpa using ControlRel.normal (l := layout data.objects) .skip f.kont⟩
      · cases eqs
        subst code
        subst kont
        let k := compiledKont (layout data.objects) f.kont
        let test := loopTest (layout data.objects) c body
        have htest := evalCondition_rel (g := target []) memory data c he
        refine ⟨_, .more within (.ifFalse (f := target (.loop test :: .block :: k)) htest)
          (.one within (.exit (f := target (.loop test :: .block :: k)) (k := k) rfl)),
          .run memory ?_ callers⟩
        exact ⟨data, by simpa using ControlRel.normal (l := layout data.objects) .skip f.kont⟩
    | @«repeat» c body _ _ f =>
      dsimp only [FrameData] at data
      dsimp only at ctrl
      have ⟨eq, eqk⟩ := ctrl.view.resolve_right (by rintro ⟨_, _, h, _, _⟩; cases h)
      subst code
      subst kont
      simp only [compiledStmt_skip, compiledKont]
      refine ⟨_, .one within (.repeat (f := target
        (.block :: compiledKont (layout data.objects) f.kont))), ?_⟩
      exact .run memory ⟨data, .testing _ _ _⟩ callers
    | @«break» k _ _ f hbreak =>
      dsimp only [FrameData] at data
      dsimp only at ctrl
      have ⟨eq, eqk⟩ := ctrl.view.resolve_right (by rintro ⟨_, _, h, _, _⟩; cases h)
      subst code
      subst kont
      simp only [compiledStmt_break]
      refine ⟨_, .one within (.exit (f := target (compiledKont (layout data.objects) f.kont))
        (compiled_breakTo _ _ _ hbreak)),
        .run memory ?_ callers⟩
      exact ⟨data, by simpa using ControlRel.normal (l := layout data.objects) .skip k⟩
    | @call fn callee _ values frame m' dst _ f args lookup evals enters =>
      dsimp only [FrameData] at data
      dsimp only at ctrl
      have ⟨eq, eqk⟩ := ctrl.view.resolve_right (by rintro ⟨_, _, h, _, _⟩; cases h)
      subst code
      subst kont
      simp only [compiledStmt_call]
      obtain ⟨ws, hws, related⟩ := evalArgs_rel memory data.env (FrameValues.addressRel (g := target []) data) args evals
      have fits : frame.stackBytes < 2 ^ 64 := by
        simp only [Clight.stackUsage] at nextBound
        omega
      obtain ⟨frame', n', qs, hentry, sub, mem, frameData, _, hcode, hsk, htk⟩ :=
        enter_rel memory callee related enters fits
      have matchCallee : FrameRel qs frame frame' := by
        refine ⟨frameData, ?_⟩
        rw [hcode, hsk, htk]
        exact .normal _ _
      refine ⟨_, .one within (.call (f := target (compiledKont (layout data.objects) f.kont))
        (function_lookup p lookup) hws hentry),
        .run mem matchCallee (.cons ⟨rfl, ?_⟩ (caller_mono sub callers))⟩
      exact frame_mono sub ⟨data, by simpa using ControlRel.normal (l := layout data.objects) .skip f.kont⟩
    | @ret _ e word dst ρ _ f caller he hs =>
      dsimp only [FrameData] at data
      dsimp only at ctrl
      have ⟨eq, eqk⟩ := ctrl.view.resolve_right (by rintro ⟨_, _, h, _, _⟩; cases h)
      subst code
      subst kont
      simp only [compiledStmt_ret]
      cases callers with
      | cons h remain =>
        obtain ⟨sameDst, callerData, callerCtrl⟩ := h
        obtain ⟨σ', hσ', env⟩ := set_rel callerData.env (.int word) hs
        refine ⟨_, .one within (.ret (f := target (compiledKont (layout data.objects) f.kont))
            (evalInt_rel (g := target []) memory data e he) ?_),
          .run memory ⟨{callerData with env := env}, callerCtrl⟩ remain⟩
        dsimp only at sameDst
        rwa [← sameDst]
    | @finish _ e word f he =>
      dsimp only [FrameData] at data
      dsimp only at ctrl
      have ⟨eq, eqk⟩ := ctrl.view.resolve_right (by rintro ⟨_, _, h, _, _⟩; cases h)
      subst code
      subst kont
      simp only [compiledStmt_ret]
      cases callers
      exact ⟨_, .one within (.finish (f := target (compiledKont (layout data.objects) f.kont))
        (evalInt_rel (g := target []) memory data e he)), .done word _ _⟩

end ClightToCminor
