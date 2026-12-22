/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.UniverseChain

/-! Semantics of the truth-jump universe-graph atom. -/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.style.longLine false
set_option linter.longDeclaration false

private theorem trEvalVar_db2_0 {d : ℕ} (a y x : ZFSet.{u})
    (env : Fin d → ZFSet.{u})
    (hv : WellScopedVar (d + 2) (.b (Index.ofNat 0)) = true) :
    EvalVar (.b (Index.ofNat 0)) hv a (pushEnv y (pushEnv x env)) = y :=
  evalVar_zero_any_arith a y (pushEnv x env) hv

private theorem trEvalVar_db2_1 {d : ℕ} (a y x : ZFSet.{u})
    (env : Fin d → ZFSet.{u})
    (hv : WellScopedVar (d + 2) (.b (Index.ofNat 1)) = true) :
    EvalVar (.b (Index.ofNat 1)) hv a (pushEnv y (pushEnv x env)) = x := by
  change EvalVar (.b (.s .z)) hv a (pushEnv y (pushEnv x env)) = x
  exact evalVar_one_any_arith (d := d) a y x env
    (bound_of_lt (d := d + 2) (k := 1) (by omega))

theorem mkeval_graphClosed_iff (m : ℕ) {γ : MKFormula}
    (hγ : MKFormula.WellScoped 1 0 γ = true)
    (P : ZFSet.{u}) {h : MKFormula.WellScoped 0 0 (graphClosedMK γ) = true} :
    MKEval m (graphClosedMK γ) h P Fin.elim0 Fin.elim0 ↔
      ∃ k u : ZFSet.{u}, P = ZFSet.pair k u ∧
        MKEval m γ hγ u (fun _ : Fin 1 => k) Fin.elim0 := by
  cases m with
  | zero =>
      exact mkevalWith_graphClosed_iff (fun _ _ => False) hγ P
  | succ m =>
      rw [mkeval_succ_iff]
      exact mkevalWith_graphClosed_iff
        (fun a v => ∃ ψ : MKFormula, ∃ hvalid : mkValidAtLevel m ψ = true,
          a = mkAstZF.{u} ψ ∧ MKEval m ψ (mkValidAtLevel_wellScoped hvalid)
            v Fin.elim0 Fin.elim0) hγ P

theorem mkeval_succ_graphTrAt_iff (m : ℕ) {γ : MKFormula}
    (hγ : MKFormula.WellScoped 1 0 γ = true)
    (hno : m = 0 → γ.noTr = true) {U : ℕ → ZFSet.{u}}
    (hgraph : ∀ (k : ℕ) (z : ZFSet.{u}),
      MKEval m γ hγ z (fun _ : Fin 1 => vnNat.{u} k) Fin.elim0 ↔ z = U k)
    {ds : ℕ} {kVar uVar : Var}
    (hk : WellScopedVar ds kVar = true)
    (hu : WellScopedVar ds uVar = true)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (hkNat : ∃ k0 : ℕ, EvalVar kVar hk A senv = vnNat.{u} k0)
    {h : MKFormula.WellScoped ds 0 (graphTrAt γ kVar uVar) = true} :
    MKEval (m + 1) (graphTrAt γ kVar uVar) h A senv Fin.elim0 ↔
      ∃ k0 : ℕ, EvalVar kVar hk A senv = vnNat.{u} k0 ∧
        EvalVar uVar hu A senv = U k0 := by
  let trM : ZFSet.{u} → ZFSet.{u} → Prop := fun a v =>
    ∃ ψ : MKFormula, ∃ hvalid : mkValidAtLevel m ψ = true,
      a = mkAstZF.{u} ψ ∧ MKEval m ψ (mkValidAtLevel_wellScoped hvalid)
        v Fin.elim0 Fin.elim0
  have hvalid : mkValidAtLevel m (graphClosedMK γ) = true := by
    cases m with
    | zero =>
        rw [mkValidAtLevel_zero_iff]
        exact ⟨graphClosedMK_wellScoped hγ, graphClosedMK_noTr (hno rfl)⟩
    | succ m =>
        rw [mkValidAtLevel_succ_iff]
        exact graphClosedMK_wellScoped hγ
  rw [mkeval_succ_iff]
  unfold graphTrAt at h ⊢
  dsimp only [MKEvalWith] at h ⊢
  constructor
  · rintro ⟨c, p, hbody⟩
    have hb0 : WellScopedVar (ds + 2) (dbVar 0) = true :=
      bound_of_lt (d := ds + 2) (k := 0) (by omega)
    have hb1 : WellScopedVar (ds + 2) (dbVar 1) = true :=
      bound_of_lt (d := ds + 2) (k := 1) (by omega)
    let body := andMK
      (substXMK (dbVar 1)
        (Formula.toMK (mkAstConstFormula (graphClosedMK γ))))
      (andMK
        (Formula.toMK (isPairAt (dbVar 0) (liftVarPow 2 kVar) (liftVarPow 2 uVar)))
        (.tr (dbVar 1) (dbVar 0)))
    have hbodyW : MKFormula.WellScoped (ds + 2) 0 body = true := by
      simpa only [body, graphTrAt, MKFormula.WellScoped] using
        graphTrAt_wellScoped hγ hk hu
    have hbody' : MKEvalWith trM body hbodyW A
        (pushEnv p (pushEnv c senv)) Fin.elim0 :=
      (mkevalWith_proof_irrel trM body _ hbodyW A _ _).mp hbody
    rw [mkeval_andMK_iff trM A (pushEnv p (pushEnv c senv)) Fin.elim0] at hbody'
    rcases hbody' with ⟨hcode, hpair, htr⟩
    have hcode' := (mkevalWith_substConstCode_iff trM
      (ds := ds + 2) (ψ := graphClosedMK γ) (target := dbVar 1)
      hb1 A (pushEnv p (pushEnv c senv))).mp hcode
    have hcodeE : c = mkAstZF.{u} (graphClosedMK γ) := by
      change EvalVar (.b (Index.ofNat 1))
        (bound_of_lt (d := ds + 2) (k := 1) (by omega))
        A (pushEnv p (pushEnv c senv)) = _ at hcode'
      rw [trEvalVar_db2_1] at hcode'
      exact hcode'
    have hpair' := (mkevalWith_toMK_iff trM
      (isPairAt (dbVar 0) (liftVarPow 2 kVar) (liftVarPow 2 uVar))
      (isPairAt_wellScoped hb0 (liftVarPow_wellScoped hk 2)
        (liftVarPow_wellScoped hu 2))
      (toMK_wellScoped (isPairAt_wellScoped hb0 (liftVarPow_wellScoped hk 2)
        (liftVarPow_wellScoped hu 2))) A (pushEnv p (pushEnv c senv)) Fin.elim0).mp hpair
    have hpairE := (eval_isPairAt_any hb0 (liftVarPow_wellScoped hk 2)
      (liftVarPow_wellScoped hu 2) A (pushEnv p (pushEnv c senv))).mp hpair'
    have hpairE : p = ZFSet.pair
        (EvalVar (liftVarPow 2 kVar) (liftVarPow_wellScoped hk 2)
          A (pushEnv p (pushEnv c senv)))
        (EvalVar (liftVarPow 2 uVar) (liftVarPow_wellScoped hu 2)
          A (pushEnv p (pushEnv c senv))) := by
      change p = ZFSet.pair _ _ at hpairE
      simpa only [trEvalVar_db2_0] using hpairE
    rw [evalVar_liftVarPow2_any hk _ A c p senv,
      evalVar_liftVarPow2_any hu _ A c p senv] at hpairE
    dsimp only [MKEvalWith] at htr
    have htr' : trM c p := by
      change trM (EvalVar (.b (Index.ofNat 1))
        (bound_of_lt (d := ds + 2) (k := 1) (by omega)) A
        (pushEnv p (pushEnv c senv)))
        (EvalVar (.b (Index.ofNat 0))
        (bound_of_lt (d := ds + 2) (k := 0) (by omega)) A
        (pushEnv p (pushEnv c senv))) at htr
      rw [trEvalVar_db2_1, trEvalVar_db2_0] at htr
      exact htr
    rcases htr' with ⟨ψ, hvalidψ, hcEq, hevalψ⟩
    have hψ : ψ = graphClosedMK γ := mkAstZF_injective (hcEq.symm.trans hcodeE)
    subst ψ
    have hevalG : MKEval m (graphClosedMK γ) (graphClosedMK_wellScoped hγ)
        p Fin.elim0 Fin.elim0 :=
      (mkeval_proof_irrel m (graphClosedMK γ) _
        (graphClosedMK_wellScoped hγ) p Fin.elim0 Fin.elim0).mp hevalψ
    have hG := (mkeval_graphClosed_iff m hγ p).mp hevalG
    rcases hG with ⟨k', u', hpEq, hgEval⟩
    have hkp : k' = EvalVar kVar hk A senv :=
      (ZFSet.pair_inj.mp (hpEq.symm.trans hpairE)).1
    have hup : u' = EvalVar uVar hu A senv :=
      (ZFSet.pair_inj.mp (hpEq.symm.trans hpairE)).2
    rcases hkNat with ⟨k0, hk0⟩
    refine ⟨k0, hk0, ?_⟩
    have hk'Eq : k' = vnNat.{u} k0 := by rw [hkp, hk0]
    subst k'
    have hU := (hgraph k0 u').mp (by simpa only [hk0] using hgEval)
    rw [hup] at hU
    exact hU
  · rintro ⟨k0, hk0, hu0⟩
    let c := mkAstZF.{u} (graphClosedMK γ)
    let p := ZFSet.pair (EvalVar kVar hk A senv) (EvalVar uVar hu A senv)
    refine ⟨c, p, ?_⟩
    have hb0 : WellScopedVar (ds + 2) (dbVar 0) = true :=
      bound_of_lt (d := ds + 2) (k := 0) (by omega)
    have hb1 : WellScopedVar (ds + 2) (dbVar 1) = true :=
      bound_of_lt (d := ds + 2) (k := 1) (by omega)
    let body := andMK
      (substXMK (dbVar 1)
        (Formula.toMK (mkAstConstFormula (graphClosedMK γ))))
      (andMK
        (Formula.toMK (isPairAt (dbVar 0) (liftVarPow 2 kVar) (liftVarPow 2 uVar)))
        (.tr (dbVar 1) (dbVar 0)))
    have hbodyW : MKFormula.WellScoped (ds + 2) 0 body = true := by
      simpa only [body, graphTrAt, MKFormula.WellScoped] using
        graphTrAt_wellScoped hγ hk hu
    apply (mkevalWith_proof_irrel trM body _ hbodyW A _ _).mpr
    rw [mkeval_andMK_iff trM A (pushEnv p (pushEnv c senv)) Fin.elim0]
    refine ⟨?_, ?_, ?_⟩
    · apply (mkevalWith_substConstCode_iff trM (ds := ds + 2)
        (ψ := graphClosedMK γ) (target := dbVar 1) hb1 A _).mpr
      change EvalVar (.b (Index.ofNat 1))
        (bound_of_lt (d := ds + 2) (k := 1) (by omega))
        A (pushEnv p (pushEnv c senv)) = _
      rw [trEvalVar_db2_1]
    · apply (mkevalWith_toMK_iff trM
        (isPairAt (dbVar 0) (liftVarPow 2 kVar) (liftVarPow 2 uVar))
        (isPairAt_wellScoped hb0 (liftVarPow_wellScoped hk 2)
          (liftVarPow_wellScoped hu 2))
        (toMK_wellScoped (isPairAt_wellScoped hb0 (liftVarPow_wellScoped hk 2)
          (liftVarPow_wellScoped hu 2))) A (pushEnv p (pushEnv c senv)) Fin.elim0).mpr
      apply (eval_isPairAt_any hb0 (liftVarPow_wellScoped hk 2)
        (liftVarPow_wellScoped hu 2) A (pushEnv p (pushEnv c senv))).mpr
      change ZFSet.pair (EvalVar kVar hk A senv) (EvalVar uVar hu A senv) =
        ZFSet.pair (EvalVar (liftVarPow 2 kVar) (liftVarPow_wellScoped hk 2)
          A (pushEnv p (pushEnv c senv)))
          (EvalVar (liftVarPow 2 uVar) (liftVarPow_wellScoped hu 2)
            A (pushEnv p (pushEnv c senv)))
      rw [evalVar_liftVarPow2_any hk _ A c p senv,
        evalVar_liftVarPow2_any hu _ A c p senv]
    · dsimp only [MKEvalWith]
      refine ⟨graphClosedMK γ, hvalid, ?_, ?_⟩
      · rfl
      · have hp : p = ZFSet.pair (vnNat.{u} k0) (U k0) := by
          simp only [p, hk0, hu0]
        have hG : MKEval m (graphClosedMK γ) (graphClosedMK_wellScoped hγ)
            p Fin.elim0 Fin.elim0 := by
          apply (mkeval_graphClosed_iff m hγ p).mpr
          refine ⟨vnNat.{u} k0, U k0, hp, ?_⟩
          exact (hgraph k0 (U k0)).mpr rfl
        exact (mkeval_proof_irrel m (graphClosedMK γ) _
          (mkValidAtLevel_wellScoped hvalid) p Fin.elim0 Fin.elim0).mpr hG

end SeventhDay
