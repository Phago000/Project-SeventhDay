/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.UniverseSatClauseMC

/-! The negation clause of the MK satisfaction class. -/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
set_option linter.style.longLine false
set_option linter.longDeclaration false

def setClauseNBody (T_idx : Index)
    (q J a dv x env senv cenv b qb : Var) : MKFormula :=
  impMK (setSatGuardMK q J a dv x env senv cenv)
    (impMK (Formula.toMK (tagPairAt a 3 b))
      (impMK (Formula.toMK (towerTupleAtF qb J b dv x env))
        (iffMK (.mc q T_idx) (notMK (.mc qb T_idx)))))

def setClauseN (T_idx : Index) : MKFormula :=
  allMKN 10 (setClauseNBody T_idx (dbVar 9) (dbVar 8) (dbVar 7) (dbVar 6)
    (dbVar 5) (dbVar 4) (dbVar 3) (dbVar 2) (dbVar 1) (dbVar 0))

theorem setClauseN_wellScoped {ds dc : ℕ} {T_idx : Index}
    (hC : T_idx.toNat < dc) :
    MKFormula.WellScoped ds dc (setClauseN T_idx) = true := by
  unfold setClauseN
  apply allMKN_wellScoped
  unfold setClauseNBody
  have h0 : WellScopedVar (ds + 10) (dbVar 0) = true := bound_of_lt (d := ds + 10) (k := 0) (by omega)
  have h1 : WellScopedVar (ds + 10) (dbVar 1) = true := bound_of_lt (d := ds + 10) (k := 1) (by omega)
  have h2 : WellScopedVar (ds + 10) (dbVar 2) = true := bound_of_lt (d := ds + 10) (k := 2) (by omega)
  have h3 : WellScopedVar (ds + 10) (dbVar 3) = true := bound_of_lt (d := ds + 10) (k := 3) (by omega)
  have h4 : WellScopedVar (ds + 10) (dbVar 4) = true := bound_of_lt (d := ds + 10) (k := 4) (by omega)
  have h5 : WellScopedVar (ds + 10) (dbVar 5) = true := bound_of_lt (d := ds + 10) (k := 5) (by omega)
  have h6 : WellScopedVar (ds + 10) (dbVar 6) = true := bound_of_lt (d := ds + 10) (k := 6) (by omega)
  have h7 : WellScopedVar (ds + 10) (dbVar 7) = true := bound_of_lt (d := ds + 10) (k := 7) (by omega)
  have h8 : WellScopedVar (ds + 10) (dbVar 8) = true := bound_of_lt (d := ds + 10) (k := 8) (by omega)
  have h9 : WellScopedVar (ds + 10) (dbVar 9) = true := bound_of_lt (d := ds + 10) (k := 9) (by omega)
  apply impMK_wellScoped
  · exact setSatGuardMK_wellScoped h9 h8 h7 h6 h5 h4 h3 h2
  apply impMK_wellScoped
  · exact toMK_wellScoped (tagPairAt_wellScoped 3 h7 h1)
  apply impMK_wellScoped
  · exact toMK_wellScoped (towerTupleAtF_wellScoped h0 h8 h1 h6 h5 h4)
  apply iffMK_wellScoped
  · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h9, hC⟩
  · apply notMK_wellScoped
    simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h0, hC⟩

set_option maxHeartbeats 2000000 in
-- The dependent ten-quantifier negation clause needs elaboration headroom.
theorem mkeval_setClauseN_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {T_idx : Index} (hC : T_idx.toNat < dc)
    (A : ZFSet.{u}) (senv0 : Fin ds → ZFSet.{u})
    (cenv0 : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped ds dc (setClauseN T_idx) = true} :
    MKEvalWith trPred (setClauseN T_idx) h A senv0 cenv0 ↔
      ∀ (q J a dv x env senv cenv b qb : ZFSet.{u}) (dS dC : ℕ),
        SetSatGuard q J a dv x env senv cenv dS dC →
        a = ZFSet.pair (vnNat.{u} 3) b →
        qb = TowerTupleSet.{u} J b dv x env →
        (cenv0 ⟨T_idx.toNat, hC⟩ q ↔ ¬ cenv0 ⟨T_idx.toNat, hC⟩ qb) := by
  unfold setClauseN at h ⊢
  simp only [allMKN] at h ⊢
  constructor
  · intro hE q J a dv x env senv cenv b qb dS dC hg hshape hqb
    let E10 : Fin (ds + 10) → ZFSet.{u} :=
      pushEnv qb (pushEnv b (pushEnv cenv (pushEnv senv (pushEnv env
        (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0)))))))))
    have h0 : WellScopedVar (ds + 10) (dbVar 0) = true := bound_of_lt (d := ds + 10) (k := 0) (by omega)
    have h1 : WellScopedVar (ds + 10) (dbVar 1) = true := bound_of_lt (d := ds + 10) (k := 1) (by omega)
    have h2 : WellScopedVar (ds + 10) (dbVar 2) = true := bound_of_lt (d := ds + 10) (k := 2) (by omega)
    have h3 : WellScopedVar (ds + 10) (dbVar 3) = true := bound_of_lt (d := ds + 10) (k := 3) (by omega)
    have h4 : WellScopedVar (ds + 10) (dbVar 4) = true := bound_of_lt (d := ds + 10) (k := 4) (by omega)
    have h5 : WellScopedVar (ds + 10) (dbVar 5) = true := bound_of_lt (d := ds + 10) (k := 5) (by omega)
    have h6 : WellScopedVar (ds + 10) (dbVar 6) = true := bound_of_lt (d := ds + 10) (k := 6) (by omega)
    have h7 : WellScopedVar (ds + 10) (dbVar 7) = true := bound_of_lt (d := ds + 10) (k := 7) (by omega)
    have h8 : WellScopedVar (ds + 10) (dbVar 8) = true := bound_of_lt (d := ds + 10) (k := 8) (by omega)
    have h9 : WellScopedVar (ds + 10) (dbVar 9) = true := bound_of_lt (d := ds + 10) (k := 9) (by omega)
    have hqEv : EvalVar (dbVar 9) h9 A E10 = q := by simp only [E10]; tower_evalVar
    have hJEv : EvalVar (dbVar 8) h8 A E10 = J := by simp only [E10]; tower_evalVar
    have hAEv : EvalVar (dbVar 7) h7 A E10 = a := by simp only [E10]; tower_evalVar
    have hDvEv : EvalVar (dbVar 6) h6 A E10 = dv := by simp only [E10]; tower_evalVar
    have hXEv : EvalVar (dbVar 5) h5 A E10 = x := by simp only [E10]; tower_evalVar
    have hEnvEv : EvalVar (dbVar 4) h4 A E10 = env := by simp only [E10]; tower_evalVar
    have hSenvEv : EvalVar (dbVar 3) h3 A E10 = senv := by simp only [E10]; tower_evalVar
    have hCenvEv : EvalVar (dbVar 2) h2 A E10 = cenv := by simp only [E10]; tower_evalVar
    have hBEv : EvalVar (dbVar 1) h1 A E10 = b := by simp only [E10]; tower_evalVar
    have hQbEv : EvalVar (dbVar 0) h0 A E10 = qb := by simp only [E10]; tower_evalVar
    rw [mkeval_allMK_iff trPred A senv0 cenv0] at hE
    have hE := hE q
    rw [mkeval_allMK_iff trPred A (pushEnv q senv0) cenv0] at hE
    have hE := hE J
    rw [mkeval_allMK_iff trPred A (pushEnv J (pushEnv q senv0)) cenv0] at hE
    have hE := hE a
    rw [mkeval_allMK_iff trPred A (pushEnv a (pushEnv J (pushEnv q senv0))) cenv0] at hE
    have hE := hE dv
    rw [mkeval_allMK_iff trPred A (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0)))) cenv0] at hE
    have hE := hE x
    rw [mkeval_allMK_iff trPred A (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0))))) cenv0] at hE
    have hE := hE env
    rw [mkeval_allMK_iff trPred A (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0)))))) cenv0] at hE
    have hE := hE senv
    rw [mkeval_allMK_iff trPred A (pushEnv senv (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0))))))) cenv0] at hE
    have hE := hE cenv
    rw [mkeval_allMK_iff trPred A (pushEnv cenv (pushEnv senv (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0)))))))) cenv0] at hE
    have hE := hE b
    rw [mkeval_allMK_iff trPred A (pushEnv b (pushEnv cenv (pushEnv senv (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0))))))))) cenv0] at hE
    have hE := hE qb
    change MKEvalWith trPred (setClauseNBody T_idx (dbVar 9) (dbVar 8) (dbVar 7) (dbVar 6)
      (dbVar 5) (dbVar 4) (dbVar 3) (dbVar 2) (dbVar 1) (dbVar 0)) _ A E10 cenv0 at hE
    unfold setClauseNBody at hE
    rw [mkeval_impMK_iff trPred A E10 cenv0] at hE
    rw [mkeval_impMK_iff trPred A E10 cenv0] at hE
    rw [mkeval_impMK_iff trPred A E10 cenv0] at hE
    rcases hg with ⟨hgq,hgJ,hgDv,hgEnv,hgPreS,hgPreC⟩
    have hGuardM : MKEvalWith trPred
        (setSatGuardMK (dbVar 9) (dbVar 8) (dbVar 7) (dbVar 6)
          (dbVar 5) (dbVar 4) (dbVar 3) (dbVar 2))
        (setSatGuardMK_wellScoped h9 h8 h7 h6 h5 h4 h3 h2) A E10 cenv0 := by
      apply (mkeval_setSatGuardMK_iff trPred h9 h8 h7 h6 h5 h4 h3 h2 A E10 cenv0).mpr
      refine ⟨dS, dC, ?_⟩
      simpa only [hqEv,hJEv,hAEv,hDvEv,hXEv,hEnvEv,hSenvEv,hCenvEv] using
        (show SetSatGuard q J a dv x env senv cenv dS dC from ⟨hgq,hgJ,hgDv,hgEnv,hgPreS,hgPreC⟩)
    have hShapeM : MKEvalWith trPred (Formula.toMK (tagPairAt (dbVar 7) 3 (dbVar 1)))
        (toMK_wellScoped (tagPairAt_wellScoped 3 h7 h1)) A E10 cenv0 := by
      apply (mkevalWith_toMK_iff trPred (tagPairAt (dbVar 7) 3 (dbVar 1))
        (tagPairAt_wellScoped 3 h7 h1)
        (toMK_wellScoped (tagPairAt_wellScoped 3 h7 h1)) A E10 cenv0).mpr
      rw [eval_tagPairAt_any 3 h7 h1 A E10]
      simpa only [hAEv,hBEv] using hshape
    have hTupleM : MKEvalWith trPred
        (Formula.toMK (towerTupleAtF (dbVar 0) (dbVar 8) (dbVar 1)
          (dbVar 6) (dbVar 5) (dbVar 4)))
        (toMK_wellScoped (towerTupleAtF_wellScoped h0 h8 h1 h6 h5 h4)) A E10 cenv0 := by
      apply (mkevalWith_toMK_iff trPred
        (towerTupleAtF (dbVar 0) (dbVar 8) (dbVar 1) (dbVar 6) (dbVar 5) (dbVar 4))
        (towerTupleAtF_wellScoped h0 h8 h1 h6 h5 h4)
        (toMK_wellScoped (towerTupleAtF_wellScoped h0 h8 h1 h6 h5 h4)) A E10 cenv0).mpr
      rw [eval_towerTupleAtF_iff h0 h8 h1 h6 h5 h4]
      simpa only [hQbEv,hJEv,hBEv,hDvEv,hXEv,hEnvEv] using hqb
    have hCon := hE hGuardM hShapeM hTupleM
    have hmcQ : MKFormula.WellScoped (ds + 10) dc (.mc (dbVar 9) T_idx) = true := by
      simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h9, hC⟩
    have hmcQb : MKFormula.WellScoped (ds + 10) dc (.mc (dbVar 0) T_idx) = true := by
      simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h0, hC⟩
    have hnotW : MKFormula.WellScoped (ds + 10) dc (notMK (.mc (dbVar 0) T_idx)) = true :=
      notMK_wellScoped hmcQb
    rw [mkevalWith_proof_irrel trPred
      (iffMK (.mc (dbVar 9) T_idx) (notMK (.mc (dbVar 0) T_idx))) _
      (iffMK_wellScoped hmcQ hnotW) A E10 cenv0] at hCon
    rw [mkeval_iffMK_iff (φ := .mc (dbVar 9) T_idx) (ψ := notMK (.mc (dbVar 0) T_idx))
      trPred hmcQ hnotW A E10 cenv0] at hCon
    rw [mkeval_mc_iff trPred hC A E10 cenv0, mkeval_notMK_iff trPred A E10 cenv0,
      mkeval_mc_iff trPred hC A E10 cenv0, hqEv, hQbEv] at hCon
    exact hCon
  · intro hR
    rw [mkeval_allMK_iff trPred A senv0 cenv0]; intro q
    rw [mkeval_allMK_iff trPred A (pushEnv q senv0) cenv0]; intro J
    rw [mkeval_allMK_iff trPred A (pushEnv J (pushEnv q senv0)) cenv0]; intro a
    rw [mkeval_allMK_iff trPred A (pushEnv a (pushEnv J (pushEnv q senv0))) cenv0]; intro dv
    rw [mkeval_allMK_iff trPred A (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0)))) cenv0]; intro x
    rw [mkeval_allMK_iff trPred A (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0))))) cenv0]; intro env
    rw [mkeval_allMK_iff trPred A (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0)))))) cenv0]; intro senv
    rw [mkeval_allMK_iff trPred A (pushEnv senv (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0))))))) cenv0]; intro cenv
    rw [mkeval_allMK_iff trPred A (pushEnv cenv (pushEnv senv (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0)))))))) cenv0]; intro b
    rw [mkeval_allMK_iff trPred A (pushEnv b (pushEnv cenv (pushEnv senv (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0))))))))) cenv0]; intro qb
    let E10 : Fin (ds + 10) → ZFSet.{u} :=
      pushEnv qb (pushEnv b (pushEnv cenv (pushEnv senv (pushEnv env
        (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0)))))))))
    change MKEvalWith trPred (setClauseNBody T_idx (dbVar 9) (dbVar 8) (dbVar 7) (dbVar 6)
      (dbVar 5) (dbVar 4) (dbVar 3) (dbVar 2) (dbVar 1) (dbVar 0)) _ A E10 cenv0
    have h0 : WellScopedVar (ds + 10) (dbVar 0) = true := bound_of_lt (d := ds + 10) (k := 0) (by omega)
    have h1 : WellScopedVar (ds + 10) (dbVar 1) = true := bound_of_lt (d := ds + 10) (k := 1) (by omega)
    have h2 : WellScopedVar (ds + 10) (dbVar 2) = true := bound_of_lt (d := ds + 10) (k := 2) (by omega)
    have h3 : WellScopedVar (ds + 10) (dbVar 3) = true := bound_of_lt (d := ds + 10) (k := 3) (by omega)
    have h4 : WellScopedVar (ds + 10) (dbVar 4) = true := bound_of_lt (d := ds + 10) (k := 4) (by omega)
    have h5 : WellScopedVar (ds + 10) (dbVar 5) = true := bound_of_lt (d := ds + 10) (k := 5) (by omega)
    have h6 : WellScopedVar (ds + 10) (dbVar 6) = true := bound_of_lt (d := ds + 10) (k := 6) (by omega)
    have h7 : WellScopedVar (ds + 10) (dbVar 7) = true := bound_of_lt (d := ds + 10) (k := 7) (by omega)
    have h8 : WellScopedVar (ds + 10) (dbVar 8) = true := bound_of_lt (d := ds + 10) (k := 8) (by omega)
    have h9 : WellScopedVar (ds + 10) (dbVar 9) = true := bound_of_lt (d := ds + 10) (k := 9) (by omega)
    have hqEv : EvalVar (dbVar 9) h9 A E10 = q := by simp only [E10]; tower_evalVar
    have hJEv : EvalVar (dbVar 8) h8 A E10 = J := by simp only [E10]; tower_evalVar
    have hAEv : EvalVar (dbVar 7) h7 A E10 = a := by simp only [E10]; tower_evalVar
    have hDvEv : EvalVar (dbVar 6) h6 A E10 = dv := by simp only [E10]; tower_evalVar
    have hXEv : EvalVar (dbVar 5) h5 A E10 = x := by simp only [E10]; tower_evalVar
    have hEnvEv : EvalVar (dbVar 4) h4 A E10 = env := by simp only [E10]; tower_evalVar
    have hSenvEv : EvalVar (dbVar 3) h3 A E10 = senv := by simp only [E10]; tower_evalVar
    have hCenvEv : EvalVar (dbVar 2) h2 A E10 = cenv := by simp only [E10]; tower_evalVar
    have hBEv : EvalVar (dbVar 1) h1 A E10 = b := by simp only [E10]; tower_evalVar
    have hQbEv : EvalVar (dbVar 0) h0 A E10 = qb := by simp only [E10]; tower_evalVar
    unfold setClauseNBody
    rw [mkeval_impMK_iff trPred A E10 cenv0]
    rw [mkeval_impMK_iff trPred A E10 cenv0]
    rw [mkeval_impMK_iff trPred A E10 cenv0]
    have hmcQ : MKFormula.WellScoped (ds + 10) dc (.mc (dbVar 9) T_idx) = true := by
      simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h9, hC⟩
    have hmcQb : MKFormula.WellScoped (ds + 10) dc (.mc (dbVar 0) T_idx) = true := by
      simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h0, hC⟩
    have hnotW : MKFormula.WellScoped (ds + 10) dc (notMK (.mc (dbVar 0) T_idx)) = true :=
      notMK_wellScoped hmcQb
    rw [mkeval_iffMK_iff (φ := .mc (dbVar 9) T_idx) (ψ := notMK (.mc (dbVar 0) T_idx))
      trPred hmcQ hnotW A E10 cenv0]
    rw [mkeval_mc_iff trPred hC A E10 cenv0, mkeval_notMK_iff trPred A E10 cenv0,
      mkeval_mc_iff trPred hC A E10 cenv0, hqEv, hQbEv]
    rw [mkeval_setSatGuardMK_iff trPred h9 h8 h7 h6 h5 h4 h3 h2 A E10 cenv0]
    rw [mkevalWith_toMK_iff trPred (tagPairAt (dbVar 7) 3 (dbVar 1))
      (tagPairAt_wellScoped 3 h7 h1) (toMK_wellScoped (tagPairAt_wellScoped 3 h7 h1))
      A E10 cenv0]
    rw [eval_tagPairAt_any 3 h7 h1 A E10, hAEv, hBEv]
    rw [mkevalWith_toMK_iff trPred
      (towerTupleAtF (dbVar 0) (dbVar 8) (dbVar 1) (dbVar 6) (dbVar 5) (dbVar 4))
      (towerTupleAtF_wellScoped h0 h8 h1 h6 h5 h4)
      (toMK_wellScoped (towerTupleAtF_wellScoped h0 h8 h1 h6 h5 h4)) A E10 cenv0]
    rw [eval_towerTupleAtF_iff h0 h8 h1 h6 h5 h4]
    rw [hQbEv,hJEv,hBEv,hDvEv,hXEv,hEnvEv]
    intro hg hshape hqb
    rcases hg with ⟨dS, dC, hg⟩
    rcases hg with ⟨hgq, hgJ, hgDv, hgEnv, hgPreS, hgPreC⟩
    have hg' : SetSatGuard q J a dv x env senv cenv dS dC := by
      simpa only [hqEv,hJEv,hAEv,hDvEv,hXEv,hEnvEv,hSenvEv,hCenvEv] using
        (show SetSatGuard (EvalVar (dbVar 9) h9 A E10)
            (EvalVar (dbVar 8) h8 A E10) (EvalVar (dbVar 7) h7 A E10)
            (EvalVar (dbVar 6) h6 A E10) (EvalVar (dbVar 5) h5 A E10)
            (EvalVar (dbVar 4) h4 A E10) (EvalVar (dbVar 3) h3 A E10)
            (EvalVar (dbVar 2) h2 A E10) dS dC from
          ⟨hgq,hgJ,hgDv,hgEnv,hgPreS,hgPreC⟩)
    exact hR q J a dv x env senv cenv b qb dS dC hg' hshape hqb

end SeventhDay
