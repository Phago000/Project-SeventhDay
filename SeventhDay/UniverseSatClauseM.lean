/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.UniverseSatGuard

/-! The membership clause of the MK satisfaction class. -/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
set_option linter.style.longLine false
set_option linter.longDeclaration false

def setClauseMBody (T_idx : Index)
    (q J a dv x env senv cenv u v val1 val2 : Var) : MKFormula :=
  impMK (setSatGuardMK q J a dv x env senv cenv)
    (impMK (Formula.toMK (tripleTagAt a 1 u v))
      (impMK (Formula.toMK (isVarZFAt u J))
        (impMK (Formula.toMK (isVarZFAt v J))
          (impMK (Formula.toMK (evalTermAt u x senv val1))
            (impMK (Formula.toMK (evalTermAt v x senv val2))
              (iffMK (.mc q T_idx) (.m val1 val2)))))))

def setClauseM (T_idx : Index) : MKFormula :=
  allMKN 12 (setClauseMBody T_idx (dbVar 11) (dbVar 10) (dbVar 9)
    (dbVar 8) (dbVar 7) (dbVar 6) (dbVar 5) (dbVar 4) (dbVar 3)
    (dbVar 2) (dbVar 1) (dbVar 0))

theorem setClauseM_wellScoped {ds dc : ℕ} {T_idx : Index}
    (hC : T_idx.toNat < dc) :
    MKFormula.WellScoped ds dc (setClauseM T_idx) = true := by
  unfold setClauseM
  apply allMKN_wellScoped
  unfold setClauseMBody
  have h0 : WellScopedVar (ds + 12) (dbVar 0) = true := bound_of_lt (d := ds + 12) (k := 0) (by omega)
  have h1 : WellScopedVar (ds + 12) (dbVar 1) = true := bound_of_lt (d := ds + 12) (k := 1) (by omega)
  have h2 : WellScopedVar (ds + 12) (dbVar 2) = true := bound_of_lt (d := ds + 12) (k := 2) (by omega)
  have h3 : WellScopedVar (ds + 12) (dbVar 3) = true := bound_of_lt (d := ds + 12) (k := 3) (by omega)
  have h4 : WellScopedVar (ds + 12) (dbVar 4) = true := bound_of_lt (d := ds + 12) (k := 4) (by omega)
  have h5 : WellScopedVar (ds + 12) (dbVar 5) = true := bound_of_lt (d := ds + 12) (k := 5) (by omega)
  have h6 : WellScopedVar (ds + 12) (dbVar 6) = true := bound_of_lt (d := ds + 12) (k := 6) (by omega)
  have h7 : WellScopedVar (ds + 12) (dbVar 7) = true := bound_of_lt (d := ds + 12) (k := 7) (by omega)
  have h8 : WellScopedVar (ds + 12) (dbVar 8) = true := bound_of_lt (d := ds + 12) (k := 8) (by omega)
  have h9 : WellScopedVar (ds + 12) (dbVar 9) = true := bound_of_lt (d := ds + 12) (k := 9) (by omega)
  have h10 : WellScopedVar (ds + 12) (dbVar 10) = true := bound_of_lt (d := ds + 12) (k := 10) (by omega)
  have h11 : WellScopedVar (ds + 12) (dbVar 11) = true := bound_of_lt (d := ds + 12) (k := 11) (by omega)
  apply impMK_wellScoped
  · exact setSatGuardMK_wellScoped h11 h10 h9 h8 h7 h6 h5 h4
  apply impMK_wellScoped
  · exact toMK_wellScoped (tripleTagAt_wellScoped 1 h9 h3 h2)
  apply impMK_wellScoped
  · exact toMK_wellScoped (isVarZFAt_wellScoped h3 h10)
  apply impMK_wellScoped
  · exact toMK_wellScoped (isVarZFAt_wellScoped h2 h10)
  apply impMK_wellScoped
  · exact toMK_wellScoped (evalTermAt_wellScoped h3 h7 h5 h1)
  apply impMK_wellScoped
  · exact toMK_wellScoped (evalTermAt_wellScoped h2 h7 h5 h0)
  apply iffMK_wellScoped
  · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h11, hC⟩
  · simp only [MKFormula.WellScoped, Bool.and_eq_true]
    exact ⟨h1, h0⟩

set_option maxHeartbeats 2000000 in -- reflected membership clauses need elaboration headroom
theorem mkeval_setClauseM_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {T_idx : Index} (hC : T_idx.toNat < dc)
    (A : ZFSet.{u}) (senv0 : Fin ds → ZFSet.{u})
    (cenv0 : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped ds dc (setClauseM T_idx) = true} :
    MKEvalWith trPred (setClauseM T_idx) h A senv0 cenv0 ↔
      ∀ (q J a dv x env senv cenv u v val1 val2 : ZFSet.{u}) (dS dC : ℕ),
        SetSatGuard q J a dv x env senv cenv dS dC →
        a = ZFSet.pair (vnNat.{u} 1) (ZFSet.pair u v) →
        IsVarCodeAt dS u → IsVarCodeAt dS v →
        TermCodeVal.{u} u x senv val1 → TermCodeVal.{u} v x senv val2 →
        (cenv0 ⟨T_idx.toNat, hC⟩ q ↔ val1 ∈ val2) := by
  unfold setClauseM at h ⊢
  simp only [allMKN] at h ⊢
  constructor
  · intro hE q J a dv x env senv cenv u v val1 val2 dS dC hg hshape hvU hvV ht1 ht2
    let E12 : Fin (ds + 12) → ZFSet.{u} :=
      pushEnv val2 (pushEnv val1 (pushEnv v (pushEnv u (pushEnv cenv (pushEnv senv
        (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0)))))))))))
    have h0 : WellScopedVar (ds + 12) (dbVar 0) = true := bound_of_lt (d := ds + 12) (k := 0) (by omega)
    have h1 : WellScopedVar (ds + 12) (dbVar 1) = true := bound_of_lt (d := ds + 12) (k := 1) (by omega)
    have h2 : WellScopedVar (ds + 12) (dbVar 2) = true := bound_of_lt (d := ds + 12) (k := 2) (by omega)
    have h3 : WellScopedVar (ds + 12) (dbVar 3) = true := bound_of_lt (d := ds + 12) (k := 3) (by omega)
    have h4 : WellScopedVar (ds + 12) (dbVar 4) = true := bound_of_lt (d := ds + 12) (k := 4) (by omega)
    have h5 : WellScopedVar (ds + 12) (dbVar 5) = true := bound_of_lt (d := ds + 12) (k := 5) (by omega)
    have h6 : WellScopedVar (ds + 12) (dbVar 6) = true := bound_of_lt (d := ds + 12) (k := 6) (by omega)
    have h7 : WellScopedVar (ds + 12) (dbVar 7) = true := bound_of_lt (d := ds + 12) (k := 7) (by omega)
    have h8 : WellScopedVar (ds + 12) (dbVar 8) = true := bound_of_lt (d := ds + 12) (k := 8) (by omega)
    have h9 : WellScopedVar (ds + 12) (dbVar 9) = true := bound_of_lt (d := ds + 12) (k := 9) (by omega)
    have h10 : WellScopedVar (ds + 12) (dbVar 10) = true := bound_of_lt (d := ds + 12) (k := 10) (by omega)
    have h11 : WellScopedVar (ds + 12) (dbVar 11) = true := bound_of_lt (d := ds + 12) (k := 11) (by omega)
    have hqEv : EvalVar (dbVar 11) h11 A E12 = q := by simp only [E12]; tower_evalVar
    have hJEv : EvalVar (dbVar 10) h10 A E12 = J := by simp only [E12]; tower_evalVar
    have hAEv : EvalVar (dbVar 9) h9 A E12 = a := by simp only [E12]; tower_evalVar
    have hDvEv : EvalVar (dbVar 8) h8 A E12 = dv := by simp only [E12]; tower_evalVar
    have hXEv : EvalVar (dbVar 7) h7 A E12 = x := by simp only [E12]; tower_evalVar
    have hEnvEv : EvalVar (dbVar 6) h6 A E12 = env := by simp only [E12]; tower_evalVar
    have hSenvEv : EvalVar (dbVar 5) h5 A E12 = senv := by simp only [E12]; tower_evalVar
    have hCenvEv : EvalVar (dbVar 4) h4 A E12 = cenv := by simp only [E12]; tower_evalVar
    have hUEv : EvalVar (dbVar 3) h3 A E12 = u := by simp only [E12]; tower_evalVar
    have hVEv : EvalVar (dbVar 2) h2 A E12 = v := by simp only [E12]; tower_evalVar
    have hVal1Ev : EvalVar (dbVar 1) h1 A E12 = val1 := by simp only [E12]; tower_evalVar
    have hVal2Ev : EvalVar (dbVar 0) h0 A E12 = val2 := by simp only [E12]; tower_evalVar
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
    have hE := hE u
    rw [mkeval_allMK_iff trPred A (pushEnv u (pushEnv cenv (pushEnv senv (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0))))))))) cenv0] at hE
    have hE := hE v
    rw [mkeval_allMK_iff trPred A (pushEnv v (pushEnv u (pushEnv cenv (pushEnv senv (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0)))))))))) cenv0] at hE
    have hE := hE val1
    rw [mkeval_allMK_iff trPred A (pushEnv val1 (pushEnv v (pushEnv u (pushEnv cenv (pushEnv senv (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0))))))))))) cenv0] at hE
    have hE := hE val2
    change MKEvalWith trPred (setClauseMBody T_idx (dbVar 11) (dbVar 10) (dbVar 9)
      (dbVar 8) (dbVar 7) (dbVar 6) (dbVar 5) (dbVar 4) (dbVar 3)
      (dbVar 2) (dbVar 1) (dbVar 0)) _ A E12 cenv0 at hE
    unfold setClauseMBody at hE
    rw [mkeval_impMK_iff trPred A E12 cenv0] at hE
    rw [mkeval_impMK_iff trPred A E12 cenv0] at hE
    rw [mkeval_impMK_iff trPred A E12 cenv0] at hE
    rw [mkeval_impMK_iff trPred A E12 cenv0] at hE
    rw [mkeval_impMK_iff trPred A E12 cenv0] at hE
    rw [mkeval_impMK_iff trPred A E12 cenv0] at hE
    rcases hg with ⟨hgq,hgJ,hgDv,hgEnv,hgPreS,hgPreC⟩
    have hGuardM : MKEvalWith trPred
        (setSatGuardMK (dbVar 11) (dbVar 10) (dbVar 9) (dbVar 8)
          (dbVar 7) (dbVar 6) (dbVar 5) (dbVar 4))
        (setSatGuardMK_wellScoped h11 h10 h9 h8 h7 h6 h5 h4) A E12 cenv0 := by
      apply (mkeval_setSatGuardMK_iff trPred h11 h10 h9 h8 h7 h6 h5 h4
        A E12 cenv0).mpr
      refine ⟨dS, dC, ?_⟩
      simpa only [hqEv,hJEv,hAEv,hDvEv,hXEv,hEnvEv,hSenvEv,hCenvEv] using
        (show SetSatGuard q J a dv x env senv cenv dS dC from ⟨hgq,hgJ,hgDv,hgEnv,hgPreS,hgPreC⟩)
    have hTripleM : MKEvalWith trPred
        (Formula.toMK (tripleTagAt (dbVar 9) 1 (dbVar 3) (dbVar 2)))
        (toMK_wellScoped (tripleTagAt_wellScoped 1 h9 h3 h2)) A E12 cenv0 := by
      apply (mkevalWith_toMK_iff trPred (tripleTagAt (dbVar 9) 1 (dbVar 3) (dbVar 2))
        (tripleTagAt_wellScoped 1 h9 h3 h2)
        (toMK_wellScoped (tripleTagAt_wellScoped 1 h9 h3 h2)) A E12 cenv0).mpr
      rw [eval_tripleTagAt_any 1 h9 h3 h2 A E12]
      simpa only [hAEv,hUEv,hVEv] using hshape
    have hVarUM : MKEvalWith trPred (Formula.toMK (isVarZFAt (dbVar 3) (dbVar 10)))
        (toMK_wellScoped (isVarZFAt_wellScoped h3 h10)) A E12 cenv0 := by
      apply (mkevalWith_toMK_iff trPred (isVarZFAt (dbVar 3) (dbVar 10))
        (isVarZFAt_wellScoped h3 h10)
        (toMK_wellScoped (isVarZFAt_wellScoped h3 h10)) A E12 cenv0).mpr
      rw [eval_isVarZFAt_iff h3 h10 A E12 (by rw [hJEv, hgJ])]
      simpa only [IsVarCodeAt, hUEv] using hvU
    have hVarVM : MKEvalWith trPred (Formula.toMK (isVarZFAt (dbVar 2) (dbVar 10)))
        (toMK_wellScoped (isVarZFAt_wellScoped h2 h10)) A E12 cenv0 := by
      apply (mkevalWith_toMK_iff trPred (isVarZFAt (dbVar 2) (dbVar 10))
        (isVarZFAt_wellScoped h2 h10)
        (toMK_wellScoped (isVarZFAt_wellScoped h2 h10)) A E12 cenv0).mpr
      rw [eval_isVarZFAt_iff h2 h10 A E12 (by rw [hJEv, hgJ])]
      simpa only [IsVarCodeAt, hVEv] using hvV
    have hTerm1M : MKEvalWith trPred
        (Formula.toMK (evalTermAt (dbVar 3) (dbVar 7) (dbVar 5) (dbVar 1)))
        (toMK_wellScoped (evalTermAt_wellScoped h3 h7 h5 h1)) A E12 cenv0 := by
      apply (mkevalWith_toMK_iff trPred (evalTermAt (dbVar 3) (dbVar 7) (dbVar 5) (dbVar 1))
        (evalTermAt_wellScoped h3 h7 h5 h1)
        (toMK_wellScoped (evalTermAt_wellScoped h3 h7 h5 h1)) A E12 cenv0).mpr
      rw [eval_evalTermAt_iff_graph h3 h7 h5 h1 A E12]
      simpa only [hUEv,hXEv,hSenvEv,hVal1Ev] using ht1
    have hTerm2M : MKEvalWith trPred
        (Formula.toMK (evalTermAt (dbVar 2) (dbVar 7) (dbVar 5) (dbVar 0)))
        (toMK_wellScoped (evalTermAt_wellScoped h2 h7 h5 h0)) A E12 cenv0 := by
      apply (mkevalWith_toMK_iff trPred (evalTermAt (dbVar 2) (dbVar 7) (dbVar 5) (dbVar 0))
        (evalTermAt_wellScoped h2 h7 h5 h0)
        (toMK_wellScoped (evalTermAt_wellScoped h2 h7 h5 h0)) A E12 cenv0).mpr
      rw [eval_evalTermAt_iff_graph h2 h7 h5 h0 A E12]
      simpa only [hVEv,hXEv,hSenvEv,hVal2Ev] using ht2
    have hCon := hE hGuardM hTripleM hVarUM hVarVM hTerm1M hTerm2M
    have hmcW : MKFormula.WellScoped (ds + 12) dc (.mc (dbVar 11) T_idx) = true := by
      simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h11, hC⟩
    have heW : MKFormula.WellScoped (ds + 12) dc (.m (dbVar 1) (dbVar 0)) = true := by
      simp only [MKFormula.WellScoped, Bool.and_eq_true]
      exact ⟨h1, h0⟩
    rw [mkevalWith_proof_irrel trPred (iffMK (.mc (dbVar 11) T_idx) (.m (dbVar 1) (dbVar 0)))
      _ (iffMK_wellScoped hmcW heW) A E12 cenv0] at hCon
    rw [mkeval_iffMK_iff (φ := .mc (dbVar 11) T_idx) (ψ := .m (dbVar 1) (dbVar 0))
      trPred hmcW heW A E12 cenv0] at hCon
    rw [mkeval_mc_iff trPred hC A E12 cenv0, mkeval_m_iff trPred A E12 cenv0,
      hqEv, hVal1Ev, hVal2Ev] at hCon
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
    rw [mkeval_allMK_iff trPred A (pushEnv cenv (pushEnv senv (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0)))))))) cenv0]; intro u
    rw [mkeval_allMK_iff trPred A (pushEnv u (pushEnv cenv (pushEnv senv (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0))))))))) cenv0]; intro v
    rw [mkeval_allMK_iff trPred A (pushEnv v (pushEnv u (pushEnv cenv (pushEnv senv (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0)))))))))) cenv0]; intro val1
    rw [mkeval_allMK_iff trPred A (pushEnv val1 (pushEnv v (pushEnv u (pushEnv cenv (pushEnv senv (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0))))))))))) cenv0]; intro val2
    let E12 : Fin (ds + 12) → ZFSet.{u} :=
      pushEnv val2 (pushEnv val1 (pushEnv v (pushEnv u (pushEnv cenv (pushEnv senv
        (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0)))))))))))
    change MKEvalWith trPred (setClauseMBody T_idx (dbVar 11) (dbVar 10) (dbVar 9)
      (dbVar 8) (dbVar 7) (dbVar 6) (dbVar 5) (dbVar 4) (dbVar 3)
      (dbVar 2) (dbVar 1) (dbVar 0)) _ A E12 cenv0
    have h0 : WellScopedVar (ds + 12) (dbVar 0) = true := bound_of_lt (d := ds + 12) (k := 0) (by omega)
    have h1 : WellScopedVar (ds + 12) (dbVar 1) = true := bound_of_lt (d := ds + 12) (k := 1) (by omega)
    have h2 : WellScopedVar (ds + 12) (dbVar 2) = true := bound_of_lt (d := ds + 12) (k := 2) (by omega)
    have h3 : WellScopedVar (ds + 12) (dbVar 3) = true := bound_of_lt (d := ds + 12) (k := 3) (by omega)
    have h4 : WellScopedVar (ds + 12) (dbVar 4) = true := bound_of_lt (d := ds + 12) (k := 4) (by omega)
    have h5 : WellScopedVar (ds + 12) (dbVar 5) = true := bound_of_lt (d := ds + 12) (k := 5) (by omega)
    have h6 : WellScopedVar (ds + 12) (dbVar 6) = true := bound_of_lt (d := ds + 12) (k := 6) (by omega)
    have h7 : WellScopedVar (ds + 12) (dbVar 7) = true := bound_of_lt (d := ds + 12) (k := 7) (by omega)
    have h8 : WellScopedVar (ds + 12) (dbVar 8) = true := bound_of_lt (d := ds + 12) (k := 8) (by omega)
    have h9 : WellScopedVar (ds + 12) (dbVar 9) = true := bound_of_lt (d := ds + 12) (k := 9) (by omega)
    have h10 : WellScopedVar (ds + 12) (dbVar 10) = true := bound_of_lt (d := ds + 12) (k := 10) (by omega)
    have h11 : WellScopedVar (ds + 12) (dbVar 11) = true := bound_of_lt (d := ds + 12) (k := 11) (by omega)
    have hqEv : EvalVar (dbVar 11) h11 A E12 = q := by simp only [E12]; tower_evalVar
    have hJEv : EvalVar (dbVar 10) h10 A E12 = J := by simp only [E12]; tower_evalVar
    have hAEv : EvalVar (dbVar 9) h9 A E12 = a := by simp only [E12]; tower_evalVar
    have hDvEv : EvalVar (dbVar 8) h8 A E12 = dv := by simp only [E12]; tower_evalVar
    have hXEv : EvalVar (dbVar 7) h7 A E12 = x := by simp only [E12]; tower_evalVar
    have hEnvEv : EvalVar (dbVar 6) h6 A E12 = env := by simp only [E12]; tower_evalVar
    have hSenvEv : EvalVar (dbVar 5) h5 A E12 = senv := by simp only [E12]; tower_evalVar
    have hCenvEv : EvalVar (dbVar 4) h4 A E12 = cenv := by simp only [E12]; tower_evalVar
    have hUEv : EvalVar (dbVar 3) h3 A E12 = u := by simp only [E12]; tower_evalVar
    have hVEv : EvalVar (dbVar 2) h2 A E12 = v := by simp only [E12]; tower_evalVar
    have hVal1Ev : EvalVar (dbVar 1) h1 A E12 = val1 := by simp only [E12]; tower_evalVar
    have hVal2Ev : EvalVar (dbVar 0) h0 A E12 = val2 := by simp only [E12]; tower_evalVar
    unfold setClauseMBody
    rw [mkeval_impMK_iff trPred A E12 cenv0]
    rw [mkeval_impMK_iff trPred A E12 cenv0]
    rw [mkeval_impMK_iff trPred A E12 cenv0]
    rw [mkeval_impMK_iff trPred A E12 cenv0]
    rw [mkeval_impMK_iff trPred A E12 cenv0]
    rw [mkeval_impMK_iff trPred A E12 cenv0]
    have hmcW : MKFormula.WellScoped (ds + 12) dc (.mc (dbVar 11) T_idx) = true := by
      simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h11, hC⟩
    have heW : MKFormula.WellScoped (ds + 12) dc (.m (dbVar 1) (dbVar 0)) = true := by
      simp only [MKFormula.WellScoped, Bool.and_eq_true]
      exact ⟨h1, h0⟩
    rw [mkeval_iffMK_iff (φ := .mc (dbVar 11) T_idx) (ψ := .m (dbVar 1) (dbVar 0))
      trPred hmcW heW A E12 cenv0]
    rw [mkeval_mc_iff trPred hC A E12 cenv0, mkeval_m_iff trPred A E12 cenv0]
    rw [hqEv, hVal1Ev, hVal2Ev]
    rw [mkeval_setSatGuardMK_iff trPred h11 h10 h9 h8 h7 h6 h5 h4 A E12 cenv0]
    rw [mkevalWith_toMK_iff trPred (tripleTagAt (dbVar 9) 1 (dbVar 3) (dbVar 2))
      (tripleTagAt_wellScoped 1 h9 h3 h2)
      (toMK_wellScoped (tripleTagAt_wellScoped 1 h9 h3 h2)) A E12 cenv0]
    rw [eval_tripleTagAt_any 1 h9 h3 h2 A E12]
    rw [hAEv, hUEv, hVEv]
    rw [mkevalWith_toMK_iff trPred (isVarZFAt (dbVar 3) (dbVar 10))
      (isVarZFAt_wellScoped h3 h10)
      (toMK_wellScoped (isVarZFAt_wellScoped h3 h10)) A E12 cenv0]
    rw [mkevalWith_toMK_iff trPred (isVarZFAt (dbVar 2) (dbVar 10))
      (isVarZFAt_wellScoped h2 h10)
      (toMK_wellScoped (isVarZFAt_wellScoped h2 h10)) A E12 cenv0]
    rw [mkevalWith_toMK_iff trPred (evalTermAt (dbVar 3) (dbVar 7) (dbVar 5) (dbVar 1))
      (evalTermAt_wellScoped h3 h7 h5 h1)
      (toMK_wellScoped (evalTermAt_wellScoped h3 h7 h5 h1)) A E12 cenv0]
    rw [eval_evalTermAt_iff_graph h3 h7 h5 h1 A E12]
    rw [hUEv, hXEv, hSenvEv, hVal1Ev]
    rw [mkevalWith_toMK_iff trPred (evalTermAt (dbVar 2) (dbVar 7) (dbVar 5) (dbVar 0))
      (evalTermAt_wellScoped h2 h7 h5 h0)
      (toMK_wellScoped (evalTermAt_wellScoped h2 h7 h5 h0)) A E12 cenv0]
    rw [eval_evalTermAt_iff_graph h2 h7 h5 h0 A E12]
    rw [hVEv, hXEv, hSenvEv, hVal2Ev]
    intro hg hshape hvUM hvVM ht1 ht2
    rcases hg with ⟨dS, dC, hg⟩
    rcases hg with ⟨hgq, hgJ, hgDv, hgEnv, hgPreS, hgPreC⟩
    have hg' : SetSatGuard q J a dv x env senv cenv dS dC := by
      simpa only [hqEv, hJEv, hAEv, hDvEv, hXEv, hEnvEv, hSenvEv, hCenvEv] using
        (show SetSatGuard (EvalVar (dbVar 11) h11 A E12)
            (EvalVar (dbVar 10) h10 A E12) (EvalVar (dbVar 9) h9 A E12)
            (EvalVar (dbVar 8) h8 A E12) (EvalVar (dbVar 7) h7 A E12)
            (EvalVar (dbVar 6) h6 A E12) (EvalVar (dbVar 5) h5 A E12)
            (EvalVar (dbVar 4) h4 A E12) dS dC from
          ⟨hgq, hgJ, hgDv, hgEnv, hgPreS, hgPreC⟩)
    have hVarU : IsVarCodeAt dS u := by
      have h := (eval_isVarZFAt_iff h3 h10 A E12 hgJ).mp hvUM
      simpa only [IsVarCodeAt, hUEv] using h
    have hVarV : IsVarCodeAt dS v := by
      have h := (eval_isVarZFAt_iff h2 h10 A E12 hgJ).mp hvVM
      simpa only [IsVarCodeAt, hVEv] using h
    exact hR q J a dv x env senv cenv u v val1 val2 dS dC
      hg' hshape hVarU hVarV ht1 ht2

end SeventhDay
