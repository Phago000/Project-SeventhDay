/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.MKMirrorTowerEnv

/-! Evaluation lemmas for the equality clause of the truth-tower class. -/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
set_option linter.style.longLine false

def towerClauseEBody (T_idx : Index)
    (q J a dv x env u v val1 val2 : Var) : MKFormula :=
  impMK (Formula.toMK (towerTupleAtF q J a dv x env))
    (impMK (andMK (towerGuardMK J a dv) (envPrefixAt env dv))
      (impMK (Formula.toMK (tripleTagAt a 0 u v))
        (impMK (Formula.toMK (evalTermAt u x env val1))
          (impMK (Formula.toMK (evalTermAt v x env val2))
            (andMK (impMK (.mc q T_idx) (.e val1 val2))
              (impMK (.e val1 val2) (.mc q T_idx)))))))

def towerClauseE (T_idx : Index) : MKFormula :=
  allMKN 10 (towerClauseEBody T_idx (dbVar 9) (dbVar 8) (dbVar 7)
    (dbVar 6) (dbVar 5) (dbVar 4) (dbVar 3) (dbVar 2) (dbVar 1) (dbVar 0))

theorem towerClauseE_wellScoped {ds dc : ℕ} {T_idx : Index}
    (hC : T_idx.toNat < dc) :
    MKFormula.WellScoped ds dc (towerClauseE T_idx) = true := by
  unfold towerClauseE
  apply allMKN_wellScoped
  unfold towerClauseEBody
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
  · exact toMK_wellScoped (towerTupleAtF_wellScoped h9 h8 h7 h6 h5 h4)
  apply impMK_wellScoped
  · apply andMK_wellScoped
    · exact towerGuardMK_wellScoped h8 h7 h6
    · exact envPrefixAt_wellScoped h4 h6
  apply impMK_wellScoped
  · exact toMK_wellScoped (tripleTagAt_wellScoped 0 h7 h3 h2)
  apply impMK_wellScoped
  · exact toMK_wellScoped (evalTermAt_wellScoped h3 h5 h4 h1)
  apply impMK_wellScoped
  · exact toMK_wellScoped (evalTermAt_wellScoped h2 h5 h4 h0)
  apply andMK_wellScoped
  · apply impMK_wellScoped
    · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h9, hC⟩
    · simp only [MKFormula.WellScoped, Bool.and_eq_true]
      exact ⟨h1, h0⟩
  · apply impMK_wellScoped
    · simp only [MKFormula.WellScoped, Bool.and_eq_true]
      exact ⟨h1, h0⟩
    · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h9, hC⟩

theorem mkeval_e_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {u v : Var}
    {h : MKFormula.WellScoped ds dc (.e u v) = true}
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) :
    MKEvalWith trPred (.e u v) h A senv cenv ↔
      EvalVar u (by
        have hh : WellScopedVar ds u = true ∧ WellScopedVar ds v = true := by
          simpa only [MKFormula.WellScoped, Bool.and_eq_true] using h
        exact hh.1) A senv =
      EvalVar v (by
        have hh : WellScopedVar ds u = true ∧ WellScopedVar ds v = true := by
          simpa only [MKFormula.WellScoped, Bool.and_eq_true] using h
        exact hh.2) A senv := by
  rfl

theorem mkeval_mc_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {q : Var} {idx : Index} (hC : idx.toNat < dc)
    {h : MKFormula.WellScoped ds dc (.mc q idx) = true}
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) :
    MKEvalWith trPred (.mc q idx) h A senv cenv ↔
      cenv ⟨idx.toNat, hC⟩ (EvalVar q (by
        have hh : WellScopedVar ds q = true ∧ idx.toNat < dc := by
          simpa only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq] using h
        exact hh.1) A senv) := by
  simp only [MKEvalWith]

theorem mkeval_towerClauseE_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {T_idx : Index} (hC : T_idx.toNat < dc)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped ds dc (towerClauseE T_idx) = true} :
    MKEvalWith trPred (towerClauseE T_idx) h A senv cenv ↔
      ∀ (q J a dv x env u v val1 val2 : ZFSet.{u}),
        q = TowerTupleSet.{u} J a dv x env →
        (∃ m : ℕ, J = vnNat.{u} m) ∧
          (((J = ∅ ∧ MemW0 a dv) ∨ (J ≠ ∅ ∧ MemW1 a dv)) ∧
            ∃ d : ℕ, dv = vnNat.{u} d ∧ EnvPrefixVal env d) →
        a = ZFSet.pair (vnNat.{u} 0) (ZFSet.pair u v) →
        TermCodeVal.{u} u x env val1 →
        TermCodeVal.{u} v x env val2 →
        (cenv ⟨T_idx.toNat, hC⟩ q ↔ val1 = val2) := by
  unfold towerClauseE at h ⊢
  simp only [allMKN] at h ⊢
  constructor
  · intro hE q J a dv x env u v val1 val2 hq hguard hshape ht1 ht2
    let E10 : Fin (ds + 10) → ZFSet.{u} :=
      pushEnv val2 (pushEnv val1 (pushEnv v (pushEnv u (pushEnv env
        (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv)))))))))
    have h9 : WellScopedVar (ds + 10) (dbVar 9) = true := bound_of_lt (d := ds + 10) (k := 9) (by omega)
    have h8 : WellScopedVar (ds + 10) (dbVar 8) = true := bound_of_lt (d := ds + 10) (k := 8) (by omega)
    have h7 : WellScopedVar (ds + 10) (dbVar 7) = true := bound_of_lt (d := ds + 10) (k := 7) (by omega)
    have h6 : WellScopedVar (ds + 10) (dbVar 6) = true := bound_of_lt (d := ds + 10) (k := 6) (by omega)
    have h5 : WellScopedVar (ds + 10) (dbVar 5) = true := bound_of_lt (d := ds + 10) (k := 5) (by omega)
    have h4 : WellScopedVar (ds + 10) (dbVar 4) = true := bound_of_lt (d := ds + 10) (k := 4) (by omega)
    have h3 : WellScopedVar (ds + 10) (dbVar 3) = true := bound_of_lt (d := ds + 10) (k := 3) (by omega)
    have h2 : WellScopedVar (ds + 10) (dbVar 2) = true := bound_of_lt (d := ds + 10) (k := 2) (by omega)
    have h1 : WellScopedVar (ds + 10) (dbVar 1) = true := bound_of_lt (d := ds + 10) (k := 1) (by omega)
    have h0 : WellScopedVar (ds + 10) (dbVar 0) = true := bound_of_lt (d := ds + 10) (k := 0) (by omega)
    have hqEv : EvalVar (dbVar 9) h9 A E10 = q := by simp only [E10]; tower_evalVar
    have hJEv : EvalVar (dbVar 8) h8 A E10 = J := by simp only [E10]; tower_evalVar
    have hAEv : EvalVar (dbVar 7) h7 A E10 = a := by simp only [E10]; tower_evalVar
    have hDvEv : EvalVar (dbVar 6) h6 A E10 = dv := by simp only [E10]; tower_evalVar
    have hXEv : EvalVar (dbVar 5) h5 A E10 = x := by simp only [E10]; tower_evalVar
    have hEnvEv : EvalVar (dbVar 4) h4 A E10 = env := by simp only [E10]; tower_evalVar
    have hUEv : EvalVar (dbVar 3) h3 A E10 = u := by simp only [E10]; tower_evalVar
    have hVEv : EvalVar (dbVar 2) h2 A E10 = v := by simp only [E10]; tower_evalVar
    have hVal1Ev : EvalVar (dbVar 1) h1 A E10 = val1 := by simp only [E10]; tower_evalVar
    have hVal2Ev : EvalVar (dbVar 0) h0 A E10 = val2 := by simp only [E10]; tower_evalVar
    rw [mkeval_allMK_iff trPred A senv cenv] at hE
    have hE := hE q
    rw [mkeval_allMK_iff trPred A (pushEnv q senv) cenv] at hE
    have hE := hE J
    rw [mkeval_allMK_iff trPred A (pushEnv J (pushEnv q senv)) cenv] at hE
    have hE := hE a
    rw [mkeval_allMK_iff trPred A (pushEnv a (pushEnv J (pushEnv q senv))) cenv] at hE
    have hE := hE dv
    rw [mkeval_allMK_iff trPred A (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv)))) cenv] at hE
    have hE := hE x
    rw [mkeval_allMK_iff trPred A (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv))))) cenv] at hE
    have hE := hE env
    rw [mkeval_allMK_iff trPred A (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv)))))) cenv] at hE
    have hE := hE u
    rw [mkeval_allMK_iff trPred A (pushEnv u (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv))))))) cenv] at hE
    have hE := hE v
    rw [mkeval_allMK_iff trPred A (pushEnv v (pushEnv u (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv)))))))) cenv] at hE
    have hE := hE val1
    rw [mkeval_allMK_iff trPred A (pushEnv val1 (pushEnv v (pushEnv u (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv))))))))) cenv] at hE
    have hE := hE val2
    change MKEvalWith trPred (towerClauseEBody T_idx (dbVar 9) (dbVar 8) (dbVar 7)
      (dbVar 6) (dbVar 5) (dbVar 4) (dbVar 3) (dbVar 2) (dbVar 1) (dbVar 0))
        _ A E10 cenv at hE
    unfold towerClauseEBody at hE
    rw [mkeval_impMK_iff trPred A E10 cenv] at hE
    rw [mkeval_impMK_iff trPred A E10 cenv] at hE
    rw [mkeval_impMK_iff trPred A E10 cenv] at hE
    rw [mkeval_impMK_iff trPred A E10 cenv] at hE
    rw [mkeval_impMK_iff trPred A E10 cenv] at hE
    rw [mkeval_andMK_iff trPred A E10 cenv] at hE
    rw [mkeval_andMK_iff trPred A E10 cenv] at hE
    rw [mkeval_impMK_iff trPred A E10 cenv] at hE
    rw [mkeval_impMK_iff trPred A E10 cenv] at hE
    have hTupleM : MKEvalWith trPred
        (Formula.toMK (towerTupleAtF (dbVar 9) (dbVar 8) (dbVar 7) (dbVar 6) (dbVar 5) (dbVar 4)))
        (toMK_wellScoped (towerTupleAtF_wellScoped h9 h8 h7 h6 h5 h4)) A E10 cenv := by
      apply (mkevalWith_toMK_iff trPred
        (towerTupleAtF (dbVar 9) (dbVar 8) (dbVar 7) (dbVar 6) (dbVar 5) (dbVar 4))
        (towerTupleAtF_wellScoped h9 h8 h7 h6 h5 h4)
        (toMK_wellScoped (towerTupleAtF_wellScoped h9 h8 h7 h6 h5 h4)) A E10 cenv).mpr
      rw [eval_towerTupleAtF_iff h9 h8 h7 h6 h5 h4]
      simpa only [hqEv, hJEv, hAEv, hDvEv, hXEv, hEnvEv] using hq
    have hGuardM : MKEvalWith trPred
        (andMK (towerGuardMK (dbVar 8) (dbVar 7) (dbVar 6))
          (envPrefixAt (dbVar 4) (dbVar 6)))
        (towerGuardFullMK_wellScoped h8 h7 h6 h4) A E10 cenv := by
      apply (mkeval_towerGuardFull_iff trPred h8 h7 h6 h4 A E10 cenv).mpr
      simpa only [hJEv, hAEv, hDvEv, hEnvEv] using hguard
    have hShapeM : MKEvalWith trPred (Formula.toMK (tripleTagAt (dbVar 7) 0 (dbVar 3) (dbVar 2)))
        (toMK_wellScoped (tripleTagAt_wellScoped 0 h7 h3 h2)) A E10 cenv := by
      apply (mkevalWith_toMK_iff trPred (tripleTagAt (dbVar 7) 0 (dbVar 3) (dbVar 2))
        (tripleTagAt_wellScoped 0 h7 h3 h2)
        (toMK_wellScoped (tripleTagAt_wellScoped 0 h7 h3 h2)) A E10 cenv).mpr
      rw [eval_tripleTagAt_any 0 h7 h3 h2 A E10]
      simpa only [hAEv, hUEv, hVEv] using hshape
    have hTerm1M : MKEvalWith trPred (Formula.toMK (evalTermAt (dbVar 3) (dbVar 5) (dbVar 4) (dbVar 1)))
        (toMK_wellScoped (evalTermAt_wellScoped h3 h5 h4 h1)) A E10 cenv := by
      apply (mkevalWith_toMK_iff trPred (evalTermAt (dbVar 3) (dbVar 5) (dbVar 4) (dbVar 1))
        (evalTermAt_wellScoped h3 h5 h4 h1)
        (toMK_wellScoped (evalTermAt_wellScoped h3 h5 h4 h1)) A E10 cenv).mpr
      rw [eval_evalTermAt_iff_graph h3 h5 h4 h1 A E10]
      simpa only [hUEv, hXEv, hEnvEv, hVal1Ev] using ht1
    have hTerm2M : MKEvalWith trPred (Formula.toMK (evalTermAt (dbVar 2) (dbVar 5) (dbVar 4) (dbVar 0)))
        (toMK_wellScoped (evalTermAt_wellScoped h2 h5 h4 h0)) A E10 cenv := by
      apply (mkevalWith_toMK_iff trPred (evalTermAt (dbVar 2) (dbVar 5) (dbVar 4) (dbVar 0))
        (evalTermAt_wellScoped h2 h5 h4 h0)
        (toMK_wellScoped (evalTermAt_wellScoped h2 h5 h4 h0)) A E10 cenv).mpr
      rw [eval_evalTermAt_iff_graph h2 h5 h4 h0 A E10]
      simpa only [hVEv, hXEv, hEnvEv, hVal2Ev] using ht2
    have hCon := hE hTupleM hGuardM hShapeM hTerm1M hTerm2M
    rw [mkeval_mc_iff trPred hC A E10 cenv] at hCon
    rw [mkeval_e_iff trPred A E10 cenv] at hCon
    rw [hqEv, hVal1Ev, hVal2Ev] at hCon
    exact ⟨hCon.1, hCon.2⟩
  · intro hR
    rw [mkeval_allMK_iff trPred A senv cenv]; intro q
    rw [mkeval_allMK_iff trPred A (pushEnv q senv) cenv]; intro J
    rw [mkeval_allMK_iff trPred A (pushEnv J (pushEnv q senv)) cenv]; intro a
    rw [mkeval_allMK_iff trPred A (pushEnv a (pushEnv J (pushEnv q senv))) cenv]; intro dv
    rw [mkeval_allMK_iff trPred A (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv)))) cenv]; intro x
    rw [mkeval_allMK_iff trPred A (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv))))) cenv]; intro env
    rw [mkeval_allMK_iff trPred A (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv)))))) cenv]; intro u
    rw [mkeval_allMK_iff trPred A (pushEnv u (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv))))))) cenv]; intro v
    rw [mkeval_allMK_iff trPred A (pushEnv v (pushEnv u (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv)))))))) cenv]; intro val1
    rw [mkeval_allMK_iff trPred A (pushEnv val1 (pushEnv v (pushEnv u (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv))))))))) cenv]; intro val2
    let E10 : Fin (ds + 10) → ZFSet.{u} :=
      pushEnv val2 (pushEnv val1 (pushEnv v (pushEnv u (pushEnv env
        (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv)))))))))
    change MKEvalWith trPred (towerClauseEBody T_idx (dbVar 9) (dbVar 8) (dbVar 7)
      (dbVar 6) (dbVar 5) (dbVar 4) (dbVar 3) (dbVar 2) (dbVar 1) (dbVar 0))
        _ A E10 cenv
    have h9 : WellScopedVar (ds + 10) (dbVar 9) = true := bound_of_lt (d := ds + 10) (k := 9) (by omega)
    have h8 : WellScopedVar (ds + 10) (dbVar 8) = true := bound_of_lt (d := ds + 10) (k := 8) (by omega)
    have h7 : WellScopedVar (ds + 10) (dbVar 7) = true := bound_of_lt (d := ds + 10) (k := 7) (by omega)
    have h6 : WellScopedVar (ds + 10) (dbVar 6) = true := bound_of_lt (d := ds + 10) (k := 6) (by omega)
    have h5 : WellScopedVar (ds + 10) (dbVar 5) = true := bound_of_lt (d := ds + 10) (k := 5) (by omega)
    have h4 : WellScopedVar (ds + 10) (dbVar 4) = true := bound_of_lt (d := ds + 10) (k := 4) (by omega)
    have h3 : WellScopedVar (ds + 10) (dbVar 3) = true := bound_of_lt (d := ds + 10) (k := 3) (by omega)
    have h2 : WellScopedVar (ds + 10) (dbVar 2) = true := bound_of_lt (d := ds + 10) (k := 2) (by omega)
    have h1 : WellScopedVar (ds + 10) (dbVar 1) = true := bound_of_lt (d := ds + 10) (k := 1) (by omega)
    have h0 : WellScopedVar (ds + 10) (dbVar 0) = true := bound_of_lt (d := ds + 10) (k := 0) (by omega)
    have hqEv : EvalVar (dbVar 9) h9 A E10 = q := by simp only [E10]; tower_evalVar
    have hJEv : EvalVar (dbVar 8) h8 A E10 = J := by simp only [E10]; tower_evalVar
    have hAEv : EvalVar (dbVar 7) h7 A E10 = a := by simp only [E10]; tower_evalVar
    have hDvEv : EvalVar (dbVar 6) h6 A E10 = dv := by simp only [E10]; tower_evalVar
    have hXEv : EvalVar (dbVar 5) h5 A E10 = x := by simp only [E10]; tower_evalVar
    have hEnvEv : EvalVar (dbVar 4) h4 A E10 = env := by simp only [E10]; tower_evalVar
    have hUEv : EvalVar (dbVar 3) h3 A E10 = u := by simp only [E10]; tower_evalVar
    have hVEv : EvalVar (dbVar 2) h2 A E10 = v := by simp only [E10]; tower_evalVar
    have hVal1Ev : EvalVar (dbVar 1) h1 A E10 = val1 := by simp only [E10]; tower_evalVar
    have hVal2Ev : EvalVar (dbVar 0) h0 A E10 = val2 := by simp only [E10]; tower_evalVar
    unfold towerClauseEBody
    rw [mkeval_impMK_iff trPred A E10 cenv]
    rw [mkeval_impMK_iff trPred A E10 cenv]
    rw [mkeval_impMK_iff trPred A E10 cenv]
    rw [mkeval_impMK_iff trPred A E10 cenv]
    rw [mkeval_impMK_iff trPred A E10 cenv]
    rw [mkeval_andMK_iff trPred A E10 cenv]
    rw [mkeval_andMK_iff trPred A E10 cenv]
    rw [mkeval_impMK_iff trPred A E10 cenv]
    rw [mkeval_impMK_iff trPred A E10 cenv]
    rw [mkeval_mc_iff trPred hC A E10 cenv]
    rw [mkeval_e_iff trPred A E10 cenv]
    rw [hqEv, hVal1Ev, hVal2Ev]
    rw [mkevalWith_toMK_iff trPred
      (towerTupleAtF (dbVar 9) (dbVar 8) (dbVar 7) (dbVar 6) (dbVar 5) (dbVar 4))
      (towerTupleAtF_wellScoped h9 h8 h7 h6 h5 h4)
      (toMK_wellScoped (towerTupleAtF_wellScoped h9 h8 h7 h6 h5 h4)) A E10 cenv]
    rw [eval_towerTupleAtF_iff h9 h8 h7 h6 h5 h4]
    rw [hqEv, hJEv, hAEv, hDvEv, hXEv, hEnvEv]
    rw [mkeval_towerGuardMK_iff trPred h8 h7 h6 A E10 cenv]
    rw [mkeval_envPrefixAt_iff trPred h4 h6 A E10 cenv]
    rw [hJEv, hAEv, hDvEv, hEnvEv]
    rw [mkevalWith_toMK_iff trPred (tripleTagAt (dbVar 7) 0 (dbVar 3) (dbVar 2))
      (tripleTagAt_wellScoped 0 h7 h3 h2)
      (toMK_wellScoped (tripleTagAt_wellScoped 0 h7 h3 h2)) A E10 cenv]
    rw [eval_tripleTagAt_any 0 h7 h3 h2 A E10]
    rw [hAEv, hUEv, hVEv]
    rw [mkevalWith_toMK_iff trPred (evalTermAt (dbVar 3) (dbVar 5) (dbVar 4) (dbVar 1))
      (evalTermAt_wellScoped h3 h5 h4 h1)
      (toMK_wellScoped (evalTermAt_wellScoped h3 h5 h4 h1)) A E10 cenv]
    rw [eval_evalTermAt_iff_graph h3 h5 h4 h1 A E10]
    rw [hUEv, hXEv, hEnvEv, hVal1Ev]
    rw [mkevalWith_toMK_iff trPred (evalTermAt (dbVar 2) (dbVar 5) (dbVar 4) (dbVar 0))
      (evalTermAt_wellScoped h2 h5 h4 h0)
      (toMK_wellScoped (evalTermAt_wellScoped h2 h5 h4 h0)) A E10 cenv]
    rw [eval_evalTermAt_iff_graph h2 h5 h4 h0 A E10]
    rw [hVEv, hXEv, hEnvEv, hVal2Ev]
    intro hq hg hs ht1 ht2
    rcases hg with ⟨⟨hfin, hrest⟩, henp⟩
    have hg' := And.intro hfin (And.intro hrest henp)
    exact ⟨(hR q J a dv x env u v val1 val2 hq hg' hs ht1 ht2).mp,
      (hR q J a dv x env u v val1 val2 hq hg' hs ht1 ht2).mpr⟩

end SeventhDay
