/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.MKMirrorTowerClauseN

/-! Evaluation lemmas for the conditional clause of the truth-tower class. -/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
set_option linter.style.longLine false
set_option linter.longDeclaration false

def towerClauseCBody (T_idx : Index)
    (q J a dv x env b c qb qc : Var) : MKFormula :=
  impMK (Formula.toMK (towerTupleAtF q J a dv x env))
    (impMK (andMK (towerGuardMK J a dv) (envPrefixAt env dv))
      (impMK (Formula.toMK (tripleTagAt a 3 b c))
        (impMK (Formula.toMK (towerTupleAtF qb J b dv x env))
          (impMK (Formula.toMK (towerTupleAtF qc J c dv x env))
            (andMK
              (impMK (.mc q T_idx) (andMK (.mc qb T_idx) (.mc qc T_idx)))
              (impMK (andMK (.mc qb T_idx) (.mc qc T_idx)) (.mc q T_idx)))))))

def towerClauseC (T_idx : Index) : MKFormula :=
  allMKN 10 (towerClauseCBody T_idx (dbVar 9) (dbVar 8) (dbVar 7)
    (dbVar 6) (dbVar 5) (dbVar 4) (dbVar 3) (dbVar 2) (dbVar 1) (dbVar 0))

theorem towerClauseC_wellScoped {ds dc : ℕ} {T_idx : Index}
    (hC : T_idx.toNat < dc) :
    MKFormula.WellScoped ds dc (towerClauseC T_idx) = true := by
  unfold towerClauseC
  apply allMKN_wellScoped
  unfold towerClauseCBody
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
  · exact toMK_wellScoped (tripleTagAt_wellScoped 3 h7 h3 h2)
  apply impMK_wellScoped
  · exact toMK_wellScoped (towerTupleAtF_wellScoped h1 h8 h3 h6 h5 h4)
  apply impMK_wellScoped
  · exact toMK_wellScoped (towerTupleAtF_wellScoped h0 h8 h2 h6 h5 h4)
  apply andMK_wellScoped
  · apply impMK_wellScoped
    · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h9, hC⟩
    · apply andMK_wellScoped
      · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h1, hC⟩
      · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h0, hC⟩
  · apply impMK_wellScoped
    · apply andMK_wellScoped
      · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h1, hC⟩
      · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h0, hC⟩
    · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h9, hC⟩

set_option maxHeartbeats 2200000 in -- dependent conditional evaluation needs elaboration headroom
theorem mkeval_towerClauseC_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {T_idx : Index} (hC : T_idx.toNat < dc)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped ds dc (towerClauseC T_idx) = true} :
    MKEvalWith trPred (towerClauseC T_idx) h A senv cenv ↔
      ∀ (q J a dv x env b c qb qc : ZFSet.{u}),
        q = TowerTupleSet.{u} J a dv x env →
        (∃ m : ℕ, J = vnNat.{u} m) ∧
          (((J = ∅ ∧ MemW0 a dv) ∨ (J ≠ ∅ ∧ MemW1 a dv)) ∧
            ∃ d : ℕ, dv = vnNat.{u} d ∧ EnvPrefixVal env d) →
        a = ZFSet.pair (vnNat.{u} 3) (ZFSet.pair b c) →
        qb = TowerTupleSet.{u} J b dv x env →
        qc = TowerTupleSet.{u} J c dv x env →
        (cenv ⟨T_idx.toNat, hC⟩ q ↔
          (cenv ⟨T_idx.toNat, hC⟩ qb ∧ cenv ⟨T_idx.toNat, hC⟩ qc)) := by
  unfold towerClauseC at h ⊢
  simp only [allMKN] at h ⊢
  constructor
  · intro hE q J a dv x env b c qb qc hq hguard hshape hqb hqc
    let E10 : Fin (ds + 10) → ZFSet.{u} :=
      pushEnv qc (pushEnv qb (pushEnv c (pushEnv b (pushEnv env (pushEnv x
        (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv)))))))))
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
    have hBEv : EvalVar (dbVar 3) h3 A E10 = b := by simp only [E10]; tower_evalVar
    have hCEv : EvalVar (dbVar 2) h2 A E10 = c := by simp only [E10]; tower_evalVar
    have hQbEv : EvalVar (dbVar 1) h1 A E10 = qb := by simp only [E10]; tower_evalVar
    have hQcEv : EvalVar (dbVar 0) h0 A E10 = qc := by simp only [E10]; tower_evalVar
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
    have hE := hE b
    rw [mkeval_allMK_iff trPred A (pushEnv b (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv))))))) cenv] at hE
    have hE := hE c
    rw [mkeval_allMK_iff trPred A (pushEnv c (pushEnv b (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv)))))))) cenv] at hE
    have hE := hE qb
    rw [mkeval_allMK_iff trPred A (pushEnv qb (pushEnv c (pushEnv b (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv))))))))) cenv] at hE
    have hE := hE qc
    change MKEvalWith trPred (towerClauseCBody T_idx (dbVar 9) (dbVar 8) (dbVar 7)
      (dbVar 6) (dbVar 5) (dbVar 4) (dbVar 3) (dbVar 2) (dbVar 1) (dbVar 0))
        _ A E10 cenv at hE
    unfold towerClauseCBody at hE
    rw [mkeval_impMK_iff trPred A E10 cenv] at hE
    rw [mkeval_impMK_iff trPred A E10 cenv] at hE
    rw [mkeval_impMK_iff trPred A E10 cenv] at hE
    rw [mkeval_impMK_iff trPred A E10 cenv] at hE
    rw [mkeval_impMK_iff trPred A E10 cenv] at hE
    rw [mkeval_andMK_iff trPred A E10 cenv] at hE
    rw [mkeval_andMK_iff trPred A E10 cenv] at hE
    rw [mkeval_impMK_iff trPred A E10 cenv] at hE
    rw [mkeval_impMK_iff trPred A E10 cenv] at hE
    rw [mkeval_andMK_iff trPred A E10 cenv] at hE
    rw [mkeval_mc_iff trPred hC A E10 cenv] at hE
    rw [mkeval_mc_iff trPred hC A E10 cenv] at hE
    rw [mkeval_mc_iff trPred hC A E10 cenv] at hE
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
    have hShapeM : MKEvalWith trPred (Formula.toMK (tripleTagAt (dbVar 7) 3 (dbVar 3) (dbVar 2)))
        (toMK_wellScoped (tripleTagAt_wellScoped 3 h7 h3 h2)) A E10 cenv := by
      apply (mkevalWith_toMK_iff trPred (tripleTagAt (dbVar 7) 3 (dbVar 3) (dbVar 2))
        (tripleTagAt_wellScoped 3 h7 h3 h2)
        (toMK_wellScoped (tripleTagAt_wellScoped 3 h7 h3 h2)) A E10 cenv).mpr
      rw [eval_tripleTagAt_any 3 h7 h3 h2 A E10]
      simpa only [hAEv, hBEv, hCEv] using hshape
    have hTuplebM : MKEvalWith trPred
        (Formula.toMK (towerTupleAtF (dbVar 1) (dbVar 8) (dbVar 3) (dbVar 6) (dbVar 5) (dbVar 4)))
        (toMK_wellScoped (towerTupleAtF_wellScoped h1 h8 h3 h6 h5 h4)) A E10 cenv := by
      apply (mkevalWith_toMK_iff trPred
        (towerTupleAtF (dbVar 1) (dbVar 8) (dbVar 3) (dbVar 6) (dbVar 5) (dbVar 4))
        (towerTupleAtF_wellScoped h1 h8 h3 h6 h5 h4)
        (toMK_wellScoped (towerTupleAtF_wellScoped h1 h8 h3 h6 h5 h4)) A E10 cenv).mpr
      rw [eval_towerTupleAtF_iff h1 h8 h3 h6 h5 h4]
      simpa only [hQbEv, hJEv, hBEv, hDvEv, hXEv, hEnvEv] using hqb
    have hTuplecM : MKEvalWith trPred
        (Formula.toMK (towerTupleAtF (dbVar 0) (dbVar 8) (dbVar 2) (dbVar 6) (dbVar 5) (dbVar 4)))
        (toMK_wellScoped (towerTupleAtF_wellScoped h0 h8 h2 h6 h5 h4)) A E10 cenv := by
      apply (mkevalWith_toMK_iff trPred
        (towerTupleAtF (dbVar 0) (dbVar 8) (dbVar 2) (dbVar 6) (dbVar 5) (dbVar 4))
        (towerTupleAtF_wellScoped h0 h8 h2 h6 h5 h4)
        (toMK_wellScoped (towerTupleAtF_wellScoped h0 h8 h2 h6 h5 h4)) A E10 cenv).mpr
      rw [eval_towerTupleAtF_iff h0 h8 h2 h6 h5 h4]
      simpa only [hQcEv, hJEv, hCEv, hDvEv, hXEv, hEnvEv] using hqc
    have hCon := hE hTupleM hGuardM hShapeM hTuplebM hTuplecM
    rw [hqEv, hQbEv, hQcEv] at hCon
    exact ⟨hCon.1, hCon.2⟩
  · intro hR
    rw [mkeval_allMK_iff trPred A senv cenv]; intro q
    rw [mkeval_allMK_iff trPred A (pushEnv q senv) cenv]; intro J
    rw [mkeval_allMK_iff trPred A (pushEnv J (pushEnv q senv)) cenv]; intro a
    rw [mkeval_allMK_iff trPred A (pushEnv a (pushEnv J (pushEnv q senv))) cenv]; intro dv
    rw [mkeval_allMK_iff trPred A (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv)))) cenv]; intro x
    rw [mkeval_allMK_iff trPred A (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv))))) cenv]; intro env
    rw [mkeval_allMK_iff trPred A (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv)))))) cenv]; intro b
    rw [mkeval_allMK_iff trPred A (pushEnv b (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv))))))) cenv]; intro c
    rw [mkeval_allMK_iff trPred A (pushEnv c (pushEnv b (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv)))))))) cenv]; intro qb
    rw [mkeval_allMK_iff trPred A (pushEnv qb (pushEnv c (pushEnv b (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv))))))))) cenv]; intro qc
    let E10 : Fin (ds + 10) → ZFSet.{u} :=
      pushEnv qc (pushEnv qb (pushEnv c (pushEnv b (pushEnv env (pushEnv x
        (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv)))))))))
    change MKEvalWith trPred (towerClauseCBody T_idx (dbVar 9) (dbVar 8) (dbVar 7)
      (dbVar 6) (dbVar 5) (dbVar 4) (dbVar 3) (dbVar 2) (dbVar 1) (dbVar 0)) _ A E10 cenv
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
    have hBEv : EvalVar (dbVar 3) h3 A E10 = b := by simp only [E10]; tower_evalVar
    have hCEv : EvalVar (dbVar 2) h2 A E10 = c := by simp only [E10]; tower_evalVar
    have hQbEv : EvalVar (dbVar 1) h1 A E10 = qb := by simp only [E10]; tower_evalVar
    have hQcEv : EvalVar (dbVar 0) h0 A E10 = qc := by simp only [E10]; tower_evalVar
    unfold towerClauseCBody
    rw [mkeval_impMK_iff trPred A E10 cenv]
    rw [mkeval_impMK_iff trPred A E10 cenv]
    rw [mkeval_impMK_iff trPred A E10 cenv]
    rw [mkeval_impMK_iff trPred A E10 cenv]
    rw [mkeval_impMK_iff trPred A E10 cenv]
    rw [mkeval_andMK_iff trPred A E10 cenv]
    rw [mkeval_andMK_iff trPred A E10 cenv]
    rw [mkeval_impMK_iff trPred A E10 cenv]
    rw [mkeval_impMK_iff trPred A E10 cenv]
    rw [mkeval_andMK_iff trPred A E10 cenv]
    rw [mkeval_mc_iff trPred hC A E10 cenv]
    rw [mkeval_mc_iff trPred hC A E10 cenv]
    rw [mkeval_mc_iff trPred hC A E10 cenv]
    rw [hqEv, hQbEv, hQcEv]
    rw [mkevalWith_toMK_iff trPred
      (towerTupleAtF (dbVar 9) (dbVar 8) (dbVar 7) (dbVar 6) (dbVar 5) (dbVar 4))
      (towerTupleAtF_wellScoped h9 h8 h7 h6 h5 h4)
      (toMK_wellScoped (towerTupleAtF_wellScoped h9 h8 h7 h6 h5 h4)) A E10 cenv]
    rw [eval_towerTupleAtF_iff h9 h8 h7 h6 h5 h4]
    rw [hqEv, hJEv, hAEv, hDvEv, hXEv, hEnvEv]
    rw [mkeval_towerGuardMK_iff trPred h8 h7 h6 A E10 cenv]
    rw [mkeval_envPrefixAt_iff trPred h4 h6 A E10 cenv]
    rw [hJEv, hAEv, hDvEv, hEnvEv]
    rw [mkevalWith_toMK_iff trPred (tripleTagAt (dbVar 7) 3 (dbVar 3) (dbVar 2))
      (tripleTagAt_wellScoped 3 h7 h3 h2)
      (toMK_wellScoped (tripleTagAt_wellScoped 3 h7 h3 h2)) A E10 cenv]
    rw [eval_tripleTagAt_any 3 h7 h3 h2 A E10]
    rw [hAEv, hBEv, hCEv]
    rw [mkevalWith_toMK_iff trPred
      (towerTupleAtF (dbVar 1) (dbVar 8) (dbVar 3) (dbVar 6) (dbVar 5) (dbVar 4))
      (towerTupleAtF_wellScoped h1 h8 h3 h6 h5 h4)
      (toMK_wellScoped (towerTupleAtF_wellScoped h1 h8 h3 h6 h5 h4)) A E10 cenv]
    rw [eval_towerTupleAtF_iff h1 h8 h3 h6 h5 h4]
    rw [hQbEv, hJEv, hBEv, hDvEv, hXEv, hEnvEv]
    rw [mkevalWith_toMK_iff trPred
      (towerTupleAtF (dbVar 0) (dbVar 8) (dbVar 2) (dbVar 6) (dbVar 5) (dbVar 4))
      (towerTupleAtF_wellScoped h0 h8 h2 h6 h5 h4)
      (toMK_wellScoped (towerTupleAtF_wellScoped h0 h8 h2 h6 h5 h4)) A E10 cenv]
    rw [eval_towerTupleAtF_iff h0 h8 h2 h6 h5 h4]
    rw [hQcEv, hJEv, hCEv, hDvEv, hXEv, hEnvEv]
    intro hq hg hs hqb hqc
    rcases hg with ⟨⟨hfin, hrest⟩, henp⟩
    have hg' := And.intro hfin (And.intro hrest henp)
    exact ⟨(hR q J a dv x env b c qb qc hq hg' hs hqb hqc).mp,
      (hR q J a dv x env b c qb qc hq hg' hs hqb hqc).mpr⟩

end SeventhDay
