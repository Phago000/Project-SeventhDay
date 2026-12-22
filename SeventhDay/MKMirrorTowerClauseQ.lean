/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.MKMirrorTowerClauseC

/-! Evaluation lemmas for the quantifier clause of the truth-tower class. -/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
set_option linter.style.longLine false

def towerQNoChild (T_idx : Index) (J b dsucc x env : Var) : MKFormula :=
  allMKN 3
    (impMK (Formula.toMK (isPairAt (dbVar 0) (dbVar 2) (liftVarPow 3 env)))
      (impMK (Formula.toMK (towerTupleAtF (dbVar 1) (liftVarPow 3 J)
          (liftVarPow 3 b) (liftVarPow 3 dsucc) (liftVarPow 3 x) (dbVar 0)))
        (notMK (.mc (dbVar 1) T_idx))))

theorem towerQNoChild_wellScoped {ds dc : ℕ} {T_idx : Index}
    (hC : T_idx.toNat < dc) {J b dsucc x env : Var}
    (hJ : WellScopedVar ds J = true) (hb : WellScopedVar ds b = true)
    (hds : WellScopedVar ds dsucc = true) (hx : WellScopedVar ds x = true)
    (henv : WellScopedVar ds env = true) :
    MKFormula.WellScoped ds dc (towerQNoChild T_idx J b dsucc x env) = true := by
  unfold towerQNoChild
  apply allMKN_wellScoped
  have h0 : WellScopedVar (ds + 3) (dbVar 0) = true := bound_of_lt (d := ds + 3) (k := 0) (by omega)
  have h1 : WellScopedVar (ds + 3) (dbVar 1) = true := bound_of_lt (d := ds + 3) (k := 1) (by omega)
  have h2 : WellScopedVar (ds + 3) (dbVar 2) = true := bound_of_lt (d := ds + 3) (k := 2) (by omega)
  apply impMK_wellScoped
  · exact toMK_wellScoped (isPairAt_wellScoped h0 h2 (liftVarPow_wellScoped henv 3))
  apply impMK_wellScoped
  · exact toMK_wellScoped (towerTupleAtF_wellScoped h1 (liftVarPow_wellScoped hJ 3)
      (liftVarPow_wellScoped hb 3) (liftVarPow_wellScoped hds 3)
      (liftVarPow_wellScoped hx 3) h0)
  · apply notMK_wellScoped
    simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h1, hC⟩

set_option maxHeartbeats 1000000 in -- nested quantifier evaluation needs elaboration headroom
theorem mkeval_towerQNoChild_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {T_idx : Index} (hC : T_idx.toNat < dc) {J b dsucc x env : Var}
    (hJ : WellScopedVar ds J = true) (hb : WellScopedVar ds b = true)
    (hds : WellScopedVar ds dsucc = true) (hx : WellScopedVar ds x = true)
    (henv : WellScopedVar ds env = true)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped ds dc (towerQNoChild T_idx J b dsucc x env) = true} :
    MKEvalWith trPred (towerQNoChild T_idx J b dsucc x env) h A senv cenv ↔
      ∀ (y qc envP : ZFSet.{u}),
        envP = ZFSet.pair y (EvalVar env henv A senv) →
        qc = TowerTupleSet.{u} (EvalVar J hJ A senv) (EvalVar b hb A senv)
          (EvalVar dsucc hds A senv) (EvalVar x hx A senv) envP →
        ¬ cenv ⟨T_idx.toNat, hC⟩ qc := by
  unfold towerQNoChild at h ⊢
  simp only [allMKN] at h ⊢
  constructor
  · intro hE y qc envP henp hqct
    let E10 : Fin (ds + 3) → ZFSet.{u} := pushEnv envP (pushEnv qc (pushEnv y senv))
    have h2 : WellScopedVar (ds + 3) (dbVar 2) = true := bound_of_lt (d := ds + 3) (k := 2) (by omega)
    have h1 : WellScopedVar (ds + 3) (dbVar 1) = true := bound_of_lt (d := ds + 3) (k := 1) (by omega)
    have h0 : WellScopedVar (ds + 3) (dbVar 0) = true := bound_of_lt (d := ds + 3) (k := 0) (by omega)
    have hyEv : EvalVar (dbVar 2) h2 A E10 = y := by simp only [E10]; tower_evalVar
    have hQcEv : EvalVar (dbVar 1) h1 A E10 = qc := by simp only [E10]; tower_evalVar
    have hEnvPEv : EvalVar (dbVar 0) h0 A E10 = envP := by simp only [E10]; tower_evalVar
    rw [mkeval_allMK_iff trPred A senv cenv] at hE
    have hE := hE y
    rw [mkeval_allMK_iff trPred A (pushEnv y senv) cenv] at hE
    have hE := hE qc
    rw [mkeval_allMK_iff trPred A (pushEnv qc (pushEnv y senv)) cenv] at hE
    have hE := hE envP
    change MKEvalWith trPred
      (impMK (Formula.toMK (isPairAt (dbVar 0) (dbVar 2) (liftVarPow 3 env)))
        (impMK (Formula.toMK (towerTupleAtF (dbVar 1) (liftVarPow 3 J)
            (liftVarPow 3 b) (liftVarPow 3 dsucc) (liftVarPow 3 x) (dbVar 0)))
          (notMK (.mc (dbVar 1) T_idx)))) _ A E10 cenv at hE
    rw [mkeval_impMK_iff trPred A E10 cenv] at hE
    rw [mkeval_impMK_iff trPred A E10 cenv] at hE
    rw [mkeval_notMK_iff trPred A E10 cenv] at hE
    have hPairM : MKEvalWith trPred
        (Formula.toMK (isPairAt (dbVar 0) (dbVar 2) (liftVarPow 3 env)))
        (toMK_wellScoped (isPairAt_wellScoped h0 h2 (liftVarPow_wellScoped henv 3))) A E10 cenv := by
      apply (mkevalWith_toMK_iff trPred (isPairAt (dbVar 0) (dbVar 2) (liftVarPow 3 env))
        (isPairAt_wellScoped h0 h2 (liftVarPow_wellScoped henv 3))
        (toMK_wellScoped (isPairAt_wellScoped h0 h2 (liftVarPow_wellScoped henv 3))) A E10 cenv).mpr
      rw [eval_isPairAt_any h0 h2 (liftVarPow_wellScoped henv 3) A E10]
      rw [hEnvPEv, hyEv, evalVar_liftVarPow3_any henv _ A y qc envP senv]
      exact henp
    have hTupleM : MKEvalWith trPred
        (Formula.toMK (towerTupleAtF (dbVar 1) (liftVarPow 3 J) (liftVarPow 3 b)
          (liftVarPow 3 dsucc) (liftVarPow 3 x) (dbVar 0)))
        (toMK_wellScoped (towerTupleAtF_wellScoped h1 (liftVarPow_wellScoped hJ 3)
          (liftVarPow_wellScoped hb 3) (liftVarPow_wellScoped hds 3)
          (liftVarPow_wellScoped hx 3) h0)) A E10 cenv := by
      apply (mkevalWith_toMK_iff trPred
        (towerTupleAtF (dbVar 1) (liftVarPow 3 J) (liftVarPow 3 b)
          (liftVarPow 3 dsucc) (liftVarPow 3 x) (dbVar 0))
        (towerTupleAtF_wellScoped h1 (liftVarPow_wellScoped hJ 3)
          (liftVarPow_wellScoped hb 3) (liftVarPow_wellScoped hds 3)
          (liftVarPow_wellScoped hx 3) h0)
        (toMK_wellScoped (towerTupleAtF_wellScoped h1 (liftVarPow_wellScoped hJ 3)
          (liftVarPow_wellScoped hb 3) (liftVarPow_wellScoped hds 3)
          (liftVarPow_wellScoped hx 3) h0)) A E10 cenv).mpr
      rw [eval_towerTupleAtF_iff h1 (liftVarPow_wellScoped hJ 3)
        (liftVarPow_wellScoped hb 3) (liftVarPow_wellScoped hds 3)
        (liftVarPow_wellScoped hx 3) h0]
      rw [hQcEv, evalVar_liftVarPow3_any hJ _ A y qc envP senv,
        evalVar_liftVarPow3_any hb _ A y qc envP senv,
        evalVar_liftVarPow3_any hds _ A y qc envP senv,
        evalVar_liftVarPow3_any hx _ A y qc envP senv, hEnvPEv]
      exact hqct
    have hCon := hE hPairM hTupleM
    rw [mkeval_mc_iff trPred hC A E10 cenv] at hCon
    rw [hQcEv] at hCon
    exact hCon
  · intro hR
    rw [mkeval_allMK_iff trPred A senv cenv]; intro y
    rw [mkeval_allMK_iff trPred A (pushEnv y senv) cenv]; intro qc
    rw [mkeval_allMK_iff trPred A (pushEnv qc (pushEnv y senv)) cenv]; intro envP
    let E10 : Fin (ds + 3) → ZFSet.{u} := pushEnv envP (pushEnv qc (pushEnv y senv))
    change MKEvalWith trPred
      (impMK (Formula.toMK (isPairAt (dbVar 0) (dbVar 2) (liftVarPow 3 env)))
        (impMK (Formula.toMK (towerTupleAtF (dbVar 1) (liftVarPow 3 J)
            (liftVarPow 3 b) (liftVarPow 3 dsucc) (liftVarPow 3 x) (dbVar 0)))
          (notMK (.mc (dbVar 1) T_idx)))) _ A E10 cenv
    have h2 : WellScopedVar (ds + 3) (dbVar 2) = true := bound_of_lt (d := ds + 3) (k := 2) (by omega)
    have h1 : WellScopedVar (ds + 3) (dbVar 1) = true := bound_of_lt (d := ds + 3) (k := 1) (by omega)
    have h0 : WellScopedVar (ds + 3) (dbVar 0) = true := bound_of_lt (d := ds + 3) (k := 0) (by omega)
    have hyEv : EvalVar (dbVar 2) h2 A E10 = y := by simp only [E10]; tower_evalVar
    have hQcEv : EvalVar (dbVar 1) h1 A E10 = qc := by simp only [E10]; tower_evalVar
    have hEnvPEv : EvalVar (dbVar 0) h0 A E10 = envP := by simp only [E10]; tower_evalVar
    rw [mkeval_impMK_iff trPred A E10 cenv]
    rw [mkeval_impMK_iff trPred A E10 cenv]
    rw [mkeval_notMK_iff trPred A E10 cenv]
    rw [mkeval_mc_iff trPred hC A E10 cenv]
    rw [hQcEv]
    rw [mkevalWith_toMK_iff trPred (isPairAt (dbVar 0) (dbVar 2) (liftVarPow 3 env))
      (isPairAt_wellScoped h0 h2 (liftVarPow_wellScoped henv 3))
      (toMK_wellScoped (isPairAt_wellScoped h0 h2 (liftVarPow_wellScoped henv 3))) A E10 cenv]
    rw [eval_isPairAt_any h0 h2 (liftVarPow_wellScoped henv 3) A E10]
    rw [hEnvPEv, hyEv, evalVar_liftVarPow3_any henv _ A y qc envP senv]
    rw [mkevalWith_toMK_iff trPred
      (towerTupleAtF (dbVar 1) (liftVarPow 3 J) (liftVarPow 3 b)
        (liftVarPow 3 dsucc) (liftVarPow 3 x) (dbVar 0))
      (towerTupleAtF_wellScoped h1 (liftVarPow_wellScoped hJ 3)
        (liftVarPow_wellScoped hb 3) (liftVarPow_wellScoped hds 3)
        (liftVarPow_wellScoped hx 3) h0)
      (toMK_wellScoped (towerTupleAtF_wellScoped h1 (liftVarPow_wellScoped hJ 3)
        (liftVarPow_wellScoped hb 3) (liftVarPow_wellScoped hds 3)
        (liftVarPow_wellScoped hx 3) h0)) A E10 cenv]
    rw [eval_towerTupleAtF_iff h1 (liftVarPow_wellScoped hJ 3)
      (liftVarPow_wellScoped hb 3) (liftVarPow_wellScoped hds 3)
      (liftVarPow_wellScoped hx 3) h0]
    rw [hQcEv, evalVar_liftVarPow3_any hJ _ A y qc envP senv,
      evalVar_liftVarPow3_any hb _ A y qc envP senv,
      evalVar_liftVarPow3_any hds _ A y qc envP senv,
      evalVar_liftVarPow3_any hx _ A y qc envP senv, hEnvPEv]
    intro henp hqct
    exact hR y qc envP henp hqct

def towerClauseQBody (T_idx : Index)
    (q J a dv dsucc x env b : Var) : MKFormula :=
  impMK (Formula.toMK (towerTupleAtF q J a dv x env))
    (impMK (andMK (towerGuardMK J a dv) (envPrefixAt env dv))
      (impMK (Formula.toMK (tagPairAt a 4 b))
        (impMK (Formula.toMK (succAt dsucc dv))
          (andMK
            (impMK (.mc q T_idx) (notMK (towerQNoChild T_idx J b dsucc x env)))
            (impMK (notMK (towerQNoChild T_idx J b dsucc x env)) (.mc q T_idx))))))

def towerClauseQ (T_idx : Index) : MKFormula :=
  allMKN 8 (towerClauseQBody T_idx (dbVar 7) (dbVar 6) (dbVar 5)
    (dbVar 4) (dbVar 3) (dbVar 2) (dbVar 1) (dbVar 0))

theorem towerClauseQ_wellScoped {ds dc : ℕ} {T_idx : Index}
    (hC : T_idx.toNat < dc) :
    MKFormula.WellScoped ds dc (towerClauseQ T_idx) = true := by
  unfold towerClauseQ
  apply allMKN_wellScoped
  unfold towerClauseQBody
  have h0 : WellScopedVar (ds + 8) (dbVar 0) = true := bound_of_lt (d := ds + 8) (k := 0) (by omega)
  have h1 : WellScopedVar (ds + 8) (dbVar 1) = true := bound_of_lt (d := ds + 8) (k := 1) (by omega)
  have h2 : WellScopedVar (ds + 8) (dbVar 2) = true := bound_of_lt (d := ds + 8) (k := 2) (by omega)
  have h3 : WellScopedVar (ds + 8) (dbVar 3) = true := bound_of_lt (d := ds + 8) (k := 3) (by omega)
  have h4 : WellScopedVar (ds + 8) (dbVar 4) = true := bound_of_lt (d := ds + 8) (k := 4) (by omega)
  have h5 : WellScopedVar (ds + 8) (dbVar 5) = true := bound_of_lt (d := ds + 8) (k := 5) (by omega)
  have h6 : WellScopedVar (ds + 8) (dbVar 6) = true := bound_of_lt (d := ds + 8) (k := 6) (by omega)
  have h7 : WellScopedVar (ds + 8) (dbVar 7) = true := bound_of_lt (d := ds + 8) (k := 7) (by omega)
  apply impMK_wellScoped
  · exact toMK_wellScoped (towerTupleAtF_wellScoped h7 h6 h5 h4 h2 h1)
  apply impMK_wellScoped
  · apply andMK_wellScoped
    · exact towerGuardMK_wellScoped h6 h5 h4
    · exact envPrefixAt_wellScoped h1 h4
  apply impMK_wellScoped
  · exact toMK_wellScoped (tagPairAt_wellScoped 4 h5 h0)
  apply impMK_wellScoped
  · exact toMK_wellScoped (succAt_wellScoped h3 h4)
  apply andMK_wellScoped
  · apply impMK_wellScoped
    · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h7, hC⟩
    · apply notMK_wellScoped
      exact towerQNoChild_wellScoped hC h6 h0 h3 h2 h1
  · apply impMK_wellScoped
    · apply notMK_wellScoped
      exact towerQNoChild_wellScoped hC h6 h0 h3 h2 h1
    · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h7, hC⟩

set_option maxHeartbeats 3000000 in -- combined quantifier clauses need elaboration headroom
theorem mkeval_towerClauseQ_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {T_idx : Index} (hC : T_idx.toNat < dc)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped ds dc (towerClauseQ T_idx) = true} :
    MKEvalWith trPred (towerClauseQ T_idx) h A senv cenv ↔
      ∀ (q J a dv dsucc x env b : ZFSet.{u}),
        q = TowerTupleSet.{u} J a dv x env →
        (∃ m : ℕ, J = vnNat.{u} m) ∧
          (((J = ∅ ∧ MemW0 a dv) ∨ (J ≠ ∅ ∧ MemW1 a dv)) ∧
            ∃ d : ℕ, dv = vnNat.{u} d ∧ EnvPrefixVal env d) →
        a = ZFSet.pair (vnNat.{u} 4) b →
        dsucc = dv ∪ {dv} →
        (cenv ⟨T_idx.toNat, hC⟩ q ↔
          ¬ ∀ (y qc envP : ZFSet.{u}),
            envP = ZFSet.pair y env →
            qc = TowerTupleSet.{u} J b dsucc x envP →
            ¬ cenv ⟨T_idx.toNat, hC⟩ qc) := by
  unfold towerClauseQ at h ⊢
  simp only [allMKN] at h ⊢
  constructor
  · intro hE q J a dv dsucc x env b hq hguard hshape hsucc
    let E10 : Fin (ds + 8) → ZFSet.{u} :=
      pushEnv b (pushEnv env (pushEnv x (pushEnv dsucc (pushEnv dv
        (pushEnv a (pushEnv J (pushEnv q senv)))))))
    have h7 : WellScopedVar (ds + 8) (dbVar 7) = true := bound_of_lt (d := ds + 8) (k := 7) (by omega)
    have h6 : WellScopedVar (ds + 8) (dbVar 6) = true := bound_of_lt (d := ds + 8) (k := 6) (by omega)
    have h5 : WellScopedVar (ds + 8) (dbVar 5) = true := bound_of_lt (d := ds + 8) (k := 5) (by omega)
    have h4 : WellScopedVar (ds + 8) (dbVar 4) = true := bound_of_lt (d := ds + 8) (k := 4) (by omega)
    have h3 : WellScopedVar (ds + 8) (dbVar 3) = true := bound_of_lt (d := ds + 8) (k := 3) (by omega)
    have h2 : WellScopedVar (ds + 8) (dbVar 2) = true := bound_of_lt (d := ds + 8) (k := 2) (by omega)
    have h1 : WellScopedVar (ds + 8) (dbVar 1) = true := bound_of_lt (d := ds + 8) (k := 1) (by omega)
    have h0 : WellScopedVar (ds + 8) (dbVar 0) = true := bound_of_lt (d := ds + 8) (k := 0) (by omega)
    have hqEv : EvalVar (dbVar 7) h7 A E10 = q := by simp only [E10]; tower_evalVar
    have hJEv : EvalVar (dbVar 6) h6 A E10 = J := by simp only [E10]; tower_evalVar
    have hAEv : EvalVar (dbVar 5) h5 A E10 = a := by simp only [E10]; tower_evalVar
    have hDvEv : EvalVar (dbVar 4) h4 A E10 = dv := by simp only [E10]; tower_evalVar
    have hDsEv : EvalVar (dbVar 3) h3 A E10 = dsucc := by simp only [E10]; tower_evalVar
    have hXEv : EvalVar (dbVar 2) h2 A E10 = x := by simp only [E10]; tower_evalVar
    have hEnvEv : EvalVar (dbVar 1) h1 A E10 = env := by simp only [E10]; tower_evalVar
    have hBEv : EvalVar (dbVar 0) h0 A E10 = b := by simp only [E10]; tower_evalVar
    rw [mkeval_allMK_iff trPred A senv cenv] at hE
    have hE := hE q
    rw [mkeval_allMK_iff trPred A (pushEnv q senv) cenv] at hE
    have hE := hE J
    rw [mkeval_allMK_iff trPred A (pushEnv J (pushEnv q senv)) cenv] at hE
    have hE := hE a
    rw [mkeval_allMK_iff trPred A (pushEnv a (pushEnv J (pushEnv q senv))) cenv] at hE
    have hE := hE dv
    rw [mkeval_allMK_iff trPred A (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv)))) cenv] at hE
    have hE := hE dsucc
    rw [mkeval_allMK_iff trPred A (pushEnv dsucc (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv))))) cenv] at hE
    have hE := hE x
    rw [mkeval_allMK_iff trPred A (pushEnv x (pushEnv dsucc (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv)))))) cenv] at hE
    have hE := hE env
    rw [mkeval_allMK_iff trPred A (pushEnv env (pushEnv x (pushEnv dsucc (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv))))))) cenv] at hE
    have hE := hE b
    change MKEvalWith trPred (towerClauseQBody T_idx (dbVar 7) (dbVar 6) (dbVar 5)
      (dbVar 4) (dbVar 3) (dbVar 2) (dbVar 1) (dbVar 0)) _ A E10 cenv at hE
    unfold towerClauseQBody at hE
    rw [mkeval_impMK_iff trPred A E10 cenv] at hE
    rw [mkeval_impMK_iff trPred A E10 cenv] at hE
    rw [mkeval_impMK_iff trPred A E10 cenv] at hE
    rw [mkeval_impMK_iff trPred A E10 cenv] at hE
    rw [mkeval_andMK_iff trPred A E10 cenv] at hE
    rw [mkeval_andMK_iff trPred A E10 cenv] at hE
    rw [mkeval_impMK_iff trPred A E10 cenv] at hE
    rw [mkeval_impMK_iff trPred A E10 cenv] at hE
    rw [mkeval_notMK_iff trPred A E10 cenv] at hE
    rw [mkeval_mc_iff trPred hC A E10 cenv] at hE
    rw [mkeval_towerQNoChild_iff trPred hC h6 h0 h3 h2 h1 A E10 cenv] at hE
    rw [hJEv, hBEv, hDsEv, hXEv, hEnvEv] at hE
    have hTupleM : MKEvalWith trPred
        (Formula.toMK (towerTupleAtF (dbVar 7) (dbVar 6) (dbVar 5) (dbVar 4) (dbVar 2) (dbVar 1)))
        (toMK_wellScoped (towerTupleAtF_wellScoped h7 h6 h5 h4 h2 h1)) A E10 cenv := by
      apply (mkevalWith_toMK_iff trPred
        (towerTupleAtF (dbVar 7) (dbVar 6) (dbVar 5) (dbVar 4) (dbVar 2) (dbVar 1))
        (towerTupleAtF_wellScoped h7 h6 h5 h4 h2 h1)
        (toMK_wellScoped (towerTupleAtF_wellScoped h7 h6 h5 h4 h2 h1)) A E10 cenv).mpr
      rw [eval_towerTupleAtF_iff h7 h6 h5 h4 h2 h1]
      simpa only [hqEv, hJEv, hAEv, hDvEv, hXEv, hEnvEv] using hq
    have hGuardM : MKEvalWith trPred
        (andMK (towerGuardMK (dbVar 6) (dbVar 5) (dbVar 4))
          (envPrefixAt (dbVar 1) (dbVar 4)))
        (towerGuardFullMK_wellScoped h6 h5 h4 h1) A E10 cenv := by
      apply (mkeval_towerGuardFull_iff trPred h6 h5 h4 h1 A E10 cenv).mpr
      simpa only [hJEv, hAEv, hDvEv, hEnvEv] using hguard
    have hShapeM : MKEvalWith trPred (Formula.toMK (tagPairAt (dbVar 5) 4 (dbVar 0)))
        (toMK_wellScoped (tagPairAt_wellScoped 4 h5 h0)) A E10 cenv := by
      apply (mkevalWith_toMK_iff trPred (tagPairAt (dbVar 5) 4 (dbVar 0))
        (tagPairAt_wellScoped 4 h5 h0)
        (toMK_wellScoped (tagPairAt_wellScoped 4 h5 h0)) A E10 cenv).mpr
      rw [eval_tagPairAt_any 4 h5 h0 A E10]
      simpa only [hAEv, hBEv] using hshape
    have hSuccM : MKEvalWith trPred (Formula.toMK (succAt (dbVar 3) (dbVar 4)))
        (toMK_wellScoped (succAt_wellScoped h3 h4)) A E10 cenv := by
      apply (mkevalWith_toMK_iff trPred (succAt (dbVar 3) (dbVar 4))
        (succAt_wellScoped h3 h4)
        (toMK_wellScoped (succAt_wellScoped h3 h4)) A E10 cenv).mpr
      rw [eval_succAt_any h3 h4 A E10]
      simpa only [hDsEv, hDvEv] using hsucc
    have hCon := hE hTupleM hGuardM hShapeM hSuccM
    exact ⟨hCon.1, hCon.2⟩
  · intro hR
    rw [mkeval_allMK_iff trPred A senv cenv]; intro q
    rw [mkeval_allMK_iff trPred A (pushEnv q senv) cenv]; intro J
    rw [mkeval_allMK_iff trPred A (pushEnv J (pushEnv q senv)) cenv]; intro a
    rw [mkeval_allMK_iff trPred A (pushEnv a (pushEnv J (pushEnv q senv))) cenv]; intro dv
    rw [mkeval_allMK_iff trPred A (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv)))) cenv]; intro dsucc
    rw [mkeval_allMK_iff trPred A (pushEnv dsucc (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv))))) cenv]; intro x
    rw [mkeval_allMK_iff trPred A (pushEnv x (pushEnv dsucc (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv)))))) cenv]; intro env
    rw [mkeval_allMK_iff trPred A (pushEnv env (pushEnv x (pushEnv dsucc (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv))))))) cenv]; intro b
    let E10 : Fin (ds + 8) → ZFSet.{u} :=
      pushEnv b (pushEnv env (pushEnv x (pushEnv dsucc (pushEnv dv
        (pushEnv a (pushEnv J (pushEnv q senv)))))))
    change MKEvalWith trPred (towerClauseQBody T_idx (dbVar 7) (dbVar 6) (dbVar 5)
      (dbVar 4) (dbVar 3) (dbVar 2) (dbVar 1) (dbVar 0)) _ A E10 cenv
    have h7 : WellScopedVar (ds + 8) (dbVar 7) = true := bound_of_lt (d := ds + 8) (k := 7) (by omega)
    have h6 : WellScopedVar (ds + 8) (dbVar 6) = true := bound_of_lt (d := ds + 8) (k := 6) (by omega)
    have h5 : WellScopedVar (ds + 8) (dbVar 5) = true := bound_of_lt (d := ds + 8) (k := 5) (by omega)
    have h4 : WellScopedVar (ds + 8) (dbVar 4) = true := bound_of_lt (d := ds + 8) (k := 4) (by omega)
    have h3 : WellScopedVar (ds + 8) (dbVar 3) = true := bound_of_lt (d := ds + 8) (k := 3) (by omega)
    have h2 : WellScopedVar (ds + 8) (dbVar 2) = true := bound_of_lt (d := ds + 8) (k := 2) (by omega)
    have h1 : WellScopedVar (ds + 8) (dbVar 1) = true := bound_of_lt (d := ds + 8) (k := 1) (by omega)
    have h0 : WellScopedVar (ds + 8) (dbVar 0) = true := bound_of_lt (d := ds + 8) (k := 0) (by omega)
    have hqEv : EvalVar (dbVar 7) h7 A E10 = q := by simp only [E10]; tower_evalVar
    have hJEv : EvalVar (dbVar 6) h6 A E10 = J := by simp only [E10]; tower_evalVar
    have hAEv : EvalVar (dbVar 5) h5 A E10 = a := by simp only [E10]; tower_evalVar
    have hDvEv : EvalVar (dbVar 4) h4 A E10 = dv := by simp only [E10]; tower_evalVar
    have hDsEv : EvalVar (dbVar 3) h3 A E10 = dsucc := by simp only [E10]; tower_evalVar
    have hXEv : EvalVar (dbVar 2) h2 A E10 = x := by simp only [E10]; tower_evalVar
    have hEnvEv : EvalVar (dbVar 1) h1 A E10 = env := by simp only [E10]; tower_evalVar
    have hBEv : EvalVar (dbVar 0) h0 A E10 = b := by simp only [E10]; tower_evalVar
    unfold towerClauseQBody
    rw [mkeval_impMK_iff trPred A E10 cenv]
    rw [mkeval_impMK_iff trPred A E10 cenv]
    rw [mkeval_impMK_iff trPred A E10 cenv]
    rw [mkeval_impMK_iff trPred A E10 cenv]
    rw [mkeval_andMK_iff trPred A E10 cenv]
    rw [mkeval_andMK_iff trPred A E10 cenv]
    rw [mkeval_impMK_iff trPred A E10 cenv]
    rw [mkeval_impMK_iff trPred A E10 cenv]
    rw [mkeval_notMK_iff trPred A E10 cenv]
    rw [mkeval_mc_iff trPred hC A E10 cenv]
    rw [mkeval_towerQNoChild_iff trPred hC h6 h0 h3 h2 h1 A E10 cenv]
    rw [hJEv, hBEv, hDsEv, hXEv, hEnvEv]
    rw [mkevalWith_toMK_iff trPred
      (towerTupleAtF (dbVar 7) (dbVar 6) (dbVar 5) (dbVar 4) (dbVar 2) (dbVar 1))
      (towerTupleAtF_wellScoped h7 h6 h5 h4 h2 h1)
      (toMK_wellScoped (towerTupleAtF_wellScoped h7 h6 h5 h4 h2 h1)) A E10 cenv]
    rw [eval_towerTupleAtF_iff h7 h6 h5 h4 h2 h1]
    rw [hqEv, hJEv, hAEv, hDvEv, hXEv, hEnvEv]
    rw [mkeval_towerGuardMK_iff trPred h6 h5 h4 A E10 cenv]
    rw [mkeval_envPrefixAt_iff trPred h1 h4 A E10 cenv]
    rw [hJEv, hAEv, hDvEv, hEnvEv]
    rw [mkevalWith_toMK_iff trPred (tagPairAt (dbVar 5) 4 (dbVar 0))
      (tagPairAt_wellScoped 4 h5 h0)
      (toMK_wellScoped (tagPairAt_wellScoped 4 h5 h0)) A E10 cenv]
    rw [eval_tagPairAt_any 4 h5 h0 A E10]
    rw [hAEv, hBEv]
    rw [mkevalWith_toMK_iff trPred (succAt (dbVar 3) (dbVar 4))
      (succAt_wellScoped h3 h4)
      (toMK_wellScoped (succAt_wellScoped h3 h4)) A E10 cenv]
    rw [eval_succAt_any h3 h4 A E10]
    rw [hDsEv, hDvEv]
    intro hq hg hs hsucc
    rcases hg with ⟨⟨hfin, hrest⟩, henp⟩
    have hg' := And.intro hfin (And.intro hrest henp)
    exact ⟨(hR q J a dv dsucc x env b hq hg' hs hsucc).mp,
      (hR q J a dv dsucc x env b hq hg' hs hsucc).mpr⟩

end SeventhDay
