/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.UniverseSatClauseC

/-! The set-quantifier clause of the MK satisfaction class. -/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
set_option linter.style.longLine false
set_option linter.longDeclaration false

theorem evalVar_liftVarPow5_q {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    (hv' : WellScopedVar (d + 5) (liftVarPow 5 v) = true)
    (a x y z w t : M) (env : Fin d → M) :
    EvalVar (liftVarPow 5 v) hv' a
        (pushEnv t (pushEnv w (pushEnv z (pushEnv y (pushEnv x env))))) =
      EvalVar v hv a env := by
  change EvalVar (liftVar (liftVarPow 4 v)) hv' a
    (pushEnv t (pushEnv w (pushEnv z (pushEnv y (pushEnv x env))))) = _
  rw [evalVar_liftVar (liftVarPow_wellScoped hv 4) a t
    (pushEnv w (pushEnv z (pushEnv y (pushEnv x env))))]
  exact evalVar_liftVarPow4_any hv _ a x y z w env

/-- Existentially unpack one child tuple of the set quantifier. -/
def setQExistsMK (T_idx : Index) (J b dv x senv cenv : Var) : MKFormula :=
  .q (.q (.q (.q (.q (
    (andMK (.m (dbVar 4) .x)
      (andMK (Formula.toMK (succAt (dbVar 2) (liftVarPow 5 J)))
        (andMK (Formula.toMK (isPairAt (dbVar 1) (dbVar 0) (liftVarPow 5 cenv)))
          (andMK (Formula.toMK (isPairAt (dbVar 0) (dbVar 4) (liftVarPow 5 senv)))
            (andMK (Formula.toMK
              (towerTupleAtF (dbVar 3) (dbVar 2) (liftVarPow 5 b)
                (liftVarPow 5 dv) (liftVarPow 5 x) (dbVar 1)))
               (.mc (dbVar 3) T_idx)))))))))))

theorem setQExistsMK_wellScoped {ds dc : ℕ} {T_idx : Index}
    (hC : T_idx.toNat < dc) {J b dv x senv cenv : Var}
    (hJ : WellScopedVar ds J = true) (hb : WellScopedVar ds b = true)
    (hdv : WellScopedVar ds dv = true) (hx : WellScopedVar ds x = true)
    (hsenv : WellScopedVar ds senv = true) (hcenv : WellScopedVar ds cenv = true) :
    MKFormula.WellScoped ds dc (setQExistsMK T_idx J b dv x senv cenv) = true := by
  unfold setQExistsMK
  change MKFormula.WellScoped (ds + 5) dc
    (andMK (.m (dbVar 4) .x)
      (andMK (Formula.toMK (succAt (dbVar 2) (liftVarPow 5 J)))
        (andMK (Formula.toMK (isPairAt (dbVar 1) (dbVar 0) (liftVarPow 5 cenv)))
          (andMK (Formula.toMK (isPairAt (dbVar 0) (dbVar 4) (liftVarPow 5 senv)))
            (andMK (Formula.toMK
              (towerTupleAtF (dbVar 3) (dbVar 2) (liftVarPow 5 b)
                (liftVarPow 5 dv) (liftVarPow 5 x) (dbVar 1)))
              (.mc (dbVar 3) T_idx)))))) = true
  have h0 : WellScopedVar (ds + 5) (dbVar 0) = true := bound_of_lt (d := ds + 5) (k := 0) (by omega)
  have h1 : WellScopedVar (ds + 5) (dbVar 1) = true := bound_of_lt (d := ds + 5) (k := 1) (by omega)
  have h2 : WellScopedVar (ds + 5) (dbVar 2) = true := bound_of_lt (d := ds + 5) (k := 2) (by omega)
  have h3 : WellScopedVar (ds + 5) (dbVar 3) = true := bound_of_lt (d := ds + 5) (k := 3) (by omega)
  have h4 : WellScopedVar (ds + 5) (dbVar 4) = true := bound_of_lt (d := ds + 5) (k := 4) (by omega)
  apply andMK_wellScoped
  · simp only [MKFormula.WellScoped, Bool.and_eq_true]
    exact ⟨h4, rfl⟩
  apply andMK_wellScoped
  · exact toMK_wellScoped (succAt_wellScoped h2 (liftVarPow_wellScoped hJ 5))
  apply andMK_wellScoped
  · exact toMK_wellScoped (isPairAt_wellScoped h1 h0 (liftVarPow_wellScoped hcenv 5))
  apply andMK_wellScoped
  · exact toMK_wellScoped (isPairAt_wellScoped h0 h4 (liftVarPow_wellScoped hsenv 5))
  apply andMK_wellScoped
  · exact toMK_wellScoped (towerTupleAtF_wellScoped h3 h2
      (liftVarPow_wellScoped hb 5) (liftVarPow_wellScoped hdv 5)
      (liftVarPow_wellScoped hx 5) h1)
  · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h3, hC⟩

set_option maxHeartbeats 2600000 in
-- The five nested existential binders need elaboration headroom.
theorem mkeval_setQExistsMK_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {T_idx : Index} (hC : T_idx.toNat < dc)
    {J b dv x senv cenv : Var}
    (hJ : WellScopedVar ds J = true) (hb : WellScopedVar ds b = true)
    (hdv : WellScopedVar ds dv = true) (hx : WellScopedVar ds x = true)
    (hsenv : WellScopedVar ds senv = true) (hcenv : WellScopedVar ds cenv = true)
    (A : ZFSet.{u}) (senvVal : Fin ds → ZFSet.{u})
    (cenvVal : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped ds dc (setQExistsMK T_idx J b dv x senv cenv) = true} :
    MKEvalWith trPred (setQExistsMK T_idx J b dv x senv cenv) h A senvVal cenvVal ↔
      ∃ (y qc Jc envP envPY : ZFSet.{u}),
        y ∈ A ∧
          Jc = EvalVar J hJ A senvVal ∪ {EvalVar J hJ A senvVal} ∧
          envP = ZFSet.pair envPY (EvalVar cenv hcenv A senvVal) ∧
          envPY = ZFSet.pair y (EvalVar senv hsenv A senvVal) ∧
          qc = TowerTupleSet.{u} Jc (EvalVar b hb A senvVal)
            (EvalVar dv hdv A senvVal) (EvalVar x hx A senvVal) envP ∧
          cenvVal ⟨T_idx.toNat, hC⟩ qc := by
  unfold setQExistsMK at h ⊢
  let body : MKFormula :=
    andMK (.m (dbVar 4) .x)
      (andMK (Formula.toMK (succAt (dbVar 2) (liftVarPow 5 J)))
        (andMK (Formula.toMK (isPairAt (dbVar 1) (dbVar 0) (liftVarPow 5 cenv)))
          (andMK (Formula.toMK (isPairAt (dbVar 0) (dbVar 4) (liftVarPow 5 senv)))
            (andMK (Formula.toMK
              (towerTupleAtF (dbVar 3) (dbVar 2) (liftVarPow 5 b)
                (liftVarPow 5 dv) (liftVarPow 5 x) (dbVar 1)))
              (.mc (dbVar 3) T_idx)))))
  have hBodyW : MKFormula.WellScoped (ds + 5) dc body = true := by
    dsimp only [body]
    simpa only [MKFormula.WellScoped] using h
  constructor
  · intro hE
    rcases (mkeval_q_iff trPred A senvVal cenvVal).mp hE with ⟨y, hE1⟩
    let E1 : Fin (ds + 1) → ZFSet.{u} := pushEnv y senvVal
    rcases (mkeval_q_iff trPred A E1 cenvVal).mp hE1 with ⟨qc, hE2⟩
    let E2 : Fin (ds + 2) → ZFSet.{u} := pushEnv qc E1
    rcases (mkeval_q_iff trPred A E2 cenvVal).mp hE2 with ⟨Jc, hE3⟩
    let E3 : Fin (ds + 3) → ZFSet.{u} := pushEnv Jc E2
    rcases (mkeval_q_iff trPred A E3 cenvVal).mp hE3 with ⟨envP, hE4⟩
    let E4 : Fin (ds + 4) → ZFSet.{u} := pushEnv envP E3
    rcases (mkeval_q_iff trPred A E4 cenvVal).mp hE4 with ⟨envPY, hE5⟩
    let E5 : Fin (ds + 5) → ZFSet.{u} := pushEnv envPY E4
    have h5' : MKEvalWith trPred body hBodyW A E5 cenvVal :=
      (mkevalWith_proof_irrel trPred body _ hBodyW A E5 cenvVal).mp hE5
    dsimp only [body] at h5'
    rw [mkeval_andMK_iff trPred A E5 cenvVal] at h5'
    rcases h5' with ⟨hMem, h5'⟩
    rw [mkeval_andMK_iff trPred A E5 cenvVal] at h5'
    rcases h5' with ⟨hSucc, h5'⟩
    rw [mkeval_andMK_iff trPred A E5 cenvVal] at h5'
    rcases h5' with ⟨hPairC, h5'⟩
    rw [mkeval_andMK_iff trPred A E5 cenvVal] at h5'
    rcases h5' with ⟨hPairS, h5'⟩
    rw [mkeval_andMK_iff trPred A E5 cenvVal] at h5'
    rcases h5' with ⟨hTuple, hMc⟩
    have h0 : WellScopedVar (ds + 5) (dbVar 0) = true :=
      bound_of_lt (d := ds + 5) (k := 0) (by omega)
    have h1 : WellScopedVar (ds + 5) (dbVar 1) = true :=
      bound_of_lt (d := ds + 5) (k := 1) (by omega)
    have h2 : WellScopedVar (ds + 5) (dbVar 2) = true :=
      bound_of_lt (d := ds + 5) (k := 2) (by omega)
    have h3 : WellScopedVar (ds + 5) (dbVar 3) = true :=
      bound_of_lt (d := ds + 5) (k := 3) (by omega)
    have h4 : WellScopedVar (ds + 5) (dbVar 4) = true :=
      bound_of_lt (d := ds + 5) (k := 4) (by omega)
    have hyEv : EvalVar (dbVar 4) h4 A E5 = y := by simp only [E5, E4, E3, E2, E1]; tower_evalVar
    have hqcEv : EvalVar (dbVar 3) h3 A E5 = qc := by simp only [E5, E4, E3, E2, E1]; tower_evalVar
    have hJcEv : EvalVar (dbVar 2) h2 A E5 = Jc := by simp only [E5, E4, E3, E2, E1]; tower_evalVar
    have hEnvPEv : EvalVar (dbVar 1) h1 A E5 = envP := by simp only [E5, E4, E3, E2, E1]; tower_evalVar
    have hEnvPYEv : EvalVar (dbVar 0) h0 A E5 = envPY := by
      simp only [E5, E4, E3, E2, E1, dbVar, index_ofNat_zero]
      exact evalVar_zero_any_arith A envPY _ h0
    rw [mkeval_m_iff trPred A E5 cenvVal] at hMem
    rw [mkevalWith_toMK_iff trPred (succAt (dbVar 2) (liftVarPow 5 J))
      (succAt_wellScoped (bound_of_lt (d := ds + 5) (k := 2) (by omega))
        (liftVarPow_wellScoped hJ 5))
      (toMK_wellScoped (succAt_wellScoped (bound_of_lt (d := ds + 5) (k := 2) (by omega))
        (liftVarPow_wellScoped hJ 5))) A E5 cenvVal] at hSucc
    rw [eval_succAt_any h2 (liftVarPow_wellScoped hJ 5) A E5] at hSucc
    rw [hJcEv, evalVar_liftVarPow5_q hJ _ A y qc Jc envP envPY senvVal] at hSucc
    rw [mkevalWith_toMK_iff trPred (isPairAt (dbVar 1) (dbVar 0) (liftVarPow 5 cenv))
      (isPairAt_wellScoped (bound_of_lt (d := ds + 5) (k := 1) (by omega))
        (bound_of_lt (d := ds + 5) (k := 0) (by omega)) (liftVarPow_wellScoped hcenv 5))
      (toMK_wellScoped (isPairAt_wellScoped (bound_of_lt (d := ds + 5) (k := 1) (by omega))
        (bound_of_lt (d := ds + 5) (k := 0) (by omega)) (liftVarPow_wellScoped hcenv 5)))
      A E5 cenvVal] at hPairC
    rw [eval_isPairAt_any h1 h0 (liftVarPow_wellScoped hcenv 5) A E5] at hPairC
    rw [hEnvPEv, hEnvPYEv, evalVar_liftVarPow5_q hcenv _ A y qc Jc envP envPY senvVal] at hPairC
    rw [mkevalWith_toMK_iff trPred (isPairAt (dbVar 0) (dbVar 4) (liftVarPow 5 senv))
      (isPairAt_wellScoped (bound_of_lt (d := ds + 5) (k := 0) (by omega))
        (bound_of_lt (d := ds + 5) (k := 4) (by omega)) (liftVarPow_wellScoped hsenv 5))
      (toMK_wellScoped (isPairAt_wellScoped (bound_of_lt (d := ds + 5) (k := 0) (by omega))
        (bound_of_lt (d := ds + 5) (k := 4) (by omega)) (liftVarPow_wellScoped hsenv 5)))
      A E5 cenvVal] at hPairS
    rw [eval_isPairAt_any h0 h4 (liftVarPow_wellScoped hsenv 5) A E5] at hPairS
    rw [hEnvPYEv, hyEv, evalVar_liftVarPow5_q hsenv _ A y qc Jc envP envPY senvVal] at hPairS
    rw [mkevalWith_toMK_iff trPred
      (towerTupleAtF (dbVar 3) (dbVar 2) (liftVarPow 5 b) (liftVarPow 5 dv)
        (liftVarPow 5 x) (dbVar 1))
      (towerTupleAtF_wellScoped (bound_of_lt (d := ds + 5) (k := 3) (by omega))
        (bound_of_lt (d := ds + 5) (k := 2) (by omega))
        (liftVarPow_wellScoped hb 5) (liftVarPow_wellScoped hdv 5)
        (liftVarPow_wellScoped hx 5) (bound_of_lt (d := ds + 5) (k := 1) (by omega)))
      (toMK_wellScoped (towerTupleAtF_wellScoped
        (bound_of_lt (d := ds + 5) (k := 3) (by omega))
        (bound_of_lt (d := ds + 5) (k := 2) (by omega))
        (liftVarPow_wellScoped hb 5) (liftVarPow_wellScoped hdv 5)
        (liftVarPow_wellScoped hx 5) (bound_of_lt (d := ds + 5) (k := 1) (by omega))))
      A E5 cenvVal] at hTuple
    rw [eval_towerTupleAtF_iff h3 h2 (liftVarPow_wellScoped hb 5)
      (liftVarPow_wellScoped hdv 5) (liftVarPow_wellScoped hx 5) h1 A E5] at hTuple
    rw [hqcEv, hJcEv, evalVar_liftVarPow5_q hb _ A y qc Jc envP envPY senvVal,
      evalVar_liftVarPow5_q hdv _ A y qc Jc envP envPY senvVal,
      evalVar_liftVarPow5_q hx _ A y qc Jc envP envPY senvVal, hEnvPEv] at hTuple
    rw [mkeval_mc_iff trPred hC A E5 cenvVal, hqcEv] at hMc
    exact ⟨y, qc, Jc, envP, envPY, hMem, hSucc, hPairC, hPairS, hTuple, hMc⟩
  · rintro ⟨y, qc, Jc, envP, envPY, hMem, hSucc, hPairC, hPairS, hTuple, hMc⟩
    apply (mkeval_q_iff trPred A senvVal cenvVal).mpr
    refine ⟨y, ?_⟩
    let E1 : Fin (ds + 1) → ZFSet.{u} := pushEnv y senvVal
    apply (mkeval_q_iff trPred A E1 cenvVal).mpr
    refine ⟨qc, ?_⟩
    let E2 : Fin (ds + 2) → ZFSet.{u} := pushEnv qc E1
    apply (mkeval_q_iff trPred A E2 cenvVal).mpr
    refine ⟨Jc, ?_⟩
    let E3 : Fin (ds + 3) → ZFSet.{u} := pushEnv Jc E2
    apply (mkeval_q_iff trPred A E3 cenvVal).mpr
    refine ⟨envP, ?_⟩
    let E4 : Fin (ds + 4) → ZFSet.{u} := pushEnv envP E3
    apply (mkeval_q_iff trPred A E4 cenvVal).mpr
    refine ⟨envPY, ?_⟩
    let E5 : Fin (ds + 5) → ZFSet.{u} := pushEnv envPY E4
    apply (mkevalWith_proof_irrel trPred body hBodyW _ A E5 cenvVal).mp
    dsimp only [body]
    have h0 : WellScopedVar (ds + 5) (dbVar 0) = true :=
      bound_of_lt (d := ds + 5) (k := 0) (by omega)
    have h1 : WellScopedVar (ds + 5) (dbVar 1) = true :=
      bound_of_lt (d := ds + 5) (k := 1) (by omega)
    have h2 : WellScopedVar (ds + 5) (dbVar 2) = true :=
      bound_of_lt (d := ds + 5) (k := 2) (by omega)
    have h3 : WellScopedVar (ds + 5) (dbVar 3) = true :=
      bound_of_lt (d := ds + 5) (k := 3) (by omega)
    have h4 : WellScopedVar (ds + 5) (dbVar 4) = true :=
      bound_of_lt (d := ds + 5) (k := 4) (by omega)
    have hyEv : EvalVar (dbVar 4) h4 A E5 = y := by
      simp only [E5, E4, E3, E2, E1]; tower_evalVar
    have hqcEv : EvalVar (dbVar 3) h3 A E5 = qc := by
      simp only [E5, E4, E3, E2, E1]; tower_evalVar
    have hJcEv : EvalVar (dbVar 2) h2 A E5 = Jc := by
      simp only [E5, E4, E3, E2, E1]; tower_evalVar
    have hEnvPEv : EvalVar (dbVar 1) h1 A E5 = envP := by
      simp only [E5, E4, E3, E2, E1]; tower_evalVar
    have hEnvPYEv : EvalVar (dbVar 0) h0 A E5 = envPY := by
      simp only [E5, E4, E3, E2, E1]; tower_evalVar
    rw [mkeval_andMK_iff trPred A E5 cenvVal]
    constructor
    · rw [mkeval_m_iff trPred A E5 cenvVal, hyEv]
      exact hMem
    rw [mkeval_andMK_iff trPred A E5 cenvVal]
    constructor
    · apply (mkevalWith_toMK_iff trPred (succAt (dbVar 2) (liftVarPow 5 J))
        (succAt_wellScoped (bound_of_lt (d := ds + 5) (k := 2) (by omega))
          (liftVarPow_wellScoped hJ 5))
        (toMK_wellScoped (succAt_wellScoped (bound_of_lt (d := ds + 5) (k := 2) (by omega))
          (liftVarPow_wellScoped hJ 5))) A E5 cenvVal).mpr
      rw [eval_succAt_any h2 (liftVarPow_wellScoped hJ 5) A E5, hJcEv,
        evalVar_liftVarPow5_q hJ _ A y qc Jc envP envPY senvVal]
      exact hSucc
    rw [mkeval_andMK_iff trPred A E5 cenvVal]
    constructor
    · apply (mkevalWith_toMK_iff trPred (isPairAt (dbVar 1) (dbVar 0) (liftVarPow 5 cenv))
        (isPairAt_wellScoped (bound_of_lt (d := ds + 5) (k := 1) (by omega))
          (bound_of_lt (d := ds + 5) (k := 0) (by omega)) (liftVarPow_wellScoped hcenv 5))
        (toMK_wellScoped (isPairAt_wellScoped (bound_of_lt (d := ds + 5) (k := 1) (by omega))
          (bound_of_lt (d := ds + 5) (k := 0) (by omega))
          (liftVarPow_wellScoped hcenv 5))) A E5 cenvVal).mpr
      rw [eval_isPairAt_any h1 h0 (liftVarPow_wellScoped hcenv 5) A E5, hEnvPEv, hEnvPYEv,
        evalVar_liftVarPow5_q hcenv _ A y qc Jc envP envPY senvVal]
      exact hPairC
    rw [mkeval_andMK_iff trPred A E5 cenvVal]
    constructor
    · apply (mkevalWith_toMK_iff trPred (isPairAt (dbVar 0) (dbVar 4) (liftVarPow 5 senv))
        (isPairAt_wellScoped (bound_of_lt (d := ds + 5) (k := 0) (by omega))
          (bound_of_lt (d := ds + 5) (k := 4) (by omega)) (liftVarPow_wellScoped hsenv 5))
        (toMK_wellScoped (isPairAt_wellScoped (bound_of_lt (d := ds + 5) (k := 0) (by omega))
          (bound_of_lt (d := ds + 5) (k := 4) (by omega))
          (liftVarPow_wellScoped hsenv 5))) A E5 cenvVal).mpr
      rw [eval_isPairAt_any h0 h4 (liftVarPow_wellScoped hsenv 5) A E5, hEnvPYEv, hyEv,
        evalVar_liftVarPow5_q hsenv _ A y qc Jc envP envPY senvVal]
      exact hPairS
    rw [mkeval_andMK_iff trPred A E5 cenvVal]
    constructor
    · apply (mkevalWith_toMK_iff trPred
        (towerTupleAtF (dbVar 3) (dbVar 2) (liftVarPow 5 b) (liftVarPow 5 dv)
          (liftVarPow 5 x) (dbVar 1))
        (towerTupleAtF_wellScoped (bound_of_lt (d := ds + 5) (k := 3) (by omega))
          (bound_of_lt (d := ds + 5) (k := 2) (by omega))
          (liftVarPow_wellScoped hb 5) (liftVarPow_wellScoped hdv 5)
          (liftVarPow_wellScoped hx 5) (bound_of_lt (d := ds + 5) (k := 1) (by omega)))
        (toMK_wellScoped (towerTupleAtF_wellScoped
          (bound_of_lt (d := ds + 5) (k := 3) (by omega))
          (bound_of_lt (d := ds + 5) (k := 2) (by omega))
          (liftVarPow_wellScoped hb 5) (liftVarPow_wellScoped hdv 5)
          (liftVarPow_wellScoped hx 5) (bound_of_lt (d := ds + 5) (k := 1) (by omega))))
        A E5 cenvVal).mpr
      rw [eval_towerTupleAtF_iff h3 h2 (liftVarPow_wellScoped hb 5)
        (liftVarPow_wellScoped hdv 5) (liftVarPow_wellScoped hx 5) h1 A E5, hqcEv, hJcEv,
        evalVar_liftVarPow5_q hb _ A y qc Jc envP envPY senvVal,
        evalVar_liftVarPow5_q hdv _ A y qc Jc envP envPY senvVal,
        evalVar_liftVarPow5_q hx _ A y qc Jc envP envPY senvVal, hEnvPEv]
      exact hTuple
    · rw [mkeval_mc_iff trPred hC A E5 cenvVal, hqcEv]
      exact hMc

def setClauseQBody (T_idx : Index)
    (q J a dv x env senv cenv b : Var) : MKFormula :=
  impMK (setSatGuardMK q J a dv x env senv cenv)
    (impMK (Formula.toMK (tagPairAt a 5 b))
      (iffMK (.mc q T_idx) (setQExistsMK T_idx J b dv x senv cenv)))

def setClauseQ (T_idx : Index) : MKFormula :=
  allMKN 9 (setClauseQBody T_idx (dbVar 8) (dbVar 7) (dbVar 6) (dbVar 5)
    (dbVar 4) (dbVar 3) (dbVar 2) (dbVar 1) (dbVar 0))

theorem setClauseQ_wellScoped {ds dc : ℕ} {T_idx : Index}
    (hC : T_idx.toNat < dc) :
    MKFormula.WellScoped ds dc (setClauseQ T_idx) = true := by
  unfold setClauseQ
  apply allMKN_wellScoped
  unfold setClauseQBody
  have h0 : WellScopedVar (ds + 9) (dbVar 0) = true := bound_of_lt (d := ds + 9) (k := 0) (by omega)
  have h1 : WellScopedVar (ds + 9) (dbVar 1) = true := bound_of_lt (d := ds + 9) (k := 1) (by omega)
  have h2 : WellScopedVar (ds + 9) (dbVar 2) = true := bound_of_lt (d := ds + 9) (k := 2) (by omega)
  have h3 : WellScopedVar (ds + 9) (dbVar 3) = true := bound_of_lt (d := ds + 9) (k := 3) (by omega)
  have h4 : WellScopedVar (ds + 9) (dbVar 4) = true := bound_of_lt (d := ds + 9) (k := 4) (by omega)
  have h5 : WellScopedVar (ds + 9) (dbVar 5) = true := bound_of_lt (d := ds + 9) (k := 5) (by omega)
  have h6 : WellScopedVar (ds + 9) (dbVar 6) = true := bound_of_lt (d := ds + 9) (k := 6) (by omega)
  have h7 : WellScopedVar (ds + 9) (dbVar 7) = true := bound_of_lt (d := ds + 9) (k := 7) (by omega)
  have h8 : WellScopedVar (ds + 9) (dbVar 8) = true := bound_of_lt (d := ds + 9) (k := 8) (by omega)
  apply impMK_wellScoped
  · exact setSatGuardMK_wellScoped h8 h7 h6 h5 h4 h3 h2 h1
  apply impMK_wellScoped
  · exact toMK_wellScoped (tagPairAt_wellScoped 5 h6 h0)
  apply iffMK_wellScoped
  · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h8, hC⟩
  · exact setQExistsMK_wellScoped hC h7 h0 h5 h4 h2 h1

set_option maxHeartbeats 2600000 in
-- The reflected existential clause combines the child helper and clause guard.
theorem mkeval_setClauseQ_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {T_idx : Index} (hC : T_idx.toNat < dc)
    (A : ZFSet.{u}) (senv0 : Fin ds → ZFSet.{u})
    (cenv0 : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped ds dc (setClauseQ T_idx) = true} :
    MKEvalWith trPred (setClauseQ T_idx) h A senv0 cenv0 ↔
      ∀ (q J a dv x env senv cenv b : ZFSet.{u}) (dS dC : ℕ),
        SetSatGuard q J a dv x env senv cenv dS dC →
        a = ZFSet.pair (vnNat.{u} 5) b →
        (cenv0 ⟨T_idx.toNat, hC⟩ q ↔
          ∃ (y qc Jc envP envPY : ZFSet.{u}),
            y ∈ A ∧ Jc = J ∪ {J} ∧ envP = ZFSet.pair envPY cenv ∧
              envPY = ZFSet.pair y senv ∧
              qc = TowerTupleSet.{u} Jc b dv x envP ∧ cenv0 ⟨T_idx.toNat, hC⟩ qc) := by
  unfold setClauseQ at h ⊢
  simp only [allMKN] at h ⊢
  constructor
  · intro hE q J a dv x env senv cenv b dS dC hg hshape
    let E9 : Fin (ds + 9) → ZFSet.{u} :=
      pushEnv b (pushEnv cenv (pushEnv senv (pushEnv env (pushEnv x (pushEnv dv
        (pushEnv a (pushEnv J (pushEnv q senv0))))))))
    have h0 : WellScopedVar (ds + 9) (dbVar 0) = true := bound_of_lt (d := ds + 9) (k := 0) (by omega)
    have h1 : WellScopedVar (ds + 9) (dbVar 1) = true := bound_of_lt (d := ds + 9) (k := 1) (by omega)
    have h2 : WellScopedVar (ds + 9) (dbVar 2) = true := bound_of_lt (d := ds + 9) (k := 2) (by omega)
    have h3 : WellScopedVar (ds + 9) (dbVar 3) = true := bound_of_lt (d := ds + 9) (k := 3) (by omega)
    have h4 : WellScopedVar (ds + 9) (dbVar 4) = true := bound_of_lt (d := ds + 9) (k := 4) (by omega)
    have h5 : WellScopedVar (ds + 9) (dbVar 5) = true := bound_of_lt (d := ds + 9) (k := 5) (by omega)
    have h6 : WellScopedVar (ds + 9) (dbVar 6) = true := bound_of_lt (d := ds + 9) (k := 6) (by omega)
    have h7 : WellScopedVar (ds + 9) (dbVar 7) = true := bound_of_lt (d := ds + 9) (k := 7) (by omega)
    have h8 : WellScopedVar (ds + 9) (dbVar 8) = true := bound_of_lt (d := ds + 9) (k := 8) (by omega)
    have hqEv : EvalVar (dbVar 8) h8 A E9 = q := by simp only [E9]; tower_evalVar
    have hJEv : EvalVar (dbVar 7) h7 A E9 = J := by simp only [E9]; tower_evalVar
    have hAEv : EvalVar (dbVar 6) h6 A E9 = a := by simp only [E9]; tower_evalVar
    have hDvEv : EvalVar (dbVar 5) h5 A E9 = dv := by simp only [E9]; tower_evalVar
    have hXEv : EvalVar (dbVar 4) h4 A E9 = x := by simp only [E9]; tower_evalVar
    have hEnvEv : EvalVar (dbVar 3) h3 A E9 = env := by simp only [E9]; tower_evalVar
    have hSenvEv : EvalVar (dbVar 2) h2 A E9 = senv := by simp only [E9]; tower_evalVar
    have hCenvEv : EvalVar (dbVar 1) h1 A E9 = cenv := by simp only [E9]; tower_evalVar
    have hBEv : EvalVar (dbVar 0) h0 A E9 = b := by simp only [E9]; tower_evalVar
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
    change MKEvalWith trPred (setClauseQBody T_idx (dbVar 8) (dbVar 7) (dbVar 6)
      (dbVar 5) (dbVar 4) (dbVar 3) (dbVar 2) (dbVar 1) (dbVar 0)) _ A E9 cenv0 at hE
    unfold setClauseQBody at hE
    rw [mkeval_impMK_iff trPred A E9 cenv0] at hE
    rw [mkeval_impMK_iff trPred A E9 cenv0] at hE
    rcases hg with ⟨hgq,hgJ,hgDv,hgEnv,hgPreS,hgPreC⟩
    have hGuardM : MKEvalWith trPred
        (setSatGuardMK (dbVar 8) (dbVar 7) (dbVar 6) (dbVar 5)
          (dbVar 4) (dbVar 3) (dbVar 2) (dbVar 1))
        (setSatGuardMK_wellScoped h8 h7 h6 h5 h4 h3 h2 h1) A E9 cenv0 := by
      apply (mkeval_setSatGuardMK_iff trPred h8 h7 h6 h5 h4 h3 h2 h1 A E9 cenv0).mpr
      refine ⟨dS, dC, ?_⟩
      simpa only [hqEv,hJEv,hAEv,hDvEv,hXEv,hEnvEv,hSenvEv,hCenvEv] using
        (show SetSatGuard q J a dv x env senv cenv dS dC from ⟨hgq,hgJ,hgDv,hgEnv,hgPreS,hgPreC⟩)
    have hShapeM : MKEvalWith trPred (Formula.toMK (tagPairAt (dbVar 6) 5 (dbVar 0)))
        (toMK_wellScoped (tagPairAt_wellScoped 5 h6 h0)) A E9 cenv0 := by
      apply (mkevalWith_toMK_iff trPred (tagPairAt (dbVar 6) 5 (dbVar 0))
        (tagPairAt_wellScoped 5 h6 h0)
        (toMK_wellScoped (tagPairAt_wellScoped 5 h6 h0)) A E9 cenv0).mpr
      rw [eval_tagPairAt_any 5 h6 h0 A E9]
      simpa only [hAEv,hBEv] using hshape
    have hCon := hE hGuardM hShapeM
    have hmcW : MKFormula.WellScoped (ds + 9) dc (.mc (dbVar 8) T_idx) = true := by
      simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h8, hC⟩
    have hexW := setQExistsMK_wellScoped (ds := ds + 9) (dc := dc) hC h7 h0 h5 h4 h2 h1
    rw [mkevalWith_proof_irrel trPred
      (iffMK (.mc (dbVar 8) T_idx) (setQExistsMK T_idx (dbVar 7) (dbVar 0) (dbVar 5)
        (dbVar 4) (dbVar 2) (dbVar 1))) _ (iffMK_wellScoped hmcW hexW) A E9 cenv0] at hCon
    rw [mkeval_iffMK_iff (φ := .mc (dbVar 8) T_idx)
      (ψ := setQExistsMK T_idx (dbVar 7) (dbVar 0) (dbVar 5) (dbVar 4) (dbVar 2) (dbVar 1))
      trPred hmcW hexW A E9 cenv0] at hCon
    rw [mkeval_mc_iff trPred hC A E9 cenv0,
      mkeval_setQExistsMK_iff trPred hC h7 h0 h5 h4 h2 h1 A E9 cenv0,
      hqEv, hJEv, hBEv, hDvEv, hXEv, hSenvEv, hCenvEv] at hCon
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
    let E9 : Fin (ds + 9) → ZFSet.{u} :=
      pushEnv b (pushEnv cenv (pushEnv senv (pushEnv env (pushEnv x (pushEnv dv
        (pushEnv a (pushEnv J (pushEnv q senv0))))))))
    change MKEvalWith trPred (setClauseQBody T_idx (dbVar 8) (dbVar 7) (dbVar 6)
      (dbVar 5) (dbVar 4) (dbVar 3) (dbVar 2) (dbVar 1) (dbVar 0)) _ A E9 cenv0
    have h0 : WellScopedVar (ds + 9) (dbVar 0) = true := bound_of_lt (d := ds + 9) (k := 0) (by omega)
    have h1 : WellScopedVar (ds + 9) (dbVar 1) = true := bound_of_lt (d := ds + 9) (k := 1) (by omega)
    have h2 : WellScopedVar (ds + 9) (dbVar 2) = true := bound_of_lt (d := ds + 9) (k := 2) (by omega)
    have h3 : WellScopedVar (ds + 9) (dbVar 3) = true := bound_of_lt (d := ds + 9) (k := 3) (by omega)
    have h4 : WellScopedVar (ds + 9) (dbVar 4) = true := bound_of_lt (d := ds + 9) (k := 4) (by omega)
    have h5 : WellScopedVar (ds + 9) (dbVar 5) = true := bound_of_lt (d := ds + 9) (k := 5) (by omega)
    have h6 : WellScopedVar (ds + 9) (dbVar 6) = true := bound_of_lt (d := ds + 9) (k := 6) (by omega)
    have h7 : WellScopedVar (ds + 9) (dbVar 7) = true := bound_of_lt (d := ds + 9) (k := 7) (by omega)
    have h8 : WellScopedVar (ds + 9) (dbVar 8) = true := bound_of_lt (d := ds + 9) (k := 8) (by omega)
    have hqEv : EvalVar (dbVar 8) h8 A E9 = q := by simp only [E9]; tower_evalVar
    have hJEv : EvalVar (dbVar 7) h7 A E9 = J := by simp only [E9]; tower_evalVar
    have hAEv : EvalVar (dbVar 6) h6 A E9 = a := by simp only [E9]; tower_evalVar
    have hDvEv : EvalVar (dbVar 5) h5 A E9 = dv := by simp only [E9]; tower_evalVar
    have hXEv : EvalVar (dbVar 4) h4 A E9 = x := by simp only [E9]; tower_evalVar
    have hEnvEv : EvalVar (dbVar 3) h3 A E9 = env := by simp only [E9]; tower_evalVar
    have hSenvEv : EvalVar (dbVar 2) h2 A E9 = senv := by simp only [E9]; tower_evalVar
    have hCenvEv : EvalVar (dbVar 1) h1 A E9 = cenv := by simp only [E9]; tower_evalVar
    have hBEv : EvalVar (dbVar 0) h0 A E9 = b := by simp only [E9]; tower_evalVar
    unfold setClauseQBody
    rw [mkeval_impMK_iff trPred A E9 cenv0]
    rw [mkeval_impMK_iff trPred A E9 cenv0]
    have hmcW : MKFormula.WellScoped (ds + 9) dc (.mc (dbVar 8) T_idx) = true := by
      simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h8, hC⟩
    have hexW := setQExistsMK_wellScoped (ds := ds + 9) (dc := dc) hC h7 h0 h5 h4 h2 h1
    rw [mkeval_iffMK_iff (φ := .mc (dbVar 8) T_idx)
      (ψ := setQExistsMK T_idx (dbVar 7) (dbVar 0) (dbVar 5) (dbVar 4) (dbVar 2) (dbVar 1))
      trPred hmcW hexW A E9 cenv0]
    rw [mkeval_mc_iff trPred hC A E9 cenv0,
      mkeval_setQExistsMK_iff trPred hC h7 h0 h5 h4 h2 h1 A E9 cenv0,
      hqEv, hJEv, hBEv, hDvEv, hXEv, hSenvEv, hCenvEv]
    rw [mkeval_setSatGuardMK_iff trPred h8 h7 h6 h5 h4 h3 h2 h1 A E9 cenv0]
    rw [mkevalWith_toMK_iff trPred (tagPairAt (dbVar 6) 5 (dbVar 0))
      (tagPairAt_wellScoped 5 h6 h0) (toMK_wellScoped (tagPairAt_wellScoped 5 h6 h0))
      A E9 cenv0]
    rw [eval_tagPairAt_any 5 h6 h0 A E9, hAEv, hBEv]
    intro hg hshape
    rcases hg with ⟨dS, dC, hg⟩
    rcases hg with ⟨hgq,hgJ,hgDv,hgEnv,hgPreS,hgPreC⟩
    have hg' : SetSatGuard q J a dv x env senv cenv dS dC := by
      simpa only [hqEv,hJEv,hAEv,hDvEv,hXEv,hEnvEv,hSenvEv,hCenvEv] using
        (show SetSatGuard (EvalVar (dbVar 8) h8 A E9)
            (EvalVar (dbVar 7) h7 A E9) (EvalVar (dbVar 6) h6 A E9)
            (EvalVar (dbVar 5) h5 A E9) (EvalVar (dbVar 4) h4 A E9)
            (EvalVar (dbVar 3) h3 A E9) (EvalVar (dbVar 2) h2 A E9)
            (EvalVar (dbVar 1) h1 A E9) dS dC from
          ⟨hgq,hgJ,hgDv,hgEnv,hgPreS,hgPreC⟩)
    exact hR q J a dv x env senv cenv b dS dC hg' hshape

end SeventhDay
