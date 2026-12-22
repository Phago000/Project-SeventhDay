/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.MKMirrorTowerClauseQ

/-! Evaluation lemmas for the truth-jump clause of the truth-tower class. -/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
set_option linter.style.longLine false
set_option linter.longDeclaration false

def towerValidTargetMK (valU dz j0 : Var) : MKFormula :=
  orMK (andMK (Formula.toMK (zeroAt j0)) (memW0At valU dz))
    (andMK (notMK (Formula.toMK (zeroAt j0))) (memW1At valU dz))

theorem towerValidTargetMK_wellScoped {ds dc : ℕ} {valU dz j0 : Var}
    (hV : WellScopedVar ds valU = true) (hDz : WellScopedVar ds dz = true)
    (hJ0 : WellScopedVar ds j0 = true) :
    MKFormula.WellScoped ds dc (towerValidTargetMK valU dz j0) = true := by
  unfold towerValidTargetMK
  apply orMK_wellScoped
  · apply andMK_wellScoped
    · exact toMK_wellScoped (zeroAt_wellScoped hJ0)
    · exact memW0At_wellScoped hV hDz
  · apply andMK_wellScoped
    · apply notMK_wellScoped
      exact toMK_wellScoped (zeroAt_wellScoped hJ0)
    · exact memW1At_wellScoped hV hDz

theorem mkeval_towerValidTargetMK_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {valU dz j0 : Var}
    (hV : WellScopedVar ds valU = true) (hDz : WellScopedVar ds dz = true)
    (hJ0 : WellScopedVar ds j0 = true)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped ds dc (towerValidTargetMK valU dz j0) = true} :
    MKEvalWith trPred (towerValidTargetMK valU dz j0) h A senv cenv ↔
      ((EvalVar j0 hJ0 A senv = ∅ ∧
          MemW0 (EvalVar valU hV A senv) (EvalVar dz hDz A senv)) ∨
        (EvalVar j0 hJ0 A senv ≠ ∅ ∧
          MemW1 (EvalVar valU hV A senv) (EvalVar dz hDz A senv))) := by
  unfold towerValidTargetMK at h ⊢
  rw [mkeval_orMK_iff trPred A senv cenv]
  constructor
  · rintro (h0 | h1)
    · left
      rw [mkeval_andMK_iff trPred A senv cenv] at h0
      rcases h0 with ⟨hz, hm⟩
      have hzv := (eval_zeroAt_any hJ0 A senv).mp
        ((mkevalWith_toMK_iff trPred (zeroAt j0) (zeroAt_wellScoped hJ0)
          (toMK_wellScoped (zeroAt_wellScoped hJ0)) A senv cenv).mp hz)
      exact ⟨hzv, (mkeval_memW0At_iff trPred hV hDz A senv cenv).mp hm⟩
    · right
      rw [mkeval_andMK_iff trPred A senv cenv] at h1
      rcases h1 with ⟨hnz, hm⟩
      have hnz' := (mkeval_notMK_iff trPred A senv cenv).mp hnz
      constructor
      · intro hzEq
        apply hnz'
        apply (mkevalWith_toMK_iff trPred (zeroAt j0) (zeroAt_wellScoped hJ0)
          (toMK_wellScoped (zeroAt_wellScoped hJ0)) A senv cenv).mpr
        exact (eval_zeroAt_any hJ0 A senv).mpr hzEq
      · exact (mkeval_memW1At_iff trPred hV hDz A senv cenv).mp hm
  · rintro (⟨hz, hm⟩ | ⟨hnz, hm⟩)
    · left
      apply (mkeval_andMK_iff trPred A senv cenv).mpr
      constructor
      · apply (mkevalWith_toMK_iff trPred (zeroAt j0) (zeroAt_wellScoped hJ0)
          (toMK_wellScoped (zeroAt_wellScoped hJ0)) A senv cenv).mpr
        exact (eval_zeroAt_any hJ0 A senv).mpr hz
      · exact (mkeval_memW0At_iff trPred hV hDz A senv cenv).mpr hm
    · right
      apply (mkeval_andMK_iff trPred A senv cenv).mpr
      constructor
      · apply (mkeval_notMK_iff trPred A senv cenv).mpr
        intro hE
        have hzEq := (eval_zeroAt_any hJ0 A senv).mp
          ((mkevalWith_toMK_iff trPred (zeroAt j0) (zeroAt_wellScoped hJ0)
            (toMK_wellScoped (zeroAt_wellScoped hJ0)) A senv cenv).mp hE)
        exact hnz hzEq
      · exact (mkeval_memW1At_iff trPred hV hDz A senv cenv).mpr hm

def towerTrGuardMK (J a dv j0 : Var) : MKFormula :=
  andMK (Formula.toMK (isFiniteOrdAt J))
    (andMK (Formula.toMK (succAt J j0))
      (andMK (notMK (Formula.toMK (zeroAt J))) (memW1At a dv)))

theorem towerTrGuardMK_wellScoped {ds dc : ℕ} {J a dv j0 : Var}
    (hJ : WellScopedVar ds J = true) (ha : WellScopedVar ds a = true)
    (hd : WellScopedVar ds dv = true) (hj0 : WellScopedVar ds j0 = true) :
    MKFormula.WellScoped ds dc (towerTrGuardMK J a dv j0) = true := by
  unfold towerTrGuardMK
  apply andMK_wellScoped
  · exact toMK_wellScoped (isFiniteOrdAt_wellScoped hJ)
  apply andMK_wellScoped
  · exact toMK_wellScoped (succAt_wellScoped hJ hj0)
  apply andMK_wellScoped
  · apply notMK_wellScoped
    exact toMK_wellScoped (zeroAt_wellScoped hJ)
  · exact memW1At_wellScoped ha hd

theorem mkeval_towerTrGuardMK_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {J a dv j0 : Var}
    (hJ : WellScopedVar ds J = true) (ha : WellScopedVar ds a = true)
    (hd : WellScopedVar ds dv = true) (hj0 : WellScopedVar ds j0 = true)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped ds dc (towerTrGuardMK J a dv j0) = true} :
    MKEvalWith trPred (towerTrGuardMK J a dv j0) h A senv cenv ↔
      (∃ m : ℕ, EvalVar J hJ A senv = vnNat.{u} m) ∧
        EvalVar J hJ A senv = EvalVar j0 hj0 A senv ∪ {EvalVar j0 hj0 A senv} ∧
        EvalVar J hJ A senv ≠ ∅ ∧
        MemW1 (EvalVar a ha A senv) (EvalVar dv hd A senv) := by
  unfold towerTrGuardMK at h ⊢
  rw [mkeval_andMK_iff trPred A senv cenv]
  constructor
  · rintro ⟨hf, hrest⟩
    have hf' := (mkevalWith_toMK_iff trPred (isFiniteOrdAt J) (isFiniteOrdAt_wellScoped hJ)
      (toMK_wellScoped (isFiniteOrdAt_wellScoped hJ)) A senv cenv).mp hf
    rw [mkeval_andMK_iff trPred A senv cenv] at hrest
    rcases hrest with ⟨hs, hrest2⟩
    rw [mkeval_andMK_iff trPred A senv cenv] at hrest2
    rcases hrest2 with ⟨hnz, hm⟩
    have hs' := (eval_succAt_any hJ hj0 A senv).mp
      ((mkevalWith_toMK_iff trPred (succAt J j0) (succAt_wellScoped hJ hj0)
        (toMK_wellScoped (succAt_wellScoped hJ hj0)) A senv cenv).mp hs)
    have hnz' := (mkeval_notMK_iff trPred A senv cenv).mp hnz
    refine ⟨(eval_isFiniteOrdAt_any hJ A senv).mp hf', hs', ?_,
      (mkeval_memW1At_iff trPred ha hd A senv cenv).mp hm⟩
    intro hzEq
    apply hnz'
    apply (mkevalWith_toMK_iff trPred (zeroAt J) (zeroAt_wellScoped hJ)
      (toMK_wellScoped (zeroAt_wellScoped hJ)) A senv cenv).mpr
    exact (eval_zeroAt_any hJ A senv).mpr hzEq
  · rintro ⟨hfin, hsucc, hnz, hm⟩
    constructor
    · apply (mkevalWith_toMK_iff trPred (isFiniteOrdAt J) (isFiniteOrdAt_wellScoped hJ)
        (toMK_wellScoped (isFiniteOrdAt_wellScoped hJ)) A senv cenv).mpr
      exact (eval_isFiniteOrdAt_any hJ A senv).mpr hfin
    apply (mkeval_andMK_iff trPred A senv cenv).mpr
    constructor
    · apply (mkevalWith_toMK_iff trPred (succAt J j0) (succAt_wellScoped hJ hj0)
        (toMK_wellScoped (succAt_wellScoped hJ hj0)) A senv cenv).mpr
      exact (eval_succAt_any hJ hj0 A senv).mpr hsucc
    apply (mkeval_andMK_iff trPred A senv cenv).mpr
    constructor
    · apply (mkeval_notMK_iff trPred A senv cenv).mpr
      intro hE
      have hzEq := (eval_zeroAt_any hJ A senv).mp
        ((mkevalWith_toMK_iff trPred (zeroAt J) (zeroAt_wellScoped hJ)
          (toMK_wellScoped (zeroAt_wellScoped hJ)) A senv cenv).mp hE)
      exact hnz hzEq
    · exact (mkeval_memW1At_iff trPred ha hd A senv cenv).mpr hm

def towerClauseTrBody (T_idx : Index)
    (q j0 J a dv x env u v valU valV dz ez qlow : Var) : MKFormula :=
  impMK (Formula.toMK (towerTupleAtF q J a dv x env))
    (impMK (andMK (towerTrGuardMK J a dv j0) (envPrefixAt env dv))
      (impMK (Formula.toMK (tripleTagAt a 5 u v))
        (impMK (Formula.toMK (evalTermAt u x env valU))
          (impMK (Formula.toMK (evalTermAt v x env valV))
            (impMK (Formula.toMK (zeroAt dz))
              (impMK (Formula.toMK (zeroAt ez))
                (impMK (Formula.toMK (towerTupleAtF qlow j0 valU dz valV ez))
                  (andMK
                    (impMK (.mc q T_idx)
                      (andMK (towerValidTargetMK valU dz j0) (.mc qlow T_idx)))
                    (impMK (andMK (towerValidTargetMK valU dz j0) (.mc qlow T_idx))
                      (.mc q T_idx))))))))))

def towerClauseTr (T_idx : Index) : MKFormula :=
  allMKN 14 (towerClauseTrBody T_idx (dbVar 13) (dbVar 12) (dbVar 11)
    (dbVar 10) (dbVar 9) (dbVar 8) (dbVar 7) (dbVar 6) (dbVar 5)
    (dbVar 4) (dbVar 3) (dbVar 2) (dbVar 1) (dbVar 0))

theorem towerClauseTr_wellScoped {ds dc : ℕ} {T_idx : Index}
    (hC : T_idx.toNat < dc) :
    MKFormula.WellScoped ds dc (towerClauseTr T_idx) = true := by
  unfold towerClauseTr
  apply allMKN_wellScoped
  unfold towerClauseTrBody
  have h13 : WellScopedVar (ds + 14) (dbVar 13) = true := bound_of_lt (d := ds + 14) (k := 13) (by omega)
  have h12 : WellScopedVar (ds + 14) (dbVar 12) = true := bound_of_lt (d := ds + 14) (k := 12) (by omega)
  have h11 : WellScopedVar (ds + 14) (dbVar 11) = true := bound_of_lt (d := ds + 14) (k := 11) (by omega)
  have h10 : WellScopedVar (ds + 14) (dbVar 10) = true := bound_of_lt (d := ds + 14) (k := 10) (by omega)
  have h9 : WellScopedVar (ds + 14) (dbVar 9) = true := bound_of_lt (d := ds + 14) (k := 9) (by omega)
  have h8 : WellScopedVar (ds + 14) (dbVar 8) = true := bound_of_lt (d := ds + 14) (k := 8) (by omega)
  have h7 : WellScopedVar (ds + 14) (dbVar 7) = true := bound_of_lt (d := ds + 14) (k := 7) (by omega)
  have h6 : WellScopedVar (ds + 14) (dbVar 6) = true := bound_of_lt (d := ds + 14) (k := 6) (by omega)
  have h5 : WellScopedVar (ds + 14) (dbVar 5) = true := bound_of_lt (d := ds + 14) (k := 5) (by omega)
  have h4 : WellScopedVar (ds + 14) (dbVar 4) = true := bound_of_lt (d := ds + 14) (k := 4) (by omega)
  have h3 : WellScopedVar (ds + 14) (dbVar 3) = true := bound_of_lt (d := ds + 14) (k := 3) (by omega)
  have h2 : WellScopedVar (ds + 14) (dbVar 2) = true := bound_of_lt (d := ds + 14) (k := 2) (by omega)
  have h1 : WellScopedVar (ds + 14) (dbVar 1) = true := bound_of_lt (d := ds + 14) (k := 1) (by omega)
  have h0 : WellScopedVar (ds + 14) (dbVar 0) = true := bound_of_lt (d := ds + 14) (k := 0) (by omega)
  apply impMK_wellScoped
  · exact toMK_wellScoped (towerTupleAtF_wellScoped h13 h11 h10 h9 h8 h7)
  apply impMK_wellScoped
  · apply andMK_wellScoped
    · exact towerTrGuardMK_wellScoped h11 h10 h9 h12
    · exact envPrefixAt_wellScoped h7 h9
  apply impMK_wellScoped
  · exact toMK_wellScoped (tripleTagAt_wellScoped 5 h10 h6 h5)
  apply impMK_wellScoped
  · exact toMK_wellScoped (evalTermAt_wellScoped h6 h8 h7 h4)
  apply impMK_wellScoped
  · exact toMK_wellScoped (evalTermAt_wellScoped h5 h8 h7 h3)
  apply impMK_wellScoped
  · exact toMK_wellScoped (zeroAt_wellScoped h2)
  apply impMK_wellScoped
  · exact toMK_wellScoped (zeroAt_wellScoped h1)
  apply impMK_wellScoped
  · exact toMK_wellScoped (towerTupleAtF_wellScoped h0 h12 h4 h2 h3 h1)
  apply andMK_wellScoped
  · apply impMK_wellScoped
    · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h13, hC⟩
    · apply andMK_wellScoped
      · exact towerValidTargetMK_wellScoped h4 h2 h12
      · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h0, hC⟩
  · apply impMK_wellScoped
    · apply andMK_wellScoped
      · exact towerValidTargetMK_wellScoped h4 h2 h12
      · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h0, hC⟩
    · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h13, hC⟩

set_option maxHeartbeats 4000000 in -- truth-jump clause evaluation needs elaboration headroom
theorem mkeval_towerClauseTr_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {T_idx : Index} (hC : T_idx.toNat < dc)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped ds dc (towerClauseTr T_idx) = true} :
    MKEvalWith trPred (towerClauseTr T_idx) h A senv cenv ↔
      ∀ (q j0 J a dv x env u v valU valV dz ez qlow : ZFSet.{u}),
        q = TowerTupleSet.{u} J a dv x env →
        ((∃ m : ℕ, J = vnNat.{u} m) ∧
          (J = j0 ∪ {j0} ∧ J ≠ ∅ ∧ MemW1 a dv)) ∧
          (∃ d : ℕ, dv = vnNat.{u} d ∧ EnvPrefixVal env d) →
        a = ZFSet.pair (vnNat.{u} 5) (ZFSet.pair u v) →
        TermCodeVal.{u} u x env valU →
        TermCodeVal.{u} v x env valV →
        dz = ∅ → ez = ∅ →
        qlow = TowerTupleSet.{u} j0 valU dz valV ez →
        (cenv ⟨T_idx.toNat, hC⟩ q ↔
          (((j0 = ∅ ∧ MemW0 valU dz) ∨ (j0 ≠ ∅ ∧ MemW1 valU dz)) ∧
            cenv ⟨T_idx.toNat, hC⟩ qlow)) := by
  unfold towerClauseTr at h ⊢
  simp only [allMKN] at h ⊢
  constructor
  · intro hE q j0 J a dv x env u v valU valV dz ez qlow
      hq hguard hshape htU htV hdz hez hlow
    let E10 : Fin (ds + 14) → ZFSet.{u} :=
      pushEnv qlow (pushEnv ez (pushEnv dz (pushEnv valV (pushEnv valU (pushEnv v
        (pushEnv u (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J
          (pushEnv j0 (pushEnv q senv)))))))))))))
    have h13 : WellScopedVar (ds + 14) (dbVar 13) = true := bound_of_lt (d := ds + 14) (k := 13) (by omega)
    have h12 : WellScopedVar (ds + 14) (dbVar 12) = true := bound_of_lt (d := ds + 14) (k := 12) (by omega)
    have h11 : WellScopedVar (ds + 14) (dbVar 11) = true := bound_of_lt (d := ds + 14) (k := 11) (by omega)
    have h10 : WellScopedVar (ds + 14) (dbVar 10) = true := bound_of_lt (d := ds + 14) (k := 10) (by omega)
    have h9 : WellScopedVar (ds + 14) (dbVar 9) = true := bound_of_lt (d := ds + 14) (k := 9) (by omega)
    have h8 : WellScopedVar (ds + 14) (dbVar 8) = true := bound_of_lt (d := ds + 14) (k := 8) (by omega)
    have h7 : WellScopedVar (ds + 14) (dbVar 7) = true := bound_of_lt (d := ds + 14) (k := 7) (by omega)
    have h6 : WellScopedVar (ds + 14) (dbVar 6) = true := bound_of_lt (d := ds + 14) (k := 6) (by omega)
    have h5 : WellScopedVar (ds + 14) (dbVar 5) = true := bound_of_lt (d := ds + 14) (k := 5) (by omega)
    have h4 : WellScopedVar (ds + 14) (dbVar 4) = true := bound_of_lt (d := ds + 14) (k := 4) (by omega)
    have h3 : WellScopedVar (ds + 14) (dbVar 3) = true := bound_of_lt (d := ds + 14) (k := 3) (by omega)
    have h2 : WellScopedVar (ds + 14) (dbVar 2) = true := bound_of_lt (d := ds + 14) (k := 2) (by omega)
    have h1 : WellScopedVar (ds + 14) (dbVar 1) = true := bound_of_lt (d := ds + 14) (k := 1) (by omega)
    have h0 : WellScopedVar (ds + 14) (dbVar 0) = true := bound_of_lt (d := ds + 14) (k := 0) (by omega)
    have hqEv : EvalVar (dbVar 13) h13 A E10 = q := by simp only [E10]; tower_evalVar
    have hJ0Ev : EvalVar (dbVar 12) h12 A E10 = j0 := by simp only [E10]; tower_evalVar
    have hJEv : EvalVar (dbVar 11) h11 A E10 = J := by simp only [E10]; tower_evalVar
    have hAEv : EvalVar (dbVar 10) h10 A E10 = a := by simp only [E10]; tower_evalVar
    have hDvEv : EvalVar (dbVar 9) h9 A E10 = dv := by simp only [E10]; tower_evalVar
    have hXEv : EvalVar (dbVar 8) h8 A E10 = x := by simp only [E10]; tower_evalVar
    have hEnvEv : EvalVar (dbVar 7) h7 A E10 = env := by simp only [E10]; tower_evalVar
    have hUEv : EvalVar (dbVar 6) h6 A E10 = u := by simp only [E10]; tower_evalVar
    have hVEv : EvalVar (dbVar 5) h5 A E10 = v := by simp only [E10]; tower_evalVar
    have hValUEv : EvalVar (dbVar 4) h4 A E10 = valU := by simp only [E10]; tower_evalVar
    have hValVEv : EvalVar (dbVar 3) h3 A E10 = valV := by simp only [E10]; tower_evalVar
    have hDzEv : EvalVar (dbVar 2) h2 A E10 = dz := by simp only [E10]; tower_evalVar
    have hEzEv : EvalVar (dbVar 1) h1 A E10 = ez := by simp only [E10]; tower_evalVar
    have hQlowEv : EvalVar (dbVar 0) h0 A E10 = qlow := by simp only [E10]; tower_evalVar
    rw [mkeval_allMK_iff trPred A senv cenv] at hE
    have hE := hE q
    rw [mkeval_allMK_iff trPred A (pushEnv q senv) cenv] at hE
    have hE := hE j0
    rw [mkeval_allMK_iff trPred A (pushEnv j0 (pushEnv q senv)) cenv] at hE
    have hE := hE J
    rw [mkeval_allMK_iff trPred A (pushEnv J (pushEnv j0 (pushEnv q senv))) cenv] at hE
    have hE := hE a
    rw [mkeval_allMK_iff trPred A (pushEnv a (pushEnv J (pushEnv j0 (pushEnv q senv)))) cenv] at hE
    have hE := hE dv
    rw [mkeval_allMK_iff trPred A (pushEnv dv (pushEnv a (pushEnv J (pushEnv j0 (pushEnv q senv))))) cenv] at hE
    have hE := hE x
    rw [mkeval_allMK_iff trPred A (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv j0 (pushEnv q senv)))))) cenv] at hE
    have hE := hE env
    rw [mkeval_allMK_iff trPred A (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv j0 (pushEnv q senv))))))) cenv] at hE
    have hE := hE u
    rw [mkeval_allMK_iff trPred A (pushEnv u (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv j0 (pushEnv q senv)))))))) cenv] at hE
    have hE := hE v
    rw [mkeval_allMK_iff trPred A (pushEnv v (pushEnv u (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv j0 (pushEnv q senv))))))))) cenv] at hE
    have hE := hE valU
    rw [mkeval_allMK_iff trPred A (pushEnv valU (pushEnv v (pushEnv u (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv j0 (pushEnv q senv)))))))))) cenv] at hE
    have hE := hE valV
    rw [mkeval_allMK_iff trPred A (pushEnv valV (pushEnv valU (pushEnv v (pushEnv u (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv j0 (pushEnv q senv))))))))))) cenv] at hE
    have hE := hE dz
    rw [mkeval_allMK_iff trPred A (pushEnv dz (pushEnv valV (pushEnv valU (pushEnv v (pushEnv u (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv j0 (pushEnv q senv)))))))))))) cenv] at hE
    have hE := hE ez
    rw [mkeval_allMK_iff trPred A (pushEnv ez (pushEnv dz (pushEnv valV (pushEnv valU (pushEnv v (pushEnv u (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv j0 (pushEnv q senv))))))))))))) cenv] at hE
    have hE := hE qlow
    change MKEvalWith trPred (towerClauseTrBody T_idx (dbVar 13) (dbVar 12) (dbVar 11)
      (dbVar 10) (dbVar 9) (dbVar 8) (dbVar 7) (dbVar 6) (dbVar 5)
      (dbVar 4) (dbVar 3) (dbVar 2) (dbVar 1) (dbVar 0)) _ A E10 cenv at hE
    unfold towerClauseTrBody at hE
    rw [mkeval_impMK_iff trPred A E10 cenv] at hE
    rw [mkeval_impMK_iff trPred A E10 cenv] at hE
    rw [mkeval_impMK_iff trPred A E10 cenv] at hE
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
    rw [mkeval_towerValidTargetMK_iff trPred h4 h2 h12 A E10 cenv] at hE
    rw [hqEv, hQlowEv, hJ0Ev, hValUEv, hDzEv] at hE
    have hTupleM : MKEvalWith trPred
        (Formula.toMK (towerTupleAtF (dbVar 13) (dbVar 11) (dbVar 10) (dbVar 9) (dbVar 8) (dbVar 7)))
        (toMK_wellScoped (towerTupleAtF_wellScoped h13 h11 h10 h9 h8 h7)) A E10 cenv := by
      apply (mkevalWith_toMK_iff trPred
        (towerTupleAtF (dbVar 13) (dbVar 11) (dbVar 10) (dbVar 9) (dbVar 8) (dbVar 7))
        (towerTupleAtF_wellScoped h13 h11 h10 h9 h8 h7)
        (toMK_wellScoped (towerTupleAtF_wellScoped h13 h11 h10 h9 h8 h7)) A E10 cenv).mpr
      rw [eval_towerTupleAtF_iff h13 h11 h10 h9 h8 h7]
      simpa only [hqEv, hJEv, hAEv, hDvEv, hXEv, hEnvEv] using hq
    have hGuardOld : MKEvalWith trPred (towerTrGuardMK (dbVar 11) (dbVar 10) (dbVar 9) (dbVar 12))
        (towerTrGuardMK_wellScoped h11 h10 h9 h12) A E10 cenv := by
      apply (mkeval_towerTrGuardMK_iff trPred h11 h10 h9 h12 A E10 cenv).mpr
      simpa only [hJEv, hJ0Ev, hAEv, hDvEv] using hguard.1
    have hGuardEnv : MKEvalWith trPred (envPrefixAt (dbVar 7) (dbVar 9))
        (envPrefixAt_wellScoped h7 h9) A E10 cenv := by
      apply (mkeval_envPrefixAt_iff trPred h7 h9 A E10 cenv).mpr
      simpa only [hDvEv, hEnvEv] using hguard.2
    have hGuardM := And.intro hGuardOld hGuardEnv
    have hShapeM : MKEvalWith trPred (Formula.toMK (tripleTagAt (dbVar 10) 5 (dbVar 6) (dbVar 5)))
        (toMK_wellScoped (tripleTagAt_wellScoped 5 h10 h6 h5)) A E10 cenv := by
      apply (mkevalWith_toMK_iff trPred (tripleTagAt (dbVar 10) 5 (dbVar 6) (dbVar 5))
        (tripleTagAt_wellScoped 5 h10 h6 h5)
        (toMK_wellScoped (tripleTagAt_wellScoped 5 h10 h6 h5)) A E10 cenv).mpr
      rw [eval_tripleTagAt_any 5 h10 h6 h5 A E10]
      simpa only [hAEv, hUEv, hVEv] using hshape
    have hTermUM : MKEvalWith trPred (Formula.toMK (evalTermAt (dbVar 6) (dbVar 8) (dbVar 7) (dbVar 4)))
        (toMK_wellScoped (evalTermAt_wellScoped h6 h8 h7 h4)) A E10 cenv := by
      apply (mkevalWith_toMK_iff trPred (evalTermAt (dbVar 6) (dbVar 8) (dbVar 7) (dbVar 4))
        (evalTermAt_wellScoped h6 h8 h7 h4)
        (toMK_wellScoped (evalTermAt_wellScoped h6 h8 h7 h4)) A E10 cenv).mpr
      rw [eval_evalTermAt_iff_graph h6 h8 h7 h4 A E10]
      simpa only [hUEv, hXEv, hEnvEv, hValUEv] using htU
    have hTermVM : MKEvalWith trPred (Formula.toMK (evalTermAt (dbVar 5) (dbVar 8) (dbVar 7) (dbVar 3)))
        (toMK_wellScoped (evalTermAt_wellScoped h5 h8 h7 h3)) A E10 cenv := by
      apply (mkevalWith_toMK_iff trPred (evalTermAt (dbVar 5) (dbVar 8) (dbVar 7) (dbVar 3))
        (evalTermAt_wellScoped h5 h8 h7 h3)
        (toMK_wellScoped (evalTermAt_wellScoped h5 h8 h7 h3)) A E10 cenv).mpr
      rw [eval_evalTermAt_iff_graph h5 h8 h7 h3 A E10]
      simpa only [hVEv, hXEv, hEnvEv, hValVEv] using htV
    have hDzM : MKEvalWith trPred (Formula.toMK (zeroAt (dbVar 2)))
        (toMK_wellScoped (zeroAt_wellScoped h2)) A E10 cenv := by
      apply (mkevalWith_toMK_iff trPred (zeroAt (dbVar 2)) (zeroAt_wellScoped h2)
        (toMK_wellScoped (zeroAt_wellScoped h2)) A E10 cenv).mpr
      rw [eval_zeroAt_any h2 A E10]
      exact hdz
    have hEzM : MKEvalWith trPred (Formula.toMK (zeroAt (dbVar 1)))
        (toMK_wellScoped (zeroAt_wellScoped h1)) A E10 cenv := by
      apply (mkevalWith_toMK_iff trPred (zeroAt (dbVar 1)) (zeroAt_wellScoped h1)
        (toMK_wellScoped (zeroAt_wellScoped h1)) A E10 cenv).mpr
      rw [eval_zeroAt_any h1 A E10]
      exact hez
    have hLowM : MKEvalWith trPred
        (Formula.toMK (towerTupleAtF (dbVar 0) (dbVar 12) (dbVar 4) (dbVar 2) (dbVar 3) (dbVar 1)))
        (toMK_wellScoped (towerTupleAtF_wellScoped h0 h12 h4 h2 h3 h1)) A E10 cenv := by
      apply (mkevalWith_toMK_iff trPred
        (towerTupleAtF (dbVar 0) (dbVar 12) (dbVar 4) (dbVar 2) (dbVar 3) (dbVar 1))
        (towerTupleAtF_wellScoped h0 h12 h4 h2 h3 h1)
        (toMK_wellScoped (towerTupleAtF_wellScoped h0 h12 h4 h2 h3 h1)) A E10 cenv).mpr
      rw [eval_towerTupleAtF_iff h0 h12 h4 h2 h3 h1]
      simpa only [hQlowEv, hJ0Ev, hValUEv, hDzEv, hValVEv, hEzEv] using hlow
    have hCon := hE hTupleM hGuardM hShapeM hTermUM hTermVM hDzM hEzM hLowM
    exact ⟨hCon.1, hCon.2⟩
  · intro hR
    rw [mkeval_allMK_iff trPred A senv cenv]; intro q
    rw [mkeval_allMK_iff trPred A (pushEnv q senv) cenv]; intro j0
    rw [mkeval_allMK_iff trPred A (pushEnv j0 (pushEnv q senv)) cenv]; intro J
    rw [mkeval_allMK_iff trPred A (pushEnv J (pushEnv j0 (pushEnv q senv))) cenv]; intro a
    rw [mkeval_allMK_iff trPred A (pushEnv a (pushEnv J (pushEnv j0 (pushEnv q senv)))) cenv]; intro dv
    rw [mkeval_allMK_iff trPred A (pushEnv dv (pushEnv a (pushEnv J (pushEnv j0 (pushEnv q senv))))) cenv]; intro x
    rw [mkeval_allMK_iff trPred A (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv j0 (pushEnv q senv)))))) cenv]; intro env
    rw [mkeval_allMK_iff trPred A (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv j0 (pushEnv q senv))))))) cenv]; intro u
    rw [mkeval_allMK_iff trPred A (pushEnv u (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv j0 (pushEnv q senv)))))))) cenv]; intro v
    rw [mkeval_allMK_iff trPred A (pushEnv v (pushEnv u (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv j0 (pushEnv q senv))))))))) cenv]; intro valU
    rw [mkeval_allMK_iff trPred A (pushEnv valU (pushEnv v (pushEnv u (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv j0 (pushEnv q senv)))))))))) cenv]; intro valV
    rw [mkeval_allMK_iff trPred A (pushEnv valV (pushEnv valU (pushEnv v (pushEnv u (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv j0 (pushEnv q senv))))))))))) cenv]; intro dz
    rw [mkeval_allMK_iff trPred A (pushEnv dz (pushEnv valV (pushEnv valU (pushEnv v (pushEnv u (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv j0 (pushEnv q senv)))))))))))) cenv]; intro ez
    rw [mkeval_allMK_iff trPred A (pushEnv ez (pushEnv dz (pushEnv valV (pushEnv valU (pushEnv v (pushEnv u (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv j0 (pushEnv q senv))))))))))))) cenv]; intro qlow
    let E10 : Fin (ds + 14) → ZFSet.{u} :=
      pushEnv qlow (pushEnv ez (pushEnv dz (pushEnv valV (pushEnv valU (pushEnv v
        (pushEnv u (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J
          (pushEnv j0 (pushEnv q senv)))))))))))))
    change MKEvalWith trPred (towerClauseTrBody T_idx (dbVar 13) (dbVar 12) (dbVar 11)
      (dbVar 10) (dbVar 9) (dbVar 8) (dbVar 7) (dbVar 6) (dbVar 5)
      (dbVar 4) (dbVar 3) (dbVar 2) (dbVar 1) (dbVar 0)) _ A E10 cenv
    have h13 : WellScopedVar (ds + 14) (dbVar 13) = true := bound_of_lt (d := ds + 14) (k := 13) (by omega)
    have h12 : WellScopedVar (ds + 14) (dbVar 12) = true := bound_of_lt (d := ds + 14) (k := 12) (by omega)
    have h11 : WellScopedVar (ds + 14) (dbVar 11) = true := bound_of_lt (d := ds + 14) (k := 11) (by omega)
    have h10 : WellScopedVar (ds + 14) (dbVar 10) = true := bound_of_lt (d := ds + 14) (k := 10) (by omega)
    have h9 : WellScopedVar (ds + 14) (dbVar 9) = true := bound_of_lt (d := ds + 14) (k := 9) (by omega)
    have h8 : WellScopedVar (ds + 14) (dbVar 8) = true := bound_of_lt (d := ds + 14) (k := 8) (by omega)
    have h7 : WellScopedVar (ds + 14) (dbVar 7) = true := bound_of_lt (d := ds + 14) (k := 7) (by omega)
    have h6 : WellScopedVar (ds + 14) (dbVar 6) = true := bound_of_lt (d := ds + 14) (k := 6) (by omega)
    have h5 : WellScopedVar (ds + 14) (dbVar 5) = true := bound_of_lt (d := ds + 14) (k := 5) (by omega)
    have h4 : WellScopedVar (ds + 14) (dbVar 4) = true := bound_of_lt (d := ds + 14) (k := 4) (by omega)
    have h3 : WellScopedVar (ds + 14) (dbVar 3) = true := bound_of_lt (d := ds + 14) (k := 3) (by omega)
    have h2 : WellScopedVar (ds + 14) (dbVar 2) = true := bound_of_lt (d := ds + 14) (k := 2) (by omega)
    have h1 : WellScopedVar (ds + 14) (dbVar 1) = true := bound_of_lt (d := ds + 14) (k := 1) (by omega)
    have h0 : WellScopedVar (ds + 14) (dbVar 0) = true := bound_of_lt (d := ds + 14) (k := 0) (by omega)
    have hqEv : EvalVar (dbVar 13) h13 A E10 = q := by simp only [E10]; tower_evalVar
    have hJ0Ev : EvalVar (dbVar 12) h12 A E10 = j0 := by simp only [E10]; tower_evalVar
    have hJEv : EvalVar (dbVar 11) h11 A E10 = J := by simp only [E10]; tower_evalVar
    have hAEv : EvalVar (dbVar 10) h10 A E10 = a := by simp only [E10]; tower_evalVar
    have hDvEv : EvalVar (dbVar 9) h9 A E10 = dv := by simp only [E10]; tower_evalVar
    have hXEv : EvalVar (dbVar 8) h8 A E10 = x := by simp only [E10]; tower_evalVar
    have hEnvEv : EvalVar (dbVar 7) h7 A E10 = env := by simp only [E10]; tower_evalVar
    have hUEv : EvalVar (dbVar 6) h6 A E10 = u := by simp only [E10]; tower_evalVar
    have hVEv : EvalVar (dbVar 5) h5 A E10 = v := by simp only [E10]; tower_evalVar
    have hValUEv : EvalVar (dbVar 4) h4 A E10 = valU := by simp only [E10]; tower_evalVar
    have hValVEv : EvalVar (dbVar 3) h3 A E10 = valV := by simp only [E10]; tower_evalVar
    have hDzEv : EvalVar (dbVar 2) h2 A E10 = dz := by simp only [E10]; tower_evalVar
    have hEzEv : EvalVar (dbVar 1) h1 A E10 = ez := by simp only [E10]; tower_evalVar
    have hQlowEv : EvalVar (dbVar 0) h0 A E10 = qlow := by simp only [E10]; tower_evalVar
    unfold towerClauseTrBody
    rw [mkeval_impMK_iff trPred A E10 cenv]
    rw [mkeval_impMK_iff trPred A E10 cenv]
    rw [mkeval_impMK_iff trPred A E10 cenv]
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
    rw [mkeval_towerValidTargetMK_iff trPred h4 h2 h12 A E10 cenv]
    rw [hqEv, hQlowEv, hJ0Ev, hValUEv, hDzEv]
    rw [mkevalWith_toMK_iff trPred
      (towerTupleAtF (dbVar 13) (dbVar 11) (dbVar 10) (dbVar 9) (dbVar 8) (dbVar 7))
      (towerTupleAtF_wellScoped h13 h11 h10 h9 h8 h7)
      (toMK_wellScoped (towerTupleAtF_wellScoped h13 h11 h10 h9 h8 h7)) A E10 cenv]
    rw [eval_towerTupleAtF_iff h13 h11 h10 h9 h8 h7]
    rw [hqEv, hJEv, hAEv, hDvEv, hXEv, hEnvEv]
    rw [mkeval_towerTrGuardMK_iff trPred h11 h10 h9 h12 A E10 cenv]
    rw [mkeval_envPrefixAt_iff trPred h7 h9 A E10 cenv]
    rw [hJEv, hJ0Ev, hAEv, hDvEv, hEnvEv]
    rw [mkevalWith_toMK_iff trPred (tripleTagAt (dbVar 10) 5 (dbVar 6) (dbVar 5))
      (tripleTagAt_wellScoped 5 h10 h6 h5)
      (toMK_wellScoped (tripleTagAt_wellScoped 5 h10 h6 h5)) A E10 cenv]
    rw [eval_tripleTagAt_any 5 h10 h6 h5 A E10]
    rw [hAEv, hUEv, hVEv]
    rw [mkevalWith_toMK_iff trPred (evalTermAt (dbVar 6) (dbVar 8) (dbVar 7) (dbVar 4))
      (evalTermAt_wellScoped h6 h8 h7 h4)
      (toMK_wellScoped (evalTermAt_wellScoped h6 h8 h7 h4)) A E10 cenv]
    rw [eval_evalTermAt_iff_graph h6 h8 h7 h4 A E10]
    rw [hUEv, hXEv, hEnvEv, hValUEv]
    rw [mkevalWith_toMK_iff trPred (evalTermAt (dbVar 5) (dbVar 8) (dbVar 7) (dbVar 3))
      (evalTermAt_wellScoped h5 h8 h7 h3)
      (toMK_wellScoped (evalTermAt_wellScoped h5 h8 h7 h3)) A E10 cenv]
    rw [eval_evalTermAt_iff_graph h5 h8 h7 h3 A E10]
    rw [hVEv, hXEv, hEnvEv, hValVEv]
    rw [mkevalWith_toMK_iff trPred (zeroAt (dbVar 2)) (zeroAt_wellScoped h2)
      (toMK_wellScoped (zeroAt_wellScoped h2)) A E10 cenv]
    rw [eval_zeroAt_any h2 A E10, hDzEv]
    rw [mkevalWith_toMK_iff trPred (zeroAt (dbVar 1)) (zeroAt_wellScoped h1)
      (toMK_wellScoped (zeroAt_wellScoped h1)) A E10 cenv]
    rw [eval_zeroAt_any h1 A E10, hEzEv]
    rw [mkevalWith_toMK_iff trPred
      (towerTupleAtF (dbVar 0) (dbVar 12) (dbVar 4) (dbVar 2) (dbVar 3) (dbVar 1))
      (towerTupleAtF_wellScoped h0 h12 h4 h2 h3 h1)
      (toMK_wellScoped (towerTupleAtF_wellScoped h0 h12 h4 h2 h3 h1)) A E10 cenv]
    rw [eval_towerTupleAtF_iff h0 h12 h4 h2 h3 h1]
    rw [hQlowEv, hJ0Ev, hValUEv, hDzEv, hValVEv, hEzEv]
    intro hq hg hs htU htV hdz hez hlow
    exact ⟨(hR q j0 J a dv x env u v valU valV dz ez qlow hq hg hs htU htV hdz hez hlow).mp,
      (hR q j0 J a dv x env u v valU valV dz ez qlow hq hg hs htU htV hdz hez hlow).mpr⟩

end SeventhDay
