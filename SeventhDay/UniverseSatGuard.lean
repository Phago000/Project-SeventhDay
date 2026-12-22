/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.UniverseSatBase

/-! Object-language rendering of the raw satisfaction-tuple guard. -/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
set_option linter.style.longLine false

/-- Guard asserting tuple shape, finite depths, paired environment codes, and
both prefix-environment conditions. -/
def setSatGuardMK (q J a dv x env senv cenv : Var) : MKFormula :=
  andMK (Formula.toMK (towerTupleAtF q J a dv x env))
    (andMK (Formula.toMK (isFiniteOrdAt J))
      (andMK (Formula.toMK (isFiniteOrdAt dv))
        (andMK (Formula.toMK (isPairAt env senv cenv))
          (andMK (envPrefixAt senv J) (envPrefixAt cenv dv)))))

theorem setSatGuardMK_wellScoped {ds dc : ℕ} {q J a dv x env senv cenv : Var}
    (hq : WellScopedVar ds q = true) (hJ : WellScopedVar ds J = true)
    (ha : WellScopedVar ds a = true) (hdv : WellScopedVar ds dv = true)
    (hx : WellScopedVar ds x = true) (henv : WellScopedVar ds env = true)
    (hsenv : WellScopedVar ds senv = true) (hcenv : WellScopedVar ds cenv = true) :
    MKFormula.WellScoped ds dc (setSatGuardMK q J a dv x env senv cenv) = true := by
  unfold setSatGuardMK
  apply andMK_wellScoped
  · exact toMK_wellScoped (towerTupleAtF_wellScoped hq hJ ha hdv hx henv)
  apply andMK_wellScoped
  · exact toMK_wellScoped (isFiniteOrdAt_wellScoped hJ)
  apply andMK_wellScoped
  · exact toMK_wellScoped (isFiniteOrdAt_wellScoped hdv)
  apply andMK_wellScoped
  · exact toMK_wellScoped (isPairAt_wellScoped henv hsenv hcenv)
  apply andMK_wellScoped
  · exact envPrefixAt_wellScoped hsenv hJ
  · exact envPrefixAt_wellScoped hcenv hdv

theorem mkeval_setSatGuardMK_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {q J a dv x env senv cenv : Var}
    (hq : WellScopedVar ds q = true) (hJ : WellScopedVar ds J = true)
    (ha : WellScopedVar ds a = true) (hdv : WellScopedVar ds dv = true)
    (hx : WellScopedVar ds x = true) (henv : WellScopedVar ds env = true)
    (hsenv : WellScopedVar ds senv = true) (hcenv : WellScopedVar ds cenv = true)
    (A : ZFSet.{u}) (senvVal : Fin ds → ZFSet.{u})
    (cenvVal : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped ds dc
      (setSatGuardMK q J a dv x env senv cenv) = true} :
    MKEvalWith trPred (setSatGuardMK q J a dv x env senv cenv) h A senvVal cenvVal ↔
      ∃ dS dC : ℕ,
        SetSatGuard.{u} (EvalVar q hq A senvVal) (EvalVar J hJ A senvVal)
          (EvalVar a ha A senvVal) (EvalVar dv hdv A senvVal)
          (EvalVar x hx A senvVal) (EvalVar env henv A senvVal)
          (EvalVar senv hsenv A senvVal) (EvalVar cenv hcenv A senvVal) dS dC := by
  unfold setSatGuardMK at h ⊢
  simp only [mkeval_andMK_iff]
  constructor
  · rintro ⟨hTuple, hFinJ, hFinDv, hPair, hPreS, hPreC⟩
    rcases (mkevalWith_toMK_iff trPred (towerTupleAtF q J a dv x env)
      (towerTupleAtF_wellScoped hq hJ ha hdv hx henv)
      (toMK_wellScoped (towerTupleAtF_wellScoped hq hJ ha hdv hx henv))
      A senvVal cenvVal).mp hTuple with hT
    rw [eval_towerTupleAtF_iff hq hJ ha hdv hx henv] at hT
    rcases (mkevalWith_toMK_iff trPred (isFiniteOrdAt J)
      (isFiniteOrdAt_wellScoped hJ) (toMK_wellScoped (isFiniteOrdAt_wellScoped hJ))
      A senvVal cenvVal).mp hFinJ with hJfin
    rcases (eval_isFiniteOrdAt_any hJ A senvVal).mp hJfin with ⟨dS, hJeq⟩
    rcases (mkevalWith_toMK_iff trPred (isFiniteOrdAt dv)
      (isFiniteOrdAt_wellScoped hdv) (toMK_wellScoped (isFiniteOrdAt_wellScoped hdv))
      A senvVal cenvVal).mp hFinDv with hDfin
    rcases (eval_isFiniteOrdAt_any hdv A senvVal).mp hDfin with ⟨dC, hDveq⟩
    rcases (mkevalWith_toMK_iff trPred (isPairAt env senv cenv)
      (isPairAt_wellScoped henv hsenv hcenv)
      (toMK_wellScoped (isPairAt_wellScoped henv hsenv hcenv))
      A senvVal cenvVal).mp hPair with hP
    rw [eval_isPairAt_any henv hsenv hcenv] at hP
    rcases (mkeval_envPrefixAt_iff trPred hsenv hJ A senvVal cenvVal).mp hPreS with
      ⟨dS', hJ'eq, hpreS⟩
    rcases (mkeval_envPrefixAt_iff trPred hcenv hdv A senvVal cenvVal).mp hPreC with
      ⟨dC', hDv'eq, hpreC⟩
    rw [hJeq] at hJ'eq
    rw [hDveq] at hDv'eq
    have hdS : dS' = dS := vnNat_injective hJ'eq.symm
    have hdC : dC' = dC := vnNat_injective hDv'eq.symm
    subst dS'
    subst dC'
    exact ⟨dS, dC, hT, hJeq, hDveq, hP, hpreS, hpreC⟩
  · rintro ⟨dS, dC, hT, hJeq, hDveq, hP, hpreS, hpreC⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply (mkevalWith_toMK_iff trPred (towerTupleAtF q J a dv x env)
        (towerTupleAtF_wellScoped hq hJ ha hdv hx henv)
        (toMK_wellScoped (towerTupleAtF_wellScoped hq hJ ha hdv hx henv))
        A senvVal cenvVal).mpr
      rw [eval_towerTupleAtF_iff hq hJ ha hdv hx henv]
      exact hT
    · apply (mkevalWith_toMK_iff trPred (isFiniteOrdAt J)
        (isFiniteOrdAt_wellScoped hJ) (toMK_wellScoped (isFiniteOrdAt_wellScoped hJ))
        A senvVal cenvVal).mpr
      exact (eval_isFiniteOrdAt_any hJ A senvVal).mpr ⟨dS, hJeq⟩
    · apply (mkevalWith_toMK_iff trPred (isFiniteOrdAt dv)
        (isFiniteOrdAt_wellScoped hdv) (toMK_wellScoped (isFiniteOrdAt_wellScoped hdv))
        A senvVal cenvVal).mpr
      exact (eval_isFiniteOrdAt_any hdv A senvVal).mpr ⟨dC, hDveq⟩
    · apply (mkevalWith_toMK_iff trPred (isPairAt env senv cenv)
        (isPairAt_wellScoped henv hsenv hcenv)
        (toMK_wellScoped (isPairAt_wellScoped henv hsenv hcenv))
        A senvVal cenvVal).mpr
      rw [eval_isPairAt_any henv hsenv hcenv]
      exact hP
    · exact (mkeval_envPrefixAt_iff trPred hsenv hJ A senvVal cenvVal).mpr
        ⟨dS, hJeq, hpreS⟩
    · exact (mkeval_envPrefixAt_iff trPred hcenv hdv A senvVal cenvVal).mpr
        ⟨dC, hDveq, hpreC⟩

end SeventhDay
