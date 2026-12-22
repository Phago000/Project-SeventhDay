/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.MKMirrorTowerClauseTr

/-! Syntax, scope and semantics of the guarded truth-tower requirements. -/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false

def isTowerClassAt (T_idx : Index) : MKFormula :=
  andMK (towerClauseE T_idx)
    (andMK (towerClauseM T_idx)
      (andMK (towerClauseN T_idx)
        (andMK (towerClauseC T_idx)
          (andMK (towerClauseQ T_idx) (towerClauseTr T_idx)))))

def TowerAxioms (T : ZFSet.{u} → Prop) : Prop :=
  (∀ (q J a dv x env u v val1 val2 : ZFSet.{u}),
      q = TowerTupleSet.{u} J a dv x env →
      (∃ m : ℕ, J = vnNat.{u} m) ∧
        (((J = ∅ ∧ MemW0 a dv) ∨ (J ≠ ∅ ∧ MemW1 a dv)) ∧
          ∃ d : ℕ, dv = vnNat.{u} d ∧ EnvPrefixVal env d) →
      a = ZFSet.pair (vnNat.{u} 0) (ZFSet.pair u v) →
      TermCodeVal.{u} u x env val1 →
      TermCodeVal.{u} v x env val2 →
      (T q ↔ val1 = val2)) ∧
  (∀ (q J a dv x env u v val1 val2 : ZFSet.{u}),
      q = TowerTupleSet.{u} J a dv x env →
      (∃ m : ℕ, J = vnNat.{u} m) ∧
        (((J = ∅ ∧ MemW0 a dv) ∨ (J ≠ ∅ ∧ MemW1 a dv)) ∧
          ∃ d : ℕ, dv = vnNat.{u} d ∧ EnvPrefixVal env d) →
      a = ZFSet.pair (vnNat.{u} 1) (ZFSet.pair u v) →
      TermCodeVal.{u} u x env val1 →
      TermCodeVal.{u} v x env val2 →
      (T q ↔ val1 ∈ val2)) ∧
  (∀ (q J a dv x env b qb : ZFSet.{u}),
      q = TowerTupleSet.{u} J a dv x env →
      (∃ m : ℕ, J = vnNat.{u} m) ∧
        (((J = ∅ ∧ MemW0 a dv) ∨ (J ≠ ∅ ∧ MemW1 a dv)) ∧
          ∃ d : ℕ, dv = vnNat.{u} d ∧ EnvPrefixVal env d) →
      a = ZFSet.pair (vnNat.{u} 2) b →
      qb = TowerTupleSet.{u} J b dv x env →
      (T q ↔ ¬ T qb)) ∧
  (∀ (q J a dv x env b c qb qc : ZFSet.{u}),
      q = TowerTupleSet.{u} J a dv x env →
      (∃ m : ℕ, J = vnNat.{u} m) ∧
        (((J = ∅ ∧ MemW0 a dv) ∨ (J ≠ ∅ ∧ MemW1 a dv)) ∧
          ∃ d : ℕ, dv = vnNat.{u} d ∧ EnvPrefixVal env d) →
      a = ZFSet.pair (vnNat.{u} 3) (ZFSet.pair b c) →
      qb = TowerTupleSet.{u} J b dv x env →
      qc = TowerTupleSet.{u} J c dv x env →
      (T q ↔ (T qb ∧ T qc))) ∧
  (∀ (q J a dv dsucc x env b : ZFSet.{u}),
      q = TowerTupleSet.{u} J a dv x env →
      (∃ m : ℕ, J = vnNat.{u} m) ∧
        (((J = ∅ ∧ MemW0 a dv) ∨ (J ≠ ∅ ∧ MemW1 a dv)) ∧
          ∃ d : ℕ, dv = vnNat.{u} d ∧ EnvPrefixVal env d) →
      a = ZFSet.pair (vnNat.{u} 4) b →
      dsucc = dv ∪ {dv} →
      (T q ↔
        ¬ ∀ (y qc envP : ZFSet.{u}),
          envP = ZFSet.pair y env →
          qc = TowerTupleSet.{u} J b dsucc x envP →
          ¬ T qc)) ∧
  (∀ (q j0 J a dv x env u v valU valV dz ez qlow : ZFSet.{u}),
      q = TowerTupleSet.{u} J a dv x env →
      ((∃ m : ℕ, J = vnNat.{u} m) ∧
        (J = j0 ∪ {j0} ∧ J ≠ ∅ ∧ MemW1 a dv)) ∧
        (∃ d : ℕ, dv = vnNat.{u} d ∧ EnvPrefixVal env d) →
      a = ZFSet.pair (vnNat.{u} 5) (ZFSet.pair u v) →
      TermCodeVal.{u} u x env valU →
      TermCodeVal.{u} v x env valV →
      dz = ∅ → ez = ∅ →
      qlow = TowerTupleSet.{u} j0 valU dz valV ez →
      (T q ↔
        (((j0 = ∅ ∧ MemW0 valU dz) ∨ (j0 ≠ ∅ ∧ MemW1 valU dz)) ∧ T qlow)))

theorem isTowerClassAt_wellScoped {ds dc : ℕ} {T_idx : Index}
    (hC : T_idx.toNat < dc) :
    MKFormula.WellScoped ds dc (isTowerClassAt T_idx) = true := by
  unfold isTowerClassAt
  apply andMK_wellScoped
  · exact towerClauseE_wellScoped hC
  apply andMK_wellScoped
  · exact towerClauseM_wellScoped hC
  apply andMK_wellScoped
  · exact towerClauseN_wellScoped hC
  apply andMK_wellScoped
  · exact towerClauseC_wellScoped hC
  apply andMK_wellScoped
  · exact towerClauseQ_wellScoped hC
  · exact towerClauseTr_wellScoped hC

set_option maxHeartbeats 2500000 in -- assembling six clauses needs elaboration headroom
theorem mkeval_isTowerClassAt_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {T_idx : Index} (hC : T_idx.toNat < dc)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped ds dc (isTowerClassAt T_idx) = true} :
    MKEvalWith trPred (isTowerClassAt T_idx) h A senv cenv ↔
      TowerAxioms (cenv ⟨T_idx.toNat, hC⟩) := by
  unfold isTowerClassAt at h ⊢
  unfold TowerAxioms
  rw [mkeval_andMK_iff trPred A senv cenv]
  rw [mkeval_andMK_iff trPred A senv cenv]
  rw [mkeval_andMK_iff trPred A senv cenv]
  rw [mkeval_andMK_iff trPred A senv cenv]
  rw [mkeval_andMK_iff trPred A senv cenv]
  rw [mkeval_towerClauseE_iff trPred hC A senv cenv]
  rw [mkeval_towerClauseM_iff trPred hC A senv cenv]
  rw [mkeval_towerClauseN_iff trPred hC A senv cenv]
  rw [mkeval_towerClauseC_iff trPred hC A senv cenv]
  rw [mkeval_towerClauseQ_iff trPred hC A senv cenv]
  rw [mkeval_towerClauseTr_iff trPred hC A senv cenv]

theorem termCodeVal_evalVar {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    (x : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    TermCodeVal.{u} (varZF.{u} v) x (envZF env) (EvalVar v hv x env) := by
  cases v with
  | x =>
      exact ⟨.x, rfl, rfl⟩
  | b i =>
      have hi : i.toNat < d := by
        simpa only [WellScopedVar, decide_eq_true_eq] using hv
      refine ⟨.b i, rfl, ?_⟩
      have hEval : EvalVar (.b i) hv x env = env ⟨i.toNat, hi⟩ := by
        simp only [EvalVar]
      rw [hEval]
      change ∃ F : ZFSet.{u},
        GraphLookupValue F (envZF env) (env ⟨i.toNat, hi⟩) i.toNat
      exact ⟨_, graphLookupValue_envGraph env hi⟩

theorem canonical_guard {j d : ℕ} {φ : JumpFormula}
    (hws : JumpFormula.WellScoped d φ = true)
    (hno : j = 0 → φ.noTr = true) :
    (∃ m : ℕ, vnNat.{u} j = vnNat.{u} m) ∧
      ((vnNat.{u} j = ∅ ∧ MemW0 (astZF.{u} φ) (vnNat.{u} d)) ∨
        (vnNat.{u} j ≠ ∅ ∧ MemW1 (astZF.{u} φ) (vnNat.{u} d))) := by
  constructor
  · exact ⟨j, rfl⟩
  · by_cases hj : j = 0
    · left
      constructor
      · rw [hj, vnNat_zero]
      · exact memW0_iff.mpr ⟨φ, d, rfl, rfl, hws, hno hj⟩
    · right
      constructor
      · intro hz
        apply hj
        have h0 : vnNat.{u} j = vnNat.{u} 0 := by rw [hz, vnNat_zero]
        exact vnNat_injective h0
      · exact memW1_iff.mpr ⟨φ, d, rfl, rfl, hws⟩

theorem vnNat_succ_ne_empty (m : ℕ) : vnNat.{u} (m + 1) ≠ ∅ := by
  intro h
  have h0 : vnNat.{u} (m + 1) = vnNat.{u} 0 := by rw [h, vnNat_zero]
  have := vnNat_injective h0
  omega

theorem validAtLevel_succ_iff (m : ℕ) (φ : JumpFormula) :
    validAtLevel (m + 1) φ = true ↔ JumpFormula.WellScoped 0 φ = true := by
  simp [validAtLevel]

theorem validTarget_iff (a : ZFSet.{u}) (m : ℕ) :
    ((vnNat.{u} m = ∅ ∧ MemW0 a ∅) ∨ (vnNat.{u} m ≠ ∅ ∧ MemW1 a ∅)) ↔
      ∃ ψ : JumpFormula, ∃ _ : validAtLevel m ψ = true, a = astZF.{u} ψ := by
  cases m with
  | zero =>
      constructor
      · rintro (⟨_, hm⟩ | ⟨hnz, _⟩)
        · rcases memW0_iff.mp hm with ⟨ψ, k, ha, hd, hws, hno⟩
          have hk : k = 0 := by
            have h0 : vnNat.{u} k = vnNat.{u} 0 := by rw [← hd, vnNat_zero]
            exact vnNat_injective h0
          subst hk
          exact ⟨ψ, validAtLevel_zero_iff.mpr ⟨hws, hno⟩, ha⟩
        · exfalso
          exact hnz vnNat_zero
      · rintro ⟨ψ, hvalid, ha⟩
        left
        constructor
        · exact vnNat_zero
        · rw [ha]
          exact memW0_iff.mpr ⟨ψ, 0, rfl, vnNat_zero.symm, (validAtLevel_zero_iff.mp hvalid).1,
            (validAtLevel_zero_iff.mp hvalid).2⟩
  | succ m =>
      constructor
      · rintro (⟨hnz, _⟩ | ⟨_, hm⟩)
        · exact absurd hnz (vnNat_succ_ne_empty m)
        · rcases memW1_iff.mp hm with ⟨ψ, k, ha, hd, hws⟩
          have hk : k = 0 := by
            have h0 : vnNat.{u} k = vnNat.{u} 0 := by
              rw [← hd, vnNat_zero]
            exact vnNat_injective h0
          subst hk
          exact ⟨ψ, (validAtLevel_succ_iff m ψ).mpr hws, ha⟩
      · rintro ⟨ψ, hvalid, ha⟩
        right
        constructor
        · exact vnNat_succ_ne_empty m
        · rw [ha]
          exact memW1_iff.mpr ⟨ψ, 0, rfl, vnNat_zero.symm, (validAtLevel_succ_iff m ψ).mp hvalid⟩

theorem envPrefixVal_envZF {d : ℕ} (env : Fin d → ZFSet.{u}) :
    EnvPrefixVal (envZF env) d := by
  intro i hi
  exact ⟨env ⟨i, hi⟩, envGraph (envZF env) i, graphLookupValue_envGraph env hi⟩

theorem canonical_guard_full {j d : ℕ} {φ : JumpFormula}
    (hws : JumpFormula.WellScoped d φ = true)
    (hno : j = 0 → φ.noTr = true) (env : Fin d → ZFSet.{u}) :
    (∃ m : ℕ, vnNat.{u} j = vnNat.{u} m) ∧
      (((vnNat.{u} j = ∅ ∧ MemW0 (astZF.{u} φ) (vnNat.{u} d)) ∨
        (vnNat.{u} j ≠ ∅ ∧ MemW1 (astZF.{u} φ) (vnNat.{u} d))) ∧
        ∃ d' : ℕ, vnNat.{u} d = vnNat.{u} d' ∧
          EnvPrefixVal (envZF env) d') := by
  rcases canonical_guard hws hno with ⟨hfin, hrest⟩
  exact ⟨hfin, hrest, d, rfl, envPrefixVal_envZF env⟩

end SeventhDay
