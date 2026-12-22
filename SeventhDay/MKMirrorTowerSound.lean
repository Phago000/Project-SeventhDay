/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.MKMirrorTowerAxioms

/-! Soundness consequences of the truth-tower axioms. -/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false

set_option maxHeartbeats 2400000 in -- uniqueness through the six clauses needs headroom
theorem towerAxioms_towerTruth_iff {T : ZFSet.{u} → Prop}
    (h : TowerAxioms T) :
    ∀ (j : ℕ) {d : ℕ} (φ : JumpFormula)
      (hws : JumpFormula.WellScoped d φ = true) (x : ZFSet.{u})
      (env : Fin d → ZFSet.{u}),
      (j = 0 → φ.noTr = true) →
      (T (TowerTuple.{u} j (astZF.{u} φ) (vnNat.{u} d) x (envZF env)) ↔
        TowerTruth T j φ hws x env) := by
  have hE := h.1
  have hM := h.2.1
  have hN := h.2.2.1
  have hC := h.2.2.2.1
  have hQ := h.2.2.2.2.1
  have hTr := h.2.2.2.2.2
  intro j d φ
  revert d
  induction φ with
  | e u v =>
    intro d hws x env hno
    have hp : WellScopedVar d u = true ∧ WellScopedVar d v = true := by
      simpa only [JumpFormula.WellScoped, Bool.and_eq_true] using hws
    simp only [TowerTruth]
    exact hE (TowerTuple j (astZF (.e u v)) (vnNat d) x (envZF env))
      (vnNat j) (astZF (.e u v)) (vnNat d) x (envZF env)
      (varZF u) (varZF v) (EvalVar u hp.1 x env) (EvalVar v hp.2 x env)
      rfl (canonical_guard_full hws hno env) rfl
      (termCodeVal_evalVar hp.1 x env) (termCodeVal_evalVar hp.2 x env)
  | m u v =>
    intro d hws x env hno
    have hp : WellScopedVar d u = true ∧ WellScopedVar d v = true := by
      simpa only [JumpFormula.WellScoped, Bool.and_eq_true] using hws
    simp only [TowerTruth]
    exact hM (TowerTuple j (astZF (.m u v)) (vnNat d) x (envZF env))
      (vnNat j) (astZF (.m u v)) (vnNat d) x (envZF env)
      (varZF u) (varZF v) (EvalVar u hp.1 x env) (EvalVar v hp.2 x env)
      rfl (canonical_guard_full hws hno env) rfl
      (termCodeVal_evalVar hp.1 x env) (termCodeVal_evalVar hp.2 x env)
  | n φ ihφ =>
    intro d hws x env hno
    have hws' : JumpFormula.WellScoped d φ = true := by
      simpa only [JumpFormula.WellScoped] using hws
    have hno' : j = 0 → φ.noTr = true := by
      intro h0
      have := hno h0
      simpa only [JumpFormula.noTr] using this
    have hich := ihφ (d := d) hws' x env hno'
    have hNinst := hN (TowerTuple j (astZF (.n φ)) (vnNat d) x (envZF env))
      (vnNat j) (astZF (.n φ)) (vnNat d) x (envZF env) (astZF φ)
      (TowerTuple j (astZF φ) (vnNat d) x (envZF env))
      rfl (canonical_guard_full hws hno env) rfl rfl
    simp only [TowerTruth]
    rw [hNinst, hich]
  | c φ ψ ihφ ihψ =>
    intro d hws x env hno
    have hp : JumpFormula.WellScoped d φ = true ∧
        JumpFormula.WellScoped d ψ = true := by
      simpa only [JumpFormula.WellScoped, Bool.and_eq_true] using hws
    have hno' : j = 0 → φ.noTr = true ∧ ψ.noTr = true := by
      intro h0
      have hh := hno h0
      simpa only [JumpFormula.noTr, Bool.and_eq_true] using hh
    have h1 := ihφ (d := d) hp.1 x env (by intro h0; exact (hno' h0).1)
    have h2 := ihψ (d := d) hp.2 x env (by intro h0; exact (hno' h0).2)
    have hCinst := hC (TowerTuple j (astZF (.c φ ψ)) (vnNat d) x (envZF env))
      (vnNat j) (astZF (.c φ ψ)) (vnNat d) x (envZF env)
      (astZF φ) (astZF ψ)
      (TowerTuple j (astZF φ) (vnNat d) x (envZF env))
      (TowerTuple j (astZF ψ) (vnNat d) x (envZF env))
      rfl (canonical_guard_full hws hno env) rfl rfl rfl
    simp only [TowerTruth]
    rw [hCinst, h1, h2]
  | q φ ihφ =>
    intro d hws x env hno
    have hws' : JumpFormula.WellScoped (d + 1) φ = true := by
      simpa only [JumpFormula.WellScoped] using hws
    have hno' : j = 0 → φ.noTr = true := by
      intro h0
      have := hno h0
      simpa only [JumpFormula.noTr] using this
    have hQinst := hQ (TowerTuple j (astZF (.q φ)) (vnNat d) x (envZF env))
      (vnNat j) (astZF (.q φ)) (vnNat d) (vnNat (d + 1)) x (envZF env)
      (astZF φ)
      rfl (canonical_guard_full hws hno env) rfl (vnNat_succ d)
    simp only [TowerTruth]
    rw [hQinst]
    constructor
    · intro hforall
      by_contra hex
      apply hforall
      intro y qc envP henp hqc
      have henp' : envP = envZF (pushEnv y env) := by
        rw [henp, envZF_pushEnv]
      rw [henp'] at hqc
      rw [hqc]
      intro hT
      have htruth : TowerTruth T j φ hws' x (pushEnv y env) := by
        exact (ihφ (d := d + 1) hws' x (pushEnv y env) hno').mp hT
      exact hex ⟨y, htruth⟩
    · rintro ⟨y, htruth⟩ hforall
      apply hforall y
        (TowerTuple j (astZF φ) (vnNat (d + 1)) x (envZF (pushEnv y env)))
        (envZF (pushEnv y env))
      · exact envZF_pushEnv y env
      · rfl
      · rw [ihφ (d := d + 1) hws' x (pushEnv y env) hno']
        exact htruth
  | tr u v =>
    intro d hws x env hno
    have hp : WellScopedVar d u = true ∧ WellScopedVar d v = true := by
      simpa only [JumpFormula.WellScoped, Bool.and_eq_true] using hws
    cases j with
    | zero =>
        exfalso
        have hbad := hno rfl
        simp only [JumpFormula.noTr] at hbad
        exact Bool.false_ne_true hbad
    | succ m =>
        let valU : ZFSet.{u} := EvalVar u hp.1 x env
        let valV : ZFSet.{u} := EvalVar v hp.2 x env
        let qlow : ZFSet.{u} := TowerTuple.{u} m valU (vnNat.{u} 0) valV ∅
        have hguard :
            ((∃ m' : ℕ, vnNat.{u} (m + 1) = vnNat.{u} m') ∧
              (vnNat.{u} (m + 1) = vnNat.{u} m ∪ {vnNat.{u} m} ∧
                vnNat.{u} (m + 1) ≠ ∅ ∧
                MemW1 (astZF.{u} (.tr u v)) (vnNat.{u} d))) ∧
              (∃ d' : ℕ, vnNat.{u} d = vnNat.{u} d' ∧
                EnvPrefixVal (envZF env) d') := by
          refine ⟨?_, d, rfl, envPrefixVal_envZF env⟩
          refine ⟨⟨m + 1, rfl⟩, ?_⟩
          exact ⟨vnNat_succ m, vnNat_succ_ne_empty m,
            memW1_iff.mpr ⟨.tr u v, d, rfl, rfl, hws⟩⟩
        have hLowEq : qlow = TowerTupleSet.{u} (vnNat.{u} m) valU ∅ valV ∅ := by
          rw [show qlow = TowerTuple.{u} m valU (vnNat.{u} 0) valV ∅ from rfl,
            TowerTuple_eq_set, vnNat_zero]
        have hTrinst := hTr
          (TowerTuple (m + 1) (astZF (.tr u v)) (vnNat d) x (envZF env))
          (vnNat m) (vnNat (m + 1)) (astZF (.tr u v)) (vnNat d) x (envZF env)
          (varZF u) (varZF v) valU valV ∅ ∅ qlow
          rfl hguard rfl (termCodeVal_evalVar hp.1 x env)
          (termCodeVal_evalVar hp.2 x env) rfl rfl hLowEq
        have hvalidEq := validTarget_iff valU m
        simp only [TowerTruth]
        rw [hTrinst]
        constructor
        · rintro ⟨hvt, hTlow⟩
          rcases hvalidEq.mp hvt with ⟨ψ, hvalid, hψ⟩
          refine ⟨ψ, hvalid, hψ, ?_⟩
          have hψ' : EvalVar u hp.1 x env = astZF ψ := by
            simpa only [valU] using hψ
          have hTlow' : T (TowerTuple m (astZF ψ) (vnNat 0) valV ∅) := by
            simpa only [qlow, valU, hψ'] using hTlow
          exact hTlow'
        · rintro ⟨ψ, hvalid, hψ, hTψ⟩
          constructor
          · exact hvalidEq.mpr ⟨ψ, hvalid, hψ⟩
          · have hψ' : EvalVar u hp.1 x env = astZF ψ := by
              simpa only [valU] using hψ
            change T (TowerTuple m (EvalVar u hp.1 x env) (vnNat 0) valV ∅)
            rw [hψ']
            exact hTψ



theorem towerAxioms_closedTower {T : ZFSet.{u} → Prop} (h : TowerAxioms T) :
    ClosedTower T := by
  constructor
  · intro d φ hws hno x env
    exact towerAxioms_towerTruth_iff h 0 φ hws x env (by intro _; exact hno)
  · intro m d φ hws x env
    exact towerAxioms_towerTruth_iff h (m + 1) φ hws x env (by intro h0; omega)

end SeventhDay
