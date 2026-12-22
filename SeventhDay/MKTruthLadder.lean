/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.MKTruthLadderCore

/-!
# The strict MK truth ladder

The fixed template is bound to the character budget `n` and names
`MKHier m n` at level `m + 1` for all budgets at least `10 ^ 10`.  From this
strict step we derive level monotonicity, non-computability, and dominance of
the pure MK Rayo value by the first MK level beyond the truth jump.
-/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
set_option linter.style.longLine false
set_option linter.longDeclaration false

theorem eval_mkStepTemplateAt_iff {d dc : ℕ} {y n : Var}
    (hy : WellScopedVar d y = true) (hn : WellScopedVar d n = true)
    (m n0 : ℕ) (A : ZFSet.{u}) (senv : Fin d → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop))
    (hnv : EvalVar n hn A senv = vnNat.{u} n0) :
    MKEval (m + 1) (mkStepTemplateAt y n)
        (mkStepTemplateAt_wellScoped hy hn) A senv cenv ↔
      EvalVar y hy A senv = vnNat.{u} (MKHier.{u} m n0) :=
  ⟨eval_mkStepTemplateAt_forward hy hn m n0 A senv cenv hnv,
    eval_mkStepTemplateAt_complete hy hn m n0 A senv cenv hnv⟩

theorem eval_mkStepTemplate_iff (m n : ℕ) (z : ZFSet.{u}) :
    MKEval (m + 1) mkStepTemplate mkStepTemplate_wellScoped z
        (pushEnv (vnNat.{u} n) Fin.elim0) Fin.elim0 ↔
      z = vnNat.{u} (MKHier.{u} m n) := by
  have hnv : EvalVar (.b .z) (bound_zero_pair 0) z
      (pushEnv (vnNat.{u} n) Fin.elim0) = vnNat.{u} n :=
    evalVar_zero_any_arith z (vnNat.{u} n) Fin.elim0 _
  have hiff := eval_mkStepTemplateAt_iff (d := 1) (dc := 0) (y := .x) (n := .b .z)
    rfl (bound_zero_pair 0) m n z (pushEnv (vnNat.{u} n) Fin.elim0) Fin.elim0 hnv
  have hp := mkeval_proof_irrel (m + 1) (mkStepTemplateAt .x (.b .z))
    mkStepTemplate_wellScoped
    (mkStepTemplateAt_wellScoped (d := 1) (dc := 0) (y := .x) (n := .b .z)
      rfl (bound_zero_pair 0))
    z (pushEnv (vnNat.{u} n) Fin.elim0) Fin.elim0
  exact hp.symm.trans hiff

abbrev mkStepFormula (n : ℕ) : MKFormula :=
  mkBindStep (binaryFormula n) mkStepTemplate

theorem mkStepFormula_wellScoped (n : ℕ) :
    MKFormula.WellScoped 0 0 (mkStepFormula n) = true := by
  unfold mkStepFormula
  exact mkBindStep_wellScoped (binaryFormula_wellScoped n) mkStepTemplate_wellScoped

theorem mkeval_mkBindStep_succ_iff (m : ℕ) {dc : ℕ} {φ : Formula}
    (hφ : WellScoped 0 φ = true)
    {R : MKFormula} (hR : MKFormula.WellScoped 1 dc R = true)
    (A : ZFSet.{u}) (cenv : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped 0 dc (mkBindStep φ R) = true} :
    MKEval (m + 1) (mkBindStep φ R) h A Fin.elim0 cenv ↔
      ∃ old : ZFSet.{u}, Eval (fun x y : ZFSet.{u} => x ∈ y) φ hφ old Fin.elim0 ∧
        MKEval (m + 1) R hR A (pushEnv old Fin.elim0) cenv := by
  change MKEvalWith (mkTruthSucc m) (mkBindStep φ R) h A Fin.elim0 cenv ↔ _
  rw [mkeval_mkBindStep_iff (mkTruthSucc m) hφ hR A cenv]
  rfl

theorem mkStepFormula_names (m n : ℕ) :
    MKName.{u} (m + 1) (mkStepFormula n) (MKHier.{u} m n) := by
  have hws := mkStepFormula_wellScoped n
  have hvalid : mkValidAtLevel (m + 1) (mkStepFormula n) = true := by
    rw [mkValidAtLevel_succ_iff]
    exact hws
  refine ⟨hvalid, ?_⟩
  intro z
  have hp := mkeval_proof_irrel (m + 1) (mkStepFormula n)
    (mkValidAtLevel_wellScoped hvalid) hws z Fin.elim0 Fin.elim0
  rw [hp]
  unfold mkStepFormula
  rw [mkeval_mkBindStep_succ_iff m (binaryFormula_wellScoped n)
    mkStepTemplate_wellScoped z Fin.elim0]
  constructor
  · rintro ⟨old, hold, htemp⟩
    have holdn : old = vnNat.{u} n := (binaryFormula_names n old).mp hold
    subst old
    exact (eval_mkStepTemplate_iff m n z).mp htemp
  · intro hz
    exact ⟨vnNat.{u} n, (binaryFormula_names n (vnNat.{u} n)).mpr rfl,
      (eval_mkStepTemplate_iff m n z).mpr hz⟩

private theorem mkBindStep_treeLen (φ : Formula) (R : MKFormula) :
    mkLenTree (mkBindStep φ R) =
      (substX (.b .z) φ).len + mkLenTree R + 2 := by
  unfold mkBindStep
  simp only [mkLenTree]
  have hto : mkLenTree (Formula.toMK (substX (.b .z) φ)) =
      (substX (.b .z) φ).len := by
    rw [mkLenTree_eq_len, toMK_len]
  rw [hto]
  omega

private theorem substX_bz_len_eq_bindPotential_ladder (φ : Formula) :
    (substX (.b .z) φ).len = bindPotential φ := by
  unfold substX bindPotential xCost
  rw [substXAt_bz_length]

private theorem mkStepTemplate_treeLen :
    mkLenTree mkStepTemplate = 66138 := by
  decide

private theorem mkStepTemplate_len : mkStepTemplate.len = 66138 := by
  rw [← mkLenTree_eq_len, mkStepTemplate_treeLen]

private theorem mkBindStep_len (φ : Formula) (R : MKFormula) :
    (mkBindStep φ R).len = (substX (.b .z) φ).len + R.len + 2 := by
  unfold mkBindStep
  simp only [MKFormula.len, MKFormula.encode, List.length_cons,
    List.length_append]
  have hto : (Formula.toMK (substX (.b .z) φ)).encode.length =
      (substX (.b .z) φ).len := by
    rw [← MKFormula.len, toMK_len]
  rw [hto]
  omega

private theorem mkStepFormula_len_eq (n : ℕ) :
    (mkStepFormula n).len = bindPotential (binaryFormula n) + 66138 + 2 := by
  unfold mkStepFormula
  rw [mkBindStep_len, substX_bz_len_eq_bindPotential_ladder, mkStepTemplate_len]

private theorem mkStepFormula_len_le (n : ℕ) :
    (mkStepFormula n).len ≤ 66206 + 2069 * Nat.log2 n := by
  have h := binaryFormula_potential_le n
  rw [mkStepFormula_len_eq]
  omega

private theorem log2_half_add_one_mk {n : ℕ} (hn : 2 ≤ n) :
    Nat.log2 n = Nat.log2 (n / 2) + 1 := by
  rw [Nat.log2_def n]
  simp only [hn, ↓reduceIte]

private theorem log2_mul_4096_le_self_mk {n : ℕ} (hn : 65536 ≤ n) :
    4096 * Nat.log2 n ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hlt : n < 131072
      · have hn0 : n ≠ 0 := by omega
        have hloglt : Nat.log2 n < 17 := by
          rw [Nat.log2_lt hn0]
          have h17 : (2 : ℕ) ^ 17 = 131072 := by decide
          rw [h17]
          omega
        omega
      · have hn2 : 2 ≤ n := by omega
        have hlog := log2_half_add_one_mk hn2
        have hmge : 65536 ≤ n / 2 := by
          rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
          omega
        have hmlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
        have ih' := ih (n / 2) hmlt hmge
        have h2m : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
        rw [hlog]
        omega

private theorem mkStepFormula_len_self {n : ℕ} (hn : 10 ^ 10 ≤ n) :
    (mkStepFormula n).len ≤ n := by
  have h4096 := log2_mul_4096_le_self_mk (n := n) (by omega)
  have hn0 : n ≠ 0 := by omega
  have hlog33 : 33 ≤ Nat.log2 n := by
    rw [Nat.le_log2 hn0]
    have hpow : (2 : ℕ) ^ 33 = 8589934592 := by decide
    rw [hpow]
    omega
  have hle := mkStepFormula_len_le n
  have hcoef : 66206 ≤ 2027 * Nat.log2 n := by
    have hmul := Nat.mul_le_mul_left 2027 hlog33
    omega
  omega

theorem mkHier_step_strict_lt :
    ∃ C : ℕ, C ≤ 10 ^ 10 ∧
      ∀ m n : ℕ, C ≤ n → MKHier.{u} m n < MKHier.{u} (m + 1) n := by
  refine ⟨10 ^ 10, by decide, ?_⟩
  intro m n hn
  exact lt_mkHier_of_name (mkStepFormula_len_self hn) (mkStepFormula_names m n)

theorem mkHier_mono_level :
    ∃ C : ℕ, C ≤ 10 ^ 10 ∧
      ∀ m₁ m₂ n : ℕ, C ≤ n → m₁ ≤ m₂ →
        MKHier.{u} m₁ n ≤ MKHier.{u} m₂ n := by
  rcases mkHier_step_strict_lt.{u} with ⟨C, hC, hlt⟩
  refine ⟨C, hC, ?_⟩
  intro m₁ m₂ n hn hle
  revert m₁
  induction m₂ with
  | zero =>
      intro m₁ hle
      have hm : m₁ = 0 := by omega
      subst m₁
      exact le_refl _
  | succ m₂ ih =>
      intro m₁ hle
      by_cases heq : m₁ = m₂ + 1
      · subst m₁
        exact le_refl _
      · have hle' : m₁ ≤ m₂ := by omega
        exact le_trans (ih m₁ hle') (le_of_lt (hlt m₂ n hn))

theorem mkHier_not_computable (m : ℕ) :
    ¬ Computable (MKHier.{u} m) := by
  intro hcomp
  rcases rayoV_eventually_dominates_computable.{u} hcomp with ⟨C0, hdom⟩
  rcases mkHier_step_strict_lt.{u} with ⟨C1, _, hstep⟩
  rcases mkHier_mono_level.{u} with ⟨C2, _, hmono⟩
  let N : ℕ := max C0 (max C1 C2)
  have hC0N : C0 ≤ N := le_max_left _ _
  have hC1N : C1 ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC2N : C2 ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  by_cases hm : m = 0
  · subst m
    have hlt := hdom N hC0N
    rw [mkHier_zero_eq_rayoMK] at hlt
    exact (not_lt_of_ge (rayoV_le_rayoMK N)) hlt
  · have hm1 : 1 ≤ m := by omega
    have h01 := hstep 0 N hC1N
    have h1m := hmono 1 m N hC2N hm1
    have hRvLt : RayoV.{u} N < MKHier.{u} m N := by
      rw [mkHier_zero_eq_rayoMK] at h01
      exact lt_of_le_of_lt (rayoV_le_rayoMK N) (lt_of_lt_of_le h01 h1m)
    exact (lt_asymm hRvLt (hdom N hC0N)).elim

theorem rayoMK_lt_mkHier_one :
    RayoMK.{0} (10 ^ 100) < MKHier.{0} 1 (10 ^ 100) := by
  have hpow : 10 ^ 10 ≤ 10 ^ 100 :=
    Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 10 ≤ 100)
  have hstep := mkHier_step_strict_lt.{0}
  rcases hstep with ⟨C, hC, hlt⟩
  have hCp : C ≤ 10 ^ 100 := hC.trans hpow
  have h := hlt 0 (10 ^ 100) hCp
  simpa only [mkHier_zero_eq_rayoMK] using h

end SeventhDay
