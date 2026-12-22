/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.ClassBinary
public import Mathlib.Order.Lattice.Nat

/-!
# Truth-class Rayo values on the true class of ZF sets

This file defines unique first-order naming in the actual class of all ZF
sets, the finite candidate sets, the true-class Rayo value, and its compactness
and growth properties.
-/

@[expose] public section

namespace SeventhDay

universe u

/-- A nine-character formula uniquely names the von Neumann natural `k`
in the whole class of ZF sets. -/
def ClassName (φ : Formula) (k : ℕ) : Prop :=
  ∃ h : WellScoped 0 φ = true,
    ∀ z : ZFSet.{u}, ClassEval φ h z Fin.elim0 ↔ z = vnNat.{u} k

theorem className_unique (φ : Formula) :
    Set.Subsingleton {k : ℕ | ClassName.{u} φ k} := by
  intro k hk l hl
  rcases hk with ⟨hφ, hkname⟩
  rcases hl with ⟨hφ', hlname⟩
  have hkeval : ClassEval φ hφ (vnNat.{u} k) Fin.elim0 :=
    (hkname (vnNat.{u} k)).mpr rfl
  have hφ' : hφ = hφ' := Subsingleton.elim _ _
  rw [hφ'] at hkeval
  have hkl : vnNat.{u} k = vnNat.{u} l := (hlname (vnNat.{u} k)).mp hkeval
  exact vnNat_injective hkl

/-- The numerical candidates named by formulas of cost at most `n`. -/
def RayoVCandidates (n : ℕ) : Set ℕ :=
  {k : ℕ | ∃ φ : Formula, φ.len ≤ n ∧ ClassName.{u} φ k}

theorem finite_rayoVCandidates (n : ℕ) :
    (RayoVCandidates.{u} n).Finite := by
  have heq : RayoVCandidates.{u} n =
      ⋃ φ ∈ FormulasLe n, {k : ℕ | ClassName.{u} φ k} := by
    ext k
    simp only [RayoVCandidates, FormulasLe, Set.mem_ofPred_eq, Set.mem_iUnion,
      exists_prop]
  rw [heq]
  exact (finite_formulasLe n).biUnion
    (fun φ _ => (className_unique φ).finite)

/-- True-class Rayo value: one more than the largest number named by a formula
of at most `n` characters. -/
noncomputable def RayoV (n : ℕ) : ℕ :=
  1 + sSup (insert 0 (RayoVCandidates.{u} n))

private theorem rayoSet_nonempty (n : ℕ) :
    (insert 0 (RayoVCandidates.{u} n)).Nonempty :=
  ⟨0, Set.mem_insert 0 _⟩

private theorem rayoSet_bddAbove (n : ℕ) :
    BddAbove (insert 0 (RayoVCandidates.{u} n)) :=
  (finite_rayoVCandidates n).insert 0 |>.bddAbove

theorem lt_rayoV_of_name {n k : ℕ} {φ : Formula}
    (hlen : φ.len ≤ n) (hname : ClassName.{u} φ k) : k < RayoV.{u} n := by
  have hk : k ∈ RayoVCandidates.{u} n := ⟨φ, hlen, hname⟩
  have hmem : k ∈ insert 0 (RayoVCandidates.{u} n) :=
    Set.mem_insert_of_mem 0 hk
  have hle : k ≤ sSup (insert 0 (RayoVCandidates.{u} n)) :=
    le_csSup (rayoSet_bddAbove n) hmem
  unfold RayoV
  omega

theorem rayoV_le_iff {n m : ℕ} :
    RayoV.{u} n ≤ m ↔ 1 ≤ m ∧
      ∀ k ∈ RayoVCandidates.{u} n, k + 1 ≤ m := by
  let s := insert 0 (RayoVCandidates.{u} n)
  have hsne : s.Nonempty := rayoSet_nonempty n
  have hsbd : BddAbove s := rayoSet_bddAbove n
  constructor
  · intro h
    have h1 : 1 ≤ m := by unfold RayoV at h; omega
    refine ⟨h1, ?_⟩
    intro k hk
    have hmem : k ∈ s := Set.mem_insert_of_mem 0 hk
    have hk_le : k ≤ sSup s := le_csSup hsbd hmem
    unfold RayoV at h
    dsimp only [s] at h hk_le
    omega
  · rintro ⟨h1, hk⟩
    have hsup : sSup s ≤ m - 1 := by
      apply csSup_le hsne
      intro b hb
      rcases hb with rfl | hbC
      · omega
      · have := hk b hbC
        omega
    unfold RayoV
    dsimp only [s] at hsup
    omega

theorem pred_rayoV_eq_zero_or_mem (n : ℕ) :
    RayoV.{u} n = 1 ∨
      ∃ k ∈ RayoVCandidates.{u} n, RayoV.{u} n = k + 1 := by
  let s := insert 0 (RayoVCandidates.{u} n)
  have hmem : sSup s ∈ s := Nat.sSup_mem (rayoSet_nonempty n) (rayoSet_bddAbove n)
  rcases hmem with hzero | hmemC
  · left
    unfold RayoV
    rw [show sSup s = 0 from hzero]
  · right
    refine ⟨sSup s, hmemC, ?_⟩
    unfold RayoV
    dsimp only [s]
    omega

theorem rayoV_mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    RayoV.{u} n₁ ≤ RayoV.{u} n₂ := by
  let s₁ := insert 0 (RayoVCandidates.{u} n₁)
  let s₂ := insert 0 (RayoVCandidates.{u} n₂)
  have hsub : s₁ ⊆ s₂ := by
    intro k hk
    rcases hk with rfl | hkC
    · exact Set.mem_insert 0 _
    · rcases hkC with ⟨φ, hlen, hname⟩
      exact Set.mem_insert_of_mem 0 ⟨φ, hlen.trans h, hname⟩
  have hsup : sSup s₁ ≤ sSup s₂ := by
    apply csSup_le (rayoSet_nonempty n₁)
    intro b hb
    exact le_csSup (rayoSet_bddAbove n₂) (hsub hb)
  unfold RayoV
  dsimp only [s₁, s₂] at hsup
  omega

theorem binaryFormula_ClassName (n : ℕ) :
    ClassName.{u} (binaryFormula n) n := by
  exact ⟨binaryFormula_wellScoped n, binaryFormula_names n⟩

theorem lt_rayoV_self :
    ∃ C : ℕ, C ≤ 10 ^ 6 ∧ ∀ n : ℕ, C ≤ n → n < RayoV.{u} n := by
  refine ⟨65536, by decide, ?_⟩
  intro n hn
  exact lt_rayoV_of_name (binaryFormula_len_le_self hn) (binaryFormula_ClassName n)

end SeventhDay
