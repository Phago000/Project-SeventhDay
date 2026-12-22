/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.UniverseChainNames

/-! Length bounds and the two final domination theorems for M2b. -/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.style.longLine false
set_option linter.longDeclaration false

private theorem mkBindStep_len_local (φ : Formula) (R : MKFormula) :
    (mkBindStep φ R).len = (substX (.b .z) φ).len + R.len + 2 := by
  unfold mkBindStep
  simp only [MKFormula.len, MKFormula.encode, List.length_cons,
    List.length_append]
  have hto : (Formula.toMK (substX (.b .z) φ)).encode.length =
      (substX (.b .z) φ).len := by
    rw [← MKFormula.len, toMK_len]
  rw [hto]
  omega

private theorem substX_bz_len_eq_bindPotential_local (φ : Formula) :
    (substX (.b .z) φ).len = bindPotential φ := by
  unfold substX bindPotential xCost
  rw [substXAt_bz_length]

theorem superDiagFormula_len_le
    (C : Var → Var → MKFormula) (n : ℕ) :
    (superDiagFormula C n).len ≤
      (superDiagTemplate C).len + 68 + 2069 * Nat.log2 n := by
  unfold superDiagFormula
  rw [mkBindStep_len_local, substX_bz_len_eq_bindPotential_local]
  have h := binaryFormula_potential_le n
  omega

private theorem superDiag_log2_half {n : ℕ} (hn : 2 ≤ n) :
    Nat.log2 n = Nat.log2 (n / 2) + 1 := by
  rw [Nat.log2_def n]
  simp only [hn, ↓reduceIte]

private theorem superDiag_log2_mul_4096_le_self {n : ℕ} (hn : 65536 ≤ n) :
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
        have hlog := superDiag_log2_half hn2
        have hmge : 65536 ≤ n / 2 := by
          rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
          omega
        have hmlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
        have ih' := ih (n / 2) hmlt hmge
        have h2m : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
        rw [hlog]
        omega

theorem exists_superDiagFormula_len_self
    (C : Var → Var → MKFormula) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (superDiagFormula C n).len ≤ n := by
  let K := (superDiagTemplate C).len + 68
  refine ⟨max 65536 (2 ^ (K + 1)), ?_⟩
  intro n hn
  have hnMain : 65536 ≤ n := le_trans (le_max_left _ _) hn
  have hnPow : 2 ^ (K + 1) ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : n ≠ 0 := by omega
  have hlogK : K + 1 ≤ Nat.log2 n := by
    rw [Nat.le_log2 hn0]
    exact hnPow
  have h4096 := superDiag_log2_mul_4096_le_self hnMain
  have hcoeff : 2069 * Nat.log2 n + K ≤ 4096 * Nat.log2 n := by
    have hK : K ≤ Nat.log2 n := by omega
    omega
  have hlen := superDiagFormula_len_le C n
  dsimp only [K] at hcoeff hlen
  omega

theorem rayoMK_dominates_pureMK_universe_chain
    {U : ℕ → ZFSet.{u}} (hU : GraphDefinableAt.{u} 0 U) :
    ∃ C : ℕ, ∀ n : ℕ, C ≤ n →
      UniverseChainMKDiag.{u} U n < RayoMK.{u} n := by
  rcases hU with ⟨γ, hγ, hno, hgraph⟩
  have hno' : γ.noTr = true := hno rfl
  obtain ⟨N, hN⟩ := exists_superDiagFormula_len_self
    (fun nVar cVar => chainCandAtDirect γ nVar cVar)
  refine ⟨N, ?_⟩
  intro n hn
  have hlen : (superDiagFormula
      (fun nVar cVar => chainCandAtDirect γ nVar cVar) n).len ≤ n :=
    hN n hn
  have hname := superDiagFormulaDirect_pureMKName hγ hno' hgraph n
  have hlt := lt_rayoMK_of_name hlen hname
  have hle := universeChainMKDiag_le_superChainMKDiag U n
  omega

theorem mkHier_dominates_definable_universe_chain
    {m : ℕ} {U : ℕ → ZFSet.{u}} (hU : GraphDefinableAt.{u} m U) :
    ∃ C : ℕ, ∀ n : ℕ, C ≤ n →
      UniverseChainMKDiag.{u} U n < MKHier.{u} (m + 1) n := by
  rcases hU with ⟨γ, hγ, hno, hgraph⟩
  obtain ⟨N, hN⟩ := exists_superDiagFormula_len_self
    (fun nVar cVar => chainCandAtTr γ nVar cVar)
  refine ⟨N, ?_⟩
  intro n hn
  have hlen : (superDiagFormula
      (fun nVar cVar => chainCandAtTr γ nVar cVar) n).len ≤ n :=
    hN n hn
  have hname := superDiagFormulaTr_mkName m hγ hno hgraph n
  have hlt := lt_mkHier_of_name hlen hname
  have hle := universeChainMKDiag_le_superChainMKDiag U n
  omega

end SeventhDay
