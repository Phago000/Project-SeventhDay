/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.MKMirrorDomination
public import SeventhDay.MKTruthBase

/-!
# Second-order satisfaction in set universes

We define the two-sorted semantics over a set universe `U`, with set
quantifiers ranging over `U` and class quantifiers ranging over
`ZFSet.powerset U`, together with the syntax codes used to reflect it.
-/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
set_option linter.style.longLine false
set_option linter.longDeclaration false

/-- Second-order MK semantics in the set universe `(U, powerset U)`. -/
noncomputable def SecondOrderSetEval (U : ZFSet.{u}) : {ds dc : ℕ} →
    (φ : MKFormula) → MKFormula.WellScoped ds dc φ = true →
    φ.noTr = true → ZFSet.{u} → (Fin ds → ZFSet.{u}) →
    (Fin dc → ZFSet.{u}) → Prop
  | _, _, .e u v, h, _, a, senv, _ =>
      let h' : WellScopedVar _ u = true ∧ WellScopedVar _ v = true := by
        simpa only [MKFormula.WellScoped, Bool.and_eq_true] using h
      EvalVar u h'.1 a senv = EvalVar v h'.2 a senv
  | _, _, .m u v, h, _, a, senv, _ =>
      let h' : WellScopedVar _ u = true ∧ WellScopedVar _ v = true := by
        simpa only [MKFormula.WellScoped, Bool.and_eq_true] using h
      EvalVar u h'.1 a senv ∈ EvalVar v h'.2 a senv
  | _, _, .mc u idx, h, _, a, senv, cenv =>
      let h' : WellScopedVar _ u = true ∧ idx.toNat < _ := by
        simpa only [MKFormula.WellScoped, Bool.and_eq_true,
          decide_eq_true_eq] using h
      EvalVar u h'.1 a senv ∈ cenv ⟨idx.toNat, h'.2⟩
  | _, _, .n φ, h, hno, a, senv, cenv =>
      ¬ SecondOrderSetEval U φ (by simpa only [MKFormula.WellScoped] using h)
        (by simpa only [MKFormula.noTr] using hno) a senv cenv
  | _, _, .c φ ψ, h, hno, a, senv, cenv =>
      let h' : MKFormula.WellScoped _ _ φ = true ∧
          MKFormula.WellScoped _ _ ψ = true := by
        simpa only [MKFormula.WellScoped, Bool.and_eq_true] using h
      let hno' : φ.noTr = true ∧ ψ.noTr = true := by
        simpa only [MKFormula.noTr, Bool.and_eq_true] using hno
      SecondOrderSetEval U φ h'.1 hno'.1 a senv cenv ∧
        SecondOrderSetEval U ψ h'.2 hno'.2 a senv cenv
  | _, _, .q φ, h, hno, a, senv, cenv =>
      ∃ y : ZFSet.{u}, y ∈ U ∧
        SecondOrderSetEval U φ (by simpa only [MKFormula.WellScoped] using h)
          (by simpa only [MKFormula.noTr] using hno) a (pushEnv y senv) cenv
  | _, _, .qc φ, h, hno, a, senv, cenv =>
      ∃ X : ZFSet.{u}, X ∈ ZFSet.powerset U ∧
        SecondOrderSetEval U φ (by simpa only [MKFormula.WellScoped] using h)
          (by simpa only [MKFormula.noTr] using hno) a senv (pushEnv X cenv)
  | _, _, .tr u v, _, hno, _, _, _ =>
      False.elim (by simp [MKFormula.noTr] at hno)

theorem secondOrderSetEval_proof_irrel (U : ZFSet.{u}) {ds dc : ℕ}
    (φ : MKFormula) (h₁ h₂ : MKFormula.WellScoped ds dc φ = true)
    (n₁ n₂ : φ.noTr = true) (a : ZFSet.{u})
    (senv : Fin ds → ZFSet.{u}) (cenv : Fin dc → ZFSet.{u}) :
    SecondOrderSetEval U φ h₁ n₁ a senv cenv ↔
      SecondOrderSetEval U φ h₂ n₂ a senv cenv := by
  rw [Subsingleton.elim h₁ h₂, Subsingleton.elim n₁ n₂]

/-- Closed formulas uniquely naming a natural in `(U, powerset U)`. -/
def ChainName (U : ℕ → ZFSet.{u}) (k : ℕ) (φ : MKFormula) (r : ℕ) : Prop :=
  ∃ (hws : MKFormula.WellScoped 0 0 φ = true) (hno : φ.noTr = true),
    ∀ z : ZFSet.{u}, SecondOrderSetEval (U k) φ hws hno z Fin.elim0 Fin.elim0 ↔
      z = vnNat.{u} r

theorem chainName_unique (U : ℕ → ZFSet.{u}) (k : ℕ) (φ : MKFormula) :
    Set.Subsingleton {r : ℕ | ChainName.{u} U k φ r} := by
  intro r hr s hs
  rcases hr with ⟨hws, hno, hr⟩
  rcases hs with ⟨hws', hno', hs⟩
  have heval := (hr (vnNat.{u} r)).mpr rfl
  have hrel := secondOrderSetEval_proof_irrel (U k) φ hws hws' hno hno'
    (vnNat.{u} r) Fin.elim0 Fin.elim0
  rw [hrel] at heval
  exact vnNat_injective ((hs (vnNat.{u} r)).mp heval)

/-- Candidates over all universes `U k` for `k ≤ n` and formula budget `n`. -/
def ChainCandidates (U : ℕ → ZFSet.{u}) (n : ℕ) : Set ℕ :=
  {r : ℕ | ∃ k : ℕ, k ≤ n ∧ ∃ φ : MKFormula, φ.len ≤ n ∧ ChainName.{u} U k φ r}

theorem finite_chainCandidates (U : ℕ → ZFSet.{u}) (n : ℕ) :
    (ChainCandidates.{u} U n).Finite := by
  have hsub : ChainCandidates.{u} U n ⊆
      ⋃ k ∈ {k : ℕ | k ≤ n}, ⋃ φ ∈ mkFormulasLe n,
        {r : ℕ | ChainName.{u} U k φ r} := by
    intro r hr
    rcases hr with ⟨k, hk, φ, hlen, hname⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, mkFormulasLe]
    exact ⟨k, hk, φ, hlen, hname⟩
  have hfinSet : (⋃ k ∈ {k : ℕ | k ≤ n},
      ⋃ φ ∈ mkFormulasLe n, {r : ℕ | ChainName.{u} U k φ r}).Finite := by
    refine (Set.finite_Iic n).biUnion ?_
    intro k _
    exact (finite_mkFormulasLe n).biUnion
      (fun φ _ => (chainName_unique U k φ).finite)
  exact hfinSet.subset hsub

/-- Diagonal upper bound for a set-universe chain. -/
noncomputable def UniverseChainMKDiag (U : ℕ → ZFSet.{u}) (n : ℕ) : ℕ :=
  1 + sSup (insert 0 (ChainCandidates.{u} U n))

theorem chainSet_nonempty (U : ℕ → ZFSet.{u}) (n : ℕ) :
    (insert 0 (ChainCandidates.{u} U n)).Nonempty :=
  ⟨0, Set.mem_insert 0 _⟩

theorem chainSet_bddAbove (U : ℕ → ZFSet.{u}) (n : ℕ) :
    BddAbove (insert 0 (ChainCandidates.{u} U n)) :=
  (finite_chainCandidates U n).insert 0 |>.bddAbove

theorem lt_universeChainMKDiag_of_chainName {U : ℕ → ZFSet.{u}} {n r k : ℕ}
    {φ : MKFormula} (hk : k ≤ n) (hlen : φ.len ≤ n)
    (hname : ChainName.{u} U k φ r) :
    r < UniverseChainMKDiag U n := by
  have hr : r ∈ ChainCandidates.{u} U n := ⟨k, hk, φ, hlen, hname⟩
  have hmem : r ∈ insert 0 (ChainCandidates.{u} U n) :=
    Set.mem_insert_of_mem 0 hr
  have hle : r ≤ sSup (insert 0 (ChainCandidates.{u} U n)) :=
    le_csSup (chainSet_bddAbove U n) hmem
  unfold UniverseChainMKDiag
  omega

theorem universeChainMKDiag_le_iff {U : ℕ → ZFSet.{u}} {n b : ℕ} :
    UniverseChainMKDiag U n ≤ b ↔ 1 ≤ b ∧
      ∀ r ∈ ChainCandidates.{u} U n, r + 1 ≤ b := by
  let s := insert 0 (ChainCandidates.{u} U n)
  have hsne : s.Nonempty := chainSet_nonempty U n
  have hsbd : BddAbove s := chainSet_bddAbove U n
  constructor
  · intro h
    have h1 : 1 ≤ b := by unfold UniverseChainMKDiag at h; omega
    refine ⟨h1, ?_⟩
    intro r hr
    have hmem : r ∈ s := Set.mem_insert_of_mem 0 hr
    have hr_le : r ≤ sSup s := le_csSup hsbd hmem
    unfold UniverseChainMKDiag at h
    dsimp only [s] at h hr_le
    omega
  · rintro ⟨h1, hr⟩
    have hsup : sSup s ≤ b - 1 := by
      apply csSup_le hsne
      intro a ha
      rcases ha with rfl | haC
      · omega
      · have := hr a haC
        omega
    unfold UniverseChainMKDiag
    dsimp only [s] at hsup
    omega

theorem universeChainMKDiag_mono_budget {U : ℕ → ZFSet.{u}} {n₁ n₂ : ℕ}
    (h : n₁ ≤ n₂) :
    UniverseChainMKDiag U n₁ ≤ UniverseChainMKDiag U n₂ := by
  let s₁ := insert 0 (ChainCandidates.{u} U n₁)
  let s₂ := insert 0 (ChainCandidates.{u} U n₂)
  have hsub : s₁ ⊆ s₂ := by
    intro r hr
    rcases hr with rfl | hrC
    · exact Set.mem_insert 0 _
    · rcases hrC with ⟨k, hk, φ, hlen, hname⟩
      exact Set.mem_insert_of_mem 0 ⟨k, hk.trans h, φ, hlen.trans h, hname⟩
  have hsup : sSup s₁ ≤ sSup s₂ := by
    apply csSup_le (chainSet_nonempty U n₁)
    intro a ha
    exact le_csSup (chainSet_bddAbove U n₂) (hsub ha)
  unfold UniverseChainMKDiag
  dsimp only [s₁, s₂] at hsup
  omega

/-- A two-argument, closed-class MK formula of level `m` defines the graph of
the sequence `U`.  The ambient value is the output and the single bound set
variable is its index. -/
def GraphDefinableAt (m : ℕ) (U : ℕ → ZFSet.{u}) : Prop :=
  ∃ (γ : MKFormula) (hws : MKFormula.WellScoped 1 0 γ = true),
    (m = 0 → γ.noTr = true) ∧
      ∀ (k : ℕ) (z : ZFSet.{u}),
        MKEval.{u} m γ hws z (fun _ : Fin 1 => vnNat.{u} k) Fin.elim0 ↔
          z = U k

end SeventhDay
