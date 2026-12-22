/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.UniverseChainDiag

/-! Proof-irrelevant wrappers and order facts for the universal diagonal. -/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.style.longLine false
set_option linter.longDeclaration false

theorem mkevalWith_graphDirectAt_any
    (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds : ℕ} {γ : MKFormula} (hγ : MKFormula.WellScoped 1 0 γ = true)
    {kVar uVar : Var} (hk : WellScopedVar ds kVar = true)
    (hu : WellScopedVar ds uVar = true)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    {h : MKFormula.WellScoped ds 0 (graphDirectAt γ kVar uVar) = true} :
    MKEvalWith trPred (graphDirectAt γ kVar uVar) h A senv Fin.elim0 ↔
      MKEvalWith trPred (graphClosedMK γ)
        (graphClosedMK_wellScoped hγ)
        (ZFSet.pair (EvalVar kVar hk A senv) (EvalVar uVar hu A senv))
        Fin.elim0 Fin.elim0 :=
  (mkevalWith_proof_irrel trPred (graphDirectAt γ kVar uVar) h
    (graphDirectAt_wellScoped hγ hk hu) A senv Fin.elim0).trans
    (mkevalWith_graphDirectAt_iff trPred hγ hk hu A senv)

theorem mkeval_succ_graphTrAt_any (m : ℕ) {γ : MKFormula}
    (hγ : MKFormula.WellScoped 1 0 γ = true)
    (hno : m = 0 → γ.noTr = true) {U : ℕ → ZFSet.{u}}
    (hgraph : ∀ (k : ℕ) (z : ZFSet.{u}),
      MKEval m γ hγ z (fun _ : Fin 1 => vnNat.{u} k) Fin.elim0 ↔ z = U k)
    {ds : ℕ} {kVar uVar : Var}
    (hk : WellScopedVar ds kVar = true)
    (hu : WellScopedVar ds uVar = true)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (hkNat : ∃ k0 : ℕ, EvalVar kVar hk A senv = vnNat.{u} k0)
    {h : MKFormula.WellScoped ds 0 (graphTrAt γ kVar uVar) = true} :
    MKEval (m + 1) (graphTrAt γ kVar uVar) h A senv Fin.elim0 ↔
      ∃ k0 : ℕ, EvalVar kVar hk A senv = vnNat.{u} k0 ∧
        EvalVar uVar hu A senv = U k0 :=
  (mkeval_proof_irrel (m + 1) (graphTrAt γ kVar uVar) h
    (graphTrAt_wellScoped hγ hk hu) A senv Fin.elim0).trans
    (mkeval_succ_graphTrAt_iff m hγ hno hgraph hk hu A senv hkNat)

theorem lt_universalChainMKDiag_iff (U : ℕ → ZFSet.{u}) (n0 r : ℕ) :
    r < UniversalChainMKDiag.{u} U n0 ↔
      r = 0 ∨ ∃ k : ℕ, k ∈ universalChainCandidates.{u} U n0 ∧ r ≤ k := by
  let S := insert 0 (universalChainCandidates.{u} U n0)
  have hne : S.Nonempty := ⟨0, Set.mem_insert 0 _⟩
  have hfin : S.Finite := (finite_universalChainCandidates U n0).insert 0
  have hbdd : BddAbove S := hfin.bddAbove
  have hsup_mem : sSup S ∈ S := hne.csSup_mem hfin
  constructor
  · intro h
    unfold UniversalChainMKDiag at h
    change r < 1 + sSup S at h
    have hr : r ≤ sSup S := by omega
    rcases hsup_mem with hm | hm
    · left
      dsimp only [S] at hr
      rw [hm] at hr
      omega
    · right
      refine ⟨sSup S, hm, hr⟩
  · rintro (rfl | ⟨k, hk, hrk⟩)
    · unfold UniversalChainMKDiag
      omega
    · have hkS : k ∈ S := Set.mem_insert_of_mem 0 hk
      have hks : k ≤ sSup S := le_csSup hbdd hkS
      unfold UniversalChainMKDiag
      dsimp only [S] at hks
      omega

theorem mem_vnNat_universalChainMKDiag_iff (U : ℕ → ZFSet.{u})
    (n0 : ℕ) (y : ZFSet.{u}) :
    y ∈ vnNat.{u} (UniversalChainMKDiag.{u} U n0) ↔
      ∃ r : ℕ, y = vnNat.{u} r ∧
        (r = 0 ∨ ∃ k : ℕ, k ∈ universalChainCandidates.{u} U n0 ∧ r ≤ k) := by
  rw [mem_vnNat_iff]
  constructor
  · rintro ⟨r, hr, hy⟩
    exact ⟨r, hy, (lt_universalChainMKDiag_iff U n0 r).mp hr⟩
  · rintro ⟨r, hy, hr⟩
    exact ⟨r, (lt_universalChainMKDiag_iff U n0 r).mpr hr, hy⟩

theorem zero_lt_universalChainMKDiag (U : ℕ → ZFSet.{u}) (n0 : ℕ) :
    0 < UniversalChainMKDiag.{u} U n0 := by
  unfold UniversalChainMKDiag
  omega

theorem lt_universalChainMKDiag_of_mem (U : ℕ → ZFSet.{u}) {n0 k : ℕ}
    (hk : k ∈ universalChainCandidates.{u} U n0) :
    k < UniversalChainMKDiag.{u} U n0 :=
  (lt_universalChainMKDiag_iff U n0 k).mpr (Or.inr ⟨k, hk, le_refl k⟩)

end SeventhDay
