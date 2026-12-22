/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.UniverseChainFinal

/-! The separated index / universe / named-value candidate formula. -/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.style.longLine false
set_option linter.longDeclaration false

/-- A value `r` is forced by every satisfaction class of `(U k, powerset U k)`
to be the value of the table-coded set `a`.  No choice of a formula code is
made here: the code `a` is part of the predicate and has already passed the
reverse length validator. -/
def UniversalCand (U : ℕ → ZFSet.{u}) (k : ℕ) (a : ZFSet.{u}) (r : ℕ) : Prop :=
  ∀ S : ZFSet.{u} → Prop, SetSatAxioms (U k) S →
    ∀ v : ZFSet.{u}, S (SetSatTuple.{u} a 0 0 v
      (∅ : ZFSet.{u}) (∅ : ZFSet.{u})) ↔ v = vnNat.{u} r

/-- For any fixed universe value and code, at most one natural number can be
forced by all satisfaction classes.  This is the uniqueness half of the
finite-superset argument; it uses the canonical raw satisfaction class rather
than choosing one of the quantified classes. -/
theorem universalCand_subsingleton (U : ℕ → ZFSet.{u}) (k : ℕ)
    (a : ZFSet.{u}) :
    Set.Subsingleton {r : ℕ | UniversalCand.{u} U k a r} := by
  intro r hr s hs
  let S := rawSetSatClass (U k)
  have hS : SetSatAxioms (U k) S := rawSetSatClass_axioms (U k)
  have hr' := (hr S hS (vnNat.{u} r)).mpr rfl
  have hs' := (hs S hS (vnNat.{u} r)).mp hr'
  exact vnNat_injective hs'

/-- The finite superset of chain candidates used by the diagonal reflection.
The code `a` must pass `mkAstLenLeTable`, hence is the canonical syntax tree
of a formula of length at most `n`.  Every genuine `ChainCandidates` member is
included; only this inclusion is needed for domination. -/
noncomputable def SuperChainCandidates (U : ℕ → ZFSet.{u}) (n : ℕ) : Set ℕ :=
  {r : ℕ | ∃ k : ℕ, k ≤ n ∧ ∀ S : ZFSet.{u} → Prop,
    SetSatAxioms (U k) S →
      ∃ a : ZFSet.{u}, MKAstLenLeTable.{u} a n ∧
        ∀ v : ZFSet.{u}, S (SetSatTuple.{u} a 0 0 v
          (∅ : ZFSet.{u}) (∅ : ZFSet.{u})) ↔ v = vnNat.{u} r}

noncomputable def SuperChainMKDiag (U : ℕ → ZFSet.{u}) (n : ℕ) : ℕ :=
  1 + sSup (insert 0 (SuperChainCandidates.{u} U n))

theorem superChainCandidates_eq_universal (U : ℕ → ZFSet.{u}) (n : ℕ) :
    SuperChainCandidates.{u} U n = universalChainCandidates.{u} U n := by
  ext r
  constructor
  · rintro ⟨k, hk, H⟩
    refine ⟨k, hk, ?_⟩
    intro S hS
    rcases H S hS with ⟨a, htable, hname⟩
    rcases mkAstLenLeTable_exists_mkAstZF htable with ⟨φ, rfl, hlen⟩
    exact ⟨φ, hlen, hname⟩
  · rintro ⟨k, hk, H⟩
    refine ⟨k, hk, ?_⟩
    intro S hS
    rcases H S hS with ⟨φ, hlen, hname⟩
    exact ⟨mkAstZF.{u} φ, mkAstLenLeTable_complete hlen, hname⟩

theorem finite_superChainCandidates (U : ℕ → ZFSet.{u}) (n : ℕ) :
    (SuperChainCandidates.{u} U n).Finite := by
  have hsub : SuperChainCandidates.{u} U n ⊆
      ⋃ k ∈ {k : ℕ | k ≤ n}, ⋃ φ ∈ mkFormulasLe n,
        {r : ℕ | ∀ v : ZFSet.{u},
          rawSetSatClass (U k)
            (SetSatTuple.{u} (mkAstZF.{u} φ) 0 0 v
              (∅ : ZFSet.{u}) (∅ : ZFSet.{u})) ↔ v = vnNat.{u} r} := by
    rintro r ⟨k, hk, H⟩
    rcases H (rawSetSatClass (U k)) (rawSetSatClass_axioms (U k)) with
      ⟨a, htable, hname⟩
    rcases mkAstLenLeTable_exists_mkAstZF htable with ⟨φ, rfl, hlen⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, mkFormulasLe]
    exact ⟨k, hk, φ, hlen, hname⟩
  have hfin : (⋃ k ∈ {k : ℕ | k ≤ n}, ⋃ φ ∈ mkFormulasLe n,
        {r : ℕ | ∀ v : ZFSet.{u},
          rawSetSatClass (U k)
            (SetSatTuple.{u} (mkAstZF.{u} φ) 0 0 v
              (∅ : ZFSet.{u}) (∅ : ZFSet.{u})) ↔ v = vnNat.{u} r}).Finite := by
    refine (Set.finite_Iic n).biUnion ?_
    intro k _
    exact (finite_mkFormulasLe n).biUnion
      (fun φ _ => (by
        refine Set.Subsingleton.finite ?_
        intro r hr s hs
        have hr' := (hr (vnNat.{u} r)).mpr rfl
        have hs' := (hs (vnNat.{u} r)).mp hr'
        exact vnNat_injective hs'))
  exact hfin.subset hsub

theorem chainCandidates_subset_superChainCandidates
    (U : ℕ → ZFSet.{u}) (n : ℕ) :
    ChainCandidates.{u} U n ⊆ SuperChainCandidates.{u} U n := by
  rintro r ⟨k, hk, φ, hlen, hws, hno, hname⟩
  refine ⟨k, hk, ?_⟩
  intro S hS
  refine ⟨mkAstZF.{u} φ, mkAstLenLeTable_complete hlen, ?_⟩
  intro v
  have hsound := setSatAxioms_sound.{u} hS (ds := 0) (dc := 0) φ hws hno v
    (∅ : ZFSet.{u}) (∅ : ZFSet.{u})
    (by intro i hi; omega) (by intro i hi; omega)
  have htuple : SetSatTuple.{u} (mkAstZF.{u} φ) 0 0 v
      (∅ : ZFSet.{u}) (∅ : ZFSet.{u}) =
      TowerTupleSet.{u} (vnNat.{u} 0) (mkAstZF.{u} φ) (vnNat.{u} 0) v
        (ZFSet.pair (∅ : ZFSet.{u}) (∅ : ZFSet.{u})) := by
    rfl
  rw [htuple, hsound]
  have hnamev := hname v
  have hemp : envOfPrefix (∅ : ZFSet.{u}) 0 = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  rw [hemp]
  exact hnamev

theorem universalChainCandidates_subset_superChainCandidates
    (U : ℕ → ZFSet.{u}) (n : ℕ) :
    universalChainCandidates.{u} U n ⊆ SuperChainCandidates.{u} U n := by
  rw [← superChainCandidates_eq_universal]

theorem mem_superChainCandidates_iff
    (U : ℕ → ZFSet.{u}) (n0 r : ℕ) :
    r ∈ SuperChainCandidates.{u} U n0 ↔
      ∃ k0 : ℕ, k0 ≤ n0 ∧ ∀ S : ZFSet.{u} → Prop,
        SetSatAxioms (U k0) S →
          ∃ a : ZFSet.{u}, MKAstLenLeTable.{u} a n0 ∧
            ∀ v : ZFSet.{u}, S
              (SetSatTuple.{u} a 0 0 v
                (∅ : ZFSet.{u}) (∅ : ZFSet.{u})) ↔
              v = vnNat.{u} r :=
  Iff.rfl

theorem universeChainMKDiag_le_superChainMKDiag
    (U : ℕ → ZFSet.{u}) (n : ℕ) :
    UniverseChainMKDiag.{u} U n ≤ SuperChainMKDiag.{u} U n := by
  have hsub : insert 0 (ChainCandidates.{u} U n) ⊆
      insert 0 (SuperChainCandidates.{u} U n) := by
    intro r hr
    rcases hr with rfl | hr
    · exact Set.mem_insert 0 _
    · exact Set.mem_insert_of_mem 0
        (chainCandidates_subset_superChainCandidates U n hr)
  have hsup := csSup_le (chainSet_nonempty U n)
    (fun a ha => le_csSup ((finite_superChainCandidates U n).insert 0 |>.bddAbove)
      (hsub ha))
  unfold UniverseChainMKDiag SuperChainMKDiag
  omega

/-- `chainCandAtDirect γ n c` binds the index `m ≤ n` and universe value
`U = U m` separately from the named value `c`.  The value `c` is unrestricted. -/
def chainCandAtDirect (γ : MKFormula) (nVar cVar : Var) : MKFormula :=
  .q (.q
    (andMK (Formula.toMK (isFiniteOrdAt (dbVar 1)))
      (andMK (Formula.toMK (ordLeAt (dbVar 1) (liftVarPow 2 nVar)))
        (andMK (graphDirectAt γ (dbVar 1) (dbVar 0))
          (universalCandidateAt (liftVarPow 2 nVar) (liftVarPow 2 cVar)
            (dbVar 0))))))

def chainCandAtTr (γ : MKFormula) (nVar cVar : Var) : MKFormula :=
  .q (.q
    (andMK (Formula.toMK (isFiniteOrdAt (dbVar 1)))
      (andMK (Formula.toMK (ordLeAt (dbVar 1) (liftVarPow 2 nVar)))
        (andMK (graphTrAt γ (dbVar 1) (dbVar 0))
          (universalCandidateAt (liftVarPow 2 nVar) (liftVarPow 2 cVar)
            (dbVar 0))))))

theorem chainCandAtDirect_wellScoped {ds : ℕ} {γ : MKFormula}
    {nVar cVar : Var} (hγ : MKFormula.WellScoped 1 0 γ = true)
    (hn : WellScopedVar ds nVar = true)
    (hc : WellScopedVar ds cVar = true) :
    MKFormula.WellScoped ds 0 (chainCandAtDirect γ nVar cVar) = true := by
  unfold chainCandAtDirect
  change MKFormula.WellScoped (ds + 2) 0
    (andMK (Formula.toMK (isFiniteOrdAt (dbVar 1)))
      (andMK (Formula.toMK (ordLeAt (dbVar 1) (liftVarPow 2 nVar)))
        (andMK (graphDirectAt γ (dbVar 1) (dbVar 0))
          (universalCandidateAt (liftVarPow 2 nVar) (liftVarPow 2 cVar)
            (dbVar 0))))) = true
  apply andMK_wellScoped
  · apply toMK_wellScoped
    exact isFiniteOrdAt_wellScoped
      (bound_of_lt (d := ds + 2) (k := 1) (by omega))
  apply andMK_wellScoped
  · apply toMK_wellScoped
    exact ordLeAt_wellScoped
      (bound_of_lt (d := ds + 2) (k := 1) (by omega))
      (liftVarPow_wellScoped hn 2)
  apply andMK_wellScoped
  · exact graphDirectAt_wellScoped hγ
      (bound_of_lt (d := ds + 2) (k := 1) (by omega))
      (bound_of_lt (d := ds + 2) (k := 0) (by omega))
  · exact universalCandidateAt_wellScoped
      (liftVarPow_wellScoped hn 2) (liftVarPow_wellScoped hc 2)
      (bound_of_lt (d := ds + 2) (k := 0) (by omega))

theorem chainCandAtTr_wellScoped {ds : ℕ} {γ : MKFormula}
    {nVar cVar : Var} (hγ : MKFormula.WellScoped 1 0 γ = true)
    (hn : WellScopedVar ds nVar = true)
    (hc : WellScopedVar ds cVar = true) :
    MKFormula.WellScoped ds 0 (chainCandAtTr γ nVar cVar) = true := by
  unfold chainCandAtTr
  change MKFormula.WellScoped (ds + 2) 0
    (andMK (Formula.toMK (isFiniteOrdAt (dbVar 1)))
      (andMK (Formula.toMK (ordLeAt (dbVar 1) (liftVarPow 2 nVar)))
        (andMK (graphTrAt γ (dbVar 1) (dbVar 0))
          (universalCandidateAt (liftVarPow 2 nVar) (liftVarPow 2 cVar)
            (dbVar 0))))) = true
  apply andMK_wellScoped
  · apply toMK_wellScoped
    exact isFiniteOrdAt_wellScoped
      (bound_of_lt (d := ds + 2) (k := 1) (by omega))
  apply andMK_wellScoped
  · apply toMK_wellScoped
    exact ordLeAt_wellScoped
      (bound_of_lt (d := ds + 2) (k := 1) (by omega))
      (liftVarPow_wellScoped hn 2)
  apply andMK_wellScoped
  · exact graphTrAt_wellScoped hγ
      (bound_of_lt (d := ds + 2) (k := 1) (by omega))
      (bound_of_lt (d := ds + 2) (k := 0) (by omega))
  · exact universalCandidateAt_wellScoped
      (liftVarPow_wellScoped hn 2) (liftVarPow_wellScoped hc 2)
      (bound_of_lt (d := ds + 2) (k := 0) (by omega))

end SeventhDay
