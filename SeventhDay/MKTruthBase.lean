/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.RayoMK

/-!
# MK syntax trees and the layered MK truth hierarchy

This file defines the Kuratowski encoding of MK syntax, its finite subformula
length table, externally levelled MK semantics, and the finite-budget MK
hierarchy.  Level zero is definitionally the pure MK semantics of `RayoMK`.
-/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
set_option linter.style.longLine false
set_option linter.longDeclaration false

/-! ## Canonical syntax trees and finite tables -/

/-- Kuratowski syntax tree of an MK formula.

The eight mutually exclusive tags are
`0 = e`, `1 = m`, `2 = mc`, `3 = n`, `4 = c`, `5 = q`, `6 = qc`, `7 = tr`.
The index in an `mc` node is stored as its von Neumann natural value. -/
noncomputable def mkAstZF : MKFormula → ZFSet.{u}
  | .e u v =>
      ZFSet.pair (vnNat.{u} 0) (ZFSet.pair (varZF.{u} u) (varZF.{u} v))
  | .m u v =>
      ZFSet.pair (vnNat.{u} 1) (ZFSet.pair (varZF.{u} u) (varZF.{u} v))
  | .mc u c =>
      ZFSet.pair (vnNat.{u} 2) (ZFSet.pair (varZF.{u} u) (vnNat.{u} c.toNat))
  | .n φ => ZFSet.pair (vnNat.{u} 3) (mkAstZF φ)
  | .c φ ψ =>
      ZFSet.pair (vnNat.{u} 4) (ZFSet.pair (mkAstZF φ) (mkAstZF ψ))
  | .q φ => ZFSet.pair (vnNat.{u} 5) (mkAstZF φ)
  | .qc φ => ZFSet.pair (vnNat.{u} 6) (mkAstZF φ)
  | .tr u v =>
      ZFSet.pair (vnNat.{u} 7) (ZFSet.pair (varZF.{u} u) (varZF.{u} v))

theorem mkAstZF_injective : Function.Injective (mkAstZF.{u}) := by
  intro φ
  induction φ with
  | e u v =>
      intro ψ h
      cases ψ <;> simp only [mkAstZF, ZFSet.pair_inj] at h
      · obtain ⟨_, hp⟩ := h
        obtain ⟨h1, h2⟩ := hp
        rw [varZF_injective h1, varZF_injective h2]
      all_goals
        exfalso
        have htag := vnNat_injective h.1
        omega
  | m u v =>
      intro ψ h
      cases ψ <;> simp only [mkAstZF, ZFSet.pair_inj] at h
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · obtain ⟨_, hp⟩ := h
        obtain ⟨h1, h2⟩ := hp
        rw [varZF_injective h1, varZF_injective h2]
      all_goals
        exfalso
        have htag := vnNat_injective h.1
        omega
  | mc u c =>
      intro ψ h
      cases ψ <;> simp only [mkAstZF, ZFSet.pair_inj] at h
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · obtain ⟨_, hp⟩ := h
        obtain ⟨hu, hc⟩ := hp
        have hcu := vnNat_injective hc
        have hc' : c = _ := Index.toNat_injective hcu
        rw [varZF_injective hu, hc']
      all_goals
        exfalso
        have htag := vnNat_injective h.1
        omega
  | n φ ih =>
      intro ψ h
      cases ψ <;> simp only [mkAstZF, ZFSet.pair_inj] at h
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · obtain ⟨_, hp⟩ := h
        rw [ih hp]
      all_goals
        exfalso
        have htag := vnNat_injective h.1
        omega
  | c φ ψ ihφ ihψ =>
      intro χ h
      cases χ <;> simp only [mkAstZF, ZFSet.pair_inj] at h
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · obtain ⟨_, hp⟩ := h
        obtain ⟨h1, h2⟩ := hp
        rw [ihφ h1, ihψ h2]
      all_goals
        exfalso
        have htag := vnNat_injective h.1
        omega
  | q φ ih =>
      intro ψ h
      cases ψ <;> simp only [mkAstZF, ZFSet.pair_inj] at h
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · obtain ⟨_, hp⟩ := h
        rw [ih hp]
      all_goals
        exfalso
        have htag := vnNat_injective h.1
        omega
  | qc φ ih =>
      intro ψ h
      cases ψ <;> simp only [mkAstZF, ZFSet.pair_inj] at h
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · obtain ⟨_, hp⟩ := h
        rw [ih hp]
      · exfalso
        have htag := vnNat_injective h.1
        omega
  | tr u v =>
      intro ψ h
      cases ψ <;> simp only [mkAstZF, ZFSet.pair_inj] at h
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · obtain ⟨_, hp⟩ := h
        obtain ⟨h1, h2⟩ := hp
        rw [varZF_injective h1, varZF_injective h2]

/-- All subformula syntax trees paired with their character lengths. -/
noncomputable def mkAstTableList : MKFormula → List (ZFSet.{u} × ℕ)
  | .e u v => [(mkAstZF (.e u v), (MKFormula.e u v).len)]
  | .m u v => [(mkAstZF (.m u v), (MKFormula.m u v).len)]
  | .mc u c => [(mkAstZF (.mc u c), (MKFormula.mc u c).len)]
  | .n φ => (mkAstZF (.n φ), (MKFormula.n φ).len) :: mkAstTableList φ
  | .c φ ψ => (mkAstZF (.c φ ψ), (MKFormula.c φ ψ).len) ::
      (mkAstTableList φ ++ mkAstTableList ψ)
  | .q φ => (mkAstZF (.q φ), (MKFormula.q φ).len) :: mkAstTableList φ
  | .qc φ => (mkAstZF (.qc φ), (MKFormula.qc φ).len) :: mkAstTableList φ
  | .tr u v => [(mkAstZF (.tr u v), (MKFormula.tr u v).len)]

/-- Finite table of all subformula syntax trees and their lengths. -/
noncomputable def mkAstTableSet (φ : MKFormula) : ZFSet.{u} :=
  (mkAstTableList φ).foldr
    (fun p s => insert (ZFSet.pair p.1 (vnNat.{u} p.2)) s) (∅ : ZFSet.{u})

private theorem mem_foldr_mkAstTable {l : List (ZFSet.{u} × ℕ)} {e : ZFSet.{u}} :
    e ∈ l.foldr (fun p s => insert (ZFSet.pair p.1 (vnNat.{u} p.2)) s) (∅ : ZFSet.{u}) ↔
      ∃ p ∈ l, e = ZFSet.pair p.1 (vnNat.{u} p.2) := by
  induction l with
  | nil =>
      simp only [List.foldr, ZFSet.notMem_empty, List.not_mem_nil, false_and,
        exists_false]
  | cons p l ih =>
      simp only [List.foldr, ZFSet.mem_insert_iff, ih, List.mem_cons]
      constructor
      · rintro (rfl | ⟨q, hq, rfl⟩)
        · exact ⟨p, Or.inl rfl, rfl⟩
        · exact ⟨q, Or.inr hq, rfl⟩
      · rintro ⟨q, rfl | hq, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨q, hq, rfl⟩

theorem mem_mkAstTableSet_iff {φ : MKFormula} {e : ZFSet.{u}} :
    e ∈ mkAstTableSet φ ↔
      ∃ p ∈ mkAstTableList φ, e = ZFSet.pair p.1 (vnNat.{u} p.2) :=
  mem_foldr_mkAstTable

/-! ## Externally levelled MK semantics -/

/-- Validity of an MK formula for naming at level `m`. -/
def mkValidAtLevel (m : ℕ) (φ : MKFormula) : Bool :=
  MKFormula.WellScoped 0 0 φ && (decide (m > 0) || φ.noTr)

theorem mkValidAtLevel_wellScoped {m : ℕ} {φ : MKFormula}
    (h : mkValidAtLevel m φ = true) :
    MKFormula.WellScoped 0 0 φ = true := by
  have hh := h
  simp only [mkValidAtLevel, Bool.and_eq_true] at hh
  exact hh.1

theorem mkValidAtLevel_zero_iff {φ : MKFormula} :
    mkValidAtLevel 0 φ = true ↔
      MKFormula.WellScoped 0 0 φ = true ∧ φ.noTr = true := by
  simp only [mkValidAtLevel, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hws, hno | hno⟩
    · omega
    · exact ⟨hws, hno⟩
  · rintro ⟨hws, hno⟩
    exact ⟨hws, Or.inr hno⟩

theorem mkValidAtLevel_succ_iff (m : ℕ) (φ : MKFormula) :
    mkValidAtLevel (m + 1) φ = true ↔
      MKFormula.WellScoped 0 0 φ = true := by
  simp [mkValidAtLevel]

/-- Externally levelled proof-guarded MK semantics.  At level zero the truth
atom is false; at level `m + 1` it recognises valid level-`m` closed codes. -/
noncomputable def MKEval : (m : ℕ) → {ds dc : ℕ} →
    (φ : MKFormula) → MKFormula.WellScoped ds dc φ = true →
    ZFSet.{u} → (Fin ds → ZFSet.{u}) → (Fin dc → (ZFSet.{u} → Prop)) → Prop
  | 0 => MKEvalWith (fun _ _ => False)
  | m + 1 => MKEvalWith (fun a v =>
      ∃ ψ : MKFormula, ∃ hvalid : mkValidAtLevel m ψ = true,
        a = mkAstZF.{u} ψ ∧
        MKEval m ψ (mkValidAtLevel_wellScoped hvalid)
          v Fin.elim0 Fin.elim0)

theorem mkeval_proof_irrel (m : ℕ) {ds dc : ℕ} (φ : MKFormula)
    (h₁ h₂ : MKFormula.WellScoped ds dc φ = true)
    (a : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) :
    MKEval m φ h₁ a senv cenv ↔ MKEval m φ h₂ a senv cenv := by
  rw [Subsingleton.elim h₁ h₂]

theorem mkeval_zero_iff {ds dc : ℕ} (φ : MKFormula)
    (h : MKFormula.WellScoped ds dc φ = true)
    (a : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) :
    MKEval 0 φ h a senv cenv ↔ MKEvalWith (fun _ _ : ZFSet.{u} => False) φ h a senv cenv :=
  Iff.rfl

theorem mkeval_succ_iff (m : ℕ) {ds dc : ℕ} (φ : MKFormula)
    (h : MKFormula.WellScoped ds dc φ = true)
    (a : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) :
    MKEval (m + 1) φ h a senv cenv ↔
      MKEvalWith (fun a v : ZFSet.{u} =>
        ∃ ψ : MKFormula, ∃ hvalid : mkValidAtLevel m ψ = true,
          a = mkAstZF.{u} ψ ∧
          MKEval m ψ (mkValidAtLevel_wellScoped hvalid)
            v Fin.elim0 Fin.elim0) φ h a senv cenv :=
  Iff.rfl

/-- A level-`m` closed MK formula uniquely names the von Neumann natural `k`. -/
noncomputable def MKName (m : ℕ) (φ : MKFormula) (k : ℕ) : Prop :=
  ∃ hvalid : mkValidAtLevel m φ = true,
    ∀ z : ZFSet.{u}, MKEval m φ (mkValidAtLevel_wellScoped hvalid) z
      Fin.elim0 Fin.elim0 ↔ z = vnNat.{u} k

theorem mkName_unique (m : ℕ) (φ : MKFormula) :
    Set.Subsingleton {k : ℕ | MKName.{u} m φ k} := by
  intro k hk l hl
  rcases hk with ⟨hφ, hkname⟩
  rcases hl with ⟨hφ', hlname⟩
  have hkeval : MKEval m φ (mkValidAtLevel_wellScoped hφ)
      (vnNat.{u} k) Fin.elim0 Fin.elim0 :=
    (hkname (vnNat.{u} k)).mpr rfl
  have hws : MKFormula.WellScoped 0 0 φ = true := mkValidAtLevel_wellScoped hφ
  have hproof := mkeval_proof_irrel m φ (mkValidAtLevel_wellScoped hφ) hws
    (vnNat.{u} k) Fin.elim0 Fin.elim0
  rw [hproof] at hkeval
  have hkl : vnNat.{u} k = vnNat.{u} l :=
    (hlname (vnNat.{u} k)).mp (by
      rw [hproof]
      exact hkeval)
  exact vnNat_injective hkl

/-- Finite-budget candidates at MK level `m`. -/
noncomputable def MKCandidates (m n : ℕ) : Set ℕ :=
  {k : ℕ | ∃ φ : MKFormula, φ.len ≤ n ∧ MKName.{u} m φ k}

theorem finite_mkCandidates (m n : ℕ) :
    (MKCandidates.{u} m n).Finite := by
  have heq : MKCandidates.{u} m n =
      ⋃ φ ∈ mkFormulasLe n, {k : ℕ | MKName.{u} m φ k} := by
    ext k
    simp only [MKCandidates, mkFormulasLe, Set.mem_ofPred_eq,
      Set.mem_iUnion, exists_prop]
  rw [heq]
  exact (finite_mkFormulasLe n).biUnion
    (fun φ _ => (mkName_unique m φ).finite)

/-- Level-`m`, budget-`n` MK hierarchy number. -/
noncomputable def MKHier (m n : ℕ) : ℕ :=
  1 + sSup (insert 0 (MKCandidates.{u} m n))

theorem mkHierSet_nonempty (m n : ℕ) :
    (insert 0 (MKCandidates.{u} m n)).Nonempty :=
  ⟨0, Set.mem_insert 0 _⟩

theorem mkHierSet_bddAbove (m n : ℕ) :
    BddAbove (insert 0 (MKCandidates.{u} m n)) :=
  (finite_mkCandidates m n).insert 0 |>.bddAbove

theorem lt_mkHier_of_name {m n k : ℕ} {φ : MKFormula}
    (hlen : φ.len ≤ n) (hname : MKName.{u} m φ k) :
    k < MKHier.{u} m n := by
  have hk : k ∈ MKCandidates.{u} m n := ⟨φ, hlen, hname⟩
  have hmem : k ∈ insert 0 (MKCandidates.{u} m n) :=
    Set.mem_insert_of_mem 0 hk
  have hle : k ≤ sSup (insert 0 (MKCandidates.{u} m n)) :=
    le_csSup (mkHierSet_bddAbove m n) hmem
  unfold MKHier
  omega

theorem mkHier_le_iff {m n b : ℕ} :
    MKHier.{u} m n ≤ b ↔ 1 ≤ b ∧
      ∀ k ∈ MKCandidates.{u} m n, k + 1 ≤ b := by
  let s := insert 0 (MKCandidates.{u} m n)
  have hsne : s.Nonempty := mkHierSet_nonempty m n
  have hsbd : BddAbove s := mkHierSet_bddAbove m n
  constructor
  · intro h
    have h1 : 1 ≤ b := by unfold MKHier at h; omega
    refine ⟨h1, ?_⟩
    intro k hk
    have hmem : k ∈ s := Set.mem_insert_of_mem 0 hk
    have hk_le : k ≤ sSup s := le_csSup hsbd hmem
    unfold MKHier at h
    dsimp only [s] at h hk_le
    omega
  · rintro ⟨h1, hk⟩
    have hsup : sSup s ≤ b - 1 := by
      apply csSup_le hsne
      intro a ha
      rcases ha with rfl | haC
      · omega
      · have := hk a haC
        omega
    unfold MKHier
    dsimp only [s] at hsup
    omega

theorem pred_mkHier_eq_zero_or_mem (m n : ℕ) :
    MKHier.{u} m n = 1 ∨
      ∃ k ∈ MKCandidates.{u} m n, MKHier.{u} m n = k + 1 := by
  let s := insert 0 (MKCandidates.{u} m n)
  have hmem : sSup s ∈ s :=
    Nat.sSup_mem (mkHierSet_nonempty m n) (mkHierSet_bddAbove m n)
  rcases hmem with hzero | hmemC
  · left
    unfold MKHier
    rw [show sSup s = 0 from hzero]
  · right
    refine ⟨sSup s, hmemC, ?_⟩
    unfold MKHier
    dsimp only [s]
    omega

theorem mkHier_mono_budget {m : ℕ} {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    MKHier.{u} m n₁ ≤ MKHier.{u} m n₂ := by
  let s₁ := insert 0 (MKCandidates.{u} m n₁)
  let s₂ := insert 0 (MKCandidates.{u} m n₂)
  have hsub : s₁ ⊆ s₂ := by
    intro k hk
    rcases hk with rfl | hkC
    · exact Set.mem_insert 0 _
    · rcases hkC with ⟨φ, hlen, hname⟩
      exact Set.mem_insert_of_mem 0 ⟨φ, hlen.trans h, hname⟩
  have hsup : sSup s₁ ≤ sSup s₂ := by
    apply csSup_le (mkHierSet_nonempty m n₁)
    intro a ha
    exact le_csSup (mkHierSet_bddAbove m n₂) (hsub ha)
  unfold MKHier
  dsimp only [s₁, s₂] at hsup
  omega

theorem mkCandidates_zero_eq_rayoMKCandidates (n : ℕ) :
    MKCandidates.{u} 0 n = RayoMKCandidates.{u} n := by
  ext k
  constructor
  · rintro ⟨φ, hlen, hvalid, hname⟩
    have hws := mkValidAtLevel_wellScoped hvalid
    have hno := (mkValidAtLevel_zero_iff.mp hvalid).2
    refine ⟨φ, hlen, hws, hno, ?_⟩
    intro z
    exact hname z
  · rintro ⟨φ, hlen, hws, hno, hname⟩
    refine ⟨φ, hlen, ?_, ?_⟩
    · rw [mkValidAtLevel_zero_iff]
      exact ⟨hws, hno⟩
    · have hvalid : mkValidAtLevel 0 φ = true := by
        rw [mkValidAtLevel_zero_iff]
        exact ⟨hws, hno⟩
      intro z
      have hp := mkeval_proof_irrel 0 φ (mkValidAtLevel_wellScoped hvalid) hws z
        Fin.elim0 Fin.elim0
      exact hp.trans (hname z)

theorem mkHier_zero_eq_rayoMK (n : ℕ) :
    MKHier.{u} 0 n = RayoMK.{u} n := by
  unfold MKHier RayoMK
  rw [mkCandidates_zero_eq_rayoMKCandidates n]

end SeventhDay
