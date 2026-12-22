/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.MKSyntax
public import SeventhDay.ClassComputable

/-!
# Pure second-order MK truth semantics and the Rayo MK value

This file defines proof-guarded two-sorted MK semantics, its pure fragment,
the finite candidate sets, `RayoMK`, and the compactness and incomputability
properties needed by the mirror-tower layer.
-/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false

/-- Push a class predicate at index zero of a finite class environment. -/
def pushClassEnv {dc : ℕ} (X : ZFSet.{u} → Prop)
    (cenv : Fin dc → (ZFSet.{u} → Prop)) : Fin (dc + 1) → (ZFSet.{u} → Prop) :=
  Fin.cases X cenv

/-- Proof-guarded two-sorted MK semantics at fixed set and class depths. -/
def MKEvalWith (trPred : ZFSet.{u} → ZFSet.{u} → Prop) {ds dc : ℕ} :
    (φ : MKFormula) → MKFormula.WellScoped ds dc φ = true →
    ZFSet.{u} → (Fin ds → ZFSet.{u}) →
    (Fin dc → (ZFSet.{u} → Prop)) → Prop
  | .e u v, h, a, senv, _cenv =>
      let h' : WellScopedVar ds u = true ∧ WellScopedVar ds v = true := by
        simpa only [MKFormula.WellScoped, Bool.and_eq_true] using h
      EvalVar u h'.1 a senv = EvalVar v h'.2 a senv
  | .m u v, h, a, senv, _cenv =>
      let h' : WellScopedVar ds u = true ∧ WellScopedVar ds v = true := by
        simpa only [MKFormula.WellScoped, Bool.and_eq_true] using h
      EvalVar u h'.1 a senv ∈ EvalVar v h'.2 a senv
  | .mc u idx, h, a, senv, cenv =>
      let h' : WellScopedVar ds u = true ∧ idx.toNat < dc := by
        simpa only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq] using h
      (cenv ⟨idx.toNat, h'.2⟩) (EvalVar u h'.1 a senv)
  | .n φ, h, a, senv, cenv =>
      ¬ MKEvalWith trPred φ (by simpa only [MKFormula.WellScoped] using h)
        a senv cenv
  | .c φ ψ, h, a, senv, cenv =>
      let h' : MKFormula.WellScoped ds dc φ = true ∧
          MKFormula.WellScoped ds dc ψ = true := by
        simpa only [MKFormula.WellScoped, Bool.and_eq_true] using h
      MKEvalWith trPred φ h'.1 a senv cenv ∧
        MKEvalWith trPred ψ h'.2 a senv cenv
  | .q φ, h, a, senv, cenv =>
      ∃ y : ZFSet.{u}, MKEvalWith trPred φ
        (by simpa only [MKFormula.WellScoped] using h) a (pushEnv y senv) cenv
  | .qc φ, h, a, senv, cenv =>
      ∃ X : ZFSet.{u} → Prop, MKEvalWith trPred φ
        (by simpa only [MKFormula.WellScoped] using h) a senv (pushClassEnv X cenv)
  | .tr u v, h, a, senv, _cenv =>
      let h' : WellScopedVar ds u = true ∧ WellScopedVar ds v = true := by
        simpa only [MKFormula.WellScoped, Bool.and_eq_true] using h
      trPred (EvalVar u h'.1 a senv) (EvalVar v h'.2 a senv)

theorem mkevalWith_proof_irrel (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} (φ : MKFormula) (h₁ h₂ : MKFormula.WellScoped ds dc φ = true)
    (a : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) :
    MKEvalWith trPred φ h₁ a senv cenv ↔
      MKEvalWith trPred φ h₂ a senv cenv := by
  rw [Subsingleton.elim h₁ h₂]

theorem mkevalWith_formula_congr (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {φ ψ : MKFormula}
    (hφ : MKFormula.WellScoped ds dc φ = true)
    (hψ : MKFormula.WellScoped ds dc ψ = true) (heq : φ = ψ)
    (a : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) :
    MKEvalWith trPred φ hφ a senv cenv ↔
      MKEvalWith trPred ψ hψ a senv cenv := by
  cases heq
  exact mkevalWith_proof_irrel trPred φ hφ hψ a senv cenv

/-- Pure MK semantics, with the truth-jump atom interpreted as false. -/
abbrev PureMKEval {ds dc : ℕ} (φ : MKFormula)
    (h : MKFormula.WellScoped ds dc φ = true) (a : ZFSet.{u})
    (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) : Prop :=
  MKEvalWith (fun _ _ => False) φ h a senv cenv

/-- A pure, closed MK formula uniquely names the von Neumann natural `k`. -/
def PureMKName (φ : MKFormula) (k : ℕ) : Prop :=
  ∃ (hws : MKFormula.WellScoped 0 0 φ = true) (_hno : φ.noTr = true),
    ∀ z : ZFSet.{u}, PureMKEval φ hws z Fin.elim0 Fin.elim0 ↔
      z = vnNat.{u} k

theorem pureMKName_unique (φ : MKFormula) :
    Set.Subsingleton {k : ℕ | PureMKName.{u} φ k} := by
  intro k hk l hl
  rcases hk with ⟨hφ, _, hkname⟩
  rcases hl with ⟨hφ', _, hlname⟩
  have hkeval : PureMKEval φ hφ (vnNat.{u} k) Fin.elim0 Fin.elim0 :=
    (hkname (vnNat.{u} k)).mpr rfl
  have hproof : hφ = hφ' := Subsingleton.elim _ _
  rw [hproof] at hkeval
  have hkl : vnNat.{u} k = vnNat.{u} l := (hlname (vnNat.{u} k)).mp hkeval
  exact vnNat_injective hkl

/-- Numerical candidates named by pure MK formulas of cost at most `n`. -/
def RayoMKCandidates (n : ℕ) : Set ℕ :=
  {k : ℕ | ∃ φ : MKFormula, φ.len ≤ n ∧ PureMKName.{u} φ k}

theorem finite_rayoMKCandidates (n : ℕ) :
    (RayoMKCandidates.{u} n).Finite := by
  have heq : RayoMKCandidates.{u} n =
      ⋃ φ ∈ mkFormulasLe n, {k : ℕ | PureMKName.{u} φ k} := by
    ext k
    simp only [RayoMKCandidates, mkFormulasLe, Set.mem_ofPred_eq,
      Set.mem_iUnion, exists_prop]
  rw [heq]
  exact (finite_mkFormulasLe n).biUnion
    (fun φ _ => (pureMKName_unique φ).finite)

/-- The pure second-order Rayo value for MK formulas of at most `n` characters. -/
noncomputable def RayoMK (n : ℕ) : ℕ :=
  1 + sSup (insert 0 (RayoMKCandidates.{u} n))

private theorem rayoMKSet_nonempty (n : ℕ) :
    (insert 0 (RayoMKCandidates.{u} n)).Nonempty :=
  ⟨0, Set.mem_insert 0 _⟩

private theorem rayoMKSet_bddAbove (n : ℕ) :
    BddAbove (insert 0 (RayoMKCandidates.{u} n)) :=
  (finite_rayoMKCandidates n).insert 0 |>.bddAbove

theorem lt_rayoMK_of_name {n k : ℕ} {φ : MKFormula}
    (hlen : φ.len ≤ n) (hname : PureMKName.{u} φ k) : k < RayoMK.{u} n := by
  have hk : k ∈ RayoMKCandidates.{u} n := ⟨φ, hlen, hname⟩
  have hmem : k ∈ insert 0 (RayoMKCandidates.{u} n) :=
    Set.mem_insert_of_mem 0 hk
  have hle : k ≤ sSup (insert 0 (RayoMKCandidates.{u} n)) :=
    le_csSup (rayoMKSet_bddAbove n) hmem
  unfold RayoMK
  omega

theorem rayoMK_le_iff {n m : ℕ} :
    RayoMK.{u} n ≤ m ↔ 1 ≤ m ∧
      ∀ k ∈ RayoMKCandidates.{u} n, k + 1 ≤ m := by
  let s := insert 0 (RayoMKCandidates.{u} n)
  have hsne : s.Nonempty := rayoMKSet_nonempty n
  have hsbd : BddAbove s := rayoMKSet_bddAbove n
  constructor
  · intro h
    have h1 : 1 ≤ m := by unfold RayoMK at h; omega
    refine ⟨h1, ?_⟩
    intro k hk
    have hmem : k ∈ s := Set.mem_insert_of_mem 0 hk
    have hk_le : k ≤ sSup s := le_csSup hsbd hmem
    unfold RayoMK at h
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
    unfold RayoMK
    dsimp only [s] at hsup
    omega

theorem pred_rayoMK_eq_zero_or_mem (n : ℕ) :
    RayoMK.{u} n = 1 ∨
      ∃ k ∈ RayoMKCandidates.{u} n, RayoMK.{u} n = k + 1 := by
  let s := insert 0 (RayoMKCandidates.{u} n)
  have hmem : sSup s ∈ s := Nat.sSup_mem (rayoMKSet_nonempty n) (rayoMKSet_bddAbove n)
  rcases hmem with hzero | hmemC
  · left
    unfold RayoMK
    rw [show sSup s = 0 from hzero]
  · right
    refine ⟨sSup s, hmemC, ?_⟩
    unfold RayoMK
    dsimp only [s]
    omega

theorem rayoMK_mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    RayoMK.{u} n₁ ≤ RayoMK.{u} n₂ := by
  let s₁ := insert 0 (RayoMKCandidates.{u} n₁)
  let s₂ := insert 0 (RayoMKCandidates.{u} n₂)
  have hsub : s₁ ⊆ s₂ := by
    intro k hk
    rcases hk with rfl | hkC
    · exact Set.mem_insert 0 _
    · rcases hkC with ⟨φ, hlen, hname⟩
      exact Set.mem_insert_of_mem 0 ⟨φ, hlen.trans h, hname⟩
  have hsup : sSup s₁ ≤ sSup s₂ := by
    apply csSup_le (rayoMKSet_nonempty n₁)
    intro b hb
    exact le_csSup (rayoMKSet_bddAbove n₂) (hsub hb)
  unfold RayoMK
  dsimp only [s₁, s₂] at hsup
  omega

/-! ## Embedding the first-order semantics into pure MK -/

theorem mkevalWith_toMK_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} (φ : Formula) (h : WellScoped ds φ = true)
    (hMK : MKFormula.WellScoped ds dc (Formula.toMK φ) = true)
    (a : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) :
    MKEvalWith trPred (Formula.toMK φ) hMK a senv cenv ↔
      Eval (fun x y : ZFSet.{u} => x ∈ y) φ h a senv := by
  induction φ generalizing ds dc a senv cenv with
  | e u v =>
      have hh : WellScopedVar ds u = true ∧ WellScopedVar ds v = true := by
        simpa only [WellScoped, Bool.and_eq_true] using h
      have hhMK : WellScopedVar ds u = true ∧ WellScopedVar ds v = true := by
        simpa only [Formula.toMK, MKFormula.WellScoped, Bool.and_eq_true] using hMK
      dsimp only [Formula.toMK] at hMK ⊢
      simp only [MKEvalWith, Eval]
  | m u v =>
      have hh : WellScopedVar ds u = true ∧ WellScopedVar ds v = true := by
        simpa only [WellScoped, Bool.and_eq_true] using h
      have hhMK : WellScopedVar ds u = true ∧ WellScopedVar ds v = true := by
        simpa only [Formula.toMK, MKFormula.WellScoped, Bool.and_eq_true] using hMK
      dsimp only [Formula.toMK] at hMK ⊢
      simp only [MKEvalWith, Eval]
  | n φ ih =>
      dsimp only [Formula.toMK] at hMK ⊢
      simp only [MKFormula.WellScoped] at hMK
      simp only [WellScoped] at h
      simp only [MKEvalWith, Eval]
      exact not_congr (ih h hMK a senv cenv)
  | c φ ψ ihφ ihψ =>
      have hh : WellScoped ds φ = true ∧ WellScoped ds ψ = true := by
        simpa only [WellScoped, Bool.and_eq_true] using h
      have hhMK : MKFormula.WellScoped ds dc (Formula.toMK φ) = true ∧
          MKFormula.WellScoped ds dc (Formula.toMK ψ) = true := by
        simpa only [Formula.toMK, MKFormula.WellScoped, Bool.and_eq_true] using hMK
      dsimp only [Formula.toMK] at hMK ⊢
      simp only [MKEvalWith, Eval]
      exact and_congr (ihφ hh.1 hhMK.1 a senv cenv)
        (ihψ hh.2 hhMK.2 a senv cenv)
  | q φ ih =>
      dsimp only [Formula.toMK] at hMK ⊢
      simp only [MKFormula.WellScoped] at hMK
      simp only [WellScoped] at h
      simp only [MKEvalWith, Eval]
      exact exists_congr (fun y => ih h hMK a (pushEnv y senv) cenv)

theorem className_to_pureMKName {φ : Formula} {k : ℕ}
    (h : ClassName.{u} φ k) : PureMKName.{u} (Formula.toMK φ) k := by
  rcases h with ⟨hws, hname⟩
  refine ⟨toMK_wellScoped (dc := 0) hws, toMK_noTr φ, ?_⟩
  intro z
  change MKEvalWith (fun _ _ : ZFSet.{u} => False)
    (Formula.toMK φ) (toMK_wellScoped (dc := 0) hws) z Fin.elim0 Fin.elim0 ↔
      z = vnNat.{u} k
  rw [mkevalWith_toMK_iff _ φ hws (toMK_wellScoped (dc := 0) hws) z Fin.elim0 Fin.elim0]
  exact hname z

theorem rayoV_le_rayoMK (n : ℕ) : RayoV.{u} n ≤ RayoMK.{u} n := by
  rw [rayoV_le_iff]
  refine ⟨by unfold RayoMK; omega, ?_⟩
  intro k hk
  rcases hk with ⟨φ, hlen, hname⟩
  have hlenMK : (Formula.toMK φ).len ≤ n := by
    rw [toMK_len]
    exact hlen
  have hlt := lt_rayoMK_of_name hlenMK (className_to_pureMKName hname)
  omega

theorem rayoMK_not_computable : ¬ Computable (RayoMK.{u}) := by
  intro hcomp
  rcases rayoV_eventually_dominates_computable.{u} hcomp with ⟨C, hdom⟩
  have hlt := hdom C le_rfl
  have hle := rayoV_le_rayoMK.{u} C
  omega

end SeventhDay
