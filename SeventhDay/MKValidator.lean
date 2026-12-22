/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.MKValidatorSound

/-!
# Public reverse length validator for MK syntax trees

This facade turns an accepted reverse table into an actual MK syntax tree,
constructs the finite subformula table for every MK formula, and states the
public soundness, completeness, zero-budget, and tree-length bounds.
-/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
set_option linter.style.longLine false
set_option linter.longDeclaration false

theorem mkEntryClauseProp_ast {n : ℕ} {F : ZFSet.{u}}
    (hvalid : ∀ e : ZFSet.{u}, e ∈ F → MKEntryValid n F e) :
    ∀ (ell : ℕ) {u : ZFSet.{u}}, MKEntryClauseProp F u (vnNat.{u} ell) →
      ∃ φ : MKFormula, u = mkAstZF.{u} φ ∧ φ.len = ell := by
  intro ell
  induction ell using Nat.strong_induction_on with
  | ind ell ih =>
      intro u hcl
      rcases hcl with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exact binopClause_mkAst (by omega) h0
      · exact binopClause_mkAst (by omega) h1
      · exact mkMcClause_ast h2
      · rcases h3 with ⟨u1, l1, hm, hshape, hell⟩
        have hell' : ell = l1 + 1 := vnNat_injective hell
        have hcl1 := mkEntryClause_of_mem hvalid hm
        rcases ih l1 (by omega) hcl1 with ⟨ψ, hu1, hl1⟩
        refine ⟨.n ψ, ?_, ?_⟩
        · rw [hshape, hu1]
          rfl
        · change ψ.len + 1 = ell
          omega
      · rcases h4 with ⟨u1, u2, l1, l2, hm1, hm2, hshape, hell⟩
        have hell' : ell = l1 + l2 + 1 := vnNat_injective hell
        have hcl1 := mkEntryClause_of_mem hvalid hm1
        have hcl2 := mkEntryClause_of_mem hvalid hm2
        rcases ih l1 (by omega) hcl1 with ⟨ψ, hu1, hl1⟩
        rcases ih l2 (by omega) hcl2 with ⟨χ, hu2, hl2⟩
        refine ⟨.c ψ χ, ?_, ?_⟩
        · rw [hshape, hu1, hu2]
          rfl
        · simp only [MKFormula.len, MKFormula.encode, List.length_cons,
            List.length_append] at hl1 hl2 ⊢
          omega
      · rcases h5 with ⟨u1, l1, hm, hshape, hell⟩
        have hell' : ell = l1 + 1 := vnNat_injective hell
        have hcl1 := mkEntryClause_of_mem hvalid hm
        rcases ih l1 (by omega) hcl1 with ⟨ψ, hu1, hl1⟩
        refine ⟨.q ψ, ?_, ?_⟩
        · rw [hshape, hu1]
          rfl
        · change ψ.len + 1 = ell
          omega
      · rcases h6 with ⟨u1, l1, hm, hshape, hell⟩
        have hell' : ell = l1 + 1 := vnNat_injective hell
        have hcl1 := mkEntryClause_of_mem hvalid hm
        rcases ih l1 (by omega) hcl1 with ⟨ψ, hu1, hl1⟩
        refine ⟨.qc ψ, ?_, ?_⟩
        · rw [hshape, hu1]
          rfl
        · change ψ.len + 1 = ell
          omega
      · exact binopClause_mkAst (by omega) h7

theorem mkAstLenLeTable_exists_mkAstZF {n : ℕ} {a : ZFSet.{u}}
    (h : MKAstLenLeTable a n) :
    ∃ φ : MKFormula, a = mkAstZF.{u} φ ∧ φ.len ≤ n := by
  rcases h with ⟨F, hvalid, ell, hle, hm⟩
  rcases hvalid _ hm with ⟨u, ell', _, heq, hcl⟩
  have hp := ZFSet.pair_inj.mp heq
  have ha : a = u := hp.1
  have hell : ell = ell' := vnNat_injective hp.2
  have hcl' : MKEntryClauseProp F a (vnNat.{u} ell) := by
    rw [ha, hell]
    exact hcl
  rcases mkEntryClauseProp_ast hvalid ell hcl' with ⟨φ, haφ, hlen⟩
  exact ⟨φ, haφ, by rw [hlen]; exact hle⟩

theorem mkAstTableList_root (φ : MKFormula) :
    (mkAstZF.{u} φ, φ.len) ∈ mkAstTableList φ := by
  cases φ <;>
    simp only [mkAstTableList, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false, true_or]

theorem mkAstTableList_entries_subset :
    ∀ {φ ψ : MKFormula},
      (mkAstZF.{u} ψ, ψ.len) ∈ mkAstTableList φ →
        ∀ {p : ZFSet.{u} × ℕ}, p ∈ mkAstTableList ψ → p ∈ mkAstTableList φ := by
  intro φ
  induction φ with
  | e u v =>
      intro ψ h p hp
      simp only [mkAstTableList, List.mem_cons, List.not_mem_nil,
        or_false] at h
      have hψ : MKFormula.e u v = ψ := mkAstZF_injective (congrArg Prod.fst h).symm
      subst ψ
      exact hp
  | m u v =>
      intro ψ h p hp
      simp only [mkAstTableList, List.mem_cons, List.not_mem_nil,
        or_false] at h
      have hψ : MKFormula.m u v = ψ := mkAstZF_injective (congrArg Prod.fst h).symm
      subst ψ
      exact hp
  | mc u c =>
      intro ψ h p hp
      simp only [mkAstTableList, List.mem_cons, List.not_mem_nil,
        or_false] at h
      have hψ : MKFormula.mc u c = ψ := mkAstZF_injective (congrArg Prod.fst h).symm
      subst ψ
      exact hp
  | n χ ih =>
      intro ψ h p hp
      simp only [mkAstTableList, List.mem_cons] at h
      rcases h with hroot | htail
      · have hψ : MKFormula.n χ = ψ := mkAstZF_injective (congrArg Prod.fst hroot).symm
        subst ψ
        exact hp
      · exact List.mem_cons_of_mem _ (ih htail hp)
  | q χ ih =>
      intro ψ h p hp
      simp only [mkAstTableList, List.mem_cons] at h
      rcases h with hroot | htail
      · have hψ : MKFormula.q χ = ψ := mkAstZF_injective (congrArg Prod.fst hroot).symm
        subst ψ
        exact hp
      · exact List.mem_cons_of_mem _ (ih htail hp)
  | qc χ ih =>
      intro ψ h p hp
      simp only [mkAstTableList, List.mem_cons] at h
      rcases h with hroot | htail
      · have hψ : MKFormula.qc χ = ψ := mkAstZF_injective (congrArg Prod.fst hroot).symm
        subst ψ
        exact hp
      · exact List.mem_cons_of_mem _ (ih htail hp)
  | tr u v =>
      intro ψ h p hp
      simp only [mkAstTableList, List.mem_cons, List.not_mem_nil,
        or_false] at h
      have hψ : MKFormula.tr u v = ψ := mkAstZF_injective (congrArg Prod.fst h).symm
      subst ψ
      exact hp
  | c φ ψ ihφ ihψ =>
      intro χ h p hp
      simp only [mkAstTableList, List.mem_cons, List.mem_append] at h
      rcases h with hroot | hleft | hright
      · have hχ : MKFormula.c φ ψ = χ := mkAstZF_injective (congrArg Prod.fst hroot).symm
        subst χ
        exact hp
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ihφ hleft hp))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihψ hright hp))

theorem mem_mkAstTableList_exists {φ : MKFormula} {p : ZFSet.{u} × ℕ}
    (hp : p ∈ mkAstTableList φ) :
    ∃ ψ : MKFormula, p = (mkAstZF.{u} ψ, ψ.len) := by
  induction φ with
  | e u v =>
      simp only [mkAstTableList, List.mem_singleton] at hp
      subst p
      exact ⟨.e u v, rfl⟩
  | m u v =>
      simp only [mkAstTableList, List.mem_singleton] at hp
      subst p
      exact ⟨.m u v, rfl⟩
  | mc u c =>
      simp only [mkAstTableList, List.mem_singleton] at hp
      subst p
      exact ⟨.mc u c, rfl⟩
  | n χ ih =>
      simp only [mkAstTableList, List.mem_cons] at hp
      rcases hp with hroot | htail
      · subst p
        exact ⟨.n χ, rfl⟩
      · exact ih htail
  | q χ ih =>
      simp only [mkAstTableList, List.mem_cons] at hp
      rcases hp with hroot | htail
      · subst p
        exact ⟨.q χ, rfl⟩
      · exact ih htail
  | qc χ ih =>
      simp only [mkAstTableList, List.mem_cons] at hp
      rcases hp with hroot | htail
      · subst p
        exact ⟨.qc χ, rfl⟩
      · exact ih htail
  | tr u v =>
      simp only [mkAstTableList, List.mem_singleton] at hp
      subst p
      exact ⟨.tr u v, rfl⟩
  | c φ ψ ihφ ihψ =>
      simp only [mkAstTableList, List.mem_cons, List.mem_append] at hp
      rcases hp with hroot | hleft | hright
      · subst p
        exact ⟨.c φ ψ, rfl⟩
      · exact ihφ hleft
      · exact ihψ hright

theorem mkAstTableList_entry_len_le {φ : MKFormula} {p : ZFSet.{u} × ℕ}
    (hp : p ∈ mkAstTableList φ) : p.2 ≤ φ.len := by
  induction φ with
  | e u v =>
      simp only [mkAstTableList, List.mem_singleton] at hp
      subst p
      exact le_refl _
  | m u v =>
      simp only [mkAstTableList, List.mem_singleton] at hp
      subst p
      exact le_refl _
  | mc u c =>
      simp only [mkAstTableList, List.mem_singleton] at hp
      subst p
      exact le_refl _
  | tr u v =>
      simp only [mkAstTableList, List.mem_singleton] at hp
      subst p
      exact le_refl _
  | n χ ih =>
      simp only [mkAstTableList, List.mem_cons] at hp
      rcases hp with hroot | htail
      · subst p
        exact le_refl _
      · have hle := ih htail
        change p.2 ≤ χ.len + 1
        omega
  | q χ ih =>
      simp only [mkAstTableList, List.mem_cons] at hp
      rcases hp with hroot | htail
      · subst p
        exact le_refl _
      · have hle := ih htail
        change p.2 ≤ χ.len + 1
        omega
  | qc χ ih =>
      simp only [mkAstTableList, List.mem_cons] at hp
      rcases hp with hroot | htail
      · subst p
        exact le_refl _
      · have hle := ih htail
        change p.2 ≤ χ.len + 1
        omega
  | c φ ψ ihφ ihψ =>
      simp only [mkAstTableList, List.mem_cons, List.mem_append] at hp
      rcases hp with hroot | hleft | hright
      · subst p
        exact le_refl _
      · have hle := ihφ hleft
        have hlen : (MKFormula.c φ ψ).len = φ.len + ψ.len + 1 := by
          simp only [MKFormula.len, MKFormula.encode, List.length_cons,
            List.length_append]
          omega
        rw [hlen]
        omega
      · have hle := ihψ hright
        have hlen : (MKFormula.c φ ψ).len = φ.len + ψ.len + 1 := by
          simp only [MKFormula.len, MKFormula.encode, List.length_cons,
            List.length_append]
          omega
        rw [hlen]
        omega

theorem pair_mem_mkAstTableSet_of_memList {φ ψ : MKFormula}
    (h : (mkAstZF.{u} ψ, ψ.len) ∈ mkAstTableList φ) :
    ZFSet.pair (mkAstZF.{u} ψ) (vnNat.{u} ψ.len) ∈ mkAstTableSet.{u} φ := by
  rw [mem_mkAstTableSet_iff]
  exact ⟨(mkAstZF.{u} ψ, ψ.len), h, rfl⟩

theorem mkAstTableSet_entryValid {φ : MKFormula} {n : ℕ}
    (hφn : φ.len ≤ n) :
    ∀ e : ZFSet.{u}, e ∈ mkAstTableSet.{u} φ →
      MKEntryValid.{u} n (mkAstTableSet.{u} φ) e := by
  intro e he
  rw [mem_mkAstTableSet_iff] at he
  rcases he with ⟨p, hpList, rfl⟩
  rcases mem_mkAstTableList_exists hpList with ⟨ψ, rfl⟩
  have hlenψ : ψ.len ≤ n := (mkAstTableList_entry_len_le hpList).trans hφn
  refine ⟨mkAstZF.{u} ψ, ψ.len, hlenψ, rfl, ?_⟩
  have hsubset : ∀ {p : ZFSet.{u} × ℕ},
      p ∈ mkAstTableList ψ → p ∈ mkAstTableList φ := by
    intro p hp
    exact mkAstTableList_entries_subset hpList hp
  cases ψ with
  | e a b =>
      left
      refine ⟨varZF.{u} a, varZF.{u} b, (encodeVar a).length,
        (encodeVar b).length, (termLen_varZF_iff a _).mpr rfl,
        (termLen_varZF_iff b _).mpr rfl, rfl, ?_⟩
      have hlen : (MKFormula.e a b).len =
          (encodeVar a).length + (encodeVar b).length + 1 := by
        simp only [MKFormula.len, MKFormula.encode, List.length_cons,
          List.length_append]
        omega
      rw [hlen]
  | m a b =>
      right
      left
      refine ⟨varZF.{u} a, varZF.{u} b, (encodeVar a).length,
        (encodeVar b).length, (termLen_varZF_iff a _).mpr rfl,
        (termLen_varZF_iff b _).mpr rfl, rfl, ?_⟩
      have hlen : (MKFormula.m a b).len =
          (encodeVar a).length + (encodeVar b).length + 1 := by
        simp only [MKFormula.len, MKFormula.encode, List.length_cons,
          List.length_append]
        omega
      rw [hlen]
  | mc a c =>
      right
      right
      left
      refine ⟨varZF.{u} a, c.toNat, (encodeVar a).length,
        (termLen_varZF_iff a _).mpr rfl, rfl, ?_⟩
      congr 1
      simp only [MKFormula.len, MKFormula.encode, List.length_cons,
        List.length_append, encodeIdx_length]
      omega
  | n χ =>
      right
      right
      right
      left
      have hchildList : (mkAstZF.{u} χ, χ.len) ∈ mkAstTableList φ := by
        apply hsubset
        exact List.mem_cons_of_mem _ (mkAstTableList_root χ)
      have hchild := pair_mem_mkAstTableSet_of_memList hchildList
      exact ⟨mkAstZF.{u} χ, χ.len, hchild, rfl, rfl⟩
  | c a b =>
      right
      right
      right
      right
      left
      have hleftList : (mkAstZF.{u} a, a.len) ∈ mkAstTableList φ := by
        apply hsubset
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (mkAstTableList_root a))
      have hrightList : (mkAstZF.{u} b, b.len) ∈ mkAstTableList φ := by
        apply hsubset
        exact List.mem_cons_of_mem _ (List.mem_append_right _ (mkAstTableList_root b))
      refine ⟨mkAstZF.{u} a, mkAstZF.{u} b, a.len, b.len,
        pair_mem_mkAstTableSet_of_memList hleftList,
        pair_mem_mkAstTableSet_of_memList hrightList, rfl, ?_⟩
      have hlen : (MKFormula.c a b).len = a.len + b.len + 1 := by
        simp only [MKFormula.len, MKFormula.encode, List.length_cons,
          List.length_append]
        omega
      rw [hlen]
  | q χ =>
      right
      right
      right
      right
      right
      left
      have hchildList : (mkAstZF.{u} χ, χ.len) ∈ mkAstTableList φ := by
        apply hsubset
        exact List.mem_cons_of_mem _ (mkAstTableList_root χ)
      have hchild := pair_mem_mkAstTableSet_of_memList hchildList
      exact ⟨mkAstZF.{u} χ, χ.len, hchild, rfl, rfl⟩
  | qc χ =>
      right
      right
      right
      right
      right
      right
      left
      have hchildList : (mkAstZF.{u} χ, χ.len) ∈ mkAstTableList φ := by
        apply hsubset
        exact List.mem_cons_of_mem _ (mkAstTableList_root χ)
      have hchild := pair_mem_mkAstTableSet_of_memList hchildList
      exact ⟨mkAstZF.{u} χ, χ.len, hchild, rfl, rfl⟩
  | tr a b =>
      right
      right
      right
      right
      right
      right
      right
      refine ⟨varZF.{u} a, varZF.{u} b, (encodeVar a).length,
        (encodeVar b).length, (termLen_varZF_iff a _).mpr rfl,
        (termLen_varZF_iff b _).mpr rfl, rfl, ?_⟩
      have hlen : (MKFormula.tr a b).len =
          (encodeVar a).length + (encodeVar b).length + 1 := by
        simp only [MKFormula.len, MKFormula.encode, List.length_cons,
          List.length_append]
        omega
      rw [hlen]

theorem mkAstLenLeTable_complete {φ : MKFormula} {n : ℕ} (h : φ.len ≤ n) :
    MKAstLenLeTable.{u} (mkAstZF.{u} φ) n := by
  refine ⟨mkAstTableSet.{u} φ, mkAstTableSet_entryValid h, φ.len, h, ?_⟩
  exact pair_mem_mkAstTableSet_of_memList (mkAstTableList_root φ)

/-- Public semantic predicate: `a` passes the MK length validator at budget `n`. -/
def MKAstLenLe (a n : ZFSet.{u}) : Prop :=
  ClassEval (mkAstLenLeAt .x (.b .z))
    (mkAstLenLeAt_wellScoped (d := 1) (aVar := .x) (nVar := .b .z) rfl
      (bound_zero_pair 0))
    a (fun _ : Fin 1 => n)

theorem mkAstLenLe_iff_table {a : ZFSet.{u}} {n : ℕ} :
    MKAstLenLe.{u} a (vnNat.{u} n) ↔ MKAstLenLeTable.{u} a n := by
  unfold MKAstLenLe
  have hx : WellScopedVar (d := 1) .x = true := rfl
  have hz : WellScopedVar (d := 1) (.b .z) = true := bound_zero_pair 0
  have hnv : EvalVar (.b .z) hz a (fun _ : Fin 1 => vnNat.{u} n) =
      vnNat.{u} n := by
    rfl
  exact eval_mkAstLenLeAt_nat_iff hx hz a (fun _ : Fin 1 => vnNat.{u} n) hnv

theorem mkAstLenLe_sound {φ : MKFormula} {n : ℕ}
    (h : MKAstLenLe.{u} (mkAstZF.{u} φ) (vnNat.{u} n)) :
    φ.len ≤ n := by
  rw [mkAstLenLe_iff_table] at h
  rcases mkAstLenLeTable_exists_mkAstZF h with ⟨ψ, hψ, hle⟩
  have hφψ : φ = ψ := mkAstZF_injective hψ
  subst ψ
  exact hle

theorem mkAstLenLe_exists_mkAstZF {a : ZFSet.{u}} {n : ℕ}
    (h : MKAstLenLe.{u} a (vnNat.{u} n)) :
    ∃ φ : MKFormula, a = mkAstZF.{u} φ ∧ φ.len ≤ n := by
  rw [mkAstLenLe_iff_table] at h
  exact mkAstLenLeTable_exists_mkAstZF h

theorem mkAstLenLe_complete (φ : MKFormula) {n : ℕ} (h : φ.len ≤ n) :
    MKAstLenLe.{u} (mkAstZF.{u} φ) (vnNat.{u} n) := by
  rw [mkAstLenLe_iff_table]
  exact mkAstLenLeTable_complete h

theorem mkAstLenLe_iff_len {φ : MKFormula} {n : ℕ} :
    MKAstLenLe.{u} (mkAstZF.{u} φ) (vnNat.{u} n) ↔ φ.len ≤ n :=
  ⟨mkAstLenLe_sound, mkAstLenLe_complete φ⟩

theorem mkAstLenLe_zero_false (φ : MKFormula) :
    ¬ MKAstLenLe.{u} (mkAstZF.{u} φ) (vnNat.{u} 0) := by
  intro h
  have hle := mkAstLenLe_sound h
  have h3 := MKFormula.three_le_len φ
  omega

set_option maxRecDepth 200000 in
theorem mkAstLenLeAt_len :
    formulaLenTree (mkAstLenLeAt (.b .z) (.b (.s .z))) = 31356 := by
  decide

set_option maxRecDepth 200000 in
theorem mkAstLenLeAt_x_len :
    formulaLenTree (mkAstLenLeAt .x (.b .z)) = 31291 := by
  decide

end SeventhDay
