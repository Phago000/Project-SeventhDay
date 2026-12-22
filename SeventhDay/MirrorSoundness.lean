/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.MirrorValidator

/-!
# Reverse table soundness and completeness

Structural soundness of the reverse validator, validity of astTableSet, and the
public AstLenLe soundness/completeness corollaries.
-/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
theorem termLen_exists_var {v : ZFSet.{u}} {l : ℕ}
    (h : TermLen v l) : ∃ x : Var, v = varZF.{u} x ∧
      l = (encodeVar x).length := by
  rcases h with ⟨hv, rfl⟩ | ⟨i, hv, rfl⟩
  · exact ⟨.x, hv, by simp only [encodeVar_length]⟩
  · exact ⟨.b i, hv, by simp only [encodeVar_length]⟩

def binopJump : ℕ → Var → Var → JumpFormula
  | 0, a, b => .e a b
  | 1, a, b => .m a b
  | _, a, b => .tr a b

theorem binopJump_astZF {tag : ℕ} (htag : tag = 0 ∨ tag = 1 ∨ tag = 5)
    (a b : Var) :
    astZF.{u} (binopJump tag a b) =
      ZFSet.pair (vnNat.{u} tag) (ZFSet.pair (varZF.{u} a) (varZF.{u} b)) := by
  rcases htag with rfl | rfl | rfl <;> rfl

theorem binopJump_len {tag : ℕ} (htag : tag = 0 ∨ tag = 1 ∨ tag = 5)
    (a b : Var) :
    (binopJump tag a b).len = 1 + (encodeVar a).length + (encodeVar b).length := by
  rcases htag with rfl | rfl | rfl <;>
    simp only [binopJump, JumpFormula.len, JumpFormula.encode, List.length_cons,
      List.length_append] <;> omega

theorem binopClause_ast {tag : ℕ} (htag : tag = 0 ∨ tag = 1 ∨ tag = 5)
    {u : ZFSet.{u}} {ell : ℕ} (h : BinopClause tag u (vnNat.{u} ell)) :
    ∃ φ : JumpFormula, u = astZF.{u} φ ∧ φ.len = ell := by
  rcases h with ⟨v1, v2, l1, l2, hT1, hT2, hu, hell⟩
  rcases termLen_exists_var hT1 with ⟨a, rfl, rfl⟩
  rcases termLen_exists_var hT2 with ⟨b, rfl, rfl⟩
  have hell' : ell = (encodeVar a).length + (encodeVar b).length + 1 :=
    vnNat_injective hell
  refine ⟨binopJump tag a b, ?_, ?_⟩
  · rw [hu, binopJump_astZF htag]
  · rw [binopJump_len htag]
    omega

theorem binopClause_eq_len {tag : ℕ} {u : ZFSet.{u}} {ell : ℕ}
    {a b : Var} (h : BinopClause tag u (vnNat.{u} ell))
    (hu : u = ZFSet.pair (vnNat.{u} tag)
      (ZFSet.pair (varZF.{u} a) (varZF.{u} b))) :
    ell = 1 + (encodeVar a).length + (encodeVar b).length := by
  rcases h with ⟨v1, v2, l1, l2, hT1, hT2, hu', hell⟩
  have hp := ZFSet.pair_inj.mp (hu'.symm.trans hu)
  have hpq := ZFSet.pair_inj.mp hp.2
  rw [hpq.1] at hT1
  rw [hpq.2] at hT2
  have hl1 := (termLen_varZF_iff a l1).mp hT1
  have hl2 := (termLen_varZF_iff b l2).mp hT2
  have hell' := vnNat_injective hell
  omega

theorem binopClause_tag_eq {tag : ℕ} {u ell : ZFSet.{u}} {t : ℕ}
    {payload : ZFSet.{u}} (h : BinopClause tag u ell)
    (hu : u = ZFSet.pair (vnNat.{u} t) payload) : tag = t := by
  rcases h with ⟨v1, v2, l1, l2, _, _, hshape, _⟩
  rw [hshape] at hu
  exact vnNat_injective (ZFSet.pair_inj.mp hu).1

theorem unopClause_tag_eq {F : ZFSet.{u}} {tag : ℕ}
    {u ell : ZFSet.{u}} {t : ℕ} {payload : ZFSet.{u}}
    (h : UnopClause F tag u ell) (hu : u = ZFSet.pair (vnNat.{u} t) payload) :
    tag = t := by
  rcases h with ⟨u1, l1, _, hshape, _⟩
  rw [hshape] at hu
  exact vnNat_injective (ZFSet.pair_inj.mp hu).1

theorem conjClause_tag_eq {F : ZFSet.{u}} {u ell : ZFSet.{u}}
    {t : ℕ} {payload : ZFSet.{u}} (h : ConjClause F u ell)
    (hu : u = ZFSet.pair (vnNat.{u} t) payload) : 3 = t := by
  rcases h with ⟨u1, u2, l1, l2, _, _, hshape, _⟩
  rw [hshape] at hu
  exact vnNat_injective (ZFSet.pair_inj.mp hu).1

theorem entryClause_of_mem {n : ℕ} {F : ZFSet.{u}} {u : ZFSet.{u}} {ell : ℕ}
    (hvalid : ∀ e : ZFSet.{u}, e ∈ F → EntryValid.{u} n F e)
    (hm : ZFSet.pair u (vnNat.{u} ell) ∈ F) :
    EntryClauseProp F u (vnNat.{u} ell) := by
  rcases hvalid _ hm with ⟨u', ell', _, heq, hcl⟩
  have hp := ZFSet.pair_inj.mp heq
  have hu : u = u' := hp.1
  have hell : ell = ell' := vnNat_injective hp.2
  subst u'
  subst ell'
  exact hcl

theorem entryClauseProp_sound {n : ℕ} {F : ZFSet.{u}}
    (hvalid : ∀ e : ZFSet.{u}, e ∈ F → EntryValid.{u} n F e) :
    ∀ (φ : JumpFormula) (ell : ℕ),
      EntryClauseProp F (astZF.{u} φ) (vnNat.{u} ell) → ell = φ.len := by
  intro φ
  induction φ with
  | e a b =>
      intro ell hcl
      rcases hcl with h0 | h1 | h5 | h2 | h4 | h3
      · have h := binopClause_eq_len (a := a) (b := b) h0 rfl
        simp only [JumpFormula.len, JumpFormula.encode, List.length_cons,
          List.length_append] at h ⊢
        omega
      · exfalso
        have ht := binopClause_tag_eq (t := 0)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h1 rfl
        omega
      · exfalso
        have ht := binopClause_tag_eq (t := 0)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h5 rfl
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 0)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h2 rfl
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 0)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h4 rfl
        omega
      · exfalso
        have ht := conjClause_tag_eq (t := 0)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h3 rfl
        omega
  | m a b =>
      intro ell hcl
      rcases hcl with h0 | h1 | h5 | h2 | h4 | h3
      · exfalso
        have ht := binopClause_tag_eq (t := 1)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h0 rfl
        omega
      · have h := binopClause_eq_len (a := a) (b := b) h1 rfl
        simp only [JumpFormula.len, JumpFormula.encode, List.length_cons,
          List.length_append] at h ⊢
        omega
      · exfalso
        have ht := binopClause_tag_eq (t := 1)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h5 rfl
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 1)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h2 rfl
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 1)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h4 rfl
        omega
      · exfalso
        have ht := conjClause_tag_eq (t := 1)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h3 rfl
        omega
  | tr a b =>
      intro ell hcl
      rcases hcl with h0 | h1 | h5 | h2 | h4 | h3
      · exfalso
        have ht := binopClause_tag_eq (t := 5)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h0 rfl
        omega
      · exfalso
        have ht := binopClause_tag_eq (t := 5)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h1 rfl
        omega
      · have h := binopClause_eq_len (a := a) (b := b) h5 rfl
        simp only [JumpFormula.len, JumpFormula.encode, List.length_cons,
          List.length_append] at h ⊢
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 5)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h2 rfl
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 5)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h4 rfl
        omega
      · exfalso
        have ht := conjClause_tag_eq (t := 5)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h3 rfl
        omega
  | n ψ ih =>
      intro ell hcl
      rcases hcl with h0 | h1 | h5 | h2 | h4 | h3
      · exfalso
        have ht := binopClause_tag_eq (t := 2) (payload := astZF.{u} ψ) h0 rfl
        omega
      · exfalso
        have ht := binopClause_tag_eq (t := 2) (payload := astZF.{u} ψ) h1 rfl
        omega
      · exfalso
        have ht := binopClause_tag_eq (t := 2) (payload := astZF.{u} ψ) h5 rfl
        omega
      · rcases h2 with ⟨u1, l1, hm, hshape, hell⟩
        have hchild := (ZFSet.pair_inj.mp hshape).2
        have hclChild : EntryClauseProp F (astZF.{u} ψ) (vnNat.{u} l1) := by
          have hm' := entryClause_of_mem hvalid hm
          rw [← hchild] at hm'
          exact hm'
        have hl1 := ih l1 hclChild
        have hell' := vnNat_injective hell
        change ell = ψ.len + 1
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 2) (payload := astZF.{u} ψ) h4 rfl
        omega
      · exfalso
        have ht := conjClause_tag_eq (t := 2) (payload := astZF.{u} ψ) h3 rfl
        omega
  | q ψ ih =>
      intro ell hcl
      rcases hcl with h0 | h1 | h5 | h2 | h4 | h3
      · exfalso
        have ht := binopClause_tag_eq (t := 4) (payload := astZF.{u} ψ) h0 rfl
        omega
      · exfalso
        have ht := binopClause_tag_eq (t := 4) (payload := astZF.{u} ψ) h1 rfl
        omega
      · exfalso
        have ht := binopClause_tag_eq (t := 4) (payload := astZF.{u} ψ) h5 rfl
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 4) (payload := astZF.{u} ψ) h2 rfl
        omega
      · rcases h4 with ⟨u1, l1, hm, hshape, hell⟩
        have hchild := (ZFSet.pair_inj.mp hshape).2
        have hclChild : EntryClauseProp F (astZF.{u} ψ) (vnNat.{u} l1) := by
          have hm' := entryClause_of_mem hvalid hm
          rw [← hchild] at hm'
          exact hm'
        have hl1 := ih l1 hclChild
        have hell' := vnNat_injective hell
        change ell = ψ.len + 1
        omega
      · exfalso
        have ht := conjClause_tag_eq (t := 4) (payload := astZF.{u} ψ) h3 rfl
        omega
  | c φ ψ ihφ ihψ =>
      intro ell hcl
      rcases hcl with h0 | h1 | h5 | h2 | h4 | h3
      · exfalso
        have ht := binopClause_tag_eq (t := 3)
          (payload := ZFSet.pair (astZF.{u} φ) (astZF.{u} ψ)) h0 rfl
        omega
      · exfalso
        have ht := binopClause_tag_eq (t := 3)
          (payload := ZFSet.pair (astZF.{u} φ) (astZF.{u} ψ)) h1 rfl
        omega
      · exfalso
        have ht := binopClause_tag_eq (t := 3)
          (payload := ZFSet.pair (astZF.{u} φ) (astZF.{u} ψ)) h5 rfl
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 3)
          (payload := ZFSet.pair (astZF.{u} φ) (astZF.{u} ψ)) h2 rfl
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 3)
          (payload := ZFSet.pair (astZF.{u} φ) (astZF.{u} ψ)) h4 rfl
        omega
      · rcases h3 with ⟨u1, u2, l1, l2, hm1, hm2, hshape, hell⟩
        have hp := (ZFSet.pair_inj.mp hshape).2
        have hp2 := ZFSet.pair_inj.mp hp
        have hcl1 : EntryClauseProp F (astZF.{u} φ) (vnNat.{u} l1) := by
          have hm' := entryClause_of_mem hvalid hm1
          rw [← hp2.1] at hm'
          exact hm'
        have hcl2 : EntryClauseProp F (astZF.{u} ψ) (vnNat.{u} l2) := by
          have hm' := entryClause_of_mem hvalid hm2
          rw [← hp2.2] at hm'
          exact hm'
        have hl1 := ihφ l1 hcl1
        have hl2 := ihψ l2 hcl2
        have hell' := vnNat_injective hell
        simp only [JumpFormula.len, JumpFormula.encode, List.length_cons,
          List.length_append] at hl1 hl2 ⊢
        omega

theorem entryClauseProp_ast {n : ℕ} {F : ZFSet.{u}}
    (hvalid : ∀ e : ZFSet.{u}, e ∈ F → EntryValid.{u} n F e) :
    ∀ (ell : ℕ) {u : ZFSet.{u}}, EntryClauseProp F u (vnNat.{u} ell) →
      ∃ φ : JumpFormula, u = astZF.{u} φ ∧ φ.len = ell := by
  intro ell
  induction ell using Nat.strong_induction_on with
  | ind ell ih =>
      intro u hcl
      rcases hcl with h0 | h1 | h5 | h2 | h4 | h3
      · exact binopClause_ast (by omega) h0
      · exact binopClause_ast (by omega) h1
      · exact binopClause_ast (by omega) h5
      · rcases h2 with ⟨u1, l1, hm, hshape, hell⟩
        have hell' : ell = l1 + 1 := vnNat_injective hell
        have hcl1 := entryClause_of_mem hvalid hm
        rcases ih l1 (by omega) hcl1 with ⟨ψ, hu1, hl1⟩
        refine ⟨.n ψ, ?_, ?_⟩
        · rw [hshape, hu1]
          rfl
        · change ψ.len + 1 = ell
          omega
      · rcases h4 with ⟨u1, l1, hm, hshape, hell⟩
        have hell' : ell = l1 + 1 := vnNat_injective hell
        have hcl1 := entryClause_of_mem hvalid hm
        rcases ih l1 (by omega) hcl1 with ⟨ψ, hu1, hl1⟩
        refine ⟨.q ψ, ?_, ?_⟩
        · rw [hshape, hu1]
          rfl
        · change ψ.len + 1 = ell
          omega
      · rcases h3 with ⟨u1, u2, l1, l2, hm1, hm2, hshape, hell⟩
        have hell' : ell = l1 + l2 + 1 := vnNat_injective hell
        have hcl1 := entryClause_of_mem hvalid hm1
        have hcl2 := entryClause_of_mem hvalid hm2
        rcases ih l1 (by omega) hcl1 with ⟨ψ, hu1, hl1⟩
        rcases ih l2 (by omega) hcl2 with ⟨χ, hu2, hl2⟩
        refine ⟨.c ψ χ, ?_, ?_⟩
        · rw [hshape, hu1, hu2]
          rfl
        · simp only [JumpFormula.len, JumpFormula.encode, List.length_cons,
            List.length_append] at hl1 hl2 ⊢
          omega

theorem astLenLeTable_exists_ast {n : ℕ} {a : ZFSet.{u}}
    (h : AstLenLeTable.{u} a n) :
    ∃ φ : JumpFormula, a = astZF.{u} φ ∧ φ.len ≤ n := by
  rcases h with ⟨F, hvalid, ell, hle, hm⟩
  rcases hvalid _ hm with ⟨u, ell', _, heq, hcl⟩
  have hp := ZFSet.pair_inj.mp heq
  have ha : a = u := hp.1
  have hell : ell = ell' := vnNat_injective hp.2
  subst u
  subst ell'
  rcases entryClauseProp_ast hvalid ell hcl with ⟨φ, haφ, hlen⟩
  exact ⟨φ, haφ, hlen ▸ hle⟩

theorem astTableList_root (φ : JumpFormula) :
    (astZF.{u} φ, φ.len) ∈ astTableList φ := by
  cases φ <;>
    simp only [astTableList, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false, true_or]

theorem astTableList_entries_subset :
    ∀ {φ ψ : JumpFormula},
      (astZF.{u} ψ, ψ.len) ∈ astTableList φ →
        ∀ {p : ZFSet.{u} × ℕ}, p ∈ astTableList ψ → p ∈ astTableList φ := by
  intro φ
  induction φ with
  | e u v =>
      intro ψ h p hp
      simp only [astTableList, List.mem_cons, List.not_mem_nil,
        or_false] at h
      have hψ : JumpFormula.e u v = ψ := astZF_injective (congrArg Prod.fst h).symm
      subst ψ
      exact hp
  | m u v =>
      intro ψ h p hp
      simp only [astTableList, List.mem_cons, List.not_mem_nil,
        or_false] at h
      have hψ : JumpFormula.m u v = ψ := astZF_injective (congrArg Prod.fst h).symm
      subst ψ
      exact hp
  | tr u v =>
      intro ψ h p hp
      simp only [astTableList, List.mem_cons, List.not_mem_nil,
        or_false] at h
      have hψ : JumpFormula.tr u v = ψ := astZF_injective (congrArg Prod.fst h).symm
      subst ψ
      exact hp
  | n χ ih =>
      intro ψ h p hp
      simp only [astTableList, List.mem_cons] at h
      rcases h with hroot | htail
      · have hψ : JumpFormula.n χ = ψ := astZF_injective (congrArg Prod.fst hroot).symm
        subst ψ
        exact hp
      · exact List.mem_cons_of_mem _ (ih htail hp)
  | q χ ih =>
      intro ψ h p hp
      simp only [astTableList, List.mem_cons] at h
      rcases h with hroot | htail
      · have hψ : JumpFormula.q χ = ψ := astZF_injective (congrArg Prod.fst hroot).symm
        subst ψ
        exact hp
      · exact List.mem_cons_of_mem _ (ih htail hp)
  | c φ ψ ihφ ihψ =>
      intro χ h p hp
      simp only [astTableList, List.mem_cons, List.mem_append] at h
      rcases h with hroot | hleft | hright
      · have hχ : JumpFormula.c φ ψ = χ := astZF_injective (congrArg Prod.fst hroot).symm
        subst χ
        exact hp
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ihφ hleft hp))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihψ hright hp))

theorem mem_astTableList_exists {φ : JumpFormula} {p : ZFSet.{u} × ℕ}
    (hp : p ∈ astTableList φ) :
    ∃ ψ : JumpFormula, p = (astZF.{u} ψ, ψ.len) := by
  induction φ with
  | e u v =>
      simp only [astTableList, List.mem_singleton] at hp
      subst p
      exact ⟨.e u v, rfl⟩
  | m u v =>
      simp only [astTableList, List.mem_singleton] at hp
      subst p
      exact ⟨.m u v, rfl⟩
  | tr u v =>
      simp only [astTableList, List.mem_singleton] at hp
      subst p
      exact ⟨.tr u v, rfl⟩
  | n χ ih =>
      simp only [astTableList, List.mem_cons] at hp
      rcases hp with hroot | htail
      · subst p
        exact ⟨.n χ, rfl⟩
      · exact ih htail
  | q χ ih =>
      simp only [astTableList, List.mem_cons] at hp
      rcases hp with hroot | htail
      · subst p
        exact ⟨.q χ, rfl⟩
      · exact ih htail
  | c φ ψ ihφ ihψ =>
      simp only [astTableList, List.mem_cons, List.mem_append] at hp
      rcases hp with hroot | hleft | hright
      · subst p
        exact ⟨.c φ ψ, rfl⟩
      · exact ihφ hleft
      · exact ihψ hright

theorem astTableList_entry_len_le {φ : JumpFormula} {p : ZFSet.{u} × ℕ}
    (hp : p ∈ astTableList φ) : p.2 ≤ φ.len := by
  induction φ with
  | e u v =>
      simp only [astTableList, List.mem_singleton] at hp
      subst p
      exact le_refl _
  | m u v =>
      simp only [astTableList, List.mem_singleton] at hp
      subst p
      exact le_refl _
  | tr u v =>
      simp only [astTableList, List.mem_singleton] at hp
      subst p
      exact le_refl _
  | n χ ih =>
      simp only [astTableList, List.mem_cons] at hp
      rcases hp with hroot | htail
      · subst p
        exact le_refl _
      · have hle := ih htail
        change p.2 ≤ χ.len + 1
        omega
  | q χ ih =>
      simp only [astTableList, List.mem_cons] at hp
      rcases hp with hroot | htail
      · subst p
        exact le_refl _
      · have hle := ih htail
        change p.2 ≤ χ.len + 1
        omega
  | c φ ψ ihφ ihψ =>
      simp only [astTableList, List.mem_cons, List.mem_append] at hp
      rcases hp with hroot | hleft | hright
      · subst p
        exact le_refl _
      · have hle := ihφ hleft
        have hlen : (JumpFormula.c φ ψ).len = φ.len + ψ.len + 1 := by
          simp only [JumpFormula.len, JumpFormula.encode, List.length_cons,
            List.length_append]
          omega
        rw [hlen]
        omega
      · have hle := ihψ hright
        have hlen : (JumpFormula.c φ ψ).len = φ.len + ψ.len + 1 := by
          simp only [JumpFormula.len, JumpFormula.encode, List.length_cons,
            List.length_append]
          omega
        rw [hlen]
        omega

theorem pair_mem_astTableSet_of_memList {φ ψ : JumpFormula}
    (h : (astZF.{u} ψ, ψ.len) ∈ astTableList φ) :
    ZFSet.pair (astZF.{u} ψ) (vnNat.{u} ψ.len) ∈ astTableSet.{u} φ := by
  rw [mem_astTableSet_iff]
  exact ⟨(astZF.{u} ψ, ψ.len), h, rfl⟩

theorem astTableSet_entryValid {φ : JumpFormula} {n : ℕ}
    (hφn : φ.len ≤ n) :
    ∀ e : ZFSet.{u}, e ∈ astTableSet.{u} φ →
      EntryValid.{u} n (astTableSet.{u} φ) e := by
  intro e he
  rw [mem_astTableSet_iff] at he
  rcases he with ⟨p, hpList, rfl⟩
  rcases mem_astTableList_exists hpList with ⟨ψ, rfl⟩
  have hlenψ : ψ.len ≤ n := (astTableList_entry_len_le hpList).trans hφn
  refine ⟨astZF.{u} ψ, ψ.len, hlenψ, rfl, ?_⟩
  have hsubset : ∀ {p : ZFSet.{u} × ℕ},
      p ∈ astTableList ψ → p ∈ astTableList φ := by
    intro p hp
    exact astTableList_entries_subset hpList hp
  cases ψ with
  | e a b =>
      left
      refine ⟨varZF.{u} a, varZF.{u} b, (encodeVar a).length,
        (encodeVar b).length, (termLen_varZF_iff a _).mpr rfl,
        (termLen_varZF_iff b _).mpr rfl, rfl, ?_⟩
      have hlen : (JumpFormula.e a b).len =
          (encodeVar a).length + (encodeVar b).length + 1 := by
        simp only [JumpFormula.len, JumpFormula.encode, List.length_cons,
          List.length_append]
        omega
      rw [hlen]
  | m a b =>
      right
      left
      refine ⟨varZF.{u} a, varZF.{u} b, (encodeVar a).length,
        (encodeVar b).length, (termLen_varZF_iff a _).mpr rfl,
        (termLen_varZF_iff b _).mpr rfl, rfl, ?_⟩
      have hlen : (JumpFormula.m a b).len =
          (encodeVar a).length + (encodeVar b).length + 1 := by
        simp only [JumpFormula.len, JumpFormula.encode, List.length_cons,
          List.length_append]
        omega
      rw [hlen]
  | tr a b =>
      right
      right
      left
      refine ⟨varZF.{u} a, varZF.{u} b, (encodeVar a).length,
        (encodeVar b).length, (termLen_varZF_iff a _).mpr rfl,
        (termLen_varZF_iff b _).mpr rfl, rfl, ?_⟩
      have hlen : (JumpFormula.tr a b).len =
          (encodeVar a).length + (encodeVar b).length + 1 := by
        simp only [JumpFormula.len, JumpFormula.encode, List.length_cons,
          List.length_append]
        omega
      rw [hlen]
  | n χ =>
      right
      right
      right
      left
      have hchildList : (astZF.{u} χ, χ.len) ∈ astTableList φ := by
        apply hsubset
        exact List.mem_cons_of_mem _ (astTableList_root χ)
      have hchild := pair_mem_astTableSet_of_memList hchildList
      exact ⟨astZF.{u} χ, χ.len, hchild, rfl, rfl⟩
  | q χ =>
      right
      right
      right
      right
      left
      have hchildList : (astZF.{u} χ, χ.len) ∈ astTableList φ := by
        apply hsubset
        exact List.mem_cons_of_mem _ (astTableList_root χ)
      have hchild := pair_mem_astTableSet_of_memList hchildList
      exact ⟨astZF.{u} χ, χ.len, hchild, rfl, rfl⟩
  | c a b =>
      right
      right
      right
      right
      right
      have hleftList : (astZF.{u} a, a.len) ∈ astTableList φ := by
        apply hsubset
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (astTableList_root a))
      have hrightList : (astZF.{u} b, b.len) ∈ astTableList φ := by
        apply hsubset
        exact List.mem_cons_of_mem _ (List.mem_append_right _ (astTableList_root b))
      refine ⟨astZF.{u} a, astZF.{u} b, a.len, b.len,
        pair_mem_astTableSet_of_memList hleftList,
        pair_mem_astTableSet_of_memList hrightList, rfl, ?_⟩
      have hlen : (JumpFormula.c a b).len = a.len + b.len + 1 := by
        simp only [JumpFormula.len, JumpFormula.encode, List.length_cons,
          List.length_append]
        omega
      rw [hlen]

theorem astLenLeTable_complete {φ : JumpFormula} {n : ℕ} (h : φ.len ≤ n) :
    AstLenLeTable.{u} (astZF.{u} φ) n := by
  refine ⟨astTableSet.{u} φ, astTableSet_entryValid h, φ.len, h, ?_⟩
  exact pair_mem_astTableSet_of_memList (astTableList_root φ)

/-- The public semantic predicate: `a` is accepted by the reverse validator at budget `n`. -/
def AstLenLe (a n : ZFSet.{u}) : Prop :=
  ClassEval (astLenLeAt .x (.b .z))
    (astLenLeAt_wellScoped (d := 1) (aVar := .x) (nVar := .b .z) rfl
      (bound_zero_pair 0))
    a (fun _ : Fin 1 => n)

theorem astLenLe_iff_table {a : ZFSet.{u}} {n : ℕ} :
    AstLenLe.{u} a (vnNat.{u} n) ↔ AstLenLeTable.{u} a n := by
  unfold AstLenLe
  have hx : WellScopedVar 1 (.x : Var) = true := rfl
  have hz : WellScopedVar 1 (.b .z : Var) = true := bound_zero_pair 0
  have hnv : EvalVar (.b .z) hz a (fun _ : Fin 1 => vnNat.{u} n) =
      vnNat.{u} n := rfl
  exact eval_astLenLeAt_nat_iff hx hz a (fun _ : Fin 1 => vnNat.{u} n) hnv

theorem astLenLe_sound {φ : JumpFormula} {n : ℕ}
    (h : AstLenLe.{u} (astZF.{u} φ) (vnNat.{u} n)) : φ.len ≤ n := by
  rw [astLenLe_iff_table] at h
  rcases astLenLeTable_exists_ast h with ⟨ψ, hψ, hle⟩
  have heq : φ = ψ := astZF_injective hψ
  subst ψ
  exact hle

theorem astLenLe_complete (φ : JumpFormula) {n : ℕ} (h : φ.len ≤ n) :
    AstLenLe.{u} (astZF.{u} φ) (vnNat.{u} n) := by
  rw [astLenLe_iff_table]
  exact astLenLeTable_complete h

theorem astLenLe_iff_len {φ : JumpFormula} {n : ℕ} :
    AstLenLe.{u} (astZF.{u} φ) (vnNat.{u} n) ↔ φ.len ≤ n :=
  ⟨astLenLe_sound, astLenLe_complete φ⟩

theorem astLenLe_exists_astZF {a : ZFSet.{u}} {n : ℕ}
    (h : AstLenLe.{u} a (vnNat.{u} n)) :
    ∃ φ : JumpFormula, a = astZF.{u} φ ∧ φ.len ≤ n := by
  rw [astLenLe_iff_table] at h
  exact astLenLeTable_exists_ast h

theorem astLenLe_zero_false (φ : JumpFormula) :
    ¬ AstLenLe.{u} (astZF.{u} φ) (vnNat.{u} 0) := by
  intro h
  have hle := astLenLe_sound h
  have h3 := three_le_len φ
  omega


end SeventhDay
