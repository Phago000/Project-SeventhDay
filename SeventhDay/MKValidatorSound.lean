/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.MKValidatorCore
public import SeventhDay.MirrorSoundness
public import SeventhDay.MirrorBudgets
public import SeventhDay.MKTruthBase

/-!
# Soundness and completeness of the MK reverse length validator

Every finite reverse table accepted by the validator is the subformula table of
an actual MK syntax tree.  This proves completeness of the table construction,
soundness of the public semantic predicate, and the zero-budget regression.
-/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
set_option linter.style.longLine false
set_option linter.longDeclaration false

def mkBinopMK : ℕ → Var → Var → MKFormula
  | 0, a, b => .e a b
  | 1, a, b => .m a b
  | _, a, b => .tr a b

theorem mkBinopMK_astZF {tag : ℕ} (htag : tag = 0 ∨ tag = 1 ∨ tag = 7)
    (a b : Var) :
    mkAstZF.{u} (mkBinopMK tag a b) =
      ZFSet.pair (vnNat.{u} tag) (ZFSet.pair (varZF.{u} a) (varZF.{u} b)) := by
  rcases htag with rfl | rfl | rfl <;> rfl

theorem mkBinopMK_len {tag : ℕ} (htag : tag = 0 ∨ tag = 1 ∨ tag = 7)
    (a b : Var) :
    (mkBinopMK tag a b).len = 1 + (encodeVar a).length + (encodeVar b).length := by
  rcases htag with rfl | rfl | rfl <;>
    simp only [mkBinopMK, MKFormula.len, MKFormula.encode, List.length_cons,
      List.length_append] <;> omega

def mkUnopMK : ℕ → MKFormula → MKFormula
  | 3, φ => .n φ
  | 5, φ => .q φ
  | _, φ => .qc φ

theorem mkUnopMK_astZF {tag : ℕ} (htag : tag = 3 ∨ tag = 5 ∨ tag = 6)
    (φ : MKFormula) :
    mkAstZF.{u} (mkUnopMK tag φ) =
      ZFSet.pair (vnNat.{u} tag) (mkAstZF.{u} φ) := by
  rcases htag with rfl | rfl | rfl <;> rfl

theorem mkUnopMK_len {tag : ℕ} (htag : tag = 3 ∨ tag = 5 ∨ tag = 6)
    (φ : MKFormula) :
    (mkUnopMK tag φ).len = φ.len + 1 := by
  rcases htag with rfl | rfl | rfl <;> rfl

def mkMcFormula (u : Var) (idx : ℕ) : MKFormula := .mc u (Index.ofNat idx)

theorem mkMcFormula_len (u : Var) (idx : ℕ) :
    (mkMcFormula u idx).len = 1 + (encodeVar u).length + (idx + 1) := by
  simp only [mkMcFormula, MKFormula.len, MKFormula.encode, List.length_cons,
    List.length_append, encodeIdx_length, Index.toNat_ofNat]
  omega

theorem binopClause_mkAst {tag : ℕ} (htag : tag = 0 ∨ tag = 1 ∨ tag = 7)
    {u : ZFSet.{u}} {ell : ℕ} (h : BinopClause tag u (vnNat.{u} ell)) :
    ∃ φ : MKFormula, u = mkAstZF.{u} φ ∧ φ.len = ell := by
  rcases h with ⟨v1, v2, l1, l2, hT1, hT2, hu, hell⟩
  rcases termLen_exists_var hT1 with ⟨a, rfl, rfl⟩
  rcases termLen_exists_var hT2 with ⟨b, rfl, rfl⟩
  have hell' : ell = (encodeVar a).length + (encodeVar b).length + 1 :=
    vnNat_injective hell
  refine ⟨mkBinopMK tag a b, ?_, ?_⟩
  · rw [hu, mkBinopMK_astZF htag]
  · rw [mkBinopMK_len htag]
    omega

theorem mkMcClause_ast {u : ZFSet.{u}} {ell : ℕ}
    (h : MKMcClause u (vnNat.{u} ell)) :
    ∃ φ : MKFormula, u = mkAstZF.{u} φ ∧ φ.len = ell := by
  rcases h with ⟨v, idx, l, hT, hu, hell⟩
  rcases termLen_exists_var hT with ⟨a, rfl, rfl⟩
  refine ⟨mkMcFormula a idx, ?_, ?_⟩
  · rw [hu]
    simp only [mkMcFormula, mkAstZF, Index.toNat_ofNat]
  · rw [mkMcFormula_len]
    have hell' : ell = (encodeVar a).length + (idx + 1) + 1 :=
      vnNat_injective hell
    omega

theorem mkMcClause_tag_eq {u ell : ZFSet.{u}} {t : ℕ} {payload : ZFSet.{u}}
    (h : MKMcClause u ell) (hu : u = ZFSet.pair (vnNat.{u} t) payload) : 2 = t := by
  rcases h with ⟨v, idx, l, _, hshape, _⟩
  rw [hshape] at hu
  exact vnNat_injective (ZFSet.pair_inj.mp hu).1

theorem mkConjClause_tag_eq {F : ZFSet.{u}} {u ell : ZFSet.{u}} {t : ℕ}
    {payload : ZFSet.{u}} (h : MKConjClause F u ell)
    (hu : u = ZFSet.pair (vnNat.{u} t) payload) : 4 = t := by
  rcases h with ⟨u1, u2, l1, l2, _, _, hshape, _⟩
  rw [hshape] at hu
  exact vnNat_injective (ZFSet.pair_inj.mp hu).1

theorem mkMcClause_eq_len_mc {a : Var} {c : Index} {ell : ℕ}
    (h : MKMcClause (mkAstZF.{u} (.mc a c)) (vnNat.{u} ell)) :
    ell = (MKFormula.mc a c).len := by
  rcases h with ⟨v, idx, l, hT, hshape, hell⟩
  have hp := ZFSet.pair_inj.mp hshape
  have hpay := ZFSet.pair_inj.mp hp.2
  have hv : v = varZF.{u} a := hpay.1.symm
  have hidx : c.toNat = idx := vnNat_injective hpay.2
  rw [hv] at hT
  have hl := (termLen_varZF_iff a l).mp hT
  have hell' := vnNat_injective hell
  rw [hl, ← hidx] at hell'
  simp only [MKFormula.len, MKFormula.encode, List.length_cons,
    List.length_append, encodeIdx_length]
  omega

theorem mkEntryClause_of_mem {n : ℕ} {F : ZFSet.{u}} {u : ZFSet.{u}} {ell : ℕ}
    (hvalid : ∀ e : ZFSet.{u}, e ∈ F → MKEntryValid n F e)
    (hm : ZFSet.pair u (vnNat.{u} ell) ∈ F) :
    MKEntryClauseProp F u (vnNat.{u} ell) := by
  rcases hvalid _ hm with ⟨u', ell', _, heq, hcl⟩
  have hp := ZFSet.pair_inj.mp heq
  have hu : u = u' := hp.1
  have hell : ell = ell' := vnNat_injective hp.2
  subst u'
  subst ell'
  exact hcl

theorem mkEntryClauseProp_sound {n : ℕ} {F : ZFSet.{u}}
    (hvalid : ∀ e : ZFSet.{u}, e ∈ F → MKEntryValid n F e) :
    ∀ (φ : MKFormula) (ell : ℕ),
      MKEntryClauseProp F (mkAstZF.{u} φ) (vnNat.{u} ell) → ell = φ.len := by
  intro φ
  induction φ with
  | e a b =>
      intro ell hcl
      rcases hcl with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
      · have h := binopClause_eq_len (a := a) (b := b) h0 rfl
        simp only [MKFormula.len, MKFormula.encode, List.length_cons,
          List.length_append] at h ⊢
        omega
      · exfalso
        have ht := binopClause_tag_eq (t := 0)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h1 rfl
        omega
      · exfalso
        have ht := mkMcClause_tag_eq (t := 0)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h2 rfl
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 0)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h3 rfl
        omega
      · exfalso
        have ht := mkConjClause_tag_eq (t := 0)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h4 rfl
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 0)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h5 rfl
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 0)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h6 rfl
        omega
      · exfalso
        have ht := binopClause_tag_eq (t := 0)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h7 rfl
        omega
  | m a b =>
      intro ell hcl
      rcases hcl with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exfalso
        have ht := binopClause_tag_eq (t := 1)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h0 rfl
        omega
      · have h := binopClause_eq_len (a := a) (b := b) h1 rfl
        simp only [MKFormula.len, MKFormula.encode, List.length_cons,
          List.length_append] at h ⊢
        omega
      · exfalso
        have ht := mkMcClause_tag_eq (t := 1)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h2 rfl
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 1)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h3 rfl
        omega
      · exfalso
        have ht := mkConjClause_tag_eq (t := 1)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h4 rfl
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 1)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h5 rfl
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 1)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h6 rfl
        omega
      · exfalso
        have ht := binopClause_tag_eq (t := 1)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h7 rfl
        omega
  | mc a c =>
      intro ell hcl
      rcases hcl with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exfalso
        have ht := binopClause_tag_eq (t := 2)
          (payload := ZFSet.pair (varZF.{u} a) (vnNat.{u} c.toNat)) h0 rfl
        omega
      · exfalso
        have ht := binopClause_tag_eq (t := 2)
          (payload := ZFSet.pair (varZF.{u} a) (vnNat.{u} c.toNat)) h1 rfl
        omega
      · exact mkMcClause_eq_len_mc h2
      · exfalso
        have ht := unopClause_tag_eq (t := 2)
          (payload := ZFSet.pair (varZF.{u} a) (vnNat.{u} c.toNat)) h3 rfl
        omega
      · exfalso
        have ht := mkConjClause_tag_eq (t := 2)
          (payload := ZFSet.pair (varZF.{u} a) (vnNat.{u} c.toNat)) h4 rfl
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 2)
          (payload := ZFSet.pair (varZF.{u} a) (vnNat.{u} c.toNat)) h5 rfl
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 2)
          (payload := ZFSet.pair (varZF.{u} a) (vnNat.{u} c.toNat)) h6 rfl
        omega
      · exfalso
        have ht := binopClause_tag_eq (t := 2)
          (payload := ZFSet.pair (varZF.{u} a) (vnNat.{u} c.toNat)) h7 rfl
        omega
  | n ψ ih =>
      intro ell hcl
      rcases hcl with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exfalso
        have ht := binopClause_tag_eq (t := 3) (payload := mkAstZF.{u} ψ) h0 rfl
        omega
      · exfalso
        have ht := binopClause_tag_eq (t := 3) (payload := mkAstZF.{u} ψ) h1 rfl
        omega
      · exfalso
        have ht := mkMcClause_tag_eq (t := 3) (payload := mkAstZF.{u} ψ) h2 rfl
        omega
      · rcases h3 with ⟨u1, l1, hm, hshape, hell⟩
        have hchild : u1 = mkAstZF.{u} ψ := (ZFSet.pair_inj.mp hshape).2.symm
        rw [hchild] at hm
        have hclChild := mkEntryClause_of_mem hvalid hm
        have hl1 := ih l1 hclChild
        have hell' : ell = l1 + 1 := vnNat_injective hell
        change ell = ψ.len + 1
        omega
      · exfalso
        have ht := mkConjClause_tag_eq (t := 3) (payload := mkAstZF.{u} ψ) h4 rfl
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 3) (payload := mkAstZF.{u} ψ) h5 rfl
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 3) (payload := mkAstZF.{u} ψ) h6 rfl
        omega
      · exfalso
        have ht := binopClause_tag_eq (t := 3) (payload := mkAstZF.{u} ψ) h7 rfl
        omega
  | c φ ψ ihφ ihψ =>
      intro ell hcl
      rcases hcl with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exfalso
        have ht := binopClause_tag_eq (t := 4)
          (payload := ZFSet.pair (mkAstZF.{u} φ) (mkAstZF.{u} ψ)) h0 rfl
        omega
      · exfalso
        have ht := binopClause_tag_eq (t := 4)
          (payload := ZFSet.pair (mkAstZF.{u} φ) (mkAstZF.{u} ψ)) h1 rfl
        omega
      · exfalso
        have ht := mkMcClause_tag_eq (t := 4)
          (payload := ZFSet.pair (mkAstZF.{u} φ) (mkAstZF.{u} ψ)) h2 rfl
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 4)
          (payload := ZFSet.pair (mkAstZF.{u} φ) (mkAstZF.{u} ψ)) h3 rfl
        omega
      · rcases h4 with ⟨u1, u2, l1, l2, hm1, hm2, hshape, hell⟩
        have hp := (ZFSet.pair_inj.mp hshape).2
        have hp2 := ZFSet.pair_inj.mp hp
        have h1 : u1 = mkAstZF.{u} φ := hp2.1.symm
        have h2 : u2 = mkAstZF.{u} ψ := hp2.2.symm
        rw [h1] at hm1
        rw [h2] at hm2
        have hcl1 := mkEntryClause_of_mem hvalid hm1
        have hcl2 := mkEntryClause_of_mem hvalid hm2
        have hl1 := ihφ l1 hcl1
        have hl2 := ihψ l2 hcl2
        have hell' : ell = l1 + l2 + 1 := vnNat_injective hell
        simp only [MKFormula.len, MKFormula.encode, List.length_cons,
          List.length_append] at hl1 hl2 ⊢
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 4)
          (payload := ZFSet.pair (mkAstZF.{u} φ) (mkAstZF.{u} ψ)) h5 rfl
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 4)
          (payload := ZFSet.pair (mkAstZF.{u} φ) (mkAstZF.{u} ψ)) h6 rfl
        omega
      · exfalso
        have ht := binopClause_tag_eq (t := 4)
          (payload := ZFSet.pair (mkAstZF.{u} φ) (mkAstZF.{u} ψ)) h7 rfl
        omega
  | q ψ ih =>
      intro ell hcl
      rcases hcl with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exfalso
        have ht := binopClause_tag_eq (t := 5) (payload := mkAstZF.{u} ψ) h0 rfl
        omega
      · exfalso
        have ht := binopClause_tag_eq (t := 5) (payload := mkAstZF.{u} ψ) h1 rfl
        omega
      · exfalso
        have ht := mkMcClause_tag_eq (t := 5) (payload := mkAstZF.{u} ψ) h2 rfl
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 5) (payload := mkAstZF.{u} ψ) h3 rfl
        omega
      · exfalso
        have ht := mkConjClause_tag_eq (t := 5) (payload := mkAstZF.{u} ψ) h4 rfl
        omega
      · rcases h5 with ⟨u1, l1, hm, hshape, hell⟩
        have hchild : u1 = mkAstZF.{u} ψ := (ZFSet.pair_inj.mp hshape).2.symm
        rw [hchild] at hm
        have hclChild := mkEntryClause_of_mem hvalid hm
        have hl1 := ih l1 hclChild
        have hell' : ell = l1 + 1 := vnNat_injective hell
        change ell = ψ.len + 1
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 5) (payload := mkAstZF.{u} ψ) h6 rfl
        omega
      · exfalso
        have ht := binopClause_tag_eq (t := 5) (payload := mkAstZF.{u} ψ) h7 rfl
        omega
  | qc ψ ih =>
      intro ell hcl
      rcases hcl with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exfalso
        have ht := binopClause_tag_eq (t := 6) (payload := mkAstZF.{u} ψ) h0 rfl
        omega
      · exfalso
        have ht := binopClause_tag_eq (t := 6) (payload := mkAstZF.{u} ψ) h1 rfl
        omega
      · exfalso
        have ht := mkMcClause_tag_eq (t := 6) (payload := mkAstZF.{u} ψ) h2 rfl
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 6) (payload := mkAstZF.{u} ψ) h3 rfl
        omega
      · exfalso
        have ht := mkConjClause_tag_eq (t := 6) (payload := mkAstZF.{u} ψ) h4 rfl
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 6) (payload := mkAstZF.{u} ψ) h5 rfl
        omega
      · rcases h6 with ⟨u1, l1, hm, hshape, hell⟩
        have hchild : u1 = mkAstZF.{u} ψ := (ZFSet.pair_inj.mp hshape).2.symm
        rw [hchild] at hm
        have hclChild := mkEntryClause_of_mem hvalid hm
        have hl1 := ih l1 hclChild
        have hell' : ell = l1 + 1 := vnNat_injective hell
        change ell = ψ.len + 1
        omega
      · exfalso
        have ht := binopClause_tag_eq (t := 6) (payload := mkAstZF.{u} ψ) h7 rfl
        omega
  | tr a b =>
      intro ell hcl
      rcases hcl with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exfalso
        have ht := binopClause_tag_eq (t := 7)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h0 rfl
        omega
      · exfalso
        have ht := binopClause_tag_eq (t := 7)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h1 rfl
        omega
      · exfalso
        have ht := mkMcClause_tag_eq (t := 7)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h2 rfl
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 7)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h3 rfl
        omega
      · exfalso
        have ht := mkConjClause_tag_eq (t := 7)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h4 rfl
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 7)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h5 rfl
        omega
      · exfalso
        have ht := unopClause_tag_eq (t := 7)
          (payload := ZFSet.pair (varZF.{u} a) (varZF.{u} b)) h6 rfl
        omega
      · have h := binopClause_eq_len (a := a) (b := b) h7 rfl
        simp only [MKFormula.len, MKFormula.encode, List.length_cons,
          List.length_append] at h ⊢
        omega

end SeventhDay
