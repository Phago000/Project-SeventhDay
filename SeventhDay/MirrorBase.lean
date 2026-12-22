/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.RayoClass
public import SeventhDay.ClassPairing
public import Mathlib.SetTheory.ZFC.Basic
public import Mathlib.Data.Char

/-!
# Mirror-hall syntax and Kuratowski syntax trees

This file begins the mirror-hall layer: the ten-character jump language,
its lossless embedding of the nine-character language, injective Kuratowski
syntax trees, and externally layered jump truth semantics.
-/

@[expose] public section

namespace SeventhDay

universe u

/-- Ten-character first-order truth-jump syntax. -/
inductive JumpFormula : Type
  | e (u v : Var)
  | m (u v : Var)
  | n (φ : JumpFormula)
  | c (φ ψ : JumpFormula)
  | q (φ : JumpFormula)
  | tr (u v : Var)
  deriving DecidableEq, Repr

namespace JumpFormula

/-- Prefix encoding, with `t` as the tag of the truth-jump atom. -/
def encode : JumpFormula → List Char
  | .e u v => 'e' :: encodeVar u ++ encodeVar v
  | .m u v => 'm' :: encodeVar u ++ encodeVar v
  | .n φ => 'n' :: encode φ
  | .c φ ψ => 'c' :: encode φ ++ encode ψ
  | .q φ => 'q' :: encode φ
  | .tr u v => 't' :: encodeVar u ++ encodeVar v

/-- Ten-character symbol cost. -/
def len (φ : JumpFormula) : ℕ := (encode φ).length

/-- Scope validity of a jump formula. -/
def WellScoped (d : ℕ) : JumpFormula → Bool
  | .e u v => WellScopedVar d u && WellScopedVar d v
  | .m u v => WellScopedVar d u && WellScopedVar d v
  | .tr u v => WellScopedVar d u && WellScopedVar d v
  | .n φ => WellScoped d φ
  | .c φ ψ => WellScoped d φ && WellScoped d ψ
  | .q φ => WellScoped (d + 1) φ

/-- Whether the truth-jump atom is absent. -/
def noTr : JumpFormula → Bool
  | .tr _ _ => false
  | .e _ _ => true
  | .m _ _ => true
  | .n φ => φ.noTr
  | .c φ ψ => φ.noTr && ψ.noTr
  | .q φ => φ.noTr

end JumpFormula

/-- Lossless embedding of the nine-character syntax into jump syntax. -/
def Formula.toJump : Formula → JumpFormula
  | .e u v => .e u v
  | .m u v => .m u v
  | .n φ => .n φ.toJump
  | .c φ ψ => .c φ.toJump ψ.toJump
  | .q φ => .q φ.toJump

/-- Inverse of `toJump` on jump formulas without `tr` (arbitrary on `tr`). -/
def JumpFormula.ofJumpNoTr : JumpFormula → Formula
  | .e u v => .e u v
  | .m u v => .m u v
  | .n φ => .n φ.ofJumpNoTr
  | .c φ ψ => .c φ.ofJumpNoTr ψ.ofJumpNoTr
  | .q φ => .q φ.ofJumpNoTr
  | .tr _ _ => .e .x .x

theorem toJump_ofJumpNoTr : ∀ φ : JumpFormula, φ.noTr = true →
    φ.ofJumpNoTr.toJump = φ := by
  intro φ
  induction φ with
  | e u v => intro _; rfl
  | m u v => intro _; rfl
  | n φ ih =>
      intro h
      simp only [JumpFormula.ofJumpNoTr, Formula.toJump]
      rw [ih h]
  | c φ ψ ihφ ihψ =>
      intro h
      simp only [JumpFormula.noTr, Bool.and_eq_true] at h
      simp only [JumpFormula.ofJumpNoTr, Formula.toJump, ihφ h.1, ihψ h.2]
  | q φ ih =>
      intro h
      simp only [JumpFormula.ofJumpNoTr, Formula.toJump, ih h]
  | tr u v => intro h; simp [JumpFormula.noTr] at h

theorem ofJumpNoTr_toJump : ∀ φ : Formula, φ.toJump.ofJumpNoTr = φ := by
  intro φ
  induction φ with
  | e u v => rfl
  | m u v => rfl
  | n φ ih => simp only [Formula.toJump, JumpFormula.ofJumpNoTr, ih]
  | c φ ψ ihφ ihψ =>
      simp only [Formula.toJump, JumpFormula.ofJumpNoTr, ihφ, ihψ]
  | q φ ih => simp only [Formula.toJump, JumpFormula.ofJumpNoTr, ih]

theorem toJump_len (φ : Formula) :
    (Formula.toJump φ).len = φ.len := by
  unfold JumpFormula.len Formula.len
  induction φ with
  | e u v => rfl
  | m u v => rfl
  | n φ ih => simp only [Formula.toJump, JumpFormula.encode, encode, List.length_cons, ih]
  | c φ ψ ihφ ihψ =>
      simp only [Formula.toJump, JumpFormula.encode, encode, List.length_cons,
        List.length_append, ihφ, ihψ]
  | q φ ih => simp only [Formula.toJump, JumpFormula.encode, encode, List.length_cons, ih]

theorem toJump_noTr (φ : Formula) : (Formula.toJump φ).noTr = true := by
  induction φ with
  | e u v => rfl
  | m u v => rfl
  | n φ ih => simpa only [Formula.toJump, JumpFormula.noTr] using ih
  | c φ ψ ihφ ihψ =>
      simpa only [Formula.toJump, JumpFormula.noTr, Bool.and_eq_true] using And.intro ihφ ihψ
  | q φ ih => simpa only [Formula.toJump, JumpFormula.noTr] using ih

theorem toJump_wellScoped {d : ℕ} {φ : Formula}
    (h : WellScoped d φ = true) :
    JumpFormula.WellScoped d (Formula.toJump φ) = true := by
  induction φ generalizing d with
  | e u v =>
      simpa only [Formula.toJump, JumpFormula.WellScoped, WellScoped,
        Bool.and_eq_true] using h
  | m u v =>
      simpa only [Formula.toJump, JumpFormula.WellScoped, WellScoped,
        Bool.and_eq_true] using h
  | n φ ih => simpa only [Formula.toJump, JumpFormula.WellScoped] using ih h
  | c φ ψ ihφ ihψ =>
      simp only [WellScoped, Bool.and_eq_true] at h
      simp only [Formula.toJump, JumpFormula.WellScoped, Bool.and_eq_true]
      exact ⟨ihφ h.1, ihψ h.2⟩
  | q φ ih => simpa only [Formula.toJump, JumpFormula.WellScoped] using ih h

theorem encode_toJump (φ : Formula) :
    JumpFormula.encode (Formula.toJump φ) = encode φ := by
  induction φ with
  | e u v => rfl
  | m u v => rfl
  | n φ ih => simp only [Formula.toJump, JumpFormula.encode, encode, ih]
  | c φ ψ ihφ ihψ =>
      simp only [Formula.toJump, JumpFormula.encode, encode, ihφ, ihψ]
  | q φ ih => simp only [Formula.toJump, JumpFormula.encode, encode, ih]

theorem encode_ofJumpNoTr : ∀ φ : JumpFormula, φ.noTr = true →
    JumpFormula.encode φ = encode φ.ofJumpNoTr := by
  intro φ
  induction φ with
  | e u v => intro _; rfl
  | m u v => intro _; rfl
  | n φ ih => intro h; simp only [JumpFormula.encode, encode, JumpFormula.ofJumpNoTr, ih h]
  | c φ ψ ihφ ihψ =>
      intro h
      simp only [JumpFormula.noTr, Bool.and_eq_true] at h
      simp only [JumpFormula.encode, encode, JumpFormula.ofJumpNoTr, ihφ h.1, ihψ h.2]
  | q φ ih => intro h; simp only [JumpFormula.encode, encode, JumpFormula.ofJumpNoTr, ih h]
  | tr u v => intro h; simp [JumpFormula.noTr] at h

private theorem jumpEncode_append_injective :
    ∀ (φ ψ : JumpFormula) (s t : List Char),
      JumpFormula.encode φ ++ s = JumpFormula.encode ψ ++ t → φ = ψ ∧ s = t := by
  intro φ
  induction φ with
  | e u v =>
      intro ψ s t h
      cases ψ with
      | e u' v' =>
          simp only [JumpFormula.encode, List.cons_append, List.cons.injEq,
            true_and] at h
          have h' : encodeVar u ++ (encodeVar v ++ s) =
              encodeVar u' ++ (encodeVar v' ++ t) := by
            simpa only [List.append_assoc] using h
          obtain ⟨rfl, hrest⟩ := encodeVar_append_injective u u'
            (encodeVar v ++ s) (encodeVar v' ++ t) h'
          obtain ⟨rfl, hst⟩ := encodeVar_append_injective v v' s t hrest
          exact ⟨rfl, hst⟩
      | m _ _ => simp [JumpFormula.encode] at h
      | n _ => simp [JumpFormula.encode] at h
      | c _ _ => simp [JumpFormula.encode] at h
      | q _ => simp [JumpFormula.encode] at h
      | tr _ _ => simp [JumpFormula.encode] at h
  | m u v =>
      intro ψ s t h
      cases ψ with
      | m u' v' =>
          simp only [JumpFormula.encode, List.cons_append, List.cons.injEq,
            true_and] at h
          have h' : encodeVar u ++ (encodeVar v ++ s) =
              encodeVar u' ++ (encodeVar v' ++ t) := by
            simpa only [List.append_assoc] using h
          obtain ⟨rfl, hrest⟩ := encodeVar_append_injective u u'
            (encodeVar v ++ s) (encodeVar v' ++ t) h'
          obtain ⟨rfl, hst⟩ := encodeVar_append_injective v v' s t hrest
          exact ⟨rfl, hst⟩
      | e _ _ => simp [JumpFormula.encode] at h
      | n _ => simp [JumpFormula.encode] at h
      | c _ _ => simp [JumpFormula.encode] at h
      | q _ => simp [JumpFormula.encode] at h
      | tr _ _ => simp [JumpFormula.encode] at h
  | n φ ih =>
      intro ψ s t h
      cases ψ with
      | n φ' =>
          simp only [JumpFormula.encode, List.cons_append, List.cons.injEq,
            true_and] at h
          obtain ⟨rfl, hst⟩ := ih φ' s t h
          exact ⟨rfl, hst⟩
      | e _ _ => simp [JumpFormula.encode] at h
      | m _ _ => simp [JumpFormula.encode] at h
      | c _ _ => simp [JumpFormula.encode] at h
      | q _ => simp [JumpFormula.encode] at h
      | tr _ _ => simp [JumpFormula.encode] at h
  | c φ ψ ihφ ihψ =>
      intro χ s t h
      cases χ with
      | c φ' ψ' =>
          simp only [JumpFormula.encode, List.cons_append, List.cons.injEq,
            true_and] at h
          have ha : JumpFormula.encode φ ++ (JumpFormula.encode ψ ++ s) =
              JumpFormula.encode φ' ++ (JumpFormula.encode ψ' ++ t) := by
            simpa only [List.append_assoc] using h
          obtain ⟨rfl, hrest⟩ := ihφ φ' (JumpFormula.encode ψ ++ s)
            (JumpFormula.encode ψ' ++ t) ha
          obtain ⟨rfl, hst⟩ := ihψ ψ' s t hrest
          exact ⟨rfl, hst⟩
      | e _ _ => simp [JumpFormula.encode] at h
      | m _ _ => simp [JumpFormula.encode] at h
      | n _ => simp [JumpFormula.encode] at h
      | q _ => simp [JumpFormula.encode] at h
      | tr _ _ => simp [JumpFormula.encode] at h
  | q φ ih =>
      intro ψ s t h
      cases ψ with
      | q φ' =>
          simp only [JumpFormula.encode, List.cons_append, List.cons.injEq,
            true_and] at h
          obtain ⟨rfl, hst⟩ := ih φ' s t h
          exact ⟨rfl, hst⟩
      | e _ _ => simp [JumpFormula.encode] at h
      | m _ _ => simp [JumpFormula.encode] at h
      | n _ => simp [JumpFormula.encode] at h
      | c _ _ => simp [JumpFormula.encode] at h
      | tr _ _ => simp [JumpFormula.encode] at h
  | tr u v =>
      intro ψ s t h
      cases ψ with
      | tr u' v' =>
          simp only [JumpFormula.encode, List.cons_append, List.cons.injEq,
            true_and] at h
          have h' : encodeVar u ++ (encodeVar v ++ s) =
              encodeVar u' ++ (encodeVar v' ++ t) := by
            simpa only [List.append_assoc] using h
          obtain ⟨rfl, hrest⟩ := encodeVar_append_injective u u'
            (encodeVar v ++ s) (encodeVar v' ++ t) h'
          obtain ⟨rfl, hst⟩ := encodeVar_append_injective v v' s t hrest
          exact ⟨rfl, hst⟩
      | e _ _ => simp [JumpFormula.encode] at h
      | m _ _ => simp [JumpFormula.encode] at h
      | n _ => simp [JumpFormula.encode] at h
      | c _ _ => simp [JumpFormula.encode] at h
      | q _ => simp [JumpFormula.encode] at h

theorem jumpEncode_injective : Function.Injective JumpFormula.encode := by
  intro φ ψ h
  exact (jumpEncode_append_injective φ ψ [] [] (by simpa using h)).1

private theorem encodeVar_length_pos (v : Var) : 0 < (encodeVar v).length := by
  cases v <;> simp [encodeVar]

theorem three_le_len (φ : JumpFormula) : 3 ≤ φ.len := by
  induction φ with
  | e u v =>
      have hu := encodeVar_length_pos u
      have hv := encodeVar_length_pos v
      simp [JumpFormula.len, JumpFormula.encode]
      omega
  | m u v =>
      have hu := encodeVar_length_pos u
      have hv := encodeVar_length_pos v
      simp [JumpFormula.len, JumpFormula.encode]
      omega
  | tr u v =>
      have hu := encodeVar_length_pos u
      have hv := encodeVar_length_pos v
      simp [JumpFormula.len, JumpFormula.encode]
      omega
  | n φ ih =>
      have ih' : 3 ≤ (JumpFormula.encode φ).length := by
        simpa only [JumpFormula.len] using ih
      simp only [JumpFormula.len, JumpFormula.encode, List.length_cons]
      omega
  | c φ ψ ihφ ihψ =>
      have ihφ' : 3 ≤ (JumpFormula.encode φ).length := by
        simpa only [JumpFormula.len] using ihφ
      have ihψ' : 3 ≤ (JumpFormula.encode ψ).length := by
        simpa only [JumpFormula.len] using ihψ
      simp only [JumpFormula.len, JumpFormula.encode, List.length_cons,
        List.length_append]
      omega
  | q φ ih =>
      have ih' : 3 ≤ (JumpFormula.encode φ).length := by
        simpa only [JumpFormula.len] using ih
      simp only [JumpFormula.len, JumpFormula.encode, List.length_cons]
      omega

/-- Jump formulas of cost at most `n`. -/
def JumpFormulasLe (n : ℕ) : Set JumpFormula := {φ | φ.len ≤ n}

private def jumpAlphabet : Finset Char := insert 't' alphabet

private theorem encode_mem_jumpAlphabet (φ : JumpFormula) {c : Char}
    (hc : c ∈ JumpFormula.encode φ) : c ∈ jumpAlphabet := by
  induction φ with
  | e u v =>
      simp only [JumpFormula.encode, List.cons_append, List.mem_cons,
        List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · simp [jumpAlphabet, alphabet]
      · exact Finset.mem_insert_of_mem (encodeVar_mem_alphabet u hc)
      · exact Finset.mem_insert_of_mem (encodeVar_mem_alphabet v hc)
  | m u v =>
      simp only [JumpFormula.encode, List.cons_append, List.mem_cons,
        List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · simp [jumpAlphabet, alphabet]
      · exact Finset.mem_insert_of_mem (encodeVar_mem_alphabet u hc)
      · exact Finset.mem_insert_of_mem (encodeVar_mem_alphabet v hc)
  | tr u v =>
      simp only [JumpFormula.encode, List.cons_append, List.mem_cons,
        List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · simp [jumpAlphabet]
      · exact Finset.mem_insert_of_mem (encodeVar_mem_alphabet u hc)
      · exact Finset.mem_insert_of_mem (encodeVar_mem_alphabet v hc)
  | n φ ih =>
      simp only [JumpFormula.encode, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [jumpAlphabet, alphabet]
      · exact ih hc
  | c φ ψ ihφ ihψ =>
      simp only [JumpFormula.encode, List.cons_append, List.mem_cons,
        List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · simp [jumpAlphabet, alphabet]
      · exact ihφ hc
      · exact ihψ hc
  | q φ ih =>
      simp only [JumpFormula.encode, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [jumpAlphabet, alphabet]
      · exact ih hc

private def liftJumpEncoded (φ : JumpFormula) : List {c : Char // c ∈ jumpAlphabet} :=
  (JumpFormula.encode φ).pmap (fun c hc => ⟨c, hc⟩)
    (fun _ hc => encode_mem_jumpAlphabet φ hc)

private lemma map_val_liftJumpEncoded (φ : JumpFormula) :
    (liftJumpEncoded φ).map Subtype.val = JumpFormula.encode φ := by
  dsimp [liftJumpEncoded]
  rw [List.map_pmap, List.pmap_eq_self]
  intro a h
  rfl

private lemma length_liftJumpEncoded (φ : JumpFormula) :
    (liftJumpEncoded φ).length = φ.len := by
  simp [liftJumpEncoded, JumpFormula.len]

private lemma liftJumpEncoded_injective : Function.Injective liftJumpEncoded := by
  intro φ ψ h
  apply jumpEncode_injective
  calc
    JumpFormula.encode φ = (liftJumpEncoded φ).map Subtype.val :=
      (map_val_liftJumpEncoded φ).symm
    _ = (liftJumpEncoded ψ).map Subtype.val := by rw [h]
    _ = JumpFormula.encode ψ := map_val_liftJumpEncoded ψ

theorem finite_jumpFormulasLe (n : ℕ) : (JumpFormulasLe n).Finite := by
  let α := {c : Char // c ∈ jumpAlphabet}
  let F : Finset (List α) := (List.finite_length_le α n).toFinset
  have hmaps : ∀ φ ∈ JumpFormulasLe n, liftJumpEncoded φ ∈ (F : Set (List α)) := by
    intro φ hφ
    change φ.len ≤ n at hφ
    have hlen : (liftJumpEncoded φ).length ≤ n := by
      simpa [length_liftJumpEncoded] using hφ
    change liftJumpEncoded φ ∈ F
    rw [Set.Finite.mem_toFinset]
    exact hlen
  have hfin : (F : Set (List α)).Finite := Finset.finite_toSet F
  have hpre : (liftJumpEncoded ⁻¹' (F : Set (List α))).Finite :=
    hfin.preimage (fun _ _ _ _ h => liftJumpEncoded_injective h)
  exact hpre.subset hmaps

/-- ZF-set representation of a variable in the Kuratowski syntax tree. -/
noncomputable def varZF : Var → ZFSet.{u}
  | .x => ZFSet.pair (vnNat.{u} 0) (vnNat.{u} 0)
  | .b i => ZFSet.pair (vnNat.{u} 1) (vnNat.{u} i.toNat)

theorem varZF_injective : Function.Injective (varZF.{u}) := by
  intro u v h
  cases u with
  | x =>
      cases v with
      | x => rfl
      | b j =>
          simp only [varZF, ZFSet.pair_inj] at h
          have htag := vnNat_injective h.1
          omega
  | b i =>
      cases v with
      | x =>
          simp only [varZF, ZFSet.pair_inj] at h
          have htag := vnNat_injective h.1
          omega
      | b j =>
          simp only [varZF, ZFSet.pair_inj] at h
          have hval : i.toNat = j.toNat := vnNat_injective h.2
          exact congrArg Var.b (Index.toNat_injective hval)

/-- Kuratowski syntax tree of a ten-character formula. -/
noncomputable def astZF : JumpFormula → ZFSet.{u}
  | .e u v =>
      ZFSet.pair (vnNat.{u} 0) (ZFSet.pair (varZF.{u} u) (varZF.{u} v))
  | .m u v =>
      ZFSet.pair (vnNat.{u} 1) (ZFSet.pair (varZF.{u} u) (varZF.{u} v))
  | .n φ => ZFSet.pair (vnNat.{u} 2) (astZF φ)
  | .c φ ψ => ZFSet.pair (vnNat.{u} 3) (ZFSet.pair (astZF φ) (astZF ψ))
  | .q φ => ZFSet.pair (vnNat.{u} 4) (astZF φ)
  | .tr u v =>
      ZFSet.pair (vnNat.{u} 5) (ZFSet.pair (varZF.{u} u) (varZF.{u} v))

theorem astZF_injective : Function.Injective (astZF.{u}) := by
  intro φ
  induction φ with
  | e u v =>
      intro ψ h
      cases ψ <;> simp only [astZF, ZFSet.pair_inj] at h
      · obtain ⟨_, hp⟩ := h
        obtain ⟨h1, h2⟩ := hp
        rw [varZF_injective h1, varZF_injective h2]
      all_goals
        exfalso
        have htag := vnNat_injective h.1
        omega
  | m u v =>
      intro ψ h
      cases ψ <;> simp only [astZF, ZFSet.pair_inj] at h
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
  | n φ ih =>
      intro ψ h
      cases ψ <;> simp only [astZF, ZFSet.pair_inj] at h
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
      cases χ <;> simp only [astZF, ZFSet.pair_inj] at h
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
      cases ψ <;> simp only [astZF, ZFSet.pair_inj] at h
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
      cases ψ <;> simp only [astZF, ZFSet.pair_inj] at h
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

/-- Validity at a fixed mirror level. -/
def validAtLevel (m : ℕ) (φ : JumpFormula) : Bool :=
  JumpFormula.WellScoped 0 φ && (decide (m > 0) || φ.noTr)

/-- Layered jump evaluation with an externally supplied interpretation of `tr`. -/
def JumpEvalWith (trPred : ZFSet.{u} → ZFSet.{u} → Prop) {d : ℕ} :
    (φ : JumpFormula) → JumpFormula.WellScoped d φ = true →
    ZFSet.{u} → (Fin d → ZFSet.{u}) → Prop
  | .e u v, h, a, env =>
      let h' : WellScopedVar d u = true ∧ WellScopedVar d v = true := by
        simpa only [JumpFormula.WellScoped, Bool.and_eq_true] using h
      EvalVar u h'.1 a env = EvalVar v h'.2 a env
  | .m u v, h, a, env =>
      let h' : WellScopedVar d u = true ∧ WellScopedVar d v = true := by
        simpa only [JumpFormula.WellScoped, Bool.and_eq_true] using h
      EvalVar u h'.1 a env ∈ EvalVar v h'.2 a env
  | .tr u v, h, a, env =>
      let h' : WellScopedVar d u = true ∧ WellScopedVar d v = true := by
        simpa only [JumpFormula.WellScoped, Bool.and_eq_true] using h
      trPred (EvalVar u h'.1 a env) (EvalVar v h'.2 a env)
  | .n φ, h, a, env =>
      ¬ JumpEvalWith trPred φ (by simpa only [JumpFormula.WellScoped] using h) a env
  | .c φ ψ, h, a, env =>
      let h' : JumpFormula.WellScoped d φ = true ∧
          JumpFormula.WellScoped d ψ = true := by
        simpa only [JumpFormula.WellScoped, Bool.and_eq_true] using h
      JumpEvalWith trPred φ h'.1 a env ∧ JumpEvalWith trPred ψ h'.2 a env
  | .q φ, h, a, env =>
      ∃ y : ZFSet.{u}, JumpEvalWith trPred φ
        (by simpa only [JumpFormula.WellScoped] using h) a (pushEnv y env)

/-- Externally levelled jump truth: level zero has empty `tr`, and level
`m+1` interprets `tr a v` as "`a` is the syntax tree of a level-`m` valid
jump formula true at `v`." -/
def JumpEval : (m : ℕ) → {d : ℕ} → (φ : JumpFormula) →
    JumpFormula.WellScoped d φ = true → ZFSet.{u} → (Fin d → ZFSet.{u}) → Prop
  | 0 => JumpEvalWith (fun _ _ => False)
  | m + 1 => JumpEvalWith (fun a v =>
      ∃ ψ : JumpFormula, ∃ hvalid : validAtLevel m ψ = true,
        a = astZF ψ ∧
        JumpEval m ψ (by exact (Bool.and_eq_true _ _).mp hvalid |>.1) v Fin.elim0)

theorem jumpEval_zero_toJump_iff {d : ℕ} {φ : Formula}
    (h : WellScoped d φ = true) (a : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    JumpEval 0 (Formula.toJump φ) (toJump_wellScoped h) a env ↔
      Eval (fun x y : ZFSet.{u} => x ∈ y) φ h a env := by
  change JumpEvalWith (fun _ _ : ZFSet.{u} => False) (Formula.toJump φ)
      (toJump_wellScoped h) a env ↔ _
  induction φ generalizing d a env with
  | e u v => rfl
  | m u v => rfl
  | n φ ih =>
      simp only [Formula.toJump, JumpEvalWith, Eval]
      exact not_congr (ih h a env)
  | c φ ψ ihφ ihψ =>
      simp only [WellScoped, Bool.and_eq_true] at h
      simp only [Formula.toJump, JumpEvalWith, Eval]
      exact and_congr (ihφ h.1 a env) (ihψ h.2 a env)
  | q φ ih =>
      simp only [WellScoped] at h
      simp only [Formula.toJump, JumpEvalWith, Eval]
      exact exists_congr (fun y => ih h a (pushEnv y env))

theorem jumpEval_formula_congr {m d : ℕ} {φ ψ : JumpFormula}
    (hφ : JumpFormula.WellScoped d φ = true)
    (hψ : JumpFormula.WellScoped d ψ = true)
    (heq : φ = ψ) (a : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    JumpEval m φ hφ a env ↔ JumpEval m ψ hψ a env := by
  cases heq
  rfl

theorem validAtLevel_wellScoped {m : ℕ} {φ : JumpFormula}
    (h : validAtLevel m φ = true) : JumpFormula.WellScoped 0 φ = true := by
  unfold validAtLevel at h
  exact (Bool.and_eq_true _ _).mp h |>.1

theorem validAtLevel_zero_iff {φ : JumpFormula} :
    validAtLevel 0 φ = true ↔
      JumpFormula.WellScoped 0 φ = true ∧ φ.noTr = true := by
  simp [validAtLevel]

private theorem ofJumpNoTr_wellScoped {d : ℕ} {φ : JumpFormula}
    (h : JumpFormula.WellScoped d φ = true) :
    WellScoped d φ.ofJumpNoTr = true := by
  induction φ generalizing d with
  | e u v =>
      simpa only [JumpFormula.ofJumpNoTr, WellScoped, JumpFormula.WellScoped,
        Bool.and_eq_true] using h
  | m u v =>
      simpa only [JumpFormula.ofJumpNoTr, WellScoped, JumpFormula.WellScoped,
        Bool.and_eq_true] using h
  | tr u v =>
      simp [JumpFormula.ofJumpNoTr, WellScoped, WellScopedVar]
  | n φ ih => simpa only [JumpFormula.ofJumpNoTr, WellScoped] using ih h
  | c φ ψ ihφ ihψ =>
      simp only [JumpFormula.WellScoped, Bool.and_eq_true] at h
      simp only [JumpFormula.ofJumpNoTr, WellScoped, Bool.and_eq_true]
      exact ⟨ihφ h.1, ihψ h.2⟩
  | q φ ih => simpa only [JumpFormula.ofJumpNoTr, WellScoped] using ih h

private theorem ofJumpNoTr_len (φ : JumpFormula) (h : φ.noTr = true) :
    φ.ofJumpNoTr.len = φ.len := by
  unfold Formula.len JumpFormula.len
  rw [encode_ofJumpNoTr φ h]

/-- A jump formula uniquely names `k` at mirror level `m`. -/
def MirrorName (m : ℕ) (φ : JumpFormula) (k : ℕ) : Prop :=
  ∃ hvalid : validAtLevel m φ = true,
    ∀ z : ZFSet.{u}, JumpEval m φ (validAtLevel_wellScoped hvalid) z Fin.elim0 ↔
      z = vnNat.{u} k

theorem mirrorName_zero_iff_className {φ : JumpFormula} {k : ℕ}
    (hno : φ.noTr = true) :
    MirrorName.{u} 0 φ k ↔ ClassName.{u} φ.ofJumpNoTr k := by
  constructor
  · rintro ⟨hvalid, hname⟩
    have hws := ofJumpNoTr_wellScoped (validAtLevel_wellScoped hvalid)
    refine ⟨hws, ?_⟩
    intro z
    have hEq : Formula.toJump φ.ofJumpNoTr = φ := toJump_ofJumpNoTr φ hno
    have hJump : JumpEval 0 φ (validAtLevel_wellScoped hvalid) z Fin.elim0 ↔
        JumpEval 0 (Formula.toJump φ.ofJumpNoTr) (toJump_wellScoped hws) z Fin.elim0 :=
      jumpEval_formula_congr (validAtLevel_wellScoped hvalid)
        (toJump_wellScoped hws) hEq.symm z Fin.elim0
    exact (jumpEval_zero_toJump_iff hws z Fin.elim0).symm.trans
      (hJump.symm.trans (hname z))
  · rintro ⟨hws, hname⟩
    have hEq : Formula.toJump φ.ofJumpNoTr = φ := toJump_ofJumpNoTr φ hno
    have hJws : JumpFormula.WellScoped 0 φ = true := by
      rw [← hEq]
      exact toJump_wellScoped hws
    refine ⟨validAtLevel_zero_iff.mpr ⟨hJws, hno⟩, ?_⟩
    intro z
    have hJump : JumpEval 0 φ hJws z Fin.elim0 ↔
        JumpEval 0 (Formula.toJump φ.ofJumpNoTr) (toJump_wellScoped hws) z Fin.elim0 :=
      jumpEval_formula_congr hJws (toJump_wellScoped hws) hEq.symm z Fin.elim0
    exact hJump.trans ((jumpEval_zero_toJump_iff hws z Fin.elim0).trans (hname z))

theorem mirrorName_unique (m : ℕ) (φ : JumpFormula) :
    Set.Subsingleton {k : ℕ | MirrorName.{u} m φ k} := by
  intro k hk l hl
  rcases hk with ⟨hvalid, hkname⟩
  rcases hl with ⟨hvalid', hlname⟩
  have hws := validAtLevel_wellScoped hvalid
  have hws' := validAtLevel_wellScoped hvalid'
  have hkeval : JumpEval m φ hws (vnNat.{u} k) Fin.elim0 :=
    (hkname (vnNat.{u} k)).mpr rfl
  have hproof : hws = hws' := Subsingleton.elim _ _
  rw [hproof] at hkeval
  have hkl : vnNat.{u} k = vnNat.{u} l := (hlname (vnNat.{u} k)).mp hkeval
  exact vnNat_injective hkl

/-- Numerical candidates named by valid level-`m` jump formulas of cost at most `n`. -/
def MirrorCandidates (m n : ℕ) : Set ℕ :=
  {k : ℕ | ∃ φ : JumpFormula, φ.len ≤ n ∧ MirrorName.{u} m φ k}

theorem finite_mirrorCandidates (m n : ℕ) :
    (MirrorCandidates.{u} m n).Finite := by
  have heq : MirrorCandidates.{u} m n =
      ⋃ φ ∈ JumpFormulasLe n, {k : ℕ | MirrorName.{u} m φ k} := by
    ext k
    simp only [MirrorCandidates, JumpFormulasLe, Set.mem_ofPred_eq,
      Set.mem_iUnion, exists_prop]
  rw [heq]
  exact (finite_jumpFormulasLe n).biUnion
    (fun φ _ => (mirrorName_unique m φ).finite)

/-- Mirror-hall number at level `m` and character budget `n`. -/
noncomputable def MirrorHier (m n : ℕ) : ℕ :=
  1 + sSup (insert 0 (MirrorCandidates.{u} m n))

theorem mirrorSet_nonempty (m n : ℕ) :
    (insert 0 (MirrorCandidates.{u} m n)).Nonempty :=
  ⟨0, Set.mem_insert 0 _⟩

theorem mirrorSet_bddAbove (m n : ℕ) :
    BddAbove (insert 0 (MirrorCandidates.{u} m n)) :=
  (finite_mirrorCandidates m n).insert 0 |>.bddAbove

theorem lt_mirrorHier_of_name {m n k : ℕ} {φ : JumpFormula}
    (hlen : φ.len ≤ n) (hname : MirrorName.{u} m φ k) :
    k < MirrorHier.{u} m n := by
  have hk : k ∈ MirrorCandidates.{u} m n := ⟨φ, hlen, hname⟩
  have hmem : k ∈ insert 0 (MirrorCandidates.{u} m n) :=
    Set.mem_insert_of_mem 0 hk
  have hle : k ≤ sSup (insert 0 (MirrorCandidates.{u} m n)) :=
    le_csSup (mirrorSet_bddAbove m n) hmem
  unfold MirrorHier
  omega

theorem mirrorHier_le_iff {m n b : ℕ} :
    MirrorHier.{u} m n ≤ b ↔ 1 ≤ b ∧
      ∀ k ∈ MirrorCandidates.{u} m n, k + 1 ≤ b := by
  let s := insert 0 (MirrorCandidates.{u} m n)
  have hsne : s.Nonempty := mirrorSet_nonempty m n
  have hsbd : BddAbove s := mirrorSet_bddAbove m n
  constructor
  · intro h
    have h1 : 1 ≤ b := by unfold MirrorHier at h; omega
    refine ⟨h1, ?_⟩
    intro k hk
    have hmem : k ∈ s := Set.mem_insert_of_mem 0 hk
    have hk_le : k ≤ sSup s := le_csSup hsbd hmem
    unfold MirrorHier at h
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
    unfold MirrorHier
    dsimp only [s] at hsup
    omega

theorem pred_mirrorHier_eq_zero_or_mem (m n : ℕ) :
    MirrorHier.{u} m n = 1 ∨
      ∃ k ∈ MirrorCandidates.{u} m n, MirrorHier.{u} m n = k + 1 := by
  let s := insert 0 (MirrorCandidates.{u} m n)
  have hmem : sSup s ∈ s :=
    Nat.sSup_mem (mirrorSet_nonempty m n) (mirrorSet_bddAbove m n)
  rcases hmem with hzero | hmemC
  · left
    unfold MirrorHier
    rw [show sSup s = 0 from hzero]
  · right
    refine ⟨sSup s, hmemC, ?_⟩
    unfold MirrorHier
    dsimp only [s]
    omega

theorem mirrorHier_mono_budget {m : ℕ} {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    MirrorHier.{u} m n₁ ≤ MirrorHier.{u} m n₂ := by
  let s₁ := insert 0 (MirrorCandidates.{u} m n₁)
  let s₂ := insert 0 (MirrorCandidates.{u} m n₂)
  have hsub : s₁ ⊆ s₂ := by
    intro k hk
    rcases hk with rfl | hkC
    · exact Set.mem_insert 0 _
    · rcases hkC with ⟨φ, hlen, hname⟩
      exact Set.mem_insert_of_mem 0 ⟨φ, hlen.trans h, hname⟩
  have hsup : sSup s₁ ≤ sSup s₂ := by
    apply csSup_le (mirrorSet_nonempty m n₁)
    intro a ha
    exact le_csSup (mirrorSet_bddAbove m n₂) (hsub ha)
  unfold MirrorHier
  dsimp only [s₁, s₂] at hsup
  omega

theorem mirrorCandidates_zero_eq_rayoVCandidates (n : ℕ) :
    MirrorCandidates.{u} 0 n = RayoVCandidates.{u} n := by
  ext k
  constructor
  · rintro ⟨φ, hlen, hname⟩
    have hno : φ.noTr = true := (validAtLevel_zero_iff.mp hname.1).2
    refine ⟨φ.ofJumpNoTr, ?_, (mirrorName_zero_iff_className hno).mp hname⟩
    have hl := ofJumpNoTr_len φ hno
    omega
  · rintro ⟨φ, hlen, hname⟩
    refine ⟨Formula.toJump φ, ?_, ?_⟩
    · rw [toJump_len]
      exact hlen
    · rw [mirrorName_zero_iff_className (toJump_noTr φ)]
      simpa only [ofJumpNoTr_toJump] using hname

theorem mirrorHier_zero_eq_rayoV (n : ℕ) :
    MirrorHier.{u} 0 n = RayoV.{u} n := by
  unfold MirrorHier RayoV
  rw [mirrorCandidates_zero_eq_rayoVCandidates n]

/-- The Hall of Mirrors number: level one at character budget `10^100`. -/
noncomputable def mirrorHallNumber : ℕ :=
  MirrorHier.{0} 1 (10 ^ 100)

theorem googol_lt_rayoV : 10 ^ 100 < RayoV.{0} (10 ^ 100) := by
  have hself : ∃ C : ℕ, C ≤ 10 ^ 6 ∧
      ∀ n : ℕ, C ≤ n → n < RayoV.{0} n := lt_rayoV_self
  rcases hself with ⟨C, hC, hlt⟩
  have hpow : 10 ^ 6 ≤ 10 ^ 100 :=
    Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 6 ≤ 100)
  exact hlt (10 ^ 100) (hC.trans hpow)

/-- Semantic finite addition table truncated at `n`. -/
noncomputable def addTableSet (n : ℕ) : ZFSet.{u} :=
  (ZFSet.prod
      (ZFSet.prod (vnNat.{u} (n + 1)) (vnNat.{u} (n + 1)))
      (vnNat.{u} (n + 1))).sep (fun e =>
    ∃ p q r : ℕ, p ≤ n ∧ q ≤ n ∧ r ≤ n ∧ p + q = r ∧
      e = ZFSet.pair (ZFSet.pair (vnNat.{u} p) (vnNat.{u} q)) (vnNat.{u} r))

theorem mem_addTableSet_iff {n : ℕ} {e : ZFSet.{u}} :
    e ∈ addTableSet.{u} n ↔
      ∃ p q r : ℕ, p ≤ n ∧ q ≤ n ∧ r ≤ n ∧ p + q = r ∧
        e = ZFSet.pair (ZFSet.pair (vnNat.{u} p) (vnNat.{u} q)) (vnNat.{u} r) := by
  unfold addTableSet
  rw [ZFSet.mem_sep]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h with ⟨p, q, r, hp, hq, hr, hsum, rfl⟩
    rw [ZFSet.mem_prod]
    refine ⟨ZFSet.pair (vnNat.{u} p) (vnNat.{u} q), ?_, vnNat.{u} r, ?_, rfl⟩
    · rw [ZFSet.pair_mem_prod]
      exact ⟨mem_vnNat_iff.mpr ⟨p, by omega, rfl⟩,
        mem_vnNat_iff.mpr ⟨q, by omega, rfl⟩⟩
    · exact mem_vnNat_iff.mpr ⟨r, by omega, rfl⟩

/-- All subformula syntax trees together with their character lengths. -/
noncomputable def astTableList : JumpFormula → List (ZFSet.{u} × ℕ)
  | .e u v => [(astZF (.e u v), (JumpFormula.e u v).len)]
  | .m u v => [(astZF (.m u v), (JumpFormula.m u v).len)]
  | .tr u v => [(astZF (.tr u v), (JumpFormula.tr u v).len)]
  | .n φ => (astZF (.n φ), (JumpFormula.n φ).len) :: astTableList φ
  | .q φ => (astZF (.q φ), (JumpFormula.q φ).len) :: astTableList φ
  | .c φ ψ => (astZF (.c φ ψ), (JumpFormula.c φ ψ).len) ::
      (astTableList φ ++ astTableList ψ)

/-- Finite table of all subformula syntax trees and their assumed lengths. -/
noncomputable def astTableSet (φ : JumpFormula) : ZFSet.{u} :=
  (astTableList φ).foldr
    (fun p s => insert (ZFSet.pair p.1 (vnNat.{u} p.2)) s) (∅ : ZFSet.{u})

private theorem mem_foldr_astTable {l : List (ZFSet.{u} × ℕ)} {e : ZFSet.{u}} :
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

theorem mem_astTableSet_iff {φ : JumpFormula} {e : ZFSet.{u}} :
    e ∈ astTableSet φ ↔
      ∃ p ∈ astTableList φ, e = ZFSet.pair p.1 (vnNat.{u} p.2) :=
  mem_foldr_astTable


end SeventhDay
