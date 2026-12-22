/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.MirrorBase

/-!
# Twelve-character two-sorted MK syntax

This file defines the two-sorted de Bruijn syntax used by the second-order
MK mirror layer, its canonical prefix encoding, tree-recursive size, scope and
truth-atom predicates, and lossless embeddings of the M1 syntaxes.
-/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false

/-- Formulas of the twelve-character two-sorted MK language. -/
inductive MKFormula : Type
  | e (u v : Var)
  | m (u v : Var)
  | mc (u : Var) (c : Index)
  | n (φ : MKFormula)
  | c (φ ψ : MKFormula)
  | q (φ : MKFormula)
  | qc (φ : MKFormula)
  | tr (u v : Var)
  deriving DecidableEq, Repr

namespace MKFormula

/-- Canonical prefix encoding over the twelve-character MK alphabet. -/
def encode : MKFormula → List Char
  | .e u v => 'e' :: encodeVar u ++ encodeVar v
  | .m u v => 'm' :: encodeVar u ++ encodeVar v
  | .mc u idx => 'C' :: encodeVar u ++ encodeIdx idx
  | .n φ => 'n' :: encode φ
  | .c φ ψ => 'c' :: encode φ ++ encode ψ
  | .q φ => 'q' :: encode φ
  | .qc φ => 'Q' :: encode φ
  | .tr u v => 'T' :: encodeVar u ++ encodeVar v

/-- Symbol cost of an MK formula. -/
def len (φ : MKFormula) : ℕ := (encode φ).length

/-- Scope validity at set-variable depth `ds` and class-variable depth `dc`. -/
def WellScoped (ds dc : ℕ) : MKFormula → Bool
  | .e u v => WellScopedVar ds u && WellScopedVar ds v
  | .m u v => WellScopedVar ds u && WellScopedVar ds v
  | .mc u idx => WellScopedVar ds u && decide (idx.toNat < dc)
  | .n φ => WellScoped ds dc φ
  | .c φ ψ => WellScoped ds dc φ && WellScoped ds dc ψ
  | .q φ => WellScoped (ds + 1) dc φ
  | .qc φ => WellScoped ds (dc + 1) φ
  | .tr u v => WellScopedVar ds u && WellScopedVar ds v

/-- Whether the truth-jump atom is absent. -/
def noTr : MKFormula → Bool
  | .e _ _ => true
  | .m _ _ => true
  | .mc _ _ => true
  | .n φ => φ.noTr
  | .c φ ψ => φ.noTr && ψ.noTr
  | .q φ => φ.noTr
  | .qc φ => φ.noTr
  | .tr _ _ => false

end MKFormula

/-- Tree-recursive character length of an MK formula. -/
def mkLenTree : MKFormula → ℕ
  | .e u v => 1 + (encodeVar u).length + (encodeVar v).length
  | .m u v => 1 + (encodeVar u).length + (encodeVar v).length
  | .mc u idx => 1 + (encodeVar u).length + (idx.toNat + 1)
  | .n φ => 1 + mkLenTree φ
  | .c φ ψ => 1 + mkLenTree φ + mkLenTree ψ
  | .q φ => 1 + mkLenTree φ
  | .qc φ => 1 + mkLenTree φ
  | .tr u v => 1 + (encodeVar u).length + (encodeVar v).length

theorem mkLenTree_eq_len (φ : MKFormula) : mkLenTree φ = φ.len := by
  induction φ with
  | e u v =>
      simp only [mkLenTree, MKFormula.len, MKFormula.encode, List.length_cons,
        List.length_append]
      omega
  | m u v =>
      simp only [mkLenTree, MKFormula.len, MKFormula.encode, List.length_cons,
        List.length_append]
      omega
  | mc u idx =>
      simp only [mkLenTree, MKFormula.len, MKFormula.encode, List.length_cons,
        List.length_append, encodeIdx_length]
      omega
  | n φ ih =>
      simp only [mkLenTree, MKFormula.len, MKFormula.encode, List.length_cons]
      rw [show mkLenTree φ = φ.len from ih]
      simp only [MKFormula.len]
      omega
  | c φ ψ ihφ ihψ =>
      simp only [mkLenTree, MKFormula.len, MKFormula.encode, List.length_cons,
        List.length_append]
      rw [show mkLenTree φ = φ.len from ihφ, show mkLenTree ψ = ψ.len from ihψ]
      simp only [MKFormula.len]
      omega
  | q φ ih =>
      simp only [mkLenTree, MKFormula.len, MKFormula.encode, List.length_cons]
      rw [show mkLenTree φ = φ.len from ih]
      simp only [MKFormula.len]
      omega
  | qc φ ih =>
      simp only [mkLenTree, MKFormula.len, MKFormula.encode, List.length_cons]
      rw [show mkLenTree φ = φ.len from ih]
      simp only [MKFormula.len]
      omega
  | tr u v =>
      simp only [mkLenTree, MKFormula.len, MKFormula.encode, List.length_cons,
        List.length_append]
      omega

private theorem mkEncode_append_injective :
    ∀ (φ ψ : MKFormula) (s t : List Char),
      MKFormula.encode φ ++ s = MKFormula.encode ψ ++ t → φ = ψ ∧ s = t := by
  intro φ
  induction φ with
  | e u v =>
      intro ψ s t h
      cases ψ with
      | e u' v' =>
          simp only [MKFormula.encode, List.cons_append, List.cons.injEq,
            true_and] at h
          have h' : encodeVar u ++ (encodeVar v ++ s) =
              encodeVar u' ++ (encodeVar v' ++ t) := by
            simpa only [List.append_assoc] using h
          obtain ⟨rfl, hrest⟩ := encodeVar_append_injective u u'
            (encodeVar v ++ s) (encodeVar v' ++ t) h'
          obtain ⟨rfl, hst⟩ := encodeVar_append_injective v v' s t hrest
          exact ⟨rfl, hst⟩
      | _ => simp [MKFormula.encode] at h
  | m u v =>
      intro ψ s t h
      cases ψ with
      | m u' v' =>
          simp only [MKFormula.encode, List.cons_append, List.cons.injEq,
            true_and] at h
          have h' : encodeVar u ++ (encodeVar v ++ s) =
              encodeVar u' ++ (encodeVar v' ++ t) := by
            simpa only [List.append_assoc] using h
          obtain ⟨rfl, hrest⟩ := encodeVar_append_injective u u'
            (encodeVar v ++ s) (encodeVar v' ++ t) h'
          obtain ⟨rfl, hst⟩ := encodeVar_append_injective v v' s t hrest
          exact ⟨rfl, hst⟩
      | _ => simp [MKFormula.encode] at h
  | mc u idx =>
      intro ψ s t h
      cases ψ with
      | mc u' idx' =>
          simp only [MKFormula.encode, List.cons_append, List.cons.injEq,
            true_and] at h
          have h' : encodeVar u ++ (encodeIdx idx ++ s) =
              encodeVar u' ++ (encodeIdx idx' ++ t) := by
            simpa only [List.append_assoc] using h
          obtain ⟨rfl, hrest⟩ := encodeVar_append_injective u u'
            (encodeIdx idx ++ s) (encodeIdx idx' ++ t) h'
          obtain ⟨rfl, hst⟩ := encodeIdx_append_injective idx idx' s t hrest
          exact ⟨rfl, hst⟩
      | _ => simp [MKFormula.encode] at h
  | n φ ih =>
      intro ψ s t h
      cases ψ with
      | n φ' =>
          simp only [MKFormula.encode, List.cons_append, List.cons.injEq,
            true_and] at h
          obtain ⟨rfl, hst⟩ := ih φ' s t h
          exact ⟨rfl, hst⟩
      | _ => simp [MKFormula.encode] at h
  | c φ ψ ihφ ihψ =>
      intro χ s t h
      cases χ with
      | c φ' ψ' =>
          simp only [MKFormula.encode, List.cons_append, List.cons.injEq,
            true_and] at h
          have ha : MKFormula.encode φ ++ (MKFormula.encode ψ ++ s) =
              MKFormula.encode φ' ++ (MKFormula.encode ψ' ++ t) := by
            simpa only [List.append_assoc] using h
          obtain ⟨rfl, hrest⟩ := ihφ φ' (MKFormula.encode ψ ++ s)
            (MKFormula.encode ψ' ++ t) ha
          obtain ⟨rfl, hst⟩ := ihψ ψ' s t hrest
          exact ⟨rfl, hst⟩
      | _ => simp [MKFormula.encode] at h
  | q φ ih =>
      intro ψ s t h
      cases ψ with
      | q φ' =>
          simp only [MKFormula.encode, List.cons_append, List.cons.injEq,
            true_and] at h
          obtain ⟨rfl, hst⟩ := ih φ' s t h
          exact ⟨rfl, hst⟩
      | _ => simp [MKFormula.encode] at h
  | qc φ ih =>
      intro ψ s t h
      cases ψ with
      | qc φ' =>
          simp only [MKFormula.encode, List.cons_append, List.cons.injEq,
            true_and] at h
          obtain ⟨rfl, hst⟩ := ih φ' s t h
          exact ⟨rfl, hst⟩
      | _ => simp [MKFormula.encode] at h
  | tr u v =>
      intro ψ s t h
      cases ψ with
      | tr u' v' =>
          simp only [MKFormula.encode, List.cons_append, List.cons.injEq,
            true_and] at h
          have h' : encodeVar u ++ (encodeVar v ++ s) =
              encodeVar u' ++ (encodeVar v' ++ t) := by
            simpa only [List.append_assoc] using h
          obtain ⟨rfl, hrest⟩ := encodeVar_append_injective u u'
            (encodeVar v ++ s) (encodeVar v' ++ t) h'
          obtain ⟨rfl, hst⟩ := encodeVar_append_injective v v' s t hrest
          exact ⟨rfl, hst⟩
      | _ => simp [MKFormula.encode] at h

theorem mkEncode_injective : Function.Injective MKFormula.encode := by
  intro φ ψ h
  exact (mkEncode_append_injective φ ψ [] [] (by simpa using h)).1

private theorem encodeVar_length_pos (v : Var) : 0 < (encodeVar v).length := by
  cases v <;> simp [encodeVar]

theorem MKFormula.three_le_len (φ : MKFormula) : 3 ≤ φ.len := by
  induction φ with
  | e u v =>
      have hu := encodeVar_length_pos u
      have hv := encodeVar_length_pos v
      simp only [MKFormula.len, MKFormula.encode, List.length_cons,
        List.length_append] at *
      omega
  | m u v =>
      have hu := encodeVar_length_pos u
      have hv := encodeVar_length_pos v
      simp only [MKFormula.len, MKFormula.encode, List.length_cons,
        List.length_append] at *
      omega
  | mc u idx =>
      have hu := encodeVar_length_pos u
      simp only [MKFormula.len, MKFormula.encode, List.length_cons,
        List.length_append, encodeIdx_length] at *
      omega
  | n φ ih =>
      simp only [MKFormula.len, MKFormula.encode, List.length_cons] at *
      omega
  | c φ ψ ihφ ihψ =>
      simp only [MKFormula.len, MKFormula.encode, List.length_cons,
        List.length_append] at *
      omega
  | q φ ih =>
      simp only [MKFormula.len, MKFormula.encode, List.length_cons] at *
      omega
  | qc φ ih =>
      simp only [MKFormula.len, MKFormula.encode, List.length_cons] at *
      omega
  | tr u v =>
      have hu := encodeVar_length_pos u
      have hv := encodeVar_length_pos v
      simp only [MKFormula.len, MKFormula.encode, List.length_cons,
        List.length_append] at *
      omega

/-- MK formulas of cost at most `n`. -/
def mkFormulasLe (n : ℕ) : Set MKFormula := {φ | φ.len ≤ n}

private def mkAlphabet : Finset Char :=
  {'x', 'b', 's', 'z', 'e', 'm', 'C', 'n', 'c', 'q', 'Q', 'T'}

private theorem alphabet_subset_mkAlphabet : alphabet ⊆ mkAlphabet := by
  decide

private theorem encode_mem_mkAlphabet (φ : MKFormula) {c : Char}
    (hc : c ∈ MKFormula.encode φ) : c ∈ mkAlphabet := by
  induction φ with
  | e u v =>
      simp only [MKFormula.encode, List.cons_append, List.mem_cons,
        List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · simp [mkAlphabet]
      · exact alphabet_subset_mkAlphabet (encodeVar_mem_alphabet u hc)
      · exact alphabet_subset_mkAlphabet (encodeVar_mem_alphabet v hc)
  | m u v =>
      simp only [MKFormula.encode, List.cons_append, List.mem_cons,
        List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · simp [mkAlphabet]
      · exact alphabet_subset_mkAlphabet (encodeVar_mem_alphabet u hc)
      · exact alphabet_subset_mkAlphabet (encodeVar_mem_alphabet v hc)
  | mc u idx =>
      simp only [MKFormula.encode, List.cons_append, List.mem_cons,
        List.mem_append] at hc
      rcases hc with rfl | hc
      · simp [mkAlphabet]
      · rcases hc with hc | hc
        · exact alphabet_subset_mkAlphabet (encodeVar_mem_alphabet u hc)
        · induction idx with
          | z =>
              simp only [encodeIdx, List.mem_cons, List.not_mem_nil,
                or_false] at hc
              subst hc
              simp [mkAlphabet]
          | s i ih =>
              simp only [encodeIdx, List.mem_cons] at hc
              rcases hc with rfl | hc
              · simp [mkAlphabet]
              · exact ih hc
  | n φ ih =>
      simp only [MKFormula.encode, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [mkAlphabet]
      · exact ih hc
  | c φ ψ ihφ ihψ =>
      simp only [MKFormula.encode, List.cons_append, List.mem_cons,
        List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · simp [mkAlphabet]
      · exact ihφ hc
      · exact ihψ hc
  | q φ ih =>
      simp only [MKFormula.encode, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [mkAlphabet]
      · exact ih hc
  | qc φ ih =>
      simp only [MKFormula.encode, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [mkAlphabet]
      · exact ih hc
  | tr u v =>
      simp only [MKFormula.encode, List.cons_append, List.mem_cons,
        List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · simp [mkAlphabet]
      · exact alphabet_subset_mkAlphabet (encodeVar_mem_alphabet u hc)
      · exact alphabet_subset_mkAlphabet (encodeVar_mem_alphabet v hc)

private def liftMKEncoded (φ : MKFormula) : List {c : Char // c ∈ mkAlphabet} :=
  (MKFormula.encode φ).pmap (fun c hc => ⟨c, hc⟩)
    (fun _ hc => encode_mem_mkAlphabet φ hc)

private lemma map_val_liftMKEncoded (φ : MKFormula) :
    (liftMKEncoded φ).map Subtype.val = MKFormula.encode φ := by
  dsimp [liftMKEncoded]
  rw [List.map_pmap, List.pmap_eq_self]
  intro a h
  rfl

private lemma length_liftMKEncoded (φ : MKFormula) :
    (liftMKEncoded φ).length = φ.len := by
  simp [liftMKEncoded, MKFormula.len]

private lemma liftMKEncoded_injective : Function.Injective liftMKEncoded := by
  intro φ ψ h
  apply mkEncode_injective
  calc
    MKFormula.encode φ = (liftMKEncoded φ).map Subtype.val :=
      (map_val_liftMKEncoded φ).symm
    _ = (liftMKEncoded ψ).map Subtype.val := by rw [h]
    _ = MKFormula.encode ψ := map_val_liftMKEncoded ψ

theorem finite_mkFormulasLe (n : ℕ) : (mkFormulasLe n).Finite := by
  let α := {c : Char // c ∈ mkAlphabet}
  let F : Finset (List α) := (List.finite_length_le α n).toFinset
  have hmaps : ∀ φ ∈ mkFormulasLe n, liftMKEncoded φ ∈ (F : Set (List α)) := by
    intro φ hφ
    change φ.len ≤ n at hφ
    have hlen : (liftMKEncoded φ).length ≤ n := by
      simpa [length_liftMKEncoded] using hφ
    change liftMKEncoded φ ∈ F
    rw [Set.Finite.mem_toFinset]
    exact hlen
  have hfin : (F : Set (List α)).Finite := Finset.finite_toSet F
  have hpre : (liftMKEncoded ⁻¹' (F : Set (List α))).Finite :=
    hfin.preimage (fun _ _ _ _ h => liftMKEncoded_injective h)
  exact hpre.subset hmaps

/-- Lossless embedding of the nine-character language into MK syntax. -/
def Formula.toMK : Formula → MKFormula
  | .e u v => .e u v
  | .m u v => .m u v
  | .n φ => .n φ.toMK
  | .c φ ψ => .c φ.toMK ψ.toMK
  | .q φ => .q φ.toMK

/-- Lossless embedding of the ten-character jump language into MK syntax. -/
def JumpFormula.toMK : JumpFormula → MKFormula
  | .e u v => .e u v
  | .m u v => .m u v
  | .n φ => .n φ.toMK
  | .c φ ψ => .c φ.toMK ψ.toMK
  | .q φ => .q φ.toMK
  | .tr u v => .tr u v

theorem toMK_len (φ : Formula) : (Formula.toMK φ).len = φ.len := by
  induction φ with
  | e u v => rfl
  | m u v => rfl
  | n φ ih =>
      simp only [Formula.toMK, MKFormula.len, Formula.len, MKFormula.encode,
        encode, List.length_cons]
      have hih : φ.toMK.encode.length = (encode φ).length := ih
      rw [hih]
  | c φ ψ ihφ ihψ =>
      simp only [Formula.toMK, MKFormula.len, Formula.len, MKFormula.encode,
        encode, List.length_cons, List.length_append]
      have hihφ : φ.toMK.encode.length = (encode φ).length := ihφ
      have hihψ : ψ.toMK.encode.length = (encode ψ).length := ihψ
      rw [hihφ, hihψ]
  | q φ ih =>
      simp only [Formula.toMK, MKFormula.len, Formula.len, MKFormula.encode,
        encode, List.length_cons]
      have hih : φ.toMK.encode.length = (encode φ).length := ih
      rw [hih]

theorem toMK_wellScoped {ds dc : ℕ} {φ : Formula}
    (h : WellScoped ds φ = true) :
    MKFormula.WellScoped ds dc (Formula.toMK φ) = true := by
  induction φ generalizing ds with
  | e u v =>
      simpa only [Formula.toMK, MKFormula.WellScoped, WellScoped,
        Bool.and_eq_true] using h
  | m u v =>
      simpa only [Formula.toMK, MKFormula.WellScoped, WellScoped,
        Bool.and_eq_true] using h
  | n φ ih => simpa only [Formula.toMK, MKFormula.WellScoped] using ih h
  | c φ ψ ihφ ihψ =>
      simp only [WellScoped, Bool.and_eq_true] at h
      simp only [Formula.toMK, MKFormula.WellScoped, Bool.and_eq_true]
      exact ⟨ihφ h.1, ihψ h.2⟩
  | q φ ih => simpa only [Formula.toMK, MKFormula.WellScoped] using ih h

theorem toMK_noTr (φ : Formula) : (Formula.toMK φ).noTr = true := by
  induction φ with
  | e u v => rfl
  | m u v => rfl
  | n φ ih => simpa only [Formula.toMK, MKFormula.noTr] using ih
  | c φ ψ ihφ ihψ =>
      simpa only [Formula.toMK, MKFormula.noTr, Bool.and_eq_true] using
        And.intro ihφ ihψ
  | q φ ih => simpa only [Formula.toMK, MKFormula.noTr] using ih

theorem toMK_encode (φ : Formula) :
    MKFormula.encode (Formula.toMK φ) = encode φ := by
  induction φ with
  | e u v => rfl
  | m u v => rfl
  | n φ ih => simp only [Formula.toMK, MKFormula.encode, encode, ih]
  | c φ ψ ihφ ihψ =>
      simp only [Formula.toMK, MKFormula.encode, encode, ihφ, ihψ]
  | q φ ih => simp only [Formula.toMK, MKFormula.encode, encode, ih]

theorem jumpToMK_len (φ : JumpFormula) : (JumpFormula.toMK φ).len = φ.len := by
  induction φ with
  | e u v => rfl
  | m u v => rfl
  | n φ ih =>
      simp only [JumpFormula.toMK, MKFormula.len, JumpFormula.len,
        MKFormula.encode, JumpFormula.encode, List.length_cons]
      have hih : φ.toMK.encode.length = φ.encode.length := ih
      rw [hih]
  | c φ ψ ihφ ihψ =>
      simp only [JumpFormula.toMK, MKFormula.len, JumpFormula.len,
        MKFormula.encode, JumpFormula.encode, List.length_cons,
        List.length_append]
      have hihφ : φ.toMK.encode.length = φ.encode.length := ihφ
      have hihψ : ψ.toMK.encode.length = ψ.encode.length := ihψ
      rw [hihφ, hihψ]
  | q φ ih =>
      simp only [JumpFormula.toMK, MKFormula.len, JumpFormula.len,
        MKFormula.encode, JumpFormula.encode, List.length_cons]
      have hih : φ.toMK.encode.length = φ.encode.length := ih
      rw [hih]
  | tr u v =>
      simp only [JumpFormula.toMK, MKFormula.len, JumpFormula.len,
        MKFormula.encode, JumpFormula.encode, List.length_cons, List.length_append]

theorem jumpToMK_wellScoped {ds dc : ℕ} {φ : JumpFormula}
    (h : JumpFormula.WellScoped ds φ = true) :
    MKFormula.WellScoped ds dc (JumpFormula.toMK φ) = true := by
  induction φ generalizing ds with
  | e u v =>
      simpa only [JumpFormula.toMK, MKFormula.WellScoped,
        JumpFormula.WellScoped, Bool.and_eq_true] using h
  | m u v =>
      simpa only [JumpFormula.toMK, MKFormula.WellScoped,
        JumpFormula.WellScoped, Bool.and_eq_true] using h
  | tr u v =>
      simpa only [JumpFormula.toMK, MKFormula.WellScoped,
        JumpFormula.WellScoped, Bool.and_eq_true] using h
  | n φ ih => simpa only [JumpFormula.toMK, MKFormula.WellScoped] using ih h
  | c φ ψ ihφ ihψ =>
      simp only [JumpFormula.WellScoped, Bool.and_eq_true] at h
      simp only [JumpFormula.toMK, MKFormula.WellScoped, Bool.and_eq_true]
      exact ⟨ihφ h.1, ihψ h.2⟩
  | q φ ih =>
      simpa only [JumpFormula.toMK, MKFormula.WellScoped] using ih h

theorem jumpToMK_noTr {φ : JumpFormula} (h : φ.noTr = true) :
    (JumpFormula.toMK φ).noTr = true := by
  induction φ with
  | e u v => rfl
  | m u v => rfl
  | n φ ih => simpa only [JumpFormula.toMK, MKFormula.noTr] using ih h
  | c φ ψ ihφ ihψ =>
      simp only [JumpFormula.noTr, Bool.and_eq_true] at h
      simp only [JumpFormula.toMK, MKFormula.noTr, Bool.and_eq_true]
      exact ⟨ihφ h.1, ihψ h.2⟩
  | q φ ih => simpa only [JumpFormula.toMK, MKFormula.noTr] using ih h
  | tr u v => simp [JumpFormula.noTr] at h

/-! ## Basic MK combinators -/

/-- MK negation. -/
def notMK (φ : MKFormula) : MKFormula := .n φ

/-- MK conjunction. -/
def andMK (φ ψ : MKFormula) : MKFormula := .c φ ψ

/-- MK disjunction. -/
def orMK (φ ψ : MKFormula) : MKFormula := .n (.c (.n φ) (.n ψ))

/-- MK implication. -/
def impMK (φ ψ : MKFormula) : MKFormula := .n (.c φ (.n ψ))

/-- MK biconditional. -/
def iffMK (φ ψ : MKFormula) : MKFormula := .c (impMK φ ψ) (impMK ψ φ)

/-- Raw universal set quantification (the body uses `.b .z` for the new binder). -/
def allMK (φ : MKFormula) : MKFormula := .n (.q (.n φ))

/-- Raw universal class quantification (the body uses `.z` for the new binder). -/
def allClassMK (φ : MKFormula) : MKFormula := .n (.qc (.n φ))

/-- Shift set-variable indices at or above `k` by one. -/
def liftSetVarAt (k : ℕ) : Var → Var
  | .x => .x
  | .b i => if i.toNat < k then .b i else .b (.s i)

/-- Shift class-variable indices at or above `k` by one. -/
def liftClassAt (k : ℕ) (i : Index) : Index :=
  if i.toNat < k then i else .s i

/-- Capture-avoiding lifting of MK formulas past one set quantifier. -/
def liftSetMKAt (k : ℕ) : MKFormula → MKFormula
  | .e u v => .e (liftSetVarAt k u) (liftSetVarAt k v)
  | .m u v => .m (liftSetVarAt k u) (liftSetVarAt k v)
  | .mc u idx => .mc (liftSetVarAt k u) idx
  | .n φ => .n (liftSetMKAt k φ)
  | .c φ ψ => .c (liftSetMKAt k φ) (liftSetMKAt k ψ)
  | .q φ => .q (liftSetMKAt (k + 1) φ)
  | .qc φ => .qc (liftSetMKAt k φ)
  | .tr u v => .tr (liftSetVarAt k u) (liftSetVarAt k v)

/-- Shift all bound set-variable indices by one. -/
def liftSetMK (φ : MKFormula) : MKFormula := liftSetMKAt 0 φ

/-- Capture-avoiding lifting of MK formulas past one class quantifier. -/
def liftClassMKAt (k : ℕ) : MKFormula → MKFormula
  | .e u v => .e u v
  | .m u v => .m u v
  | .mc u idx => .mc u (liftClassAt k idx)
  | .n φ => .n (liftClassMKAt k φ)
  | .c φ ψ => .c (liftClassMKAt k φ) (liftClassMKAt k ψ)
  | .q φ => .q (liftClassMKAt k φ)
  | .qc φ => .qc (liftClassMKAt (k + 1) φ)
  | .tr u v => .tr u v

/-- Shift all bound class-variable indices by one. -/
def liftClassMK (φ : MKFormula) : MKFormula := liftClassMKAt 0 φ

theorem liftSetVarAt_wellScoped {ds k : ℕ} {v : Var}
    (h : WellScopedVar ds v = true) (_hk : k ≤ ds) :
    WellScopedVar (ds + 1) (liftSetVarAt k v) = true := by
  cases v with
  | x => rfl
  | b i =>
      have hi : i.toNat < ds := by simpa [WellScopedVar] using h
      simp only [liftSetVarAt]
      split_ifs with hlt
      · simp only [WellScopedVar, decide_eq_true_eq]
        omega
      · simp only [WellScopedVar, Index.toNat_s]
        exact decide_eq_true (Nat.succ_lt_succ hi)

theorem liftClassAt_wellScoped {dc k : ℕ} {i : Index}
    (h : i.toNat < dc) (_hk : k ≤ dc) :
    (liftClassAt k i).toNat < dc + 1 := by
  unfold liftClassAt
  split_ifs with hlt
  · omega
  · simp only [Index.toNat_s]
    omega

theorem liftSetMKAt_wellScoped {ds dc k : ℕ} {φ : MKFormula}
    (h : MKFormula.WellScoped ds dc φ = true) (hk : k ≤ ds) :
    MKFormula.WellScoped (ds + 1) dc (liftSetMKAt k φ) = true := by
  induction φ generalizing ds dc k with
  | e u v =>
      simp only [MKFormula.WellScoped, Bool.and_eq_true] at h
      simp only [liftSetMKAt, MKFormula.WellScoped, Bool.and_eq_true]
      exact ⟨liftSetVarAt_wellScoped h.1 hk, liftSetVarAt_wellScoped h.2 hk⟩
  | m u v =>
      simp only [MKFormula.WellScoped, Bool.and_eq_true] at h
      simp only [liftSetMKAt, MKFormula.WellScoped, Bool.and_eq_true]
      exact ⟨liftSetVarAt_wellScoped h.1 hk, liftSetVarAt_wellScoped h.2 hk⟩
  | mc u idx =>
      simp only [MKFormula.WellScoped, Bool.and_eq_true] at h
      simp only [liftSetMKAt, MKFormula.WellScoped, Bool.and_eq_true]
      exact ⟨liftSetVarAt_wellScoped h.1 hk, h.2⟩
  | n φ ih =>
      simp only [MKFormula.WellScoped] at h ⊢
      exact ih h hk
  | c φ ψ ihφ ihψ =>
      simp only [MKFormula.WellScoped, Bool.and_eq_true] at h
      simp only [liftSetMKAt, MKFormula.WellScoped, Bool.and_eq_true]
      exact ⟨ihφ h.1 hk, ihψ h.2 hk⟩
  | q φ ih =>
      simp only [MKFormula.WellScoped] at h
      simp only [liftSetMKAt, MKFormula.WellScoped]
      exact ih h (by omega)
  | qc φ ih =>
      simp only [MKFormula.WellScoped] at h
      simp only [liftSetMKAt, MKFormula.WellScoped]
      exact ih h hk
  | tr u v =>
      simp only [MKFormula.WellScoped, Bool.and_eq_true] at h
      simp only [liftSetMKAt, MKFormula.WellScoped, Bool.and_eq_true]
      exact ⟨liftSetVarAt_wellScoped h.1 hk, liftSetVarAt_wellScoped h.2 hk⟩

theorem liftClassMKAt_wellScoped {ds dc k : ℕ} {φ : MKFormula}
    (h : MKFormula.WellScoped ds dc φ = true) (hk : k ≤ dc) :
    MKFormula.WellScoped ds (dc + 1) (liftClassMKAt k φ) = true := by
  induction φ generalizing ds dc k with
  | e u v => exact h
  | m u v => exact h
  | mc u idx =>
      simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [liftClassMKAt, MKFormula.WellScoped, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨h.1, liftClassAt_wellScoped h.2 hk⟩
  | n φ ih =>
      simp only [MKFormula.WellScoped] at h ⊢
      exact ih h hk
  | c φ ψ ihφ ihψ =>
      simp only [MKFormula.WellScoped, Bool.and_eq_true] at h
      simp only [liftClassMKAt, MKFormula.WellScoped, Bool.and_eq_true]
      exact ⟨ihφ h.1 hk, ihψ h.2 hk⟩
  | q φ ih =>
      simp only [MKFormula.WellScoped] at h
      simp only [liftClassMKAt, MKFormula.WellScoped]
      exact ih h hk
  | qc φ ih =>
      simp only [MKFormula.WellScoped] at h
      simp only [liftClassMKAt, MKFormula.WellScoped]
      exact ih h (by omega)
  | tr u v => exact h

theorem liftSetMK_wellScoped {ds dc : ℕ} {φ : MKFormula}
    (h : MKFormula.WellScoped ds dc φ = true) :
    MKFormula.WellScoped (ds + 1) dc (liftSetMK φ) = true :=
  liftSetMKAt_wellScoped h (by omega)

theorem liftClassMK_wellScoped {ds dc : ℕ} {φ : MKFormula}
    (h : MKFormula.WellScoped ds dc φ = true) :
    MKFormula.WellScoped ds (dc + 1) (liftClassMK φ) = true :=
  liftClassMKAt_wellScoped h (by omega)

theorem notMK_wellScoped {ds dc : ℕ} {φ : MKFormula}
    (h : MKFormula.WellScoped ds dc φ = true) :
    MKFormula.WellScoped ds dc (notMK φ) = true := h

theorem andMK_wellScoped {ds dc : ℕ} {φ ψ : MKFormula}
    (hφ : MKFormula.WellScoped ds dc φ = true)
    (hψ : MKFormula.WellScoped ds dc ψ = true) :
    MKFormula.WellScoped ds dc (andMK φ ψ) = true := by
  simpa only [andMK, MKFormula.WellScoped, Bool.and_eq_true] using And.intro hφ hψ

theorem orMK_wellScoped {ds dc : ℕ} {φ ψ : MKFormula}
    (hφ : MKFormula.WellScoped ds dc φ = true)
    (hψ : MKFormula.WellScoped ds dc ψ = true) :
    MKFormula.WellScoped ds dc (orMK φ ψ) = true := by
  simpa only [orMK, notMK, andMK, MKFormula.WellScoped, Bool.and_eq_true] using
    And.intro hφ hψ

theorem impMK_wellScoped {ds dc : ℕ} {φ ψ : MKFormula}
    (hφ : MKFormula.WellScoped ds dc φ = true)
    (hψ : MKFormula.WellScoped ds dc ψ = true) :
    MKFormula.WellScoped ds dc (impMK φ ψ) = true := by
  simpa only [impMK, notMK, andMK, MKFormula.WellScoped, Bool.and_eq_true] using
    And.intro hφ hψ

theorem iffMK_wellScoped {ds dc : ℕ} {φ ψ : MKFormula}
    (hφ : MKFormula.WellScoped ds dc φ = true)
    (hψ : MKFormula.WellScoped ds dc ψ = true) :
    MKFormula.WellScoped ds dc (iffMK φ ψ) = true :=
  andMK_wellScoped (impMK_wellScoped hφ hψ) (impMK_wellScoped hψ hφ)

theorem allMK_wellScoped {ds dc : ℕ} {φ : MKFormula}
    (h : MKFormula.WellScoped (ds + 1) dc φ = true) :
    MKFormula.WellScoped ds dc (allMK φ) = true := by
  simpa only [allMK, notMK, MKFormula.WellScoped] using h

theorem allClassMK_wellScoped {ds dc : ℕ} {φ : MKFormula}
    (h : MKFormula.WellScoped ds (dc + 1) φ = true) :
    MKFormula.WellScoped ds dc (allClassMK φ) = true := by
  simpa only [allClassMK, notMK, MKFormula.WellScoped] using h

/-- Jump-style binding step lifted to MK syntax. -/
def mkBindStep (φ : Formula) (R : MKFormula) : MKFormula :=
  .q (.c (Formula.toMK (substX (.b .z) φ)) R)

theorem mkBindStep_wellScoped {dc : ℕ} {φ : Formula} {R : MKFormula}
    (hφ : WellScoped 0 φ = true)
    (hR : MKFormula.WellScoped 1 dc R = true) :
    MKFormula.WellScoped 0 dc (mkBindStep φ R) = true := by
  unfold mkBindStep
  change MKFormula.WellScoped 1 dc
    (.c (Formula.toMK (substX (.b .z) φ)) R) = true
  apply andMK_wellScoped
  · exact toMK_wellScoped (substX_wellScoped (bound_zero_pair 0) hφ)
  · exact hR

end SeventhDay
