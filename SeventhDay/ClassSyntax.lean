/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Card

/-!
# Nine-character object-language syntax

This file defines the unindexed de Bruijn syntax used by Project SeventhDay,
its canonical nine-character prefix encoding, proof-guarded evaluation, and
the small syntactic combinators used by later modules.
-/

@[expose] public section

namespace SeventhDay

universe u

/-- Unary de Bruijn indices. -/
inductive Index : Type
  | z
  | s (i : Index)
  deriving DecidableEq, Repr

namespace Index

/-- Interpret an index as a natural number. -/
def toNat : Index → ℕ
  | .z => 0
  | .s i => toNat i + 1

/-- Build a unary index from a natural number. -/
def ofNat : ℕ → Index
  | 0 => .z
  | k + 1 => .s (ofNat k)

/-- Add `k` successors to an index. -/
def addNat (i : Index) (k : ℕ) : Index :=
  match k with
  | 0 => i
  | k + 1 => .s (addNat i k)

@[simp]
theorem toNat_z : toNat .z = 0 := rfl

@[simp]
theorem toNat_s (i : Index) : toNat (.s i) = toNat i + 1 := rfl

theorem toNat_ofNat (k : ℕ) : (ofNat k).toNat = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [ofNat, toNat_s, ih]

theorem ofNat_toNat (i : Index) : ofNat i.toNat = i := by
  induction i with
  | z => rfl
  | s i ih =>
      simp only [toNat_s, ofNat, ih]

theorem toNat_injective : Function.Injective (toNat : Index → ℕ) := by
  intro i j h
  rw [← ofNat_toNat i, ← ofNat_toNat j, h]

theorem toNat_addNat (i : Index) (k : ℕ) : (addNat i k).toNat = i.toNat + k := by
  induction k with
  | zero => simp [addNat]
  | succ k ih =>
      simp only [addNat, toNat_s, ih, Nat.add_assoc]

end Index

/-- Variables: the distinguished free variable `x`, or a bound variable `b i`. -/
inductive Var : Type
  | x
  | b (i : Index)
  deriving DecidableEq, Repr

/-- Formulas of the nine-character object language. -/
inductive Formula : Type
  | e (u v : Var)
  | m (u v : Var)
  | n (φ : Formula)
  | c (φ ψ : Formula)
  | q (φ : Formula)
  deriving DecidableEq, Repr

/-- Prefix code of an index. -/
def encodeIdx : Index → List Char
  | .z => ['z']
  | .s i => 's' :: encodeIdx i

/-- Prefix code of a variable. -/
def encodeVar : Var → List Char
  | .x => ['x']
  | .b i => 'b' :: encodeIdx i

/-- Canonical prefix encoding of a formula. -/
def encode : Formula → List Char
  | .e u v => 'e' :: encodeVar u ++ encodeVar v
  | .m u v => 'm' :: encodeVar u ++ encodeVar v
  | .n φ => 'n' :: encode φ
  | .c φ ψ => 'c' :: encode φ ++ encode ψ
  | .q φ => 'q' :: encode φ

/-- Symbol cost of a formula. -/
def Formula.len (φ : Formula) : ℕ := (encode φ).length

/-- Scope validity of a variable at binding depth `d`. -/
def WellScopedVar (d : ℕ) : Var → Bool
  | .x => true
  | .b i => decide (Index.toNat i < d)

/-- Scope validity of a formula at binding depth `d`. -/
def WellScoped (d : ℕ) : Formula → Bool
  | .e u v => WellScopedVar d u && WellScopedVar d v
  | .m u v => WellScopedVar d u && WellScopedVar d v
  | .n φ => WellScoped d φ
  | .c φ ψ => WellScoped d φ && WellScoped d ψ
  | .q φ => WellScoped (d + 1) φ

/-- The nine-character alphabet. -/
def alphabet : Finset Char := {'x', 'b', 's', 'z', 'e', 'm', 'n', 'c', 'q'}

theorem encodeIdx_mem_alphabet (i : Index) {c : Char} (hc : c ∈ encodeIdx i) :
    c ∈ alphabet := by
  induction i with
  | z =>
      simp only [encodeIdx, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp [alphabet]
  | s i ih =>
      simp only [encodeIdx, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [alphabet]
      · exact ih hc

theorem encodeVar_mem_alphabet (v : Var) {c : Char} (hc : c ∈ encodeVar v) :
    c ∈ alphabet := by
  cases v with
  | x =>
      simp only [encodeVar, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp [alphabet]
  | b i =>
      simp only [encodeVar, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [alphabet]
      · exact encodeIdx_mem_alphabet i hc

theorem alphabet_card : alphabet.card = 9 := by
  decide

theorem encode_mem_alphabet (φ : Formula) {c : Char} (hc : c ∈ encode φ) :
    c ∈ alphabet := by
  induction φ with
  | e u v =>
      simp only [encode, List.cons_append, List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · simp [alphabet]
      · exact encodeVar_mem_alphabet u hc
      · exact encodeVar_mem_alphabet v hc
  | m u v =>
      simp only [encode, List.cons_append, List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · simp [alphabet]
      · exact encodeVar_mem_alphabet u hc
      · exact encodeVar_mem_alphabet v hc
  | n φ ih =>
      simp only [encode, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [alphabet]
      · exact ih hc
  | c φ ψ ihφ ihψ =>
      simp only [encode, List.cons_append, List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · simp [alphabet]
      · exact ihφ hc
      · exact ihψ hc
  | q φ ih =>
      simp only [encode, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [alphabet]
      · exact ih hc

private theorem encodeIdx_append_inj :
    ∀ (i j : Index) (s t : List Char),
      encodeIdx i ++ s = encodeIdx j ++ t → i = j ∧ s = t := by
  intro i
  induction i with
  | z =>
      intro j s t h
      cases j with
      | z =>
          simp only [encodeIdx, List.singleton_append, List.cons.injEq, true_and] at h
          exact ⟨rfl, h⟩
      | s j => simp [encodeIdx] at h
  | s i ih =>
      intro j s t h
      cases j with
      | z => simp [encodeIdx] at h
      | s j =>
          simp only [encodeIdx, List.cons_append, List.cons.injEq, true_and] at h
          obtain ⟨rfl, rfl⟩ := ih j s t h
          exact ⟨rfl, rfl⟩

private theorem encodeVar_append_inj :
    ∀ (u v : Var) (s t : List Char),
      encodeVar u ++ s = encodeVar v ++ t → u = v ∧ s = t := by
  intro u v s t h
  cases u with
  | x =>
      cases v with
      | x =>
          simp only [encodeVar, List.singleton_append, List.cons.injEq, true_and] at h
          exact ⟨rfl, h⟩
      | b j => simp [encodeVar] at h
  | b i =>
      cases v with
      | x => simp [encodeVar] at h
      | b j =>
          simp only [encodeVar, List.cons_append, List.cons.injEq, true_and] at h
          obtain ⟨rfl, rfl⟩ := encodeIdx_append_inj i j s t h
          exact ⟨rfl, rfl⟩

private theorem encode_append_inj :
    ∀ (φ ψ : Formula) (s t : List Char),
      encode φ ++ s = encode ψ ++ t → φ = ψ ∧ s = t := by
  intro φ
  induction φ with
  | e u v =>
      intro ψ s t h
      cases ψ with
      | e u' v' =>
          simp only [encode, List.cons_append, List.cons.injEq, true_and] at h
          have h' : encodeVar u ++ (encodeVar v ++ s) =
              encodeVar u' ++ (encodeVar v' ++ t) := by
            simpa only [List.append_assoc] using h
          obtain ⟨rfl, h⟩ := encodeVar_append_inj u u' (encodeVar v ++ s)
            (encodeVar v' ++ t) h'
          have htail : encodeVar v ++ s = encodeVar v' ++ t :=
            List.append_cancel_left (by simpa only [List.append_assoc] using h)
          obtain ⟨rfl, hst⟩ := encodeVar_append_inj v v' s t htail
          exact ⟨rfl, hst⟩
      | m _ _ => simp [encode] at h
      | n _ => simp [encode] at h
      | c _ _ => simp [encode] at h
      | q _ => simp [encode] at h
  | m u v =>
      intro ψ s t h
      cases ψ with
      | m u' v' =>
          simp only [encode, List.cons_append, List.cons.injEq, true_and] at h
          have h' : encodeVar u ++ (encodeVar v ++ s) =
              encodeVar u' ++ (encodeVar v' ++ t) := by
            simpa only [List.append_assoc] using h
          obtain ⟨rfl, h⟩ := encodeVar_append_inj u u' (encodeVar v ++ s)
            (encodeVar v' ++ t) h'
          have htail : encodeVar v ++ s = encodeVar v' ++ t :=
            List.append_cancel_left (by simpa only [List.append_assoc] using h)
          obtain ⟨rfl, hst⟩ := encodeVar_append_inj v v' s t htail
          exact ⟨rfl, hst⟩
      | e _ _ => simp [encode] at h
      | n _ => simp [encode] at h
      | c _ _ => simp [encode] at h
      | q _ => simp [encode] at h
  | n φ ih =>
      intro ψ s t h
      cases ψ with
      | n φ' =>
          simp only [encode, List.cons_append, List.cons.injEq, true_and] at h
          obtain ⟨rfl, rfl⟩ := ih φ' s t h
          exact ⟨rfl, rfl⟩
      | e _ _ => simp [encode] at h
      | m _ _ => simp [encode] at h
      | c _ _ => simp [encode] at h
      | q _ => simp [encode] at h
  | c φ ψ ihφ ihψ =>
      intro χ s t h
      cases χ with
      | c φ' ψ' =>
          simp only [encode, List.cons_append, List.cons.injEq, true_and] at h
          have ha : encode φ ++ (encode ψ ++ s) = encode φ' ++ (encode ψ' ++ t) := by
            simpa only [List.append_assoc] using h
          obtain ⟨rfl, hrest⟩ := ihφ φ' (encode ψ ++ s) (encode ψ' ++ t) ha
          obtain ⟨rfl, hst⟩ := ihψ ψ' s t hrest
          exact ⟨rfl, hst⟩
      | e _ _ => simp [encode] at h
      | m _ _ => simp [encode] at h
      | n _ => simp [encode] at h
      | q _ => simp [encode] at h
  | q φ ih =>
      intro ψ s t h
      cases ψ with
      | q φ' =>
          simp only [encode, List.cons_append, List.cons.injEq, true_and] at h
          obtain ⟨rfl, rfl⟩ := ih φ' s t h
          exact ⟨rfl, rfl⟩
      | e _ _ => simp [encode] at h
      | m _ _ => simp [encode] at h
      | n _ => simp [encode] at h
      | c _ _ => simp [encode] at h

theorem encode_injective : Function.Injective encode := by
  intro φ ψ h
  have h' : encode φ ++ [] = encode ψ ++ [] := by simpa using h
  exact (encode_append_inj φ ψ [] [] h').1

theorem encodeIdx_append_injective (i j : Index) (s t : List Char)
    (h : encodeIdx i ++ s = encodeIdx j ++ t) : i = j ∧ s = t :=
  encodeIdx_append_inj i j s t h

theorem encodeVar_append_injective (u v : Var) (s t : List Char)
    (h : encodeVar u ++ s = encodeVar v ++ t) : u = v ∧ s = t :=
  encodeVar_append_inj u v s t h

theorem encode_append_injective (φ ψ : Formula) (s t : List Char)
    (h : encode φ ++ s = encode ψ ++ t) : φ = ψ ∧ s = t :=
  encode_append_inj φ ψ s t h

private theorem encodeIdx_length_pos (i : Index) : 0 < (encodeIdx i).length := by
  cases i <;> simp [encodeIdx]

private theorem encodeVar_length_pos (v : Var) : 0 < (encodeVar v).length := by
  cases v <;> simp [encodeVar]

theorem Formula.three_le_len (φ : Formula) : 3 ≤ φ.len := by
  induction φ with
  | e u v =>
      have hu := encodeVar_length_pos u
      have hv := encodeVar_length_pos v
      simp [Formula.len, encode]
      omega
  | m u v =>
      have hu := encodeVar_length_pos u
      have hv := encodeVar_length_pos v
      simp [Formula.len, encode]
      omega
  | n φ ih =>
      have ih' : 3 ≤ (encode φ).length := by simpa [Formula.len] using ih
      simp [Formula.len, encode]
      omega
  | c φ ψ ihφ ihψ =>
      have ihφ' : 3 ≤ (encode φ).length := by simpa [Formula.len] using ihφ
      have ihψ' : 3 ≤ (encode ψ).length := by simpa [Formula.len] using ihψ
      simp [Formula.len, encode]
      omega
  | q φ ih =>
      have ih' : 3 ≤ (encode φ).length := by simpa [Formula.len] using ih
      simp [Formula.len, encode]
      omega

/-- The set of formulas of cost at most `n`. -/
def FormulasLe (n : ℕ) : Set Formula := {φ | φ.len ≤ n}

private def liftEncoded (φ : Formula) : List {c : Char // c ∈ alphabet} :=
  (encode φ).pmap (fun c hc => ⟨c, hc⟩)
    (fun _ hc => encode_mem_alphabet φ hc)

private lemma map_val_liftEncoded (φ : Formula) :
    (liftEncoded φ).map Subtype.val = encode φ := by
  dsimp [liftEncoded]
  rw [List.map_pmap, List.pmap_eq_self]
  intro a h
  rfl

private lemma length_liftEncoded (φ : Formula) : (liftEncoded φ).length = φ.len := by
  simp [liftEncoded, Formula.len]

private lemma liftEncoded_injective : Function.Injective liftEncoded := by
  intro φ ψ h
  apply encode_injective
  calc
    encode φ = (liftEncoded φ).map Subtype.val := (map_val_liftEncoded φ).symm
    _ = (liftEncoded ψ).map Subtype.val := by rw [h]
    _ = encode ψ := map_val_liftEncoded ψ

theorem finite_formulasLe (n : ℕ) : (FormulasLe n).Finite := by
  let α := {c : Char // c ∈ alphabet}
  let F : Finset (List α) := (List.finite_length_le α n).toFinset
  have hmaps : ∀ φ ∈ FormulasLe n, liftEncoded φ ∈ (F : Set (List α)) := by
    intro φ hφ
    change φ.len ≤ n at hφ
    have hlen : (liftEncoded φ).length ≤ n := by
      simpa [length_liftEncoded] using hφ
    change liftEncoded φ ∈ F
    rw [Set.Finite.mem_toFinset]
    exact hlen
  have hfin : (F : Set (List α)).Finite := Finset.finite_toSet F
  have hpre : (liftEncoded ⁻¹' (F : Set (List α))).Finite :=
    hfin.preimage (fun _ _ _ _ h => liftEncoded_injective h)
  exact hpre.subset hmaps

/-! ## Environment and proof-guarded semantics -/

/-- Push a value at the newest end (`0`) of a finite environment. -/
def pushEnv {M : Type u} {d : ℕ} (y : M) (env : Fin d → M) : Fin (d + 1) → M :=
  Fin.cases y env

@[simp]
theorem pushEnv_zero {M : Type u} {d : ℕ} (y : M) (env : Fin d → M) :
    pushEnv y env 0 = y := rfl

@[simp]
theorem pushEnv_succ {M : Type u} {d : ℕ} (y : M) (env : Fin d → M) (i : Fin d) :
    pushEnv y env i.succ = env i := rfl

/-- Evaluate a variable using only the bound supplied by its scope proof. -/
def EvalVar {M : Type u} {d : ℕ} (v : Var) (hv : WellScopedVar d v = true) (a : M)
    (env : Fin d → M) : M :=
  match v with
  | .x => a
  | .b i => env ⟨Index.toNat i, by simpa [WellScopedVar] using of_decide_eq_true hv⟩

/-- Structural proof-guarded evaluation in an arbitrary binary-relational model. -/
def Eval {M : Type u} (E : M → M → Prop) {d : ℕ} :
    (φ : Formula) → WellScoped d φ = true → M → (Fin d → M) → Prop
  | .e u v, h, a, env =>
      let h' : WellScopedVar d u = true ∧ WellScopedVar d v = true := by
        simpa [WellScoped] using h
      EvalVar u h'.1 a env = EvalVar v h'.2 a env
  | .m u v, h, a, env =>
      let h' : WellScopedVar d u = true ∧ WellScopedVar d v = true := by
        simpa [WellScoped] using h
      E (EvalVar u h'.1 a env) (EvalVar v h'.2 a env)
  | .n φ, h, a, env =>
      ¬ Eval E φ (by simpa [WellScoped] using h) a env
  | .c φ ψ, h, a, env =>
      let h' : WellScoped d φ = true ∧ WellScoped d ψ = true := by
        simpa [WellScoped] using h
      Eval E φ h'.1 a env ∧ Eval E ψ h'.2 a env
  | .q φ, h, a, env =>
      ∃ y : M, Eval E φ (by simpa [WellScoped] using h) a (pushEnv y env)

/-! ## Syntactic combinators -/

/-- Object-language negation. -/
def notF (φ : Formula) : Formula := .n φ

/-- Object-language conjunction. -/
def andF (φ ψ : Formula) : Formula := .c φ ψ

/-- Object-language disjunction. -/
def orF (φ ψ : Formula) : Formula := .n (.c (.n φ) (.n ψ))

/-- Object-language implication. -/
def impF (φ ψ : Formula) : Formula := .n (.c φ (.n ψ))

/-- Object-language biconditional. -/
def iffF (φ ψ : Formula) : Formula := .c (impF φ ψ) (impF ψ φ)

/-- Object-language universal quantification. -/
def allF (φ : Formula) : Formula := .n (.q (.n φ))

/-- Shift every bound-variable index up by one. -/
def liftVar : Var → Var
  | .x => .x
  | .b i => .b (.s i)

/-- Shift bound variables whose index is at least `k`. -/
def liftVarAt (k : ℕ) : Var → Var
  | .x => .x
  | .b i => if Index.toNat i < k then .b i else .b (.s i)

/-- Standard de Bruijn lifting of a formula, with cutoff `k`. -/
def liftFormulaAt (k : ℕ) : Formula → Formula
  | .e u v => .e (liftVarAt k u) (liftVarAt k v)
  | .m u v => .m (liftVarAt k u) (liftVarAt k v)
  | .n φ => .n (liftFormulaAt k φ)
  | .c φ ψ => .c (liftFormulaAt k φ) (liftFormulaAt k ψ)
  | .q φ => .q (liftFormulaAt (k + 1) φ)

/-- Lift a formula under one new outer binder. -/
def liftFormula (φ : Formula) : Formula := liftFormulaAt 0 φ

theorem wellScopedVar_mono {d d' : ℕ} {v : Var}
    (h : WellScopedVar d v = true) (hd : d ≤ d') : WellScopedVar d' v = true := by
  cases v with
  | x => rfl
  | b i =>
      simp only [WellScopedVar, decide_eq_true_eq] at h ⊢
      omega

theorem liftVar_wellScoped {d : ℕ} {v : Var}
    (h : WellScopedVar d v = true) : WellScopedVar (d + 1) (liftVar v) = true := by
  cases v with
  | x => rfl
  | b i =>
      simp only [liftVar, WellScopedVar, decide_eq_true_eq] at h ⊢
      simp only [Index.toNat_s]
      omega

theorem liftVarAt_wellScoped {d k : ℕ} {v : Var}
    (h : WellScopedVar d v = true) (_hk : k ≤ d + 1) :
    WellScopedVar (d + 1) (liftVarAt k v) = true := by
  cases v with
  | x => rfl
  | b i =>
      have hi : i.toNat < d := by simpa [WellScopedVar] using h
      simp only [liftVarAt]
      split_ifs with hlt
      · simp only [WellScopedVar, decide_eq_true_eq]
        omega
      · simp only [WellScopedVar, decide_eq_true_eq]
        change i.toNat + 1 < d + 1
        omega

theorem liftFormulaAt_wellScoped {d k : ℕ} {φ : Formula}
    (h : WellScoped d φ = true) (hk : k ≤ d) :
    WellScoped (d + 1) (liftFormulaAt k φ) = true := by
  induction φ generalizing d k with
  | e u v =>
      simp only [WellScoped, Bool.and_eq_true] at h
      simp only [liftFormulaAt, WellScoped, Bool.and_eq_true]
      exact ⟨liftVarAt_wellScoped h.1 (by omega), liftVarAt_wellScoped h.2 (by omega)⟩
  | m u v =>
      simp only [WellScoped, Bool.and_eq_true] at h
      simp only [liftFormulaAt, WellScoped, Bool.and_eq_true]
      exact ⟨liftVarAt_wellScoped h.1 (by omega), liftVarAt_wellScoped h.2 (by omega)⟩
  | n φ ih =>
      simp only [WellScoped] at h
      simp only [liftFormulaAt, WellScoped]
      exact ih h hk
  | c φ ψ ihφ ihψ =>
      simp only [WellScoped, Bool.and_eq_true] at h
      simp only [liftFormulaAt, WellScoped, Bool.and_eq_true]
      exact ⟨ihφ h.1 hk, ihψ h.2 hk⟩
  | q φ ih =>
      simp only [WellScoped] at h
      simp only [liftFormulaAt, WellScoped]
      exact ih h (by omega)

theorem liftFormula_wellScoped {d : ℕ} {φ : Formula}
    (h : WellScoped d φ = true) : WellScoped (d + 1) (liftFormula φ) = true :=
  liftFormulaAt_wellScoped h (by omega)

theorem notF_wellScoped {d : ℕ} {φ : Formula}
    (h : WellScoped d φ = true) : WellScoped d (notF φ) = true := h

theorem andF_wellScoped {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true) :
    WellScoped d (andF φ ψ) = true := by
  simpa only [andF, WellScoped, Bool.and_eq_true] using And.intro hφ hψ

theorem orF_wellScoped {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true) :
    WellScoped d (orF φ ψ) = true := by
  simpa only [orF, notF, andF, WellScoped, Bool.and_eq_true] using And.intro hφ hψ

theorem impF_wellScoped {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true) :
    WellScoped d (impF φ ψ) = true := by
  simpa only [impF, notF, andF, WellScoped, Bool.and_eq_true] using And.intro hφ hψ

theorem iffF_wellScoped {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true) :
    WellScoped d (iffF φ ψ) = true :=
  andF_wellScoped (impF_wellScoped hφ hψ) (impF_wellScoped hψ hφ)

theorem allF_wellScoped {d : ℕ} {φ : Formula}
    (h : WellScoped (d + 1) φ = true) : WellScoped d (allF φ) = true := by
  simpa only [allF, notF, WellScoped] using h

theorem notF_len (φ : Formula) : (notF φ).len = φ.len + 1 := by
  simp only [notF, Formula.len, encode, List.length_cons]

theorem andF_len (φ ψ : Formula) : (andF φ ψ).len = φ.len + ψ.len + 1 := by
  simp only [andF, Formula.len, encode, List.length_cons, List.length_append]
  omega

theorem orF_len (φ ψ : Formula) : (orF φ ψ).len = φ.len + ψ.len + 4 := by
  simp only [orF, Formula.len, encode, List.length_cons, List.length_append]
  omega

theorem impF_len (φ ψ : Formula) : (impF φ ψ).len = φ.len + ψ.len + 3 := by
  simp only [impF, Formula.len, encode, List.length_cons, List.length_append]
  omega

theorem iffF_len (φ ψ : Formula) : (iffF φ ψ).len = 2 * φ.len + 2 * ψ.len + 7 := by
  simp only [iffF, impF, Formula.len, encode, List.length_cons,
    List.length_append]
  omega

theorem allF_len (φ : Formula) : (allF φ).len = φ.len + 3 := by
  simp only [allF, Formula.len, encode, List.length_cons]

theorem eval_notF_iff {M : Type u} (E : M → M → Prop) {d : ℕ} {φ : Formula}
    (hφ : WellScoped d φ = true) (a : M) (env : Fin d → M) :
    Eval E (notF φ) (notF_wellScoped hφ) a env ↔ ¬ Eval E φ hφ a env := Iff.rfl

theorem eval_andF_iff {M : Type u} (E : M → M → Prop) {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true)
    (a : M) (env : Fin d → M) :
    Eval E (andF φ ψ) (andF_wellScoped hφ hψ) a env ↔
      Eval E φ hφ a env ∧ Eval E ψ hψ a env := Iff.rfl

theorem eval_m_iff {M : Type u} (E : M → M → Prop) {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true)
    (a : M) (env : Fin d → M) :
    Eval E (.m u v) (by simp [WellScoped, hu, hv]) a env ↔
      E (EvalVar u hu a env) (EvalVar v hv a env) := Iff.rfl

theorem eval_e_iff {M : Type u} (E : M → M → Prop) {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true)
    (a : M) (env : Fin d → M) :
    Eval E (.e u v) (by simp [WellScoped, hu, hv]) a env ↔
      EvalVar u hu a env = EvalVar v hv a env := Iff.rfl

theorem eval_proof_irrel {M : Type u} (E : M → M → Prop) {d : ℕ}
    (φ : Formula) (h₁ h₂ : WellScoped d φ = true) (a : M) (env : Fin d → M) :
    Eval E φ h₁ a env ↔ Eval E φ h₂ a env := by
  have he : h₁ = h₂ := Subsingleton.elim _ _
  rw [he]

theorem eval_formula_congr {M : Type u} (E : M → M → Prop) {d : ℕ}
    {φ ψ : Formula} (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true)
    (heq : φ = ψ) (a : M) (env : Fin d → M) :
    Eval E φ hφ a env ↔ Eval E ψ hψ a env := by
  cases heq
  exact eval_proof_irrel E φ hφ hψ a env

theorem eval_orF_iff {M : Type u} (E : M → M → Prop) {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true)
    (a : M) (env : Fin d → M) :
    Eval E (orF φ ψ) (orF_wellScoped hφ hψ) a env ↔
      Eval E φ hφ a env ∨ Eval E ψ hψ a env := by
  unfold orF
  dsimp only [Eval]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    apply h
    exact ⟨fun hf => hn (Or.inl hf), fun hf => hn (Or.inr hf)⟩
  · rintro (h | h)
    · intro hc
      exact hc.1 h
    · intro hc
      exact hc.2 h

theorem eval_impF_iff {M : Type u} (E : M → M → Prop) {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true)
    (a : M) (env : Fin d → M) :
    Eval E (impF φ ψ) (impF_wellScoped hφ hψ) a env ↔
      (Eval E φ hφ a env → Eval E ψ hψ a env) := by
  unfold impF
  dsimp only [Eval]
  constructor
  · intro h hφe
    apply Classical.byContradiction
    intro hn
    exact h ⟨hφe, hn⟩
  · intro h hc
    exact hc.2 (h hc.1)

theorem eval_iffF_iff {M : Type u} (E : M → M → Prop) {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true)
    (a : M) (env : Fin d → M) :
    Eval E (iffF φ ψ) (iffF_wellScoped hφ hψ) a env ↔
      (Eval E φ hφ a env ↔ Eval E ψ hψ a env) := by
  constructor
  · intro h
    exact ⟨(eval_impF_iff E hφ hψ a env).mp h.1,
      (eval_impF_iff E hψ hφ a env).mp h.2⟩
  · intro h
    exact ⟨(eval_impF_iff E hφ hψ a env).mpr (fun hp => h.mp hp),
      (eval_impF_iff E hψ hφ a env).mpr (fun hq => h.mpr hq)⟩

theorem eval_allF_iff {M : Type u} (E : M → M → Prop) {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 1) φ = true) (a : M) (env : Fin d → M) :
    Eval E (allF φ) (allF_wellScoped hφ) a env ↔
      ∀ y : M, Eval E φ hφ a (pushEnv y env) := by
  simp only [allF, Eval, not_exists, not_not]

/-! ### Lifting preserves evaluation -/

/-- Agreement of a lifted and an unlifted environment below a cutoff. -/
def EnvAgreeAt {M : Type u} {d : ℕ} (k : ℕ) (env' : Fin (d + 1) → M)
    (env : Fin d → M) : Prop :=
  (∀ i : Fin d, i.val < k → env' ⟨i.val, by omega⟩ = env i) ∧
  (∀ i : Fin d, k ≤ i.val → env' ⟨i.val + 1, by omega⟩ = env i)

private theorem evalVar_liftVarAt {M : Type u} {d k : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) (hwk : k ≤ d + 1)
    (a : M) {env' : Fin (d + 1) → M} {env : Fin d → M}
    (hag : EnvAgreeAt k env' env) :
    EvalVar (liftVarAt k v) (liftVarAt_wellScoped hv hwk) a env' =
      EvalVar v hv a env := by
  cases v with
  | x => rfl
  | b i =>
      have hi : i.toNat < d := by simpa [WellScopedVar] using hv
      simp only [liftVarAt]
      split_ifs with hlt
      · have h1 := hag.1 ⟨i.toNat, hi⟩ hlt
        simp only [EvalVar]
        exact h1
      · have hge : k ≤ i.toNat := by omega
        have h2 := hag.2 ⟨i.toNat, hi⟩ hge
        simp only [EvalVar]
        simp only [Index.toNat_s]
        simpa using h2

theorem eval_liftFormulaAt_iff {M : Type u} (E : M → M → Prop) {d k : ℕ} {φ : Formula}
    (h : WellScoped d φ = true) (hk : k ≤ d) (a : M)
    {env' : Fin (d + 1) → M} {env : Fin d → M} (hag : EnvAgreeAt k env' env) :
    Eval E (liftFormulaAt k φ) (liftFormulaAt_wellScoped h hk) a env' ↔
      Eval E φ h a env := by
  induction φ generalizing d k a env' env with
  | e u v =>
      simp only [WellScoped, Bool.and_eq_true] at h
      simp only [liftFormulaAt, Eval]
      have hu := evalVar_liftVarAt h.1 (by omega) a hag
      have hv := evalVar_liftVarAt h.2 (by omega) a hag
      rw [hu, hv]
  | m u v =>
      simp only [WellScoped, Bool.and_eq_true] at h
      simp only [liftFormulaAt, Eval]
      have hu := evalVar_liftVarAt h.1 (by omega) a hag
      have hv := evalVar_liftVarAt h.2 (by omega) a hag
      rw [hu, hv]
  | n φ ih =>
      simp only [WellScoped] at h
      simp only [liftFormulaAt, Eval]
      exact not_congr (ih h hk a hag)
  | c φ ψ ihφ ihψ =>
      simp only [WellScoped, Bool.and_eq_true] at h
      simp only [liftFormulaAt, Eval]
      exact and_congr (ihφ h.1 hk a hag) (ihψ h.2 hk a hag)
  | q φ ih =>
      simp only [WellScoped] at h
      simp only [liftFormulaAt, Eval]
      apply exists_congr
      intro y
      apply ih h (by omega) a
      constructor
      · intro i hi
        cases i using Fin.cases with
        | zero =>
            change pushEnv y env' (0 : Fin ((d + 1) + 1)) = pushEnv y env (0 : Fin (d + 1))
            simp only [pushEnv_zero]
        | succ j =>
            have hj : j.val < k := by
              simp only [Fin.val_succ] at hi
              omega
            simp only [pushEnv_succ]
            exact hag.1 j hj
      · intro i hi
        cases i using Fin.cases with
        | zero => simp only [Fin.val_zero] at hi; omega
        | succ j =>
            have hj : k ≤ j.val := by
              simp only [Fin.val_succ] at hi
              omega
            simp only [pushEnv_succ]
            exact hag.2 j hj

theorem eval_liftFormula_iff {M : Type u} (E : M → M → Prop) {d : ℕ} {φ : Formula}
    (h : WellScoped d φ = true) (a : M) (y : M) (env : Fin d → M) :
    Eval E (liftFormula φ) (liftFormula_wellScoped h) a (pushEnv y env) ↔
      Eval E φ h a env := by
  apply eval_liftFormulaAt_iff E h (by omega) a
  constructor
  · intro i hi
    omega
  · intro i hi
    exact pushEnv_succ y env i

/-! ### Free-variable substitution -/

/-- Replace `x` by a variable, lifting it under binders. -/
def substVarXAt (v : Var) (k : ℕ) : Var → Var
  | .x => match v with
      | .x => .x
      | .b i => .b (Index.addNat i k)
  | .b i => .b i

/-- Replace `x` by `v` in a formula, lifting `v` at each enclosing quantifier. -/
def substXAt (v : Var) (k : ℕ) : Formula → Formula
  | .e u w => .e (substVarXAt v k u) (substVarXAt v k w)
  | .m u w => .m (substVarXAt v k u) (substVarXAt v k w)
  | .n φ => .n (substXAt v k φ)
  | .c φ ψ => .c (substXAt v k φ) (substXAt v k ψ)
  | .q φ => .q (substXAt v (k + 1) φ)

/-- Substitute a variable for the free variable `x`. -/
def substX (v : Var) (φ : Formula) : Formula := substXAt v 0 φ

theorem substVarXAt_wellScoped {d k : ℕ} {v w : Var}
    (hv : WellScopedVar d v = true) (hw : WellScopedVar k w = true) :
    WellScopedVar (d + k) (substVarXAt v k w) = true := by
  cases w with
  | x =>
      cases v with
      | x => rfl
      | b i =>
          have hi : i.toNat < d := by simpa [WellScopedVar] using hv
          simp only [substVarXAt, WellScopedVar, decide_eq_true_eq, Index.toNat_addNat]
          omega
  | b i =>
      have hi : i.toNat < k := by simpa [WellScopedVar] using hw
      simp only [substVarXAt, WellScopedVar, decide_eq_true_eq]
      omega

theorem substXAt_wellScoped {d k : ℕ} {v : Var} {φ : Formula}
    (hv : WellScopedVar d v = true) (hφ : WellScoped k φ = true) :
    WellScoped (d + k) (substXAt v k φ) = true := by
  induction φ generalizing d k with
  | e u w =>
      simp only [WellScoped, Bool.and_eq_true] at hφ
      simp only [substXAt, WellScoped, Bool.and_eq_true]
      exact ⟨substVarXAt_wellScoped hv hφ.1, substVarXAt_wellScoped hv hφ.2⟩
  | m u w =>
      simp only [WellScoped, Bool.and_eq_true] at hφ
      simp only [substXAt, WellScoped, Bool.and_eq_true]
      exact ⟨substVarXAt_wellScoped hv hφ.1, substVarXAt_wellScoped hv hφ.2⟩
  | n φ ih =>
      simp only [WellScoped] at hφ
      simp only [substXAt, WellScoped]
      exact ih hv hφ
  | c φ ψ ihφ ihψ =>
      simp only [WellScoped, Bool.and_eq_true] at hφ
      simp only [substXAt, WellScoped, Bool.and_eq_true]
      exact ⟨ihφ hv hφ.1, ihψ hv hφ.2⟩
  | q φ ih =>
      simp only [WellScoped] at hφ
      simp only [substXAt, WellScoped]
      have h := ih (d := d) (k := k + 1) hv hφ
      simpa only [Nat.add_assoc] using h

theorem substX_wellScoped {d : ℕ} {v : Var} {φ : Formula}
    (hv : WellScopedVar d v = true) (hφ : WellScoped 0 φ = true) :
    WellScoped d (substX v φ) = true := by
  simpa [substX] using substXAt_wellScoped (d := d) (k := 0) hv hφ

/-- Agreement between a total environment and a split inner/outer context. -/
def EnvAppendAgree {M : Type u} (d k : ℕ) (env : Fin (d + k) → M)
    (inner : Fin k → M) (outer : Fin d → M) : Prop :=
  (∀ i : Fin k, env ⟨i.val, by omega⟩ = inner i) ∧
  (∀ j : Fin d, env ⟨j.val + k, by omega⟩ = outer j)

private theorem evalVar_substVarXAt {M : Type u} {d k : ℕ} {v w : Var}
    (hv : WellScopedVar d v = true) (hw : WellScopedVar k w = true) (a : M)
    {env : Fin (d + k) → M} {inner : Fin k → M} {outer : Fin d → M}
    (hag : EnvAppendAgree d k env inner outer) :
    EvalVar (substVarXAt v k w) (substVarXAt_wellScoped hv hw) a env =
      EvalVar w hw (EvalVar v hv a outer) inner := by
  cases w with
  | x =>
      cases v with
      | x =>
          simp only [substVarXAt, EvalVar]
      | b i =>
          have hi : i.toNat < d := by simpa [WellScopedVar] using hv
          have h2 := hag.2 ⟨i.toNat, hi⟩
          simp only [substVarXAt, EvalVar, Index.toNat_addNat]
          simpa only [Nat.add_comm] using h2
  | b i =>
      have hi : i.toNat < k := by simpa [WellScopedVar] using hw
      simp only [substVarXAt, EvalVar]
      exact hag.1 ⟨i.toNat, hi⟩

theorem eval_substXAt_iff {M : Type u} (E : M → M → Prop) {d k : ℕ}
    {v : Var} {φ : Formula} (hv : WellScopedVar d v = true)
    (hφ : WellScoped k φ = true) (a : M)
    {env : Fin (d + k) → M} {inner : Fin k → M} {outer : Fin d → M}
    (hag : EnvAppendAgree d k env inner outer) :
    Eval E (substXAt v k φ) (substXAt_wellScoped hv hφ) a env ↔
      Eval E φ hφ (EvalVar v hv a outer) inner := by
  induction φ generalizing d k a inner outer env with
  | e u w =>
      simp only [WellScoped, Bool.and_eq_true] at hφ
      simp only [substXAt, Eval]
      rw [evalVar_substVarXAt hv hφ.1 a hag,
        evalVar_substVarXAt hv hφ.2 a hag]
  | m u w =>
      simp only [WellScoped, Bool.and_eq_true] at hφ
      simp only [substXAt, Eval]
      rw [evalVar_substVarXAt hv hφ.1 a hag,
        evalVar_substVarXAt hv hφ.2 a hag]
  | n φ ih =>
      simp only [WellScoped] at hφ
      simp only [substXAt, Eval]
      exact not_congr (ih hv hφ a hag)
  | c φ ψ ihφ ihψ =>
      simp only [WellScoped, Bool.and_eq_true] at hφ
      simp only [substXAt, Eval]
      exact and_congr (ihφ hv hφ.1 a hag) (ihψ hv hφ.2 a hag)
  | q φ ih =>
      simp only [WellScoped] at hφ
      simp only [substXAt, Eval]
      apply exists_congr
      intro y
      apply ih (d := d) (k := k + 1) hv hφ a
        (inner := pushEnv y inner) (outer := outer)
      refine ⟨?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero =>
            change pushEnv y env (0 : Fin (d + k + 1)) = pushEnv y inner (0 : Fin (k + 1))
            simp only [pushEnv_zero]
        | succ j =>
            simp only [pushEnv_succ]
            exact hag.1 j
      · intro j
        have hprev := hag.2 j
        have hfin : (⟨j.val + (k + 1), by omega⟩ : Fin (d + (k + 1))) =
            (⟨j.val + k, by omega⟩ : Fin (d + k)).succ := by
          apply Fin.ext
          simp only [Fin.val_succ]
          omega
        rw [hfin]
        simp only [pushEnv_succ]
        exact hprev

theorem eval_substX_iff {M : Type u} (E : M → M → Prop) {d : ℕ} {v : Var}
    {φ : Formula} (hv : WellScopedVar d v = true)
    (hφ : WellScoped 0 φ = true) (a : M) (outer : Fin d → M) :
    Eval E (substX v φ) (substX_wellScoped hv hφ) a outer ↔
      Eval E φ hφ (EvalVar v hv a outer) Fin.elim0 := by
  have h := eval_substXAt_iff E (d := d) (k := 0) hv hφ a
    (env := outer) (inner := Fin.elim0) (outer := outer) ?_
  · simpa [substX] using h
  · constructor
    · intro i
      exact Fin.elim0 i
    · intro j
      simp

/-! ### Binding syntax -/

/-- Bind the free variable of `φ` to a fresh variable and combine it with a
relation template whose first bound variable is the old value and whose free
variable is the new value. -/
def bindStep (φ R : Formula) : Formula :=
  .q (.c (substX (.b .z) φ) R)

theorem bindStep_wellScoped {φ R : Formula}
    (hφ : WellScoped 0 φ = true) (hR : WellScoped 1 R = true) :
    WellScoped 0 (bindStep φ R) = true := by
  simp only [bindStep, WellScoped, Bool.and_eq_true]
  constructor
  · have hb : WellScopedVar 1 (.b .z) = true := by
      simp [WellScopedVar, Index.toNat]
    simpa using substX_wellScoped (d := 1) hb hφ
  · exact hR

theorem bindStep_len (φ R : Formula) :
    (bindStep φ R).len = (substX (.b .z) φ).len + R.len + 2 := by
  simp only [bindStep, Formula.len, encode, List.length_cons, List.length_append]
  omega

/-- Evaluation of a lifted variable under a freshly pushed environment,
for an arbitrary scope proof of the lifted variable. -/
theorem evalVar_liftVar_any {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) (hv' : WellScopedVar (d + 1) (liftVar v) = true)
    (a : M) (y : M) (env : Fin d → M) :
    EvalVar (liftVar v) hv' a (pushEnv y env) =
      EvalVar v hv a env := by
  cases v with
  | x => rfl
  | b i =>
      have hi : i.toNat < d := by simpa [WellScopedVar] using hv
      simp only [liftVar, EvalVar, Index.toNat_s]
      have hfin : (⟨i.toNat + 1, by omega⟩ : Fin (d + 1)) =
          (⟨i.toNat, hi⟩ : Fin d).succ := by
        apply Fin.ext
        rfl
      rw [hfin, pushEnv_succ]

/-- Evaluation of a lifted variable under a freshly pushed environment. -/
theorem evalVar_liftVar {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) (a : M) (y : M) (env : Fin d → M) :
    EvalVar (liftVar v) (liftVar_wellScoped hv) a (pushEnv y env) =
      EvalVar v hv a env :=
  evalVar_liftVar_any hv (liftVar_wellScoped hv) a y env

private theorem eval_bindStep_aux {M : Type u} (E : M → M → Prop)
    {φ R : Formula} (hφ : WellScoped 0 φ = true) (hR : WellScoped 1 R = true)
    (h : WellScoped 0 (bindStep φ R) = true) (a : M) :
    Eval E (bindStep φ R) h a Fin.elim0 ↔
      ∃ old : M, Eval E φ hφ old Fin.elim0 ∧
        Eval E R hR a (pushEnv old Fin.elim0) := by
  unfold bindStep at h ⊢
  change WellScoped 1
      (.c (substX (.b .z) φ) R) = true at h
  dsimp only [Eval] at h ⊢
  have hb : WellScopedVar 1 (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hS : WellScoped 1 (substX (.b .z) φ) = true :=
    substX_wellScoped hb hφ
  apply exists_congr
  intro old
  change Eval E (substX (.b .z) φ) hS a (pushEnv old Fin.elim0) ∧
      Eval E R hR a (pushEnv old Fin.elim0) ↔
    Eval E φ hφ old Fin.elim0 ∧ Eval E R hR a (pushEnv old Fin.elim0)
  rw [eval_substX_iff E hb hφ a (pushEnv old Fin.elim0)]
  have hz : EvalVar (.b .z) hb a (pushEnv old Fin.elim0) = old := by
    simp only [EvalVar, Index.toNat]
    change pushEnv old Fin.elim0 (0 : Fin 1) = old
    rw [pushEnv_zero]
  rw [hz]

theorem eval_bindStep_iff {M : Type u} (E : M → M → Prop)
    {φ R : Formula} (hφ : WellScoped 0 φ = true) (hR : WellScoped 1 R = true)
    (a : M) :
    Eval E (bindStep φ R) (bindStep_wellScoped hφ hR) a Fin.elim0 ↔
      ∃ old : M, Eval E φ hφ old Fin.elim0 ∧
        Eval E R hR a (pushEnv old Fin.elim0) :=
  eval_bindStep_aux E hφ hR (bindStep_wellScoped hφ hR) a

end SeventhDay
