/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.UniverseChainDomination

/-!
# Internal universe-chain naming

This module restricts the second-order naming relation to the model domain,
adds the domain guard `guardInU`, and proves same-budget domination through
the shared `n + 5` shift.  It also supplies the tightness lemma for the
universe-chain diagonal and explicit cardinality results for the ten- and
twelve-character alphabets.
-/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
set_option linter.style.longLine false
set_option linter.longDeclaration false

/-! ## Explicit jump and MK alphabets -/

def jumpAlphabetSet : Finset Char := insert 't' alphabet

def mkAlphabetSet : Finset Char :=
  {'x', 'b', 's', 'z', 'e', 'm', 'C', 'n', 'c', 'q', 'Q', 'T'}

theorem jumpAlphabetSet_card : jumpAlphabetSet.card = 10 := by decide

theorem mkAlphabetSet_card : mkAlphabetSet.card = 12 := by decide

theorem jumpEncode_mem_alphabet (φ : JumpFormula) {c : Char}
    (hc : c ∈ JumpFormula.encode φ) : c ∈ jumpAlphabetSet := by
  induction φ with
  | e u v =>
      simp only [JumpFormula.encode, List.cons_append, List.mem_cons,
        List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · simp [jumpAlphabetSet, alphabet]
      · exact Finset.mem_insert_of_mem (encodeVar_mem_alphabet u hc)
      · exact Finset.mem_insert_of_mem (encodeVar_mem_alphabet v hc)
  | m u v =>
      simp only [JumpFormula.encode, List.cons_append, List.mem_cons,
        List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · simp [jumpAlphabetSet, alphabet]
      · exact Finset.mem_insert_of_mem (encodeVar_mem_alphabet u hc)
      · exact Finset.mem_insert_of_mem (encodeVar_mem_alphabet v hc)
  | tr u v =>
      simp only [JumpFormula.encode, List.cons_append, List.mem_cons,
        List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · simp [jumpAlphabetSet]
      · exact Finset.mem_insert_of_mem (encodeVar_mem_alphabet u hc)
      · exact Finset.mem_insert_of_mem (encodeVar_mem_alphabet v hc)
  | n φ ih =>
      simp only [JumpFormula.encode, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [jumpAlphabetSet, alphabet]
      · exact ih hc
  | c φ ψ ihφ ihψ =>
      simp only [JumpFormula.encode, List.cons_append, List.mem_cons,
        List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · simp [jumpAlphabetSet, alphabet]
      · exact ihφ hc
      · exact ihψ hc
  | q φ ih =>
      simp only [JumpFormula.encode, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [jumpAlphabetSet, alphabet]
      · exact ih hc

private theorem alphabet_subset_mkAlphabetSet : alphabet ⊆ mkAlphabetSet := by decide

theorem mkEncode_mem_alphabet (φ : MKFormula) {c : Char}
    (hc : c ∈ MKFormula.encode φ) : c ∈ mkAlphabetSet := by
  induction φ with
  | e u v =>
      simp only [MKFormula.encode, List.cons_append, List.mem_cons,
        List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · simp [mkAlphabetSet]
      · exact alphabet_subset_mkAlphabetSet (encodeVar_mem_alphabet u hc)
      · exact alphabet_subset_mkAlphabetSet (encodeVar_mem_alphabet v hc)
  | m u v =>
      simp only [MKFormula.encode, List.cons_append, List.mem_cons,
        List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · simp [mkAlphabetSet]
      · exact alphabet_subset_mkAlphabetSet (encodeVar_mem_alphabet u hc)
      · exact alphabet_subset_mkAlphabetSet (encodeVar_mem_alphabet v hc)
  | mc u idx =>
      simp only [MKFormula.encode, List.cons_append, List.mem_cons,
        List.mem_append] at hc
      rcases hc with rfl | hc
      · simp [mkAlphabetSet]
      · rcases hc with hc | hc
        · exact alphabet_subset_mkAlphabetSet (encodeVar_mem_alphabet u hc)
        · induction idx with
          | z =>
              simp only [encodeIdx, List.mem_cons, List.not_mem_nil,
                or_false] at hc
              subst hc
              simp [mkAlphabetSet]
          | s i ih =>
              simp only [encodeIdx, List.mem_cons] at hc
              rcases hc with rfl | hc
              · simp [mkAlphabetSet]
              · exact ih hc
  | n φ ih =>
      simp only [MKFormula.encode, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [mkAlphabetSet]
      · exact ih hc
  | c φ ψ ihφ ihψ =>
      simp only [MKFormula.encode, List.cons_append, List.mem_cons,
        List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · simp [mkAlphabetSet]
      · exact ihφ hc
      · exact ihψ hc
  | q φ ih =>
      simp only [MKFormula.encode, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [mkAlphabetSet]
      · exact ih hc
  | qc φ ih =>
      simp only [MKFormula.encode, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [mkAlphabetSet]
      · exact ih hc
  | tr u v =>
      simp only [MKFormula.encode, List.cons_append, List.mem_cons,
        List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · simp [mkAlphabetSet]
      · exact alphabet_subset_mkAlphabetSet (encodeVar_mem_alphabet u hc)
      · exact alphabet_subset_mkAlphabetSet (encodeVar_mem_alphabet v hc)

/-! ## Tightness of the universe-chain diagonal -/

theorem pred_universeChainMKDiag_eq_zero_or_mem (U : ℕ → ZFSet.{u}) (n : ℕ) :
    UniverseChainMKDiag.{u} U n = 1 ∨
      ∃ r ∈ ChainCandidates.{u} U n, UniverseChainMKDiag.{u} U n = r + 1 := by
  let s := insert 0 (ChainCandidates.{u} U n)
  have hmem : sSup s ∈ s :=
    Nat.sSup_mem (chainSet_nonempty U n) (chainSet_bddAbove U n)
  rcases hmem with hzero | hmemC
  · left
    unfold UniverseChainMKDiag
    rw [show sSup s = 0 from hzero]
  · right
    refine ⟨sSup s, hmemC, ?_⟩
    unfold UniverseChainMKDiag
    dsimp only [s] at hmemC ⊢
    omega

/-! ## Standard internal model naming -/

/-- Standard internal second-order naming in `(U k, powerset (U k))`:
the named von Neumann natural belongs to `U k` and is the unique element of
`U k` satisfying `φ`. -/
def InternalChainName (U : ℕ → ZFSet.{u}) (k : ℕ) (φ : MKFormula) (r : ℕ) : Prop :=
  ∃ (hws : MKFormula.WellScoped 0 0 φ = true) (hno : φ.noTr = true),
    vnNat.{u} r ∈ U k ∧
      ∀ z : ZFSet.{u}, z ∈ U k →
        (SecondOrderSetEval (U k) φ hws hno z Fin.elim0 Fin.elim0 ↔
          z = vnNat.{u} r)

theorem internalChainName_unique (U : ℕ → ZFSet.{u}) (k : ℕ) (φ : MKFormula) :
    Set.Subsingleton {r : ℕ | InternalChainName.{u} U k φ r} := by
  intro r hr s hs
  rcases hr with ⟨hws, hno, hr_mem, hr⟩
  rcases hs with ⟨hws', hno', hs_mem, hs⟩
  have heval : SecondOrderSetEval (U k) φ hws hno (vnNat.{u} r)
      Fin.elim0 Fin.elim0 := (hr (vnNat.{u} r) hr_mem).mpr rfl
  have hrel := secondOrderSetEval_proof_irrel (U k) φ hws hws' hno hno'
    (vnNat.{u} r) Fin.elim0 Fin.elim0
  rw [hrel] at heval
  exact vnNat_injective ((hs (vnNat.{u} r) hr_mem).mp heval)

def InternalChainCandidates (U : ℕ → ZFSet.{u}) (n : ℕ) : Set ℕ :=
  {r : ℕ | ∃ k : ℕ, k ≤ n ∧ ∃ φ : MKFormula, φ.len ≤ n ∧
    InternalChainName.{u} U k φ r}

theorem finite_internalChainCandidates (U : ℕ → ZFSet.{u}) (n : ℕ) :
    (InternalChainCandidates.{u} U n).Finite := by
  have hsub : InternalChainCandidates.{u} U n ⊆
      ⋃ k ∈ {k : ℕ | k ≤ n}, ⋃ φ ∈ mkFormulasLe n,
        {r : ℕ | InternalChainName.{u} U k φ r} := by
    intro r hr
    rcases hr with ⟨k, hk, φ, hlen, hname⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, mkFormulasLe]
    exact ⟨k, hk, φ, hlen, hname⟩
  have hfinSet : (⋃ k ∈ {k : ℕ | k ≤ n},
      ⋃ φ ∈ mkFormulasLe n, {r : ℕ | InternalChainName.{u} U k φ r}).Finite := by
    refine (Set.finite_Iic n).biUnion ?_
    intro k _
    exact (finite_mkFormulasLe n).biUnion
      (fun φ _ => (internalChainName_unique U k φ).finite)
  exact hfinSet.subset hsub

noncomputable def InternalUniverseChainMKDiag (U : ℕ → ZFSet.{u}) (n : ℕ) : ℕ :=
  1 + sSup (insert 0 (InternalChainCandidates.{u} U n))

private theorem internalChainSet_nonempty (U : ℕ → ZFSet.{u}) (n : ℕ) :
    (insert 0 (InternalChainCandidates.{u} U n)).Nonempty :=
  ⟨0, Set.mem_insert 0 _⟩

private theorem internalChainSet_bddAbove (U : ℕ → ZFSet.{u}) (n : ℕ) :
    BddAbove (insert 0 (InternalChainCandidates.{u} U n)) :=
  (finite_internalChainCandidates U n).insert 0 |>.bddAbove

theorem lt_internalUniverseChainMKDiag_of_name {U : ℕ → ZFSet.{u}} {n r k : ℕ}
    {φ : MKFormula} (hk : k ≤ n) (hlen : φ.len ≤ n)
    (hname : InternalChainName.{u} U k φ r) :
    r < InternalUniverseChainMKDiag.{u} U n := by
  have hr : r ∈ InternalChainCandidates.{u} U n := ⟨k, hk, φ, hlen, hname⟩
  have hmem : r ∈ insert 0 (InternalChainCandidates.{u} U n) :=
    Set.mem_insert_of_mem 0 hr
  have hle : r ≤ sSup (insert 0 (InternalChainCandidates.{u} U n)) :=
    le_csSup (internalChainSet_bddAbove U n) hmem
  unfold InternalUniverseChainMKDiag
  omega

theorem internalUniverseChainMKDiag_le_iff {U : ℕ → ZFSet.{u}} {n b : ℕ} :
    InternalUniverseChainMKDiag.{u} U n ≤ b ↔ 1 ≤ b ∧
      ∀ r ∈ InternalChainCandidates.{u} U n, r + 1 ≤ b := by
  let s := insert 0 (InternalChainCandidates.{u} U n)
  have hsne : s.Nonempty := internalChainSet_nonempty U n
  have hsbd : BddAbove s := internalChainSet_bddAbove U n
  constructor
  · intro h
    have h1 : 1 ≤ b := by unfold InternalUniverseChainMKDiag at h; omega
    refine ⟨h1, ?_⟩
    intro r hr
    have hmem : r ∈ s := Set.mem_insert_of_mem 0 hr
    have hr_le : r ≤ sSup s := le_csSup hsbd hmem
    unfold InternalUniverseChainMKDiag at h
    dsimp only [s] at h hr_le
    omega
  · rintro ⟨h1, hr⟩
    have hsup : sSup s ≤ b - 1 := by
      apply csSup_le hsne
      intro a ha
      rcases ha with rfl | haC
      · omega
      · have := hr a haC
        omega
    unfold InternalUniverseChainMKDiag
    dsimp only [s] at hsup
    omega

theorem pred_internalUniverseChainMKDiag_eq_zero_or_mem
    (U : ℕ → ZFSet.{u}) (n : ℕ) :
    InternalUniverseChainMKDiag.{u} U n = 1 ∨
      ∃ r ∈ InternalChainCandidates.{u} U n,
        InternalUniverseChainMKDiag.{u} U n = r + 1 := by
  let s := insert 0 (InternalChainCandidates.{u} U n)
  have hmem : sSup s ∈ s :=
    Nat.sSup_mem (internalChainSet_nonempty U n) (internalChainSet_bddAbove U n)
  rcases hmem with hzero | hmemC
  · left
    unfold InternalUniverseChainMKDiag
    rw [show sSup s = 0 from hzero]
  · right
    refine ⟨sSup s, hmemC, ?_⟩
    unfold InternalUniverseChainMKDiag
    dsimp only [s] at hmemC ⊢
    omega

theorem internalUniverseChainMKDiag_mono_budget {U : ℕ → ZFSet.{u}} {n₁ n₂ : ℕ}
    (h : n₁ ≤ n₂) :
    InternalUniverseChainMKDiag.{u} U n₁ ≤ InternalUniverseChainMKDiag.{u} U n₂ := by
  let s₁ := insert 0 (InternalChainCandidates.{u} U n₁)
  let s₂ := insert 0 (InternalChainCandidates.{u} U n₂)
  have hsub : s₁ ⊆ s₂ := by
    intro r hr
    rcases hr with rfl | hrC
    · exact Set.mem_insert 0 _
    · rcases hrC with ⟨k, hk, φ, hlen, hname⟩
      exact Set.mem_insert_of_mem 0 ⟨k, hk.trans h, φ, hlen.trans h, hname⟩
  have hsup : sSup s₁ ≤ sSup s₂ := by
    apply csSup_le (internalChainSet_nonempty U n₁)
    intro a ha
    exact le_csSup (internalChainSet_bddAbove U n₂) (hsub ha)
  unfold InternalUniverseChainMKDiag
  dsimp only [s₁, s₂] at hsup
  omega

/-! ## The five-character domain guard -/

/-- Five-character guard `(∃ X ⊆ U, x ∈ X) ∧ φ`, restricting ambient `x` to `U`. -/
def guardInU (φ : MKFormula) : MKFormula :=
  .c (.qc (.mc .x .z)) φ

theorem guardInU_len (φ : MKFormula) : (guardInU φ).len = φ.len + 5 := by
  simp only [guardInU, MKFormula.len, MKFormula.encode, encodeVar, encodeIdx,
    List.length_cons, List.length_append, List.length_nil]
  omega

theorem guardInU_wellScoped {φ : MKFormula}
    (hws : MKFormula.WellScoped 0 0 φ = true) :
    MKFormula.WellScoped 0 0 (guardInU φ) = true := by
  simp [guardInU, MKFormula.WellScoped, WellScopedVar, Index.toNat, hws]

theorem guardInU_noTr {φ : MKFormula} (hno : φ.noTr = true) :
    (guardInU φ).noTr = true := by
  simp [guardInU, MKFormula.noTr, hno]

private theorem secondOrderEval_guardInU_iff {U : ℕ → ZFSet.{u}} {k : ℕ}
    {φ : MKFormula} (hws : MKFormula.WellScoped 0 0 φ = true)
    (hno : φ.noTr = true) (z : ZFSet.{u}) :
    SecondOrderSetEval (U k) (guardInU φ)
        (guardInU_wellScoped hws) (guardInU_noTr hno) z Fin.elim0 Fin.elim0 ↔
      z ∈ U k ∧ SecondOrderSetEval (U k) φ hws hno z Fin.elim0 Fin.elim0 := by
  unfold guardInU
  simp only [SecondOrderSetEval]
  constructor
  · rintro ⟨hfirst, hsecond⟩
    constructor
    · rcases hfirst with ⟨X, hX, hzX⟩
      have hzX' : z ∈ X := by simpa [EvalVar, pushEnv] using hzX
      exact (ZFSet.mem_powerset.mp hX) hzX'
    · exact (secondOrderSetEval_proof_irrel (U k) φ _ hws _ hno z
        Fin.elim0 Fin.elim0).mp hsecond
  · rintro ⟨hzU, hsecond⟩
    constructor
    · refine ⟨{z}, ZFSet.mem_powerset.mpr ?_, ?_⟩
      · intro w hw
        rw [ZFSet.mem_singleton.mp hw]
        exact hzU
      · simp [EvalVar, pushEnv]
    · exact (secondOrderSetEval_proof_irrel (U k) φ _ hws _ hno z
        Fin.elim0 Fin.elim0).mpr hsecond

theorem internalChainName_to_chainName {U : ℕ → ZFSet.{u}} {k r : ℕ}
    {φ : MKFormula} (h : InternalChainName.{u} U k φ r) :
    ChainName.{u} U k (guardInU φ) r := by
  rcases h with ⟨hws, hno, hrmem, hiff⟩
  refine ⟨guardInU_wellScoped hws, guardInU_noTr hno, ?_⟩
  intro z
  rw [secondOrderEval_guardInU_iff hws hno z]
  constructor
  · rintro ⟨hzU, hzE⟩
    exact (hiff z hzU).mp hzE
  · intro hzr
    have hzU : z ∈ U k := hzr ▸ hrmem
    exact ⟨hzU, (hiff z hzU).mpr hzr⟩

theorem internalChainCandidates_subset_shift (U : ℕ → ZFSet.{u}) (n : ℕ) :
    InternalChainCandidates.{u} U n ⊆ ChainCandidates.{u} U (n + 5) := by
  intro r hr
  rcases hr with ⟨k, hk, φ, hlen, hname⟩
  refine ⟨k, by omega, guardInU φ, ?_, internalChainName_to_chainName hname⟩
  rw [guardInU_len]
  omega

theorem internalUniverseChainMKDiag_le_shift (U : ℕ → ZFSet.{u}) (n : ℕ) :
    InternalUniverseChainMKDiag.{u} U n ≤ UniverseChainMKDiag.{u} U (n + 5) := by
  have hsub : insert 0 (InternalChainCandidates.{u} U n) ⊆
      insert 0 (ChainCandidates.{u} U (n + 5)) := by
    intro r hr
    rcases hr with rfl | hrC
    · exact Set.mem_insert 0 _
    · exact Set.mem_insert_of_mem 0
        (internalChainCandidates_subset_shift U n hrC)
  have hsup : sSup (insert 0 (InternalChainCandidates.{u} U n)) ≤
      sSup (insert 0 (ChainCandidates.{u} U (n + 5))) := by
    apply csSup_le (internalChainSet_nonempty U n)
    intro a ha
    exact le_csSup (chainSet_bddAbove U (n + 5)) (hsub ha)
  unfold InternalUniverseChainMKDiag UniverseChainMKDiag
  omega

/-! ## Same-budget domination via the `n + 5` shift -/

private theorem internalChain_log2_add_five_le (n : ℕ) (hn : 5 ≤ n) :
    Nat.log2 (n + 5) ≤ Nat.log2 n + 1 := by
  have hnne : n ≠ 0 := by omega
  have hlt : n + 5 < 2 ^ (Nat.log2 n + 2) := by
    have h1 : n + 5 ≤ 2 * n := by omega
    have h2 : 2 * n < 2 * 2 ^ (Nat.log2 n + 1) :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n := n)) (by decide)
    have h3 : 2 * 2 ^ (Nat.log2 n + 1) = 2 ^ (Nat.log2 n + 2) := by
      calc
        2 * 2 ^ (Nat.log2 n + 1) = 2 ^ 1 * 2 ^ (Nat.log2 n + 1) := by rw [pow_one]
        _ = 2 ^ (1 + (Nat.log2 n + 1)) := (pow_add 2 1 (Nat.log2 n + 1)).symm
        _ = 2 ^ (Nat.log2 n + 2) := by
          rw [show 1 + (Nat.log2 n + 1) = Nat.log2 n + 2 by omega]
    omega
  have hne : n + 5 ≠ 0 := by omega
  have h := (Nat.log2_lt hne).mpr hlt
  omega

private theorem internalChain_log2_half {n : ℕ} (hn : 2 ≤ n) :
    Nat.log2 n = Nat.log2 (n / 2) + 1 := by
  rw [Nat.log2_def n]
  simp only [hn, ↓reduceIte]

private theorem internalChain_log2_mul_4096_le_self {n : ℕ} (hn : 65536 ≤ n) :
    4096 * Nat.log2 n ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hlt : n < 131072
      · have hn0 : n ≠ 0 := by omega
        have hloglt : Nat.log2 n < 17 := by
          rw [Nat.log2_lt hn0]
          have h17 : (2 : ℕ) ^ 17 = 131072 := by decide
          rw [h17]
          omega
        omega
      · have hn2 : 2 ≤ n := by omega
        have hlog := internalChain_log2_half hn2
        have hmge : 65536 ≤ n / 2 := by
          rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
          omega
        have hmlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
        have ih' := ih (n / 2) hmlt hmge
        have h2m : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
        rw [hlog]
        omega

theorem exists_superDiagFormula_shift5_len_self
    (C : Var → Var → MKFormula) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (superDiagFormula C (n + 5)).len ≤ n := by
  let K := (superDiagTemplate C).len + 68 + 2069
  refine ⟨max 65536 (2 ^ (K + 1)), ?_⟩
  intro n hn
  have hnMain : 65536 ≤ n := le_trans (le_max_left _ _) hn
  have hnPow : 2 ^ (K + 1) ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : n ≠ 0 := by omega
  have hlogK : K + 1 ≤ Nat.log2 n := by
    rw [Nat.le_log2 hn0]
    exact hnPow
  have h4096 := internalChain_log2_mul_4096_le_self hnMain
  have hlog5 := internalChain_log2_add_five_le n (by omega)
  have hcoeff : 2069 * Nat.log2 n + K ≤ 4096 * Nat.log2 n := by
    have hK : K ≤ Nat.log2 n := by omega
    have h1 : 2069 * Nat.log2 n + K ≤ 2069 * Nat.log2 n + Nat.log2 n :=
      Nat.add_le_add_left hK _
    have h2 : 2069 * Nat.log2 n + Nat.log2 n = 2070 * Nat.log2 n := by
      rw [show 2070 = 2069 + 1 by omega, Nat.add_mul, Nat.one_mul]
    have h3 : 2070 * Nat.log2 n ≤ 4096 * Nat.log2 n :=
      Nat.mul_le_mul_right (Nat.log2 n) (by decide)
    rw [h2] at h1
    exact le_trans h1 h3
  have hlen := superDiagFormula_len_le C (n + 5)
  have hlogmul : 2069 * Nat.log2 (n + 5) ≤ 2069 * (Nat.log2 n + 1) :=
    Nat.mul_le_mul_left 2069 hlog5
  dsimp only [K] at hcoeff hlen
  omega

theorem rayoMK_dominates_pureMK_internal_universe_chain
    {U : ℕ → ZFSet.{u}} (hU : GraphDefinableAt.{u} 0 U) :
    ∃ C : ℕ, ∀ n : ℕ, C ≤ n →
      InternalUniverseChainMKDiag.{u} U n < RayoMK.{u} n := by
  rcases hU with ⟨γ, hγ, hno, hgraph⟩
  have hno' : γ.noTr = true := hno rfl
  obtain ⟨N, hN⟩ := exists_superDiagFormula_shift5_len_self
    (fun nVar cVar => chainCandAtDirect γ nVar cVar)
  refine ⟨N, ?_⟩
  intro n hn
  have hlen : (superDiagFormula
      (fun nVar cVar => chainCandAtDirect γ nVar cVar) (n + 5)).len ≤ n := hN n hn
  have hname := superDiagFormulaDirect_pureMKName hγ hno' hgraph (n + 5)
  have hlt := lt_rayoMK_of_name hlen hname
  exact lt_of_le_of_lt
    (le_trans (internalUniverseChainMKDiag_le_shift U n)
      (universeChainMKDiag_le_superChainMKDiag U (n + 5))) hlt

theorem mkHier_dominates_definable_internal_universe_chain
    {m : ℕ} {U : ℕ → ZFSet.{u}} (hU : GraphDefinableAt.{u} m U) :
    ∃ C : ℕ, ∀ n : ℕ, C ≤ n →
      InternalUniverseChainMKDiag.{u} U n < MKHier.{u} (m + 1) n := by
  rcases hU with ⟨γ, hγ, hno, hgraph⟩
  obtain ⟨N, hN⟩ := exists_superDiagFormula_shift5_len_self
    (fun nVar cVar => chainCandAtTr γ nVar cVar)
  refine ⟨N, ?_⟩
  intro n hn
  have hlen : (superDiagFormula
      (fun nVar cVar => chainCandAtTr γ nVar cVar) (n + 5)).len ≤ n := hN n hn
  have hname := superDiagFormulaTr_mkName m hγ hno hgraph (n + 5)
  have hlt := lt_mkHier_of_name hlen hname
  exact lt_of_le_of_lt
    (le_trans (internalUniverseChainMKDiag_le_shift U n)
      (universeChainMKDiag_le_superChainMKDiag U (n + 5))) hlt

/-! ## Regression sanity checks -/

theorem internalChainName_mem_domain {U : ℕ → ZFSet.{u}} {k r : ℕ}
    {φ : MKFormula} (h : InternalChainName.{u} U k φ r) :
    vnNat.{u} r ∈ U k :=
  h.2.2.1

theorem internalChainName_empty_of_transitive {U : ℕ → ZFSet.{u}} {k : ℕ}
    (h0 : (∅ : ZFSet.{u}) ∈ U k)
    (htrans : ∀ a ∈ U k, ∀ b ∈ a, b ∈ U k) :
    InternalChainName.{u} U k (.n (.q (.m (.b .z) .x))) 0 := by
  have hws : MKFormula.WellScoped 0 0
      (MKFormula.n (MKFormula.q (MKFormula.m (Var.b .z) Var.x))) = true := by decide
  have hno : (MKFormula.n (MKFormula.q (MKFormula.m (Var.b .z) Var.x))).noTr = true := by
    decide
  refine ⟨hws, hno, ?_, ?_⟩
  · rw [vnNat_zero]
    exact h0
  · intro z hz
    have heval : SecondOrderSetEval (U k) (.n (.q (.m (.b .z) .x))) hws hno z
        Fin.elim0 Fin.elim0 ↔ ¬ ∃ y : ZFSet.{u}, y ∈ U k ∧ y ∈ z := by
      simp only [SecondOrderSetEval, EvalVar]
      rfl
    rw [heval, vnNat_zero]
    constructor
    · intro hne
      rw [ZFSet.eq_empty]
      intro w hw
      exact hne ⟨w, htrans z hz w hw, hw⟩
    · intro hze
      rintro ⟨y, _, hyz⟩
      rw [hze] at hyz
      exact ZFSet.notMem_empty y hyz

end SeventhDay
