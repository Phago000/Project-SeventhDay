/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.ClassSyntax
public import Mathlib.SetTheory.ZFC.Basic
public import Mathlib.SetTheory.ZFC.VonNeumann

/-!
# Binary set-theoretic templates on the true universe of ZF sets

This file evaluates the nine-character language in the actual class of ZF
sets and constructs the elementary set-theoretic templates needed for the
binary numeral compiler.
-/

@[expose] public section

namespace SeventhDay

universe u

/-- Semantics in the true class of all ZF sets. -/
abbrev ClassEval {d : ℕ} (φ : Formula) (h : WellScoped d φ = true)
    (a : ZFSet.{u}) (env : Fin d → ZFSet.{u}) : Prop :=
  Eval (fun x y : ZFSet.{u} => x ∈ y) φ h a env

/-- The von Neumann natural `n` as a ZF set. -/
noncomputable def vnNat (n : ℕ) : ZFSet.{u} :=
  (n : Ordinal.{u}).toZFSet

theorem vnNat_zero : vnNat.{u} 0 = ∅ := by
  simp only [vnNat, Nat.cast_zero, Ordinal.toZFSet_zero]

theorem vnNat_succ (n : ℕ) :
    vnNat.{u} (n + 1) = vnNat.{u} n ∪ {vnNat.{u} n} := by
  have h : vnNat.{u} (n + 1) = insert (vnNat.{u} n) (vnNat.{u} n) := by
    simp only [vnNat, Nat.cast_add_one, Ordinal.toZFSet_add_one]
  rw [h]
  apply ZFSet.ext
  intro z
  simp only [ZFSet.mem_insert_iff, ZFSet.mem_union, ZFSet.mem_singleton]
  exact or_comm

theorem vnNat_injective : Function.Injective (vnNat.{u}) := by
  intro m n h
  have hcast : (m : Ordinal.{u}) = (n : Ordinal.{u}) :=
    Ordinal.toZFSet_injective h
  exact Nat.cast_injective hcast

theorem vnNat_mem_iff (m n : ℕ) :
    vnNat.{u} m ∈ vnNat.{u} n ↔ m < n := by
  simp only [vnNat, Ordinal.toZFSet_mem_toZFSet_iff]
  exact Nat.cast_lt

theorem mem_vnNat_iff {x : ZFSet.{u}} {n : ℕ} :
    x ∈ vnNat.{u} n ↔ ∃ m : ℕ, m < n ∧ x = vnNat.{u} m := by
  constructor
  · induction n generalizing x with
    | zero =>
        intro hx
        rw [vnNat_zero] at hx
        exact (ZFSet.notMem_empty x hx).elim
    | succ n ih =>
        intro hx
        rw [vnNat_succ] at hx
        simp only [ZFSet.mem_union, ZFSet.mem_singleton] at hx
        rcases hx with hx | rfl
        · rcases ih hx with ⟨m, hm, rfl⟩
          exact ⟨m, by omega, rfl⟩
        · exact ⟨n, Nat.lt_succ_self n, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact (vnNat_mem_iff m n).mpr hm

theorem vnNat_zero_mem_succ (n : ℕ) : vnNat.{u} n ∈ vnNat.{u} (n + 1) :=
  (vnNat_mem_iff n (n + 1)).mpr (Nat.lt_succ_self n)

private theorem m_wellScoped {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true) :
    WellScoped d (.m u v) = true := by
  simp only [WellScoped, Bool.and_eq_true]
  exact ⟨hu, hv⟩

private theorem e_wellScoped {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true) :
    WellScoped d (.e u v) = true := by
  simp only [WellScoped, Bool.and_eq_true]
  exact ⟨hu, hv⟩

private theorem bound_zero_wellScoped (d : ℕ) :
    WellScopedVar (d + 1) (.b .z) = true := by
  simp [WellScopedVar, Index.toNat]

@[simp]
theorem encodeVar_bz_length : (encodeVar (Var.b .z)).length = 2 := rfl

/-- The formula asserting that `v` is empty. -/
def zeroAt (v : Var) : Formula :=
  .n (.q (.m (.b .z) (liftVar v)))

theorem zeroAt_wellScoped {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) : WellScoped d (zeroAt v) = true := by
  simp only [zeroAt, WellScoped]
  exact m_wellScoped (bound_zero_wellScoped d) (liftVar_wellScoped hv)

theorem zeroAt_len (v : Var) :
    (zeroAt v).len = 5 + (encodeVar (liftVar v)).length := by
  simp only [zeroAt, Formula.len, encode, List.length_cons, List.length_append,
    encodeVar_bz_length]
  omega

private theorem eval_zeroAt_aux {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    (h : WellScoped d (zeroAt v) = true)
    (a : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (zeroAt v) h a env ↔
      EvalVar v hv a env = ∅ := by
  unfold zeroAt at h ⊢
  change WellScoped (d + 1) (.m (.b .z) (liftVar v)) = true at h
  dsimp only [Eval] at h ⊢
  simp only [evalVar_liftVar_any hv]
  constructor
  · intro hno
    rw [ZFSet.eq_empty]
    intro z hz
    exact hno ⟨z, hz⟩
  · intro heq ⟨y, hy⟩
    rw [heq] at hy
    exact ZFSet.notMem_empty y hy

theorem eval_zeroAt_iff {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    (a : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (zeroAt v) (zeroAt_wellScoped hv) a env ↔
      EvalVar v hv a env = ∅ :=
  eval_zeroAt_aux hv (zeroAt_wellScoped hv) a env

/-- The formula asserting `w = v ∪ {v}` (von Neumann successor). -/
def succAt (w v : Var) : Formula :=
  allF (iffF (.m (.b .z) (liftVar w))
    (orF (.m (.b .z) (liftVar v)) (.e (.b .z) (liftVar v))))

theorem succAt_wellScoped {d : ℕ} {w v : Var}
    (hw : WellScopedVar d w = true) (hv : WellScopedVar d v = true) :
    WellScoped d (succAt w v) = true := by
  apply allF_wellScoped
  apply iffF_wellScoped
  · exact m_wellScoped (by simp [WellScopedVar, Index.toNat]) (liftVar_wellScoped hw)
  · apply orF_wellScoped
    · exact m_wellScoped (by simp [WellScopedVar, Index.toNat]) (liftVar_wellScoped hv)
    · exact e_wellScoped (by simp [WellScopedVar, Index.toNat]) (liftVar_wellScoped hv)

theorem atom_m_len (u v : Var) :
    (Formula.m u v).len = 1 + (encodeVar u).length + (encodeVar v).length := by
  simp only [Formula.len, encode, List.length_cons, List.length_append]
  omega

theorem atom_e_len (u v : Var) :
    (Formula.e u v).len = 1 + (encodeVar u).length + (encodeVar v).length := by
  simp only [Formula.len, encode, List.length_cons, List.length_append]
  omega

theorem succAt_len (w v : Var) :
    (succAt w v).len =
      2 * (3 + (encodeVar (liftVar w)).length) +
      4 * (3 + (encodeVar (liftVar v)).length) + 18 := by
  simp only [succAt, allF_len, iffF_len, orF_len, atom_m_len, atom_e_len,
    encodeVar_bz_length]
  omega
private theorem evalVar_bound_zero {M : Type u} {d : ℕ} (a y : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 1) (.b .z) = true) :
    EvalVar (.b .z) hv a (pushEnv y env) = y := by
  simp only [EvalVar]
  change pushEnv y env (0 : Fin (d + 1)) = y
  rw [pushEnv_zero]

private theorem evalVar_bound_one {M : Type u} {d : ℕ} (a y₁ y₂ : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 2) (.b (.s .z)) = true) :
    EvalVar (.b (.s .z)) hv a (pushEnv y₁ (pushEnv y₂ env)) = y₂ := by
  simp only [EvalVar]
  change pushEnv y₁ (pushEnv y₂ env) ((0 : Fin (d + 1)).succ) = y₂
  rw [pushEnv_succ]
  rw [pushEnv_zero]

private theorem evalVar_bound_two {M : Type u} {d : ℕ}
    (a y₁ y₂ y₃ : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 3) (.b (.s (.s .z))) = true) :
    EvalVar (.b (.s (.s .z))) hv a (pushEnv y₁ (pushEnv y₂ (pushEnv y₃ env))) = y₃ := by
  simp only [EvalVar]
  change pushEnv y₁ (pushEnv y₂ (pushEnv y₃ env))
    ((0 : Fin (d + 1)).succ.succ) = y₃
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_zero]

private theorem evalVar_bound_three {M : Type u} {d : ℕ}
    (a y₁ y₂ y₃ y₄ : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 4) (.b (.s (.s (.s .z)))) = true) :
    EvalVar (.b (.s (.s (.s .z)))) hv a
      (pushEnv y₁ (pushEnv y₂ (pushEnv y₃ (pushEnv y₄ env)))) = y₄ := by
  simp only [EvalVar, Index.toNat]
  change pushEnv y₁ (pushEnv y₂ (pushEnv y₃ (pushEnv y₄ env)))
    ((0 : Fin (d + 1)).succ.succ.succ) = y₄
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_zero]

private theorem eval_succAt_aux {d : ℕ} {w v : Var}
    (hw : WellScopedVar d w = true) (hv : WellScopedVar d v = true)
    (h : WellScoped d (succAt w v) = true)
    (a : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (succAt w v) h a env ↔
      EvalVar w hw a env = EvalVar v hv a env ∪ {EvalVar v hv a env} := by
  unfold succAt at h ⊢
  change WellScoped (d + 1)
      (iffF (.m (.b .z) (liftVar w))
        (orF (.m (.b .z) (liftVar v)) (.e (.b .z) (liftVar v)))) = true at h
  change Eval (fun x y : ZFSet.{u} => x ∈ y)
      (allF (iffF (.m (.b .z) (liftVar w))
        (orF (.m (.b .z) (liftVar v)) (.e (.b .z) (liftVar v)))))
      (allF_wellScoped h) a env ↔ _
  rw [eval_allF_iff (fun x y : ZFSet.{u} => x ∈ y) h a env]
  have hz : WellScopedVar (d + 1) (.b .z) = true := bound_zero_wellScoped d
  have hA : WellScoped (d + 1) (.m (.b .z) (liftVar w)) = true :=
    m_wellScoped hz (liftVar_wellScoped hw)
  have hB1 : WellScoped (d + 1) (.m (.b .z) (liftVar v)) = true :=
    m_wellScoped hz (liftVar_wellScoped hv)
  have hB2 : WellScoped (d + 1) (.e (.b .z) (liftVar v)) = true :=
    e_wellScoped hz (liftVar_wellScoped hv)
  have hB : WellScoped (d + 1)
      (orF (.m (.b .z) (liftVar v)) (.e (.b .z) (liftVar v))) = true :=
    orF_wellScoped hB1 hB2
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    have hziff := h z
    rw [eval_iffF_iff (fun x y : ZFSet.{u} => x ∈ y) hA hB] at hziff
    rw [eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) hz (liftVar_wellScoped hw)
      a (pushEnv z env)] at hziff
    rw [eval_orF_iff (fun x y : ZFSet.{u} => x ∈ y) hB1 hB2
      a (pushEnv z env)] at hziff
    rw [eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) hz (liftVar_wellScoped hv)
      a (pushEnv z env)] at hziff
    rw [eval_e_iff (fun x y : ZFSet.{u} => x ∈ y) hz (liftVar_wellScoped hv)
      a (pushEnv z env)] at hziff
    rw [evalVar_bound_zero a z env] at hziff
    rw [evalVar_liftVar_any hw, evalVar_liftVar_any hv] at hziff
    rw [ZFSet.mem_union, ZFSet.mem_singleton]
    exact hziff
  · intro heq y
    have hzmem : y ∈ EvalVar w hw a env ↔
        y ∈ EvalVar v hv a env ∨ y = EvalVar v hv a env := by
      have h := congrArg (fun s => y ∈ s) heq
      rw [ZFSet.mem_union, ZFSet.mem_singleton] at h
      exact Iff.of_eq h
    apply (eval_iffF_iff (fun x y : ZFSet.{u} => x ∈ y) hA hB
      a (pushEnv y env)).mpr
    rw [eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) hz (liftVar_wellScoped hw)
      a (pushEnv y env)]
    rw [eval_orF_iff (fun x y : ZFSet.{u} => x ∈ y) hB1 hB2
      a (pushEnv y env)]
    rw [eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) hz (liftVar_wellScoped hv)
      a (pushEnv y env)]
    rw [eval_e_iff (fun x y : ZFSet.{u} => x ∈ y) hz (liftVar_wellScoped hv)
      a (pushEnv y env)]
    rw [evalVar_bound_zero a y env]
    rw [evalVar_liftVar_any hw, evalVar_liftVar_any hv]
    exact hzmem

theorem eval_succAt_iff {d : ℕ} {w v : Var}
    (hw : WellScopedVar d w = true) (hv : WellScopedVar d v = true)
    (a : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (succAt w v) (succAt_wellScoped hw hv) a env ↔
      EvalVar w hw a env = EvalVar v hv a env ∪ {EvalVar v hv a env} :=
  eval_succAt_aux hw hv (succAt_wellScoped hw hv) a env

/-- Formula asserting that `z` is the singleton of `a`. -/
def isSingletonAt (z a : Var) : Formula :=
  allF (iffF (.m (.b .z) (liftVar z)) (.e (.b .z) (liftVar a)))

theorem isSingletonAt_wellScoped {d : ℕ} {z a : Var}
    (hz : WellScopedVar d z = true) (ha : WellScopedVar d a = true) :
    WellScoped d (isSingletonAt z a) = true := by
  apply allF_wellScoped
  apply iffF_wellScoped
  · exact m_wellScoped (bound_zero_wellScoped d) (liftVar_wellScoped hz)
  · exact e_wellScoped (bound_zero_wellScoped d) (liftVar_wellScoped ha)

theorem isSingletonAt_len (z a : Var) :
    (isSingletonAt z a).len =
      2 * (3 + (encodeVar (liftVar z)).length) +
      2 * (3 + (encodeVar (liftVar a)).length) + 10 := by
  simp only [isSingletonAt, allF_len, iffF_len, atom_m_len, atom_e_len,
    encodeVar_bz_length]

private theorem eval_isSingletonAt_aux {d : ℕ} {z a : Var}
    (hz : WellScopedVar d z = true) (ha : WellScopedVar d a = true)
    (h : WellScoped d (isSingletonAt z a) = true)
    (b : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (isSingletonAt z a) h b env ↔
      EvalVar z hz b env = {EvalVar a ha b env} := by
  unfold isSingletonAt at h ⊢
  change WellScoped (d + 1)
      (iffF (.m (.b .z) (liftVar z)) (.e (.b .z) (liftVar a))) = true at h
  change Eval (fun x y : ZFSet.{u} => x ∈ y)
      (allF (iffF (.m (.b .z) (liftVar z)) (.e (.b .z) (liftVar a))))
      (allF_wellScoped h) b env ↔ _
  rw [eval_allF_iff (fun x y : ZFSet.{u} => x ∈ y) h b env]
  have hz1 : WellScopedVar (d + 1) (.b .z) = true := bound_zero_wellScoped d
  have hA : WellScoped (d + 1) (.m (.b .z) (liftVar z)) = true :=
    m_wellScoped hz1 (liftVar_wellScoped hz)
  have hB : WellScoped (d + 1) (.e (.b .z) (liftVar a)) = true :=
    e_wellScoped hz1 (liftVar_wellScoped ha)
  constructor
  · intro hh
    apply ZFSet.ext
    intro y
    have hy := hh y
    rw [eval_iffF_iff (fun x y : ZFSet.{u} => x ∈ y) hA hB
      b (pushEnv y env)] at hy
    rw [eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) hz1 (liftVar_wellScoped hz)
      b (pushEnv y env)] at hy
    rw [eval_e_iff (fun x y : ZFSet.{u} => x ∈ y) hz1 (liftVar_wellScoped ha)
      b (pushEnv y env)] at hy
    rw [evalVar_bound_zero b y env, evalVar_liftVar_any hz,
      evalVar_liftVar_any ha] at hy
    simpa only [ZFSet.mem_singleton] using hy
  · intro heq y
    have hy : y ∈ EvalVar z hz b env ↔ y = EvalVar a ha b env := by
      have h' := congrArg (fun s => y ∈ s) heq
      rw [ZFSet.mem_singleton] at h'
      exact Iff.of_eq h'
    apply (eval_iffF_iff (fun x y : ZFSet.{u} => x ∈ y) hA hB
      b (pushEnv y env)).mpr
    rw [eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) hz1 (liftVar_wellScoped hz)
      b (pushEnv y env)]
    rw [eval_e_iff (fun x y : ZFSet.{u} => x ∈ y) hz1 (liftVar_wellScoped ha)
      b (pushEnv y env)]
    rw [evalVar_bound_zero b y env, evalVar_liftVar_any hz,
      evalVar_liftVar_any ha]
    exact hy

theorem eval_isSingletonAt_iff {d : ℕ} {z a : Var}
    (hz : WellScopedVar d z = true) (ha : WellScopedVar d a = true)
    (b : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (isSingletonAt z a) (isSingletonAt_wellScoped hz ha) b env ↔
      EvalVar z hz b env = {EvalVar a ha b env} :=
  eval_isSingletonAt_aux hz ha (isSingletonAt_wellScoped hz ha) b env

/-- Formula asserting that `z` is the unordered pair `{a,b}`. -/
def isUnorderedPairAt (z a b : Var) : Formula :=
  allF (iffF (.m (.b .z) (liftVar z))
    (orF (.e (.b .z) (liftVar a)) (.e (.b .z) (liftVar b))))

theorem isUnorderedPairAt_wellScoped {d : ℕ} {z a b : Var}
    (hz : WellScopedVar d z = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true) :
    WellScoped d (isUnorderedPairAt z a b) = true := by
  apply allF_wellScoped
  apply iffF_wellScoped
  · exact m_wellScoped (bound_zero_wellScoped d) (liftVar_wellScoped hz)
  · exact orF_wellScoped
      (e_wellScoped (bound_zero_wellScoped d) (liftVar_wellScoped ha))
      (e_wellScoped (bound_zero_wellScoped d) (liftVar_wellScoped hb))

theorem isUnorderedPairAt_len (z a b : Var) :
    (isUnorderedPairAt z a b).len =
      2 * (3 + (encodeVar (liftVar z)).length) +
      2 * (10 + (encodeVar (liftVar a)).length +
        (encodeVar (liftVar b)).length) + 10 := by
  simp only [isUnorderedPairAt, allF_len, iffF_len, orF_len, atom_m_len,
    atom_e_len, encodeVar_bz_length]
  omega

private theorem eval_isUnorderedPairAt_aux {d : ℕ} {z a b : Var}
    (hz : WellScopedVar d z = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true)
    (h : WellScoped d (isUnorderedPairAt z a b) = true)
    (q : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (isUnorderedPairAt z a b) h q env ↔
      EvalVar z hz q env =
        {EvalVar a ha q env, EvalVar b hb q env} := by
  unfold isUnorderedPairAt at h ⊢
  change WellScoped (d + 1)
      (iffF (.m (.b .z) (liftVar z))
        (orF (.e (.b .z) (liftVar a)) (.e (.b .z) (liftVar b)))) = true at h
  change Eval (fun x y : ZFSet.{u} => x ∈ y)
      (allF (iffF (.m (.b .z) (liftVar z))
        (orF (.e (.b .z) (liftVar a)) (.e (.b .z) (liftVar b)))))
      (allF_wellScoped h) q env ↔ _
  rw [eval_allF_iff (fun x y : ZFSet.{u} => x ∈ y) h q env]
  have hz1 : WellScopedVar (d + 1) (.b .z) = true := bound_zero_wellScoped d
  have hA : WellScoped (d + 1) (.m (.b .z) (liftVar z)) = true :=
    m_wellScoped hz1 (liftVar_wellScoped hz)
  have hB1 : WellScoped (d + 1) (.e (.b .z) (liftVar a)) = true :=
    e_wellScoped hz1 (liftVar_wellScoped ha)
  have hB2 : WellScoped (d + 1) (.e (.b .z) (liftVar b)) = true :=
    e_wellScoped hz1 (liftVar_wellScoped hb)
  have hB : WellScoped (d + 1)
      (orF (.e (.b .z) (liftVar a)) (.e (.b .z) (liftVar b))) = true :=
    orF_wellScoped hB1 hB2
  constructor
  · intro hh
    apply ZFSet.ext
    intro y
    have hy := hh y
    rw [eval_iffF_iff (fun x y : ZFSet.{u} => x ∈ y) hA hB
      q (pushEnv y env)] at hy
    rw [eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) hz1 (liftVar_wellScoped hz)
      q (pushEnv y env)] at hy
    rw [eval_orF_iff (fun x y : ZFSet.{u} => x ∈ y) hB1 hB2
      q (pushEnv y env)] at hy
    rw [eval_e_iff (fun x y : ZFSet.{u} => x ∈ y) hz1 (liftVar_wellScoped ha)
      q (pushEnv y env)] at hy
    rw [eval_e_iff (fun x y : ZFSet.{u} => x ∈ y) hz1 (liftVar_wellScoped hb)
      q (pushEnv y env)] at hy
    rw [evalVar_bound_zero q y env, evalVar_liftVar_any hz,
      evalVar_liftVar_any ha, evalVar_liftVar_any hb] at hy
    simpa only [ZFSet.mem_pair] using hy
  · intro heq y
    have hy : y ∈ EvalVar z hz q env ↔
        y = EvalVar a ha q env ∨ y = EvalVar b hb q env := by
      have h' := congrArg (fun s => y ∈ s) heq
      rw [ZFSet.mem_pair] at h'
      exact Iff.of_eq h'
    apply (eval_iffF_iff (fun x y : ZFSet.{u} => x ∈ y) hA hB
      q (pushEnv y env)).mpr
    rw [eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) hz1 (liftVar_wellScoped hz)
      q (pushEnv y env)]
    rw [eval_orF_iff (fun x y : ZFSet.{u} => x ∈ y) hB1 hB2
      q (pushEnv y env)]
    rw [eval_e_iff (fun x y : ZFSet.{u} => x ∈ y) hz1 (liftVar_wellScoped ha)
      q (pushEnv y env)]
    rw [eval_e_iff (fun x y : ZFSet.{u} => x ∈ y) hz1 (liftVar_wellScoped hb)
      q (pushEnv y env)]
    rw [evalVar_bound_zero q y env, evalVar_liftVar_any hz,
      evalVar_liftVar_any ha, evalVar_liftVar_any hb]
    exact hy

theorem eval_isUnorderedPairAt_iff {d : ℕ} {z a b : Var}
    (hz : WellScopedVar d z = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true)
    (q : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (isUnorderedPairAt z a b) (isUnorderedPairAt_wellScoped hz ha hb) q env ↔
      EvalVar z hz q env =
        {EvalVar a ha q env, EvalVar b hb q env} :=
  eval_isUnorderedPairAt_aux hz ha hb
    (isUnorderedPairAt_wellScoped hz ha hb) q env

/-- Kuratowski ordered-pair template: `p = {{a},{a,b}}`. -/
def isPairAt (p a b : Var) : Formula :=
  allF (iffF (.m (.b .z) (liftVar p))
    (orF (isSingletonAt (.b .z) (liftVar a))
      (isUnorderedPairAt (.b .z) (liftVar a) (liftVar b))))

theorem isPairAt_wellScoped {d : ℕ} {p a b : Var}
    (hp : WellScopedVar d p = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true) :
    WellScoped d (isPairAt p a b) = true := by
  apply allF_wellScoped
  apply iffF_wellScoped
  · exact m_wellScoped (bound_zero_wellScoped d) (liftVar_wellScoped hp)
  · apply orF_wellScoped
    · exact isSingletonAt_wellScoped (bound_zero_wellScoped d)
        (liftVar_wellScoped ha)
    · exact isUnorderedPairAt_wellScoped (bound_zero_wellScoped d)
        (liftVar_wellScoped ha) (liftVar_wellScoped hb)

theorem isPairAt_len (p a b : Var) :
    (isPairAt p a b).len =
      2 * (3 + (encodeVar (liftVar p)).length) +
      2 * ((isSingletonAt (.b .z) (liftVar a)).len +
        (isUnorderedPairAt (.b .z) (liftVar a) (liftVar b)).len) + 18 := by
  simp only [isPairAt, allF_len, iffF_len, orF_len, atom_m_len,
    encodeVar_bz_length, isSingletonAt_len, isUnorderedPairAt_len]
  omega

private theorem eval_isPairAt_aux {d : ℕ} {p a b : Var}
    (hp : WellScopedVar d p = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true)
    (h : WellScoped d (isPairAt p a b) = true)
    (q : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (isPairAt p a b) h q env ↔
      EvalVar p hp q env =
        ZFSet.pair (EvalVar a ha q env) (EvalVar b hb q env) := by
  unfold isPairAt at h ⊢
  change WellScoped (d + 1)
      (iffF (.m (.b .z) (liftVar p))
        (orF (isSingletonAt (.b .z) (liftVar a))
          (isUnorderedPairAt (.b .z) (liftVar a) (liftVar b)))) = true at h
  change Eval (fun x y : ZFSet.{u} => x ∈ y)
      (allF (iffF (.m (.b .z) (liftVar p))
        (orF (isSingletonAt (.b .z) (liftVar a))
          (isUnorderedPairAt (.b .z) (liftVar a) (liftVar b)))))
      (allF_wellScoped h) q env ↔ _
  rw [eval_allF_iff (fun x y : ZFSet.{u} => x ∈ y) h q env]
  have hz1 : WellScopedVar (d + 1) (.b .z) = true := bound_zero_wellScoped d
  have hA : WellScoped (d + 1) (.m (.b .z) (liftVar p)) = true :=
    m_wellScoped hz1 (liftVar_wellScoped hp)
  have hB1 : WellScoped (d + 1) (isSingletonAt (.b .z) (liftVar a)) = true :=
    isSingletonAt_wellScoped hz1 (liftVar_wellScoped ha)
  have hB2 : WellScoped (d + 1)
      (isUnorderedPairAt (.b .z) (liftVar a) (liftVar b)) = true :=
    isUnorderedPairAt_wellScoped hz1 (liftVar_wellScoped ha) (liftVar_wellScoped hb)
  have hB : WellScoped (d + 1)
      (orF (isSingletonAt (.b .z) (liftVar a))
        (isUnorderedPairAt (.b .z) (liftVar a) (liftVar b))) = true :=
    orF_wellScoped hB1 hB2
  have hliftZ : WellScopedVar (d + 1) (.b .z) = true := hz1
  constructor
  · intro hh
    apply ZFSet.ext
    intro y
    have hy := hh y
    rw [eval_iffF_iff (fun x y : ZFSet.{u} => x ∈ y) hA hB
      q (pushEnv y env)] at hy
    rw [eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) hz1 (liftVar_wellScoped hp)
      q (pushEnv y env)] at hy
    rw [eval_orF_iff (fun x y : ZFSet.{u} => x ∈ y) hB1 hB2
      q (pushEnv y env)] at hy
    rw [eval_isSingletonAt_aux hz1 (liftVar_wellScoped ha) hB1
      q (pushEnv y env)] at hy
    rw [eval_isUnorderedPairAt_aux hz1 (liftVar_wellScoped ha)
      (liftVar_wellScoped hb) hB2 q (pushEnv y env)] at hy
    rw [evalVar_bound_zero q y env, evalVar_liftVar_any hp,
      evalVar_liftVar_any ha, evalVar_liftVar_any hb] at hy
    rw [ZFSet.pair, ZFSet.mem_pair]
    exact hy
  · intro heq y
    have hy : y ∈ EvalVar p hp q env ↔ y = {EvalVar a ha q env} ∨
        y = {EvalVar a ha q env, EvalVar b hb q env} := by
      have h' := congrArg (fun s => y ∈ s) heq
      rw [ZFSet.pair, ZFSet.mem_pair] at h'
      exact Iff.of_eq h'
    apply (eval_iffF_iff (fun x y : ZFSet.{u} => x ∈ y) hA hB
      q (pushEnv y env)).mpr
    rw [eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) hz1 (liftVar_wellScoped hp)
      q (pushEnv y env)]
    rw [eval_orF_iff (fun x y : ZFSet.{u} => x ∈ y) hB1 hB2
      q (pushEnv y env)]
    rw [eval_isSingletonAt_aux hz1 (liftVar_wellScoped ha) hB1
      q (pushEnv y env)]
    rw [eval_isUnorderedPairAt_aux hz1 (liftVar_wellScoped ha)
      (liftVar_wellScoped hb) hB2 q (pushEnv y env)]
    rw [evalVar_bound_zero q y env, evalVar_liftVar_any hp,
      evalVar_liftVar_any ha, evalVar_liftVar_any hb]
    exact hy

theorem eval_isPairAt_iff {d : ℕ} {p a b : Var}
    (hp : WellScopedVar d p = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true)
    (q : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (isPairAt p a b) (isPairAt_wellScoped hp ha hb) q env ↔
      EvalVar p hp q env =
        ZFSet.pair (EvalVar a ha q env) (EvalVar b hb q env) :=
  eval_isPairAt_aux hp ha hb (isPairAt_wellScoped hp ha hb) q env

/-- Formula asserting that the ordered pair of `a` and `b` belongs to `F`. -/
def pairMemAt (F a b : Var) : Formula :=
  .q (.c (.m (.b .z) (liftVar F))
    (isPairAt (.b .z) (liftVar a) (liftVar b)))

theorem eval_pairMemAt_aux {d : ℕ} {F a b : Var}
    (hF : WellScopedVar d F = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true)
    (h : WellScoped d (pairMemAt F a b) = true)
    (q : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (pairMemAt F a b) h q env ↔
      ZFSet.pair (EvalVar a ha q env) (EvalVar b hb q env) ∈ EvalVar F hF q env := by
  unfold pairMemAt at h ⊢
  change WellScoped (d + 1)
      (.c (.m (.b .z) (liftVar F))
        (isPairAt (.b .z) (liftVar a) (liftVar b))) = true at h
  dsimp only [Eval] at h ⊢
  have hz : WellScopedVar (d + 1) (.b .z) = true := bound_zero_wellScoped d
  have hM : WellScoped (d + 1) (.m (.b .z) (liftVar F)) = true :=
    m_wellScoped hz (liftVar_wellScoped hF)
  have hP : WellScoped (d + 1)
      (isPairAt (.b .z) (liftVar a) (liftVar b)) = true :=
    isPairAt_wellScoped hz (liftVar_wellScoped ha) (liftVar_wellScoped hb)
  constructor
  · rintro ⟨p, hp⟩
    have h1 := hp.1
    have h2 := hp.2
    rw [evalVar_bound_zero q p env, evalVar_liftVar_any hF] at h1
    change Eval (fun x y : ZFSet.{u} => x ∈ y)
      (isPairAt (.b .z) (liftVar a) (liftVar b)) hP q (pushEnv p env) at h2
    rw [show Eval (fun x y : ZFSet.{u} => x ∈ y)
        (isPairAt (.b .z) (liftVar a) (liftVar b)) hP q (pushEnv p env) ↔
        EvalVar (.b .z) hz q (pushEnv p env) =
          ZFSet.pair (EvalVar (liftVar a) (liftVar_wellScoped ha) q (pushEnv p env))
            (EvalVar (liftVar b) (liftVar_wellScoped hb) q (pushEnv p env)) from
      eval_isPairAt_aux hz (liftVar_wellScoped ha) (liftVar_wellScoped hb)
        hP q (pushEnv p env)] at h2
    rw [evalVar_bound_zero q p env, evalVar_liftVar_any ha,
      evalVar_liftVar_any hb] at h2
    rw [← h2]
    exact h1
  · intro hmem
    refine ⟨ZFSet.pair (EvalVar a ha q env) (EvalVar b hb q env), ?_⟩
    constructor
    · rw [evalVar_bound_zero q _ env, evalVar_liftVar_any hF]
      exact hmem
    · change Eval (fun x y : ZFSet.{u} => x ∈ y)
        (isPairAt (.b .z) (liftVar a) (liftVar b)) hP q
        (pushEnv (ZFSet.pair (EvalVar a ha q env) (EvalVar b hb q env)) env)
      rw [show Eval (fun x y : ZFSet.{u} => x ∈ y)
          (isPairAt (.b .z) (liftVar a) (liftVar b)) hP q
          (pushEnv (ZFSet.pair (EvalVar a ha q env) (EvalVar b hb q env)) env) ↔
          EvalVar (.b .z) hz q
              (pushEnv (ZFSet.pair (EvalVar a ha q env) (EvalVar b hb q env)) env) =
            ZFSet.pair (EvalVar (liftVar a) (liftVar_wellScoped ha) q
                (pushEnv (ZFSet.pair (EvalVar a ha q env) (EvalVar b hb q env)) env))
              (EvalVar (liftVar b) (liftVar_wellScoped hb) q
                (pushEnv (ZFSet.pair (EvalVar a ha q env) (EvalVar b hb q env)) env)) from
        eval_isPairAt_aux hz (liftVar_wellScoped ha) (liftVar_wellScoped hb)
          hP q _]
      rw [evalVar_bound_zero q _ env, evalVar_liftVar_any ha,
        evalVar_liftVar_any hb]

theorem pairMemAt_wellScoped {d : ℕ} {F a b : Var}
    (hF : WellScopedVar d F = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true) :
    WellScoped d (pairMemAt F a b) = true := by
  unfold pairMemAt
  exact andF_wellScoped
    (m_wellScoped (bound_zero_wellScoped d) (liftVar_wellScoped hF))
    (isPairAt_wellScoped (bound_zero_wellScoped d)
      (liftVar_wellScoped ha) (liftVar_wellScoped hb))

theorem eval_pairMemAt_iff {d : ℕ} {F a b : Var}
    (hF : WellScopedVar d F = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true)
    (q : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (pairMemAt F a b)
        (pairMemAt_wellScoped hF ha hb) q env ↔
      ZFSet.pair (EvalVar a ha q env) (EvalVar b hb q env) ∈ EvalVar F hF q env :=
  eval_pairMemAt_aux hF ha hb (pairMemAt_wellScoped hF ha hb) q env

/-- Formula asserting that `F` contains a pair whose first component is `a`. -/
def pairMemSomeAt (F a : Var) : Formula :=
  .q (pairMemAt (liftVar F) (liftVar a) (.b .z))

theorem pairMemSomeAt_wellScoped {d : ℕ} {F a : Var}
    (hF : WellScopedVar d F = true) (ha : WellScopedVar d a = true) :
    WellScoped d (pairMemSomeAt F a) = true := by
  unfold pairMemSomeAt
  exact pairMemAt_wellScoped (d := d + 1)
    (liftVar_wellScoped hF) (liftVar_wellScoped ha) (bound_zero_wellScoped d)

theorem eval_pairMemSomeAt_iff {d : ℕ} {F a : Var}
    (hF : WellScopedVar d F = true) (ha : WellScopedVar d a = true)
    (q : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (pairMemSomeAt F a)
        (pairMemSomeAt_wellScoped hF ha) q env ↔
      ∃ z : ZFSet.{u}, ZFSet.pair (EvalVar a ha q env) z ∈ EvalVar F hF q env := by
  unfold pairMemSomeAt
  dsimp only [Eval]
  apply exists_congr
  intro z
  change Eval (fun x y : ZFSet.{u} => x ∈ y)
      (pairMemAt (liftVar F) (liftVar a) (.b .z))
      (pairMemAt_wellScoped (liftVar_wellScoped hF) (liftVar_wellScoped ha)
        (bound_zero_wellScoped d)) q (pushEnv z env) ↔
    ZFSet.pair (EvalVar a ha q env) z ∈ EvalVar F hF q env
  rw [eval_pairMemAt_iff (liftVar_wellScoped hF) (liftVar_wellScoped ha)
    (bound_zero_wellScoped d) q (pushEnv z env)]
  rw [evalVar_bound_zero q z env, evalVar_liftVar_any hF,
    evalVar_liftVar_any ha]

/-- Iterated lifting of a variable. -/
def liftVarPow : ℕ → Var → Var
  | 0, v => v
  | n + 1, v => liftVar (liftVarPow n v)

theorem liftVarPow_wellScoped {d : ℕ} {v : Var}
    (h : WellScopedVar d v = true) (n : ℕ) :
    WellScopedVar (d + n) (liftVarPow n v) = true := by
  induction n with
  | zero => simpa [liftVarPow] using h
  | succ n ih =>
      simpa only [liftVarPow, Nat.add_succ] using liftVar_wellScoped ih

private theorem evalVar_liftVar_two {M : Type u} {d : ℕ} {v : Var}
    (h : WellScopedVar d v = true)
    (hv2 : WellScopedVar (d + 2) (liftVarPow 2 v) = true)
    (a : M) (y₁ y₂ : M) (env : Fin d → M) :
    EvalVar (liftVarPow 2 v) hv2 a (pushEnv y₁ (pushEnv y₂ env)) =
      EvalVar v h a env := by
  change EvalVar (liftVar (liftVarPow 1 v)) hv2 a
    (pushEnv y₁ (pushEnv y₂ env)) = EvalVar v h a env
  rw [evalVar_liftVar_any (liftVarPow_wellScoped h 1) hv2]
  exact evalVar_liftVar_any h (liftVarPow_wellScoped h 1) a y₂ env

private theorem evalVar_liftVar_three {M : Type u} {d : ℕ} {v : Var}
    (h : WellScopedVar d v = true)
    (hv3 : WellScopedVar (d + 3) (liftVarPow 3 v) = true)
    (a : M) (y₁ y₂ y₃ : M) (env : Fin d → M) :
    EvalVar (liftVarPow 3 v) hv3 a (pushEnv y₁ (pushEnv y₂ (pushEnv y₃ env))) =
      EvalVar v h a env := by
  change EvalVar (liftVar (liftVarPow 2 v)) hv3 a
    (pushEnv y₁ (pushEnv y₂ (pushEnv y₃ env))) = EvalVar v h a env
  rw [evalVar_liftVar_any (liftVarPow_wellScoped h 2) hv3]
  exact evalVar_liftVar_two h (liftVarPow_wellScoped h 2) a y₂ y₃ env

private theorem evalVar_liftVar_four {M : Type u} {d : ℕ} {v : Var}
    (h : WellScopedVar d v = true)
    (hv4 : WellScopedVar (d + 4) (liftVarPow 4 v) = true)
    (a : M) (y₁ y₂ y₃ y₄ : M) (env : Fin d → M) :
    EvalVar (liftVarPow 4 v) hv4 a
        (pushEnv y₁ (pushEnv y₂ (pushEnv y₃ (pushEnv y₄ env)))) =
      EvalVar v h a env := by
  change EvalVar (liftVar (liftVarPow 3 v)) hv4 a
    (pushEnv y₁ (pushEnv y₂ (pushEnv y₃ (pushEnv y₄ env)))) = EvalVar v h a env
  rw [evalVar_liftVar_any (liftVarPow_wellScoped h 3) hv4]
  exact evalVar_liftVar_three h (liftVarPow_wellScoped h 3) a y₂ y₃ y₄ env

/-- Domain totality of a functional graph on `y ∪ {y}`. -/
def graphDomainAt (F y : Var) : Formula :=
  allF (impF
    (orF (.m (.b .z) (liftVar y)) (.e (.b .z) (liftVar y)))
    (pairMemSomeAt (liftVar F) (.b .z)))

/-- Uniqueness of values of a functional graph. -/
def graphUniqueAt (F : Var) : Formula :=
  allF (allF (allF
    (impF
      (pairMemAt (liftVarPow 3 F) (.b (.s (.s .z))) (.b (.s .z)))
      (impF
        (pairMemAt (liftVarPow 3 F) (.b (.s (.s .z))) (.b .z))
        (.e (.b (.s .z)) (.b .z))))))

/-- The base clause: the graph maps the empty ordinal to `y`. -/
def graphBaseAt (F y : Var) : Formula :=
  .q (.c (zeroAt (.b .z))
    (pairMemAt (liftVar F) (.b .z) (liftVar y)))

/-- The successor step clause for the recursion `z ↦ z ∪ {z}`. -/
def graphStepAt (F y : Var) : Formula :=
  allF (allF (allF (allF
    (impF
      (.c
        (.c
          (.c
            (.m (.b (.s (.s (.s .z)))) (liftVarPow 4 y))
            (pairMemAt (liftVarPow 4 F) (.b (.s (.s (.s .z)))) (.b (.s (.s .z)))))
          (succAt (.b (.s .z)) (.b (.s (.s .z)))))
        (succAt (.b .z) (.b (.s (.s (.s .z))))))
      (pairMemAt (liftVarPow 4 F) (.b .z) (.b (.s .z)))))))

theorem graphDomainAt_wellScoped {d : ℕ} {F y : Var}
    (hF : WellScopedVar d F = true) (hy : WellScopedVar d y = true) :
    WellScoped d (graphDomainAt F y) = true := by
  unfold graphDomainAt
  apply allF_wellScoped
  apply impF_wellScoped
  · apply orF_wellScoped
    · exact m_wellScoped (bound_zero_wellScoped d) (liftVar_wellScoped hy)
    · exact e_wellScoped (bound_zero_wellScoped d) (liftVar_wellScoped hy)
  · exact pairMemSomeAt_wellScoped (liftVar_wellScoped hF) (bound_zero_wellScoped d)

theorem graphUniqueAt_wellScoped {d : ℕ} {F : Var}
    (hF : WellScopedVar d F = true) :
    WellScoped d (graphUniqueAt F) = true := by
  unfold graphUniqueAt
  apply allF_wellScoped
  apply allF_wellScoped
  apply allF_wellScoped
  apply impF_wellScoped
  · exact pairMemAt_wellScoped (liftVarPow_wellScoped hF 3)
      (by simp [WellScopedVar, Index.toNat]) (by simp [WellScopedVar, Index.toNat])
  · apply impF_wellScoped
    · exact pairMemAt_wellScoped (liftVarPow_wellScoped hF 3)
        (by simp [WellScopedVar, Index.toNat]) (by simp [WellScopedVar, Index.toNat])
    · exact e_wellScoped (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])

theorem graphBaseAt_wellScoped {d : ℕ} {F y : Var}
    (hF : WellScopedVar d F = true) (hy : WellScopedVar d y = true) :
    WellScoped d (graphBaseAt F y) = true := by
  unfold graphBaseAt
  apply andF_wellScoped
  · exact zeroAt_wellScoped (bound_zero_wellScoped d)
  · exact pairMemAt_wellScoped (liftVar_wellScoped hF)
      (bound_zero_wellScoped d) (liftVar_wellScoped hy)

theorem graphStepAt_wellScoped {d : ℕ} {F y : Var}
    (hF : WellScopedVar d F = true) (hy : WellScopedVar d y = true) :
    WellScoped d (graphStepAt F y) = true := by
  unfold graphStepAt
  apply allF_wellScoped
  apply allF_wellScoped
  apply allF_wellScoped
  apply allF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · apply andF_wellScoped
      · apply andF_wellScoped
        · exact m_wellScoped (by simp [WellScopedVar, Index.toNat])
            (liftVarPow_wellScoped hy 4)
        · exact pairMemAt_wellScoped (liftVarPow_wellScoped hF 4)
            (by simp [WellScopedVar, Index.toNat])
            (by simp [WellScopedVar, Index.toNat])
      · exact succAt_wellScoped (by simp [WellScopedVar, Index.toNat])
          (by simp [WellScopedVar, Index.toNat])
    · exact succAt_wellScoped (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
  · exact pairMemAt_wellScoped (liftVarPow_wellScoped hF 4)
      (by simp [WellScopedVar, Index.toNat]) (by simp [WellScopedVar, Index.toNat])

theorem eval_graphDomainAt_aux {d : ℕ} {F y : Var}
    (hF : WellScopedVar d F = true) (hy : WellScopedVar d y = true)
    (h : WellScoped d (graphDomainAt F y) = true)
    (q : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (graphDomainAt F y) h q env ↔
      ∀ i : ZFSet.{u}, i ∈ EvalVar y hy q env ∨ i = EvalVar y hy q env →
        ∃ z : ZFSet.{u}, ZFSet.pair i z ∈ EvalVar F hF q env := by
  unfold graphDomainAt at h ⊢
  change WellScoped (d + 1)
      (impF (orF (.m (.b .z) (liftVar y)) (.e (.b .z) (liftVar y)))
        (pairMemSomeAt (liftVar F) (.b .z))) = true at h
  change Eval (fun x y : ZFSet.{u} => x ∈ y)
      (allF (impF (orF (.m (.b .z) (liftVar y)) (.e (.b .z) (liftVar y)))
        (pairMemSomeAt (liftVar F) (.b .z))))
      (allF_wellScoped h) q env ↔ _
  rw [eval_allF_iff (fun x y : ZFSet.{u} => x ∈ y) h q env]
  have hz : WellScopedVar (d + 1) (.b .z) = true := bound_zero_wellScoped d
  have hAm : WellScoped (d + 1) (.m (.b .z) (liftVar y)) = true :=
    m_wellScoped hz (liftVar_wellScoped hy)
  have hAe : WellScoped (d + 1) (.e (.b .z) (liftVar y)) = true :=
    e_wellScoped hz (liftVar_wellScoped hy)
  have hA : WellScoped (d + 1)
      (orF (.m (.b .z) (liftVar y)) (.e (.b .z) (liftVar y))) = true :=
    orF_wellScoped hAm hAe
  have hB : WellScoped (d + 1) (pairMemSomeAt (liftVar F) (.b .z)) = true :=
    pairMemSomeAt_wellScoped (liftVar_wellScoped hF) hz
  constructor
  · intro hh i hi
    have hbody := hh i
    rw [eval_impF_iff (fun x y : ZFSet.{u} => x ∈ y) hA hB
      q (pushEnv i env)] at hbody
    have hAi : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (orF (.m (.b .z) (liftVar y)) (.e (.b .z) (liftVar y))) hA
        q (pushEnv i env) := by
      apply (eval_orF_iff (fun x y : ZFSet.{u} => x ∈ y) hAm hAe
        q (pushEnv i env)).mpr
      rcases hi with hi | hi
      · apply Or.inl
        rw [eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) hz (liftVar_wellScoped hy)
          q (pushEnv i env)]
        rw [evalVar_bound_zero q i env, evalVar_liftVar_any hy]
        exact hi
      · apply Or.inr
        rw [eval_e_iff (fun x y : ZFSet.{u} => x ∈ y) hz (liftVar_wellScoped hy)
          q (pushEnv i env)]
        rw [evalVar_bound_zero q i env, evalVar_liftVar_any hy]
        exact hi
    have hBi := hbody hAi
    rw [eval_pairMemSomeAt_iff (liftVar_wellScoped hF) hz
      q (pushEnv i env)] at hBi
    rw [evalVar_bound_zero q i env, evalVar_liftVar_any hF] at hBi
    exact hBi
  · intro hpred i
    rw [eval_impF_iff (fun x y : ZFSet.{u} => x ∈ y) hA hB q (pushEnv i env)]
    intro hAi
    have hi : i ∈ EvalVar y hy q env ∨ i = EvalVar y hy q env := by
      have hAi' := (eval_orF_iff (fun x y : ZFSet.{u} => x ∈ y) hAm hAe
        q (pushEnv i env)).mp hAi
      rcases hAi' with hleft | hright
      · apply Or.inl
        rw [eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) hz (liftVar_wellScoped hy)
          q (pushEnv i env)] at hleft
        rw [evalVar_bound_zero q i env, evalVar_liftVar_any hy] at hleft
        exact hleft
      · apply Or.inr
        rw [eval_e_iff (fun x y : ZFSet.{u} => x ∈ y) hz (liftVar_wellScoped hy)
          q (pushEnv i env)] at hright
        rw [evalVar_bound_zero q i env, evalVar_liftVar_any hy] at hright
        exact hright
    rw [eval_pairMemSomeAt_iff (liftVar_wellScoped hF) hz q (pushEnv i env)]
    rw [evalVar_bound_zero q i env, evalVar_liftVar_any hF]
    exact hpred i hi

theorem eval_graphUniqueAt_aux {d : ℕ} {F : Var}
    (hF : WellScopedVar d F = true)
    (h : WellScoped d (graphUniqueAt F) = true)
    (q : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (graphUniqueAt F) h q env ↔
      ∀ i z w : ZFSet.{u},
        ZFSet.pair i z ∈ EvalVar F hF q env →
        ZFSet.pair i w ∈ EvalVar F hF q env → z = w := by
  unfold graphUniqueAt at h ⊢
  change WellScoped (d + 3)
      (impF
        (pairMemAt (liftVarPow 3 F) (.b (.s (.s .z))) (.b (.s .z)))
        (impF
          (pairMemAt (liftVarPow 3 F) (.b (.s (.s .z))) (.b .z))
          (.e (.b (.s .z)) (.b .z)))) = true at h
  change Eval (fun x y : ZFSet.{u} => x ∈ y)
      (allF (allF (allF
        (impF
          (pairMemAt (liftVarPow 3 F) (.b (.s (.s .z))) (.b (.s .z)))
          (impF
            (pairMemAt (liftVarPow 3 F) (.b (.s (.s .z))) (.b .z))
            (.e (.b (.s .z)) (.b .z)))))))
      (allF_wellScoped (allF_wellScoped (allF_wellScoped h))) q env ↔ _
  rw [eval_allF_iff (fun x y : ZFSet.{u} => x ∈ y)
    (allF_wellScoped (allF_wellScoped h)) q env]
  have hFi : WellScopedVar (d + 3) (liftVarPow 3 F) = true :=
    liftVarPow_wellScoped hF 3
  have hI : WellScopedVar (d + 3) (.b (.s (.s .z))) = true := by
    simp [WellScopedVar, Index.toNat]
  have hZ : WellScopedVar (d + 3) (.b (.s .z)) = true := by
    simp [WellScopedVar, Index.toNat]
  have hW : WellScopedVar (d + 3) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hA : WellScoped (d + 3)
      (pairMemAt (liftVarPow 3 F) (.b (.s (.s .z))) (.b (.s .z))) = true :=
    pairMemAt_wellScoped hFi hI hZ
  have hB1 : WellScoped (d + 3)
      (pairMemAt (liftVarPow 3 F) (.b (.s (.s .z))) (.b .z)) = true :=
    pairMemAt_wellScoped hFi hI hW
  have hB2 : WellScoped (d + 3) (.e (.b (.s .z)) (.b .z)) = true :=
    e_wellScoped hZ hW
  have hB : WellScoped (d + 3)
      (impF (pairMemAt (liftVarPow 3 F) (.b (.s (.s .z))) (.b .z))
        (.e (.b (.s .z)) (.b .z))) = true :=
    impF_wellScoped hB1 hB2
  constructor
  · intro hh i z w hiz hiw
    have hi := hh i
    rw [eval_allF_iff (fun x y : ZFSet.{u} => x ∈ y)
      (allF_wellScoped h) q (pushEnv i env)] at hi
    have hzi := hi z
    rw [eval_allF_iff (fun x y : ZFSet.{u} => x ∈ y)
      h q (pushEnv z (pushEnv i env))] at hzi
    have hwi := hzi w
    let stk : Fin (d + 3) → ZFSet.{u} := pushEnv w (pushEnv z (pushEnv i env))
    have hizE : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (pairMemAt (liftVarPow 3 F) (.b (.s (.s .z))) (.b (.s .z))) hA q stk := by
      apply (eval_pairMemAt_aux hFi hI hZ hA q stk).mpr
      rw [evalVar_bound_two q w z i env,
        evalVar_bound_one q w z (pushEnv i env),
        evalVar_liftVar_three hF hFi]
      exact hiz
    have hiwE : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (pairMemAt (liftVarPow 3 F) (.b (.s (.s .z))) (.b .z)) hB1 q stk := by
      apply (eval_pairMemAt_aux hFi hI hW hB1 q stk).mpr
      rw [evalVar_bound_two q w z i env,
        evalVar_bound_zero q w (pushEnv z (pushEnv i env)),
        evalVar_liftVar_three hF hFi]
      exact hiw
    have hwi' := hwi
    change Eval (fun x y : ZFSet.{u} => x ∈ y)
      (impF
        (pairMemAt (liftVarPow 3 F) (.b (.s (.s .z))) (.b (.s .z)))
        (impF
          (pairMemAt (liftVarPow 3 F) (.b (.s (.s .z))) (.b .z))
          (.e (.b (.s .z)) (.b .z)))) h
      q (pushEnv w (pushEnv z (pushEnv i env))) at hwi'
    rw [eval_impF_iff (fun x y : ZFSet.{u} => x ∈ y) hA hB q stk] at hwi'
    have hinner := hwi' hizE
    rw [eval_impF_iff (fun x y : ZFSet.{u} => x ∈ y) hB1 hB2 q stk] at hinner
    have heq := hinner hiwE
    change EvalVar (.b (.s .z)) hZ q stk = EvalVar (.b .z) hW q stk at heq
    rw [evalVar_bound_one q w z (pushEnv i env),
      evalVar_bound_zero q w (pushEnv z (pushEnv i env))] at heq
    exact heq
  · intro hpred i
    rw [eval_allF_iff (fun x y : ZFSet.{u} => x ∈ y)
      (allF_wellScoped h) q (pushEnv i env)]
    intro z
    rw [eval_allF_iff (fun x y : ZFSet.{u} => x ∈ y)
      h q (pushEnv z (pushEnv i env))]
    intro w
    let stk : Fin (d + 3) → ZFSet.{u} := pushEnv w (pushEnv z (pushEnv i env))
    rw [eval_impF_iff (fun x y : ZFSet.{u} => x ∈ y) hA hB q stk]
    intro hizE
    rw [eval_impF_iff (fun x y : ZFSet.{u} => x ∈ y) hB1 hB2 q stk]
    intro hiwE
    have hiz : ZFSet.pair i z ∈ EvalVar F hF q env := by
      have h' := (eval_pairMemAt_aux hFi hI hZ hA q stk).mp hizE
      rw [evalVar_bound_two q w z i env,
        evalVar_bound_one q w z (pushEnv i env),
        evalVar_liftVar_three hF hFi] at h'
      exact h'
    have hiw : ZFSet.pair i w ∈ EvalVar F hF q env := by
      have h' := (eval_pairMemAt_aux hFi hI hW hB1 q stk).mp hiwE
      rw [evalVar_bound_two q w z i env,
        evalVar_bound_zero q w (pushEnv z (pushEnv i env)),
        evalVar_liftVar_three hF hFi] at h'
      exact h'
    have hzw : z = w := hpred i z w hiz hiw
    change EvalVar (.b (.s .z)) hZ q stk = EvalVar (.b .z) hW q stk
    rw [evalVar_bound_one q w z (pushEnv i env),
      evalVar_bound_zero q w (pushEnv z (pushEnv i env))]
    exact hzw

theorem eval_graphBaseAt_aux {d : ℕ} {F y : Var}
    (hF : WellScopedVar d F = true) (hy : WellScopedVar d y = true)
    (h : WellScoped d (graphBaseAt F y) = true)
    (q : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (graphBaseAt F y) h q env ↔
      ∃ i : ZFSet.{u}, i = ∅ ∧
        ZFSet.pair i (EvalVar y hy q env) ∈ EvalVar F hF q env := by
  unfold graphBaseAt at h ⊢
  change WellScoped (d + 1)
      (.c (zeroAt (.b .z)) (pairMemAt (liftVar F) (.b .z) (liftVar y))) = true at h
  dsimp only [Eval] at h ⊢
  apply exists_congr
  intro i
  have hz : WellScopedVar (d + 1) (.b .z) = true := bound_zero_wellScoped d
  have hZ : WellScoped (d + 1) (zeroAt (.b .z)) = true := zeroAt_wellScoped hz
  have hF1 : WellScopedVar (d + 1) (liftVar F) = true := liftVar_wellScoped hF
  have hY1 : WellScopedVar (d + 1) (liftVar y) = true := liftVar_wellScoped hy
  have hP : WellScoped (d + 1) (pairMemAt (liftVar F) (.b .z) (liftVar y)) = true :=
    pairMemAt_wellScoped hF1 hz hY1
  change Eval (fun x y : ZFSet.{u} => x ∈ y) (zeroAt (.b .z)) hZ q (pushEnv i env) ∧
      Eval (fun x y : ZFSet.{u} => x ∈ y)
        (pairMemAt (liftVar F) (.b .z) (liftVar y)) hP q (pushEnv i env) ↔
    EvalVar (.b .z) hz q (pushEnv i env) = ∅ ∧
      ZFSet.pair (EvalVar (.b .z) hz q (pushEnv i env)) (EvalVar y hy q env) ∈
        EvalVar F hF q env
  rw [show Eval (fun x y : ZFSet.{u} => x ∈ y) (zeroAt (.b .z)) hZ q (pushEnv i env) ↔
      EvalVar (.b .z) hz q (pushEnv i env) = ∅ from
    eval_zeroAt_aux hz hZ q (pushEnv i env)]
  rw [show Eval (fun x y : ZFSet.{u} => x ∈ y)
        (pairMemAt (liftVar F) (.b .z) (liftVar y)) hP q (pushEnv i env) ↔
      ZFSet.pair (EvalVar (.b .z) hz q (pushEnv i env))
        (EvalVar (liftVar y) hY1 q (pushEnv i env)) ∈
          EvalVar (liftVar F) hF1 q (pushEnv i env) from
    eval_pairMemAt_aux hF1 hz hY1 hP q (pushEnv i env)]
  rw [evalVar_bound_zero q i env, evalVar_liftVar_any hy, evalVar_liftVar_any hF]

set_option linter.longDeclaration false in
theorem eval_graphStepAt_aux {d : ℕ} {F y : Var}
    (hF : WellScopedVar d F = true) (hy : WellScopedVar d y = true)
    (h : WellScoped d (graphStepAt F y) = true)
    (q : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (graphStepAt F y) h q env ↔
      ∀ i z w j : ZFSet.{u}, i ∈ EvalVar y hy q env →
        ZFSet.pair i z ∈ EvalVar F hF q env →
        w = z ∪ {z} → j = i ∪ {i} →
        ZFSet.pair j w ∈ EvalVar F hF q env := by
  unfold graphStepAt at h ⊢
  change WellScoped (d + 4)
      (impF
        (.c
          (.c
            (.c
              (.m (.b (.s (.s (.s .z)))) (liftVarPow 4 y))
              (pairMemAt (liftVarPow 4 F) (.b (.s (.s (.s .z)))) (.b (.s (.s .z)))))
            (succAt (.b (.s .z)) (.b (.s (.s .z)))))
          (succAt (.b .z) (.b (.s (.s (.s .z))))))
        (pairMemAt (liftVarPow 4 F) (.b .z) (.b (.s .z)))) = true at h
  change Eval (fun x y : ZFSet.{u} => x ∈ y)
      (allF (allF (allF (allF
        (impF
          (.c
            (.c
              (.c
                (.m (.b (.s (.s (.s .z)))) (liftVarPow 4 y))
                (pairMemAt (liftVarPow 4 F) (.b (.s (.s (.s .z)))) (.b (.s (.s .z)))))
              (succAt (.b (.s .z)) (.b (.s (.s .z)))))
            (succAt (.b .z) (.b (.s (.s (.s .z))))))
          (pairMemAt (liftVarPow 4 F) (.b .z) (.b (.s .z))))))))
      (allF_wellScoped (allF_wellScoped (allF_wellScoped (allF_wellScoped h))))
      q env ↔ _
  rw [eval_allF_iff (fun x y : ZFSet.{u} => x ∈ y)
    (allF_wellScoped (allF_wellScoped (allF_wellScoped h))) q env]
  have hz3 : WellScopedVar (d + 4) (.b (.s (.s (.s .z)))) = true := by
    simp [WellScopedVar, Index.toNat]
  have hz2 : WellScopedVar (d + 4) (.b (.s (.s .z))) = true := by
    simp [WellScopedVar, Index.toNat]
  have hz1 : WellScopedVar (d + 4) (.b (.s .z)) = true := by
    simp [WellScopedVar, Index.toNat]
  have hz0 : WellScopedVar (d + 4) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hF4 : WellScopedVar (d + 4) (liftVarPow 4 F) = true :=
    liftVarPow_wellScoped hF 4
  have hY4 : WellScopedVar (d + 4) (liftVarPow 4 y) = true :=
    liftVarPow_wellScoped hy 4
  have hA1 : WellScoped (d + 4)
      (.m (.b (.s (.s (.s .z)))) (liftVarPow 4 y)) = true :=
    m_wellScoped hz3 hY4
  have hA2 : WellScoped (d + 4)
      (pairMemAt (liftVarPow 4 F) (.b (.s (.s (.s .z)))) (.b (.s (.s .z)))) = true :=
    pairMemAt_wellScoped hF4 hz3 hz2
  have hA3 : WellScoped (d + 4)
      (succAt (.b (.s .z)) (.b (.s (.s .z)))) = true :=
    succAt_wellScoped hz1 hz2
  have hA4 : WellScoped (d + 4)
      (succAt (.b .z) (.b (.s (.s (.s .z))))) = true :=
    succAt_wellScoped hz0 hz3
  have hAnte : WellScoped (d + 4)
      (.c
        (.c
          (.c
            (.m (.b (.s (.s (.s .z)))) (liftVarPow 4 y))
            (pairMemAt (liftVarPow 4 F) (.b (.s (.s (.s .z)))) (.b (.s (.s .z)))))
          (succAt (.b (.s .z)) (.b (.s (.s .z)))))
        (succAt (.b .z) (.b (.s (.s (.s .z)))))) = true :=
    andF_wellScoped (andF_wellScoped (andF_wellScoped hA1 hA2) hA3) hA4
  have hCons : WellScoped (d + 4)
      (pairMemAt (liftVarPow 4 F) (.b .z) (.b (.s .z))) = true :=
    pairMemAt_wellScoped hF4 hz0 hz1
  have hB : WellScoped (d + 4)
      (impF
        (.c
          (.c
            (.c
              (.m (.b (.s (.s (.s .z)))) (liftVarPow 4 y))
              (pairMemAt (liftVarPow 4 F) (.b (.s (.s (.s .z)))) (.b (.s (.s .z)))))
            (succAt (.b (.s .z)) (.b (.s (.s .z)))))
          (succAt (.b .z) (.b (.s (.s (.s .z))))))
        (pairMemAt (liftVarPow 4 F) (.b .z) (.b (.s .z)))) = true :=
    impF_wellScoped hAnte hCons
  constructor
  · intro hh i z w j hiMem hiz hwz hji
    have h1 := hh i
    rw [eval_allF_iff (fun x y : ZFSet.{u} => x ∈ y)
      (allF_wellScoped (allF_wellScoped h)) q (pushEnv i env)] at h1
    have h2 := h1 z
    rw [eval_allF_iff (fun x y : ZFSet.{u} => x ∈ y)
      (allF_wellScoped h) q (pushEnv z (pushEnv i env))] at h2
    have h3 := h2 w
    rw [eval_allF_iff (fun x y : ZFSet.{u} => x ∈ y)
      h q (pushEnv w (pushEnv z (pushEnv i env)))] at h3
    have hb := h3 j
    let stk : Fin (d + 4) → ZFSet.{u} :=
      pushEnv j (pushEnv w (pushEnv z (pushEnv i env)))
    change Eval (fun x y : ZFSet.{u} => x ∈ y)
      (impF
        (.c
          (.c
            (.c
              (.m (.b (.s (.s (.s .z)))) (liftVarPow 4 y))
              (pairMemAt (liftVarPow 4 F) (.b (.s (.s (.s .z)))) (.b (.s (.s .z)))))
            (succAt (.b (.s .z)) (.b (.s (.s .z)))))
          (succAt (.b .z) (.b (.s (.s (.s .z))))))
        (pairMemAt (liftVarPow 4 F) (.b .z) (.b (.s .z)))) h
      q (pushEnv j (pushEnv w (pushEnv z (pushEnv i env)))) at hb
    rw [eval_impF_iff (fun x y : ZFSet.{u} => x ∈ y) hAnte hCons q stk] at hb
    have hm : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (.m (.b (.s (.s (.s .z)))) (liftVarPow 4 y)) hA1 q stk := by
      rw [eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) hz3 hY4 q stk]
      rw [evalVar_bound_three q j w z i env, evalVar_liftVar_four hy hY4]
      exact hiMem
    have hpiz : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (pairMemAt (liftVarPow 4 F) (.b (.s (.s (.s .z)))) (.b (.s (.s .z)))) hA2 q stk := by
      apply (eval_pairMemAt_aux hF4 hz3 hz2 hA2 q stk).mpr
      rw [evalVar_bound_three q j w z i env,
        evalVar_bound_two q j w z (pushEnv i env),
        evalVar_liftVar_four hF hF4]
      exact hiz
    have hsz : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (succAt (.b (.s .z)) (.b (.s (.s .z)))) hA3 q stk := by
      apply (eval_succAt_aux hz1 hz2 hA3 q stk).mpr
      rw [evalVar_bound_one q j w (pushEnv z (pushEnv i env)),
        evalVar_bound_two q j w z (pushEnv i env)]
      exact hwz
    have hjiE : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (succAt (.b .z) (.b (.s (.s (.s .z))))) hA4 q stk := by
      apply (eval_succAt_aux hz0 hz3 hA4 q stk).mpr
      rw [evalVar_bound_zero q j (pushEnv w (pushEnv z (pushEnv i env))),
        evalVar_bound_three q j w z i env]
      exact hji
    have hAnteE : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (.c
          (.c
            (.c
              (.m (.b (.s (.s (.s .z)))) (liftVarPow 4 y))
              (pairMemAt (liftVarPow 4 F) (.b (.s (.s (.s .z)))) (.b (.s (.s .z)))))
            (succAt (.b (.s .z)) (.b (.s (.s .z)))))
          (succAt (.b .z) (.b (.s (.s (.s .z)))))) hAnte q stk := by
      change Eval (fun x y : ZFSet.{u} => x ∈ y)
        (andF (andF (andF
          (.m (.b (.s (.s (.s .z)))) (liftVarPow 4 y))
          (pairMemAt (liftVarPow 4 F) (.b (.s (.s (.s .z)))) (.b (.s (.s .z)))))
          (succAt (.b (.s .z)) (.b (.s (.s .z)))))
          (succAt (.b .z) (.b (.s (.s (.s .z)))))) hAnte q stk
      rw [eval_andF_iff (fun x y : ZFSet.{u} => x ∈ y)
        (andF_wellScoped (andF_wellScoped hA1 hA2) hA3) hA4 q stk]
      constructor
      · rw [eval_andF_iff (fun x y : ZFSet.{u} => x ∈ y)
          (andF_wellScoped hA1 hA2) hA3 q stk]
        constructor
        · rw [eval_andF_iff (fun x y : ZFSet.{u} => x ∈ y)
            hA1 hA2 q stk]
          exact ⟨hm, hpiz⟩
        · exact hsz
      · exact hjiE
    have hcon := hb hAnteE
    have hval := (eval_pairMemAt_aux hF4 hz0 hz1 hCons q stk).mp hcon
    rw [evalVar_bound_zero q j (pushEnv w (pushEnv z (pushEnv i env))),
      evalVar_bound_one q j w (pushEnv z (pushEnv i env)),
      evalVar_liftVar_four hF hF4] at hval
    exact hval
  · intro hpred i
    rw [eval_allF_iff (fun x y : ZFSet.{u} => x ∈ y)
      (allF_wellScoped (allF_wellScoped h)) q (pushEnv i env)]
    intro z
    rw [eval_allF_iff (fun x y : ZFSet.{u} => x ∈ y)
      (allF_wellScoped h) q (pushEnv z (pushEnv i env))]
    intro w
    rw [eval_allF_iff (fun x y : ZFSet.{u} => x ∈ y)
      h q (pushEnv w (pushEnv z (pushEnv i env)))]
    intro j
    let stk : Fin (d + 4) → ZFSet.{u} :=
      pushEnv j (pushEnv w (pushEnv z (pushEnv i env)))
    rw [eval_impF_iff (fun x y : ZFSet.{u} => x ∈ y) hAnte hCons q stk]
    intro hAnteE
    have hAnteParts := (eval_andF_iff (fun x y : ZFSet.{u} => x ∈ y)
      (andF_wellScoped (andF_wellScoped hA1 hA2) hA3) hA4 q stk).mp hAnteE
    have hAnte123 := (eval_andF_iff (fun x y : ZFSet.{u} => x ∈ y)
      (andF_wellScoped hA1 hA2) hA3 q stk).mp hAnteParts.1
    have hAnte12 := (eval_andF_iff (fun x y : ZFSet.{u} => x ∈ y)
      hA1 hA2 q stk).mp hAnte123.1
    have hiMem : i ∈ EvalVar y hy q env := by
      have hm := (eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) hz3 hY4 q stk).mp hAnte12.1
      change EvalVar (.b (.s (.s (.s .z)))) hz3 q stk ∈
          EvalVar (liftVarPow 4 y) hY4 q stk at hm
      rw [evalVar_bound_three q j w z i env, evalVar_liftVar_four hy hY4] at hm
      exact hm
    have hiz : ZFSet.pair i z ∈ EvalVar F hF q env := by
      have hm := (eval_pairMemAt_aux hF4 hz3 hz2 hA2 q stk).mp hAnte12.2
      rw [evalVar_bound_three q j w z i env,
        evalVar_bound_two q j w z (pushEnv i env),
        evalVar_liftVar_four hF hF4] at hm
      exact hm
    have hwz : w = z ∪ {z} := by
      have hm := (eval_succAt_aux hz1 hz2 hA3 q stk).mp hAnte123.2
      rw [evalVar_bound_one q j w (pushEnv z (pushEnv i env)),
        evalVar_bound_two q j w z (pushEnv i env)] at hm
      exact hm
    have hji : j = i ∪ {i} := by
      have hm := (eval_succAt_aux hz0 hz3 hA4 q stk).mp hAnteParts.2
      rw [evalVar_bound_zero q j (pushEnv w (pushEnv z (pushEnv i env))),
        evalVar_bound_three q j w z i env] at hm
      exact hm
    have hcon : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (pairMemAt (liftVarPow 4 F) (.b .z) (.b (.s .z))) hCons q stk := by
      apply (eval_pairMemAt_aux hF4 hz0 hz1 hCons q stk).mpr
      rw [evalVar_bound_zero q j (pushEnv w (pushEnv z (pushEnv i env))),
        evalVar_bound_one q j w (pushEnv z (pushEnv i env)),
        evalVar_liftVar_four hF hF4]
      exact hpred i z w j hiMem hiz hwz hji
    exact hcon

/-- Existential graph formula for doubling a von Neumann ordinal:
there is a functional graph on `y ∪ {y}` starting at `0 ↦ y`, closed under
successors, whose value at `y` is `x`. -/
def doubleStepAt (y newVal : Var) : Formula :=
  .q (andF
    (graphDomainAt (.b .z) (liftVar y))
    (andF
      (graphUniqueAt (.b .z))
      (andF
        (graphBaseAt (.b .z) (liftVar y))
        (andF
          (graphStepAt (.b .z) (liftVar y))
          (pairMemAt (.b .z) (liftVar y) (liftVar newVal))))))

/-- The fixed binary doubling template, with old value `b z` and new value `x`. -/
def doubleFormula : Formula := doubleStepAt (.b .z) .x

theorem doubleFormula_wellScoped : WellScoped 1 doubleFormula = true := by
  decide

/-- Semantic recursion-graph predicate for ordinal doubling. -/
def DoubleGraph (y x F : ZFSet.{u}) : Prop :=
  (∀ i : ZFSet.{u}, i ∈ y ∨ i = y → ∃ z : ZFSet.{u}, ZFSet.pair i z ∈ F) ∧
  (∀ i z w : ZFSet.{u}, ZFSet.pair i z ∈ F → ZFSet.pair i w ∈ F → z = w) ∧
  (∃ i : ZFSet.{u}, i = ∅ ∧ ZFSet.pair i y ∈ F) ∧
  (∀ i z w j : ZFSet.{u}, i ∈ y → ZFSet.pair i z ∈ F →
    w = z ∪ {z} → j = i ∪ {i} → ZFSet.pair j w ∈ F) ∧
  ZFSet.pair y x ∈ F

/-- The explicit finite graph of the map `i ↦ k + i` for `i ≤ k`. -/
noncomputable def doubleGraphSet (k : ℕ) : ZFSet.{u} :=
  ZFSet.pairSep (fun i z : ZFSet.{u} =>
      ∃ m : ℕ, i = vnNat m ∧ z = vnNat (k + m))
    (vnNat (k + 1)) (vnNat (2 * k + 1))

theorem pair_mem_doubleGraphSet_iff {k : ℕ} {i z : ZFSet.{u}} :
    ZFSet.pair i z ∈ doubleGraphSet.{u} k ↔
      ∃ m : ℕ, m ≤ k ∧ i = vnNat m ∧ z = vnNat (k + m) := by
  rw [doubleGraphSet, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨a, ha, b, hb, hp, hz⟩
    rw [ZFSet.pair_inj] at hp
    rcases hp with ⟨rfl, rfl⟩
    rcases mem_vnNat_iff.mp ha with ⟨m, hm, rfl⟩
    rcases hz with ⟨m', hm', rfl⟩
    have hmm : m = m' := vnNat_injective hm'
    subst m'
    refine ⟨m, by omega, rfl, rfl⟩
  · rintro ⟨m, hm, rfl, rfl⟩
    refine ⟨vnNat m, ?_, vnNat (k + m), ?_, rfl, ⟨m, rfl, rfl⟩⟩
    · exact mem_vnNat_iff.mpr ⟨m, by omega, rfl⟩
    · exact mem_vnNat_iff.mpr ⟨k + m, by omega, rfl⟩

theorem exists_doubleGraph_iff (k : ℕ) (x : ZFSet.{u}) :
    (∃ F : ZFSet.{u}, DoubleGraph (vnNat k) x F) ↔ x = vnNat (2 * k) := by
  constructor
  · rintro ⟨F, hdom, huniq, hbase, hstep, hfinal⟩
    have hval : ∀ n : ℕ, n ≤ k → ∀ z : ZFSet.{u},
        ZFSet.pair (vnNat n) z ∈ F → z = vnNat (k + n) := by
      intro n
      induction n with
      | zero =>
          intro _ z hz
          rcases hbase with ⟨i₀, hi₀, hpair₀⟩
          have hpair : ZFSet.pair (vnNat 0) (vnNat k) ∈ F := by
            simpa only [vnNat_zero, hi₀] using hpair₀
          have h := huniq (vnNat 0) z (vnNat k) hz hpair
          simpa only [Nat.add_zero] using h
      | succ n ih =>
          intro hnle z hz
          have hnk : n < k := by omega
          have hmem : vnNat n ∈ vnNat k := (vnNat_mem_iff n k).mpr hnk
          rcases hdom (vnNat n) (Or.inl hmem) with ⟨z₀, hz₀⟩
          have hz₀val : z₀ = vnNat (k + n) := ih (by omega) z₀ hz₀
          have hzsucc : vnNat (k + n + 1) = z₀ ∪ {z₀} := by
            rw [hz₀val]
            exact vnNat_succ (k + n)
          have hisucc : vnNat n ∪ {vnNat n} = vnNat (n + 1) :=
            (vnNat_succ n).symm
          have hstepVal := hstep (vnNat n) z₀ (vnNat (k + n + 1)) (vnNat (n + 1))
            hmem hz₀ hzsucc hisucc.symm
          have h := huniq (vnNat (n + 1)) z (vnNat (k + n + 1)) hz hstepVal
          simpa only [Nat.add_assoc] using h
    have h := hval k (le_refl k) x hfinal
    simpa only [two_mul] using h
  · intro hx
    refine ⟨doubleGraphSet k, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have hi' : ∃ m : ℕ, m ≤ k ∧ i = vnNat m := by
        rcases hi with hi | rfl
        · rcases mem_vnNat_iff.mp hi with ⟨m, hm, rfl⟩
          exact ⟨m, by omega, rfl⟩
        · exact ⟨k, le_refl k, rfl⟩
      rcases hi' with ⟨m, hm, rfl⟩
      refine ⟨vnNat (k + m), ?_⟩
      exact (pair_mem_doubleGraphSet_iff).mpr ⟨m, hm, rfl, rfl⟩
    · intro i z w hiz hiw
      rcases (pair_mem_doubleGraphSet_iff).mp hiz with ⟨m, hm, rfl, rfl⟩
      rcases (pair_mem_doubleGraphSet_iff).mp hiw with ⟨n, hn, hi, rfl⟩
      have hmn : m = n := vnNat_injective hi
      subst n
      rfl
    · refine ⟨vnNat 0, vnNat_zero, ?_⟩
      exact (pair_mem_doubleGraphSet_iff).mpr ⟨0, Nat.zero_le k, rfl, by simp⟩
    · intro i z w j hi hiz hwz hji
      rcases mem_vnNat_iff.mp hi with ⟨m, hm, rfl⟩
      rcases (pair_mem_doubleGraphSet_iff).mp hiz with ⟨a, ha, hi, hz⟩
      have ham : m = a := vnNat_injective hi
      subst a
      have hw : w = vnNat (k + (m + 1)) := by
        rw [hwz, hz, ← vnNat_succ, Nat.add_assoc]
      have hj : j = vnNat (m + 1) := by
        rw [hji, ← vnNat_succ]
      rw [hj, hw]
      exact (pair_mem_doubleGraphSet_iff).mpr ⟨m + 1, by omega, rfl, rfl⟩
    · rw [hx]
      exact (pair_mem_doubleGraphSet_iff).mpr ⟨k, le_refl k, rfl, by rw [two_mul]⟩

private theorem eval_doubleStepAt_aux {d : ℕ} {y newVal : Var}
    (hy : WellScopedVar d y = true) (hn : WellScopedVar d newVal = true)
    (h : WellScoped d (doubleStepAt y newVal) = true)
    (q : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (doubleStepAt y newVal) h q env ↔
      ∃ F : ZFSet.{u}, DoubleGraph (EvalVar y hy q env)
        (EvalVar newVal hn q env) F := by
  unfold doubleStepAt at h ⊢
  change WellScoped (d + 1)
      (andF
        (graphDomainAt (.b .z) (liftVar y))
        (andF
          (graphUniqueAt (.b .z))
          (andF
            (graphBaseAt (.b .z) (liftVar y))
            (andF
              (graphStepAt (.b .z) (liftVar y))
              (pairMemAt (.b .z) (liftVar y) (liftVar newVal)))))) = true at h
  dsimp only [Eval] at h ⊢
  apply exists_congr
  intro F
  have hz : WellScopedVar (d + 1) (.b .z) = true := bound_zero_wellScoped d
  have hy1 : WellScopedVar (d + 1) (liftVar y) = true := liftVar_wellScoped hy
  have hn1 : WellScopedVar (d + 1) (liftVar newVal) = true := liftVar_wellScoped hn
  have hD : WellScoped (d + 1)
      (graphDomainAt (.b .z) (liftVar y)) = true :=
    graphDomainAt_wellScoped hz hy1
  have hU : WellScoped (d + 1) (graphUniqueAt (.b .z)) = true :=
    graphUniqueAt_wellScoped hz
  have hB : WellScoped (d + 1)
      (graphBaseAt (.b .z) (liftVar y)) = true :=
    graphBaseAt_wellScoped hz hy1
  have hS : WellScoped (d + 1)
      (graphStepAt (.b .z) (liftVar y)) = true :=
    graphStepAt_wellScoped hz hy1
  have hP : WellScoped (d + 1)
      (pairMemAt (.b .z) (liftVar y) (liftVar newVal)) = true :=
    pairMemAt_wellScoped hz hy1 hn1
  constructor
  · rintro ⟨hD', hU', hB', hS', hP'⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hd := (eval_graphDomainAt_aux hz hy1 hD q (pushEnv F env)).mp hD'
      simpa only [evalVar_bound_zero q F env, evalVar_liftVar_any hy] using hd
    · have hu := (eval_graphUniqueAt_aux hz hU q (pushEnv F env)).mp hU'
      simpa only [evalVar_bound_zero q F env] using hu
    · have hb := (eval_graphBaseAt_aux hz hy1 hB q (pushEnv F env)).mp hB'
      simpa only [evalVar_bound_zero q F env, evalVar_liftVar_any hy] using hb
    · have hs := (eval_graphStepAt_aux hz hy1 hS q (pushEnv F env)).mp hS'
      simpa only [evalVar_bound_zero q F env, evalVar_liftVar_any hy] using hs
    · have hp := (eval_pairMemAt_aux hz hy1 hn1 hP q (pushEnv F env)).mp hP'
      simpa only [evalVar_bound_zero q F env, evalVar_liftVar_any hy,
        evalVar_liftVar_any hn] using hp
  · rintro ⟨hD', hU', hB', hS', hP'⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · apply (eval_graphDomainAt_aux hz hy1 hD q (pushEnv F env)).mpr
      simpa only [evalVar_bound_zero q F env, evalVar_liftVar_any hy] using hD'
    · apply (eval_graphUniqueAt_aux hz hU q (pushEnv F env)).mpr
      simpa only [evalVar_bound_zero q F env] using hU'
    · apply (eval_graphBaseAt_aux hz hy1 hB q (pushEnv F env)).mpr
      simpa only [evalVar_bound_zero q F env, evalVar_liftVar_any hy] using hB'
    · apply (eval_graphStepAt_aux hz hy1 hS q (pushEnv F env)).mpr
      simpa only [evalVar_bound_zero q F env, evalVar_liftVar_any hy] using hS'
    · apply (eval_pairMemAt_aux hz hy1 hn1 hP q (pushEnv F env)).mpr
      simpa only [evalVar_bound_zero q F env, evalVar_liftVar_any hy,
        evalVar_liftVar_any hn] using hP'

theorem eval_doubleFormula_iff (q : ZFSet.{u}) (env : Fin 1 → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) doubleFormula
        doubleFormula_wellScoped q env ↔
      ∃ F : ZFSet.{u}, DoubleGraph (env 0) q F := by
  have hy : WellScopedVar 1 (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hn : WellScopedVar 1 (.x) = true := rfl
  have h := eval_doubleStepAt_aux hy hn doubleFormula_wellScoped q env
  change Eval (fun x y : ZFSet.{u} => x ∈ y) (doubleStepAt (.b .z) .x)
      doubleFormula_wellScoped q env ↔ ∃ F : ZFSet.{u}, DoubleGraph (env 0) q F
  have h0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 := rfl
  simpa only [EvalVar, Index.toNat, h0] using h

theorem doubleFormula_names (k : ℕ) (a : ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) doubleFormula
        doubleFormula_wellScoped a (fun _ : Fin 1 => vnNat k) ↔
      a = vnNat (2 * k) := by
  rw [eval_doubleFormula_iff]
  constructor
  · rintro ⟨F, hG⟩
    exact (exists_doubleGraph_iff k a).mp ⟨F, hG⟩
  · intro ha
    exact (exists_doubleGraph_iff k a).mpr ha

/-- Closed formula for zero (the empty set). -/
def zeroFormula : Formula := zeroAt .x

/-- Binary successor relation template: old value is `b z`, new value is `x`. -/
def succFormula : Formula := succAt .x (.b .z)

theorem zeroFormula_wellScoped : WellScoped 0 zeroFormula = true := by
  unfold zeroFormula
  exact zeroAt_wellScoped (d := 0) (v := .x) rfl

theorem succFormula_wellScoped : WellScoped 1 succFormula = true := by
  unfold succFormula
  apply succAt_wellScoped
  · rfl
  · simp [WellScopedVar, Index.toNat]

theorem zeroFormula_names (a : ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) zeroFormula
        zeroFormula_wellScoped a Fin.elim0 ↔ a = vnNat 0 := by
  unfold zeroFormula
  rw [eval_zeroAt_aux (v := .x) (d := 0) rfl zeroFormula_wellScoped a Fin.elim0]
  simp only [EvalVar, vnNat_zero]

theorem succFormula_names (k : ℕ) (a : ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) succFormula
        succFormula_wellScoped a (fun _ : Fin 1 => vnNat k) ↔
      a = vnNat (k + 1) := by
  unfold succFormula
  have hx : WellScopedVar 1 (.x) = true := rfl
  have hz : WellScopedVar 1 (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  change Eval (fun x y : ZFSet.{u} => x ∈ y) (succAt .x (.b .z))
      succFormula_wellScoped a (fun _ : Fin 1 => vnNat k) ↔ _
  rw [show Eval (fun x y : ZFSet.{u} => x ∈ y) (succAt .x (.b .z))
      succFormula_wellScoped a (fun _ : Fin 1 => vnNat k) ↔
      EvalVar (.x) hx a (fun _ : Fin 1 => vnNat k) =
        EvalVar (.b .z) hz a (fun _ : Fin 1 => vnNat k) ∪
          {EvalVar (.b .z) hz a (fun _ : Fin 1 => vnNat k)} from
    eval_succAt_aux hx hz succFormula_wellScoped a (fun _ : Fin 1 => vnNat k)]
  simp only [EvalVar]
  rw [vnNat_succ]

/-- Closed formula for one, obtained by binding zero and applying successor. -/
def oneFormula : Formula := bindStep zeroFormula succFormula

theorem oneFormula_wellScoped : WellScoped 0 oneFormula = true := by
  unfold oneFormula
  exact bindStep_wellScoped zeroFormula_wellScoped succFormula_wellScoped

theorem oneFormula_names (a : ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) oneFormula
        oneFormula_wellScoped a Fin.elim0 ↔ a = vnNat 1 := by
  unfold oneFormula
  change Eval (fun x y : ZFSet.{u} => x ∈ y) (bindStep zeroFormula succFormula)
      (bindStep_wellScoped zeroFormula_wellScoped succFormula_wellScoped) a Fin.elim0 ↔
    a = vnNat 1
  rw [eval_bindStep_iff (fun x y : ZFSet.{u} => x ∈ y)
    zeroFormula_wellScoped succFormula_wellScoped a]
  constructor
  · rintro ⟨old, hold, hsucc⟩
    have ho : old = vnNat 0 := (zeroFormula_names old).mp hold
    rw [ho] at hsucc
    have henv : pushEnv (vnNat 0) (M := ZFSet.{u}) Fin.elim0 =
        (fun _ : Fin 1 => vnNat 0) := by
      funext i
      have hi : i = (0 : Fin 1) := Fin.ext (by omega)
      rw [hi]
      simp
    rw [henv] at hsucc
    have hs := (succFormula_names 0 a).mp hsucc
    simpa using hs
  · intro ha
    refine ⟨vnNat 0, (zeroFormula_names (vnNat 0)).mpr rfl, ?_⟩
    have henv : pushEnv (vnNat 0) (M := ZFSet.{u}) Fin.elim0 =
        (fun _ : Fin 1 => vnNat 0) := by
      funext i
      have hi : i = (0 : Fin 1) := Fin.ext (by omega)
      rw [hi]
      simp
    rw [henv]
    exact (succFormula_names 0 a).mpr (by simpa using ha)

private theorem pushEnv_fin1 (x : ZFSet.{u}) :
    pushEnv x (M := ZFSet.{u}) Fin.elim0 = (fun _ : Fin 1 => x) := by
  funext i
  have hi : i = (0 : Fin 1) := Fin.ext (by omega)
  rw [hi]
  simp

private theorem bindStep_names {m k : ℕ} {φ R : Formula}
    (hφ : WellScoped 0 φ = true) (hR : WellScoped 1 R = true)
    (hφname : ∀ old : ZFSet.{u},
      Eval (fun x y : ZFSet.{u} => x ∈ y) φ hφ old Fin.elim0 ↔ old = vnNat m)
    (hRname : ∀ a : ZFSet.{u},
      Eval (fun x y : ZFSet.{u} => x ∈ y) R hR a
          (fun _ : Fin 1 => vnNat m) ↔ a = vnNat k)
    (a : ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (bindStep φ R)
        (bindStep_wellScoped hφ hR) a Fin.elim0 ↔ a = vnNat k := by
  rw [eval_bindStep_iff (fun x y : ZFSet.{u} => x ∈ y) hφ hR a]
  constructor
  · rintro ⟨old, hold, hRel⟩
    have ho : old = vnNat m := (hφname old).mp hold
    rw [ho, pushEnv_fin1 (vnNat m)] at hRel
    exact (hRname a).mp hRel
  · intro ha
    refine ⟨vnNat m, (hφname (vnNat m)).mpr rfl, ?_⟩
    rw [pushEnv_fin1 (vnNat m)]
    exact (hRname a).mpr ha

/-- The binary numeral compiler. -/
def binaryFormula (n : ℕ) : Formula :=
  if n = 0 then
    zeroFormula
  else if n = 1 then
    oneFormula
  else
    let φ := binaryFormula (n / 2)
    let ψ := bindStep φ doubleFormula
    if n % 2 = 0 then
      ψ
    else
      bindStep ψ succFormula
termination_by n
decreasing_by
  have hn : 2 ≤ n := by omega
  exact Nat.div_lt_self (by omega) (by decide)

theorem binaryFormula_zero : binaryFormula 0 = zeroFormula := by
  simp [binaryFormula]

theorem binaryFormula_one : binaryFormula 1 = oneFormula := by
  simp [binaryFormula]

theorem binaryFormula_even (n : ℕ) (hn : 0 < n) :
    binaryFormula (2 * n) = bindStep (binaryFormula n) doubleFormula := by
  rw [binaryFormula]
  have h0 : 2 * n ≠ 0 := by omega
  have h1 : 2 * n ≠ 1 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  have hmod : (2 * n) % 2 = 0 := by omega
  simp only [h0, h1, ite_false, hdiv, hmod, ite_true]

theorem binaryFormula_odd (n : ℕ) (hn : 0 < n) :
    binaryFormula (2 * n + 1) =
      bindStep (bindStep (binaryFormula n) doubleFormula) succFormula := by
  rw [binaryFormula]
  have h0 : 2 * n + 1 ≠ 0 := by omega
  have h1 : 2 * n + 1 ≠ 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
  simp only [h0, h1, ite_false, hdiv, hmod]

theorem binaryFormula_wellScoped (n : ℕ) :
    WellScoped 0 (binaryFormula n) = true := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases h0 : n = 0
      · subst n
        simpa only [binaryFormula_zero] using zeroFormula_wellScoped
      · by_cases h1 : n = 1
        · subst n
          simpa only [binaryFormula_one] using oneFormula_wellScoped
        · have hn0 : 0 < n := Nat.pos_of_ne_zero h0
          have hhalfpos : 0 < n / 2 := Nat.div_pos (by omega) (by decide)
          have hhalflt : n / 2 < n := Nat.div_lt_self hn0 (by decide)
          have ih' := ih (n / 2) hhalflt
          by_cases he : n % 2 = 0
          · have heq : n = 2 * (n / 2) := by omega
            rw [heq, binaryFormula_even (n / 2) hhalfpos]
            exact bindStep_wellScoped ih' doubleFormula_wellScoped
          · have hmod1 : n % 2 = 1 := by omega
            have heq : n = 2 * (n / 2) + 1 := by omega
            rw [heq, binaryFormula_odd (n / 2) hhalfpos]
            exact bindStep_wellScoped
              (bindStep_wellScoped ih' doubleFormula_wellScoped)
              succFormula_wellScoped

theorem binaryFormula_names (n : ℕ) :
    ∀ a : ZFSet.{u}, Eval (fun x y : ZFSet.{u} => x ∈ y) (binaryFormula n)
        (binaryFormula_wellScoped n) a Fin.elim0 ↔ a = vnNat n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro a
      by_cases h0 : n = 0
      · subst n
        simpa only [binaryFormula_zero] using zeroFormula_names a
      · by_cases h1 : n = 1
        · subst n
          simpa only [binaryFormula_one] using oneFormula_names a
        · have hn0 : 0 < n := Nat.pos_of_ne_zero h0
          have hhalfpos : 0 < n / 2 := Nat.div_pos (by omega) (by decide)
          have hhalflt : n / 2 < n := Nat.div_lt_self hn0 (by decide)
          have ih' := ih (n / 2) hhalflt
          by_cases he : n % 2 = 0
          · have heq : n = 2 * (n / 2) := by omega
            have hEq : binaryFormula n =
                bindStep (binaryFormula (n / 2)) doubleFormula := by
              calc
                binaryFormula n = binaryFormula (2 * (n / 2)) := congrArg binaryFormula heq
                _ = bindStep (binaryFormula (n / 2)) doubleFormula :=
                  binaryFormula_even (n / 2) hhalfpos
            have hEval := eval_formula_congr (fun x y : ZFSet.{u} => x ∈ y)
              (binaryFormula_wellScoped n)
              (bindStep_wellScoped (binaryFormula_wellScoped (n / 2))
                doubleFormula_wellScoped) hEq a Fin.elim0
            have h := bindStep_names (m := n / 2) (k := 2 * (n / 2))
              (binaryFormula_wellScoped (n / 2))
              doubleFormula_wellScoped ih' ?_ a
            · have htarget : (a = vnNat (2 * (n / 2))) ↔ a = vnNat n := by
                rw [← heq]
              exact hEval.trans (h.trans htarget)
            · intro old
              exact doubleFormula_names (n / 2) old
          · have hmod1 : n % 2 = 1 := by omega
            have heq : n = 2 * (n / 2) + 1 := by omega
            have hEq : binaryFormula n =
                bindStep (bindStep (binaryFormula (n / 2)) doubleFormula)
                  succFormula := by
              calc
                binaryFormula n = binaryFormula (2 * (n / 2) + 1) := congrArg binaryFormula heq
                _ = bindStep (bindStep (binaryFormula (n / 2)) doubleFormula)
                    succFormula := binaryFormula_odd (n / 2) hhalfpos
            have hFirst : ∀ old : ZFSet.{u},
                Eval (fun x y : ZFSet.{u} => x ∈ y)
                    (bindStep (binaryFormula (n / 2)) doubleFormula)
                    (bindStep_wellScoped (binaryFormula_wellScoped (n / 2))
                      doubleFormula_wellScoped) old Fin.elim0 ↔
                  old = vnNat (2 * (n / 2)) := by
              intro old
              refine bindStep_names (m := n / 2) (k := 2 * (n / 2))
                (binaryFormula_wellScoped (n / 2))
                doubleFormula_wellScoped ih' ?_ old
              intro b
              exact doubleFormula_names (n / 2) b
            have hTotal : ∀ old : ZFSet.{u},
                Eval (fun x y : ZFSet.{u} => x ∈ y)
                    (bindStep (bindStep (binaryFormula (n / 2)) doubleFormula)
                      succFormula)
                    (bindStep_wellScoped
                      (bindStep_wellScoped (binaryFormula_wellScoped (n / 2))
                        doubleFormula_wellScoped)
                      succFormula_wellScoped) old Fin.elim0 ↔
                  old = vnNat (2 * (n / 2) + 1) := by
              intro old
              refine bindStep_names (m := 2 * (n / 2)) (k := 2 * (n / 2) + 1)
                (bindStep_wellScoped (binaryFormula_wellScoped (n / 2))
                  doubleFormula_wellScoped)
                succFormula_wellScoped hFirst ?_ old
              intro b
              exact succFormula_names (2 * (n / 2)) b
            have h := hTotal a
            have hEval := eval_formula_congr (fun x y : ZFSet.{u} => x ∈ y)
              (binaryFormula_wellScoped n)
              (bindStep_wellScoped
                (bindStep_wellScoped (binaryFormula_wellScoped (n / 2))
                  doubleFormula_wellScoped) succFormula_wellScoped)
              hEq a Fin.elim0
            have htarget : (a = vnNat (2 * (n / 2) + 1)) ↔ a = vnNat n := by
              rw [← heq]
            exact hEval.trans (h.trans htarget)

/-- Number of occurrences of the unique free variable `x` in a formula. -/
def xCount : Formula → ℕ
  | .e u v => (if u = .x then 1 else 0) + (if v = .x then 1 else 0)
  | .m u v => (if u = .x then 1 else 0) + (if v = .x then 1 else 0)
  | .n φ => xCount φ
  | .c φ ψ => xCount φ + xCount ψ
  | .q φ => xCount φ

/-- Depth-weighted occurrences of `x`: an occurrence at depth `d` contributes `d+1`. -/
def xCostAt : ℕ → Formula → ℕ
  | k, .e u v =>
      (if u = .x then k + 1 else 0) + (if v = .x then k + 1 else 0)
  | k, .m u v =>
      (if u = .x then k + 1 else 0) + (if v = .x then k + 1 else 0)
  | k, .n φ => xCostAt k φ
  | k, .c φ ψ => xCostAt k φ + xCostAt k ψ
  | k, .q φ => xCostAt (k + 1) φ

/-- Depth-weighted free-variable cost at the root. -/
def xCost (φ : Formula) : ℕ := xCostAt 0 φ

theorem xCostAt_succ (k : ℕ) (φ : Formula) :
    xCostAt (k + 1) φ = xCostAt k φ + xCount φ := by
  induction φ generalizing k with
  | e u v =>
      simp only [xCostAt, xCount]
      split_ifs <;> omega
  | m u v =>
      simp only [xCostAt, xCount]
      split_ifs <;> omega
  | n φ ih =>
      simpa only [xCostAt, xCount] using ih k
  | c φ ψ ihφ ihψ =>
      simp only [xCostAt, xCount, ihφ, ihψ]
      omega
  | q φ ih =>
      simpa only [xCostAt, xCount, Nat.add_assoc] using ih (k + 1)

theorem encodeIdx_length (i : Index) : (encodeIdx i).length = i.toNat + 1 := by
  induction i with
  | z => rfl
  | s i ih =>
      simp only [encodeIdx, List.length_cons, ih, Index.toNat_s]

theorem encodeVar_b_length (i : Index) :
    (encodeVar (.b i)).length = i.toNat + 2 := by
  simp only [encodeVar, List.length_cons, encodeIdx_length]

private theorem substVarXAt_bz_length (k : ℕ) (w : Var) :
    (encodeVar (substVarXAt (.b .z) k w)).length =
      (encodeVar w).length + (if w = .x then k + 1 else 0) := by
  cases w with
  | x =>
      change (encodeVar (.b (Index.addNat .z k))).length =
        (encodeVar Var.x).length + (k + 1)
      rw [encodeVar_b_length, encodeVar, List.length_cons, List.length_nil,
        Index.toNat_addNat, Index.toNat_z]
      omega
  | b i =>
      change (encodeVar (.b i)).length = (encodeVar (.b i)).length + 0
      omega

theorem substXAt_bz_length (k : ℕ) (φ : Formula) :
    (substXAt (.b .z) k φ).len = φ.len + xCostAt k φ := by
  induction φ generalizing k with
  | e u v =>
      simp only [substXAt, xCostAt, atom_e_len]
      rw [substVarXAt_bz_length k u, substVarXAt_bz_length k v]
      omega
  | m u v =>
      simp only [substXAt, xCostAt, atom_m_len]
      rw [substVarXAt_bz_length k u, substVarXAt_bz_length k v]
      omega
  | n φ ih =>
      change (substXAt (.b .z) k φ).len + 1 = φ.len + 1 + xCostAt k φ
      rw [ih k]
      omega
  | c φ ψ ihφ ihψ =>
      simp only [substXAt, xCostAt, Formula.len, encode, List.length_cons,
        List.length_append]
      have h1 : (encode (substXAt (.b .z) k φ)).length =
          (encode φ).length + xCostAt k φ := by
        simpa only [Formula.len] using ihφ k
      have h2 : (encode (substXAt (.b .z) k ψ)).length =
          (encode ψ).length + xCostAt k ψ := by
        simpa only [Formula.len] using ihψ k
      rw [h1, h2]
      omega
  | q φ ih =>
      change (substXAt (.b .z) (k + 1) φ).len + 1 =
        φ.len + 1 + xCostAt (k + 1) φ
      rw [ih (k + 1)]
      omega

/-- Linear binding potential: cost plus the depth-weighted free-variable count. -/
def bindPotential (φ : Formula) : ℕ := φ.len + xCost φ

theorem bindStep_len_potential (φ R : Formula) :
    (bindStep φ R).len = bindPotential φ + R.len + 2 := by
  rw [bindStep_len, substX, substXAt_bz_length]
  rfl

theorem xCount_substXAt_bz (k : ℕ) (φ : Formula) :
    xCount (substXAt (.b .z) k φ) = 0 := by
  induction φ generalizing k with
  | e u v =>
      cases u <;> cases v <;> simp [substXAt, substVarXAt, xCount]
  | m u v =>
      cases u <;> cases v <;> simp [substXAt, substVarXAt, xCount]
  | n φ ih => simpa only [substXAt, xCount] using ih k
  | c φ ψ ihφ ihψ =>
      simp only [substXAt, xCount, ihφ, ihψ]
  | q φ ih => simpa only [substXAt, xCount] using ih (k + 1)

theorem xCostAt_zero_of_xCount_zero (φ : Formula) (h : xCount φ = 0) :
    xCost φ = 0 := by
  induction φ with
  | e u v =>
      simp only [xCount] at h
      simp only [xCost, xCostAt]
      by_cases hu : u = .x <;> by_cases hv : v = .x <;> simp [hu, hv] at h ⊢
  | m u v =>
      simp only [xCount] at h
      simp only [xCost, xCostAt]
      by_cases hu : u = .x <;> by_cases hv : v = .x <;> simp [hu, hv] at h ⊢
  | n φ ih =>
      simp only [xCount] at h
      simpa only [xCost, xCostAt] using ih h
  | c φ ψ ihφ ihψ =>
      simp only [xCount] at h
      have hφ : xCount φ = 0 := by omega
      have hψ : xCount ψ = 0 := by omega
      change xCost φ + xCost ψ = 0
      rw [ihφ hφ, ihψ hψ]
  | q φ ih =>
      simp only [xCount] at h
      rw [xCost, xCostAt, xCostAt_succ]
      have hcost : xCostAt 0 φ = 0 := by simpa only [xCost] using ih h
      rw [hcost, h]

theorem xCost_bindStep (φ R : Formula) :
    xCost (bindStep φ R) = xCost R + xCount R := by
  unfold bindStep
  simp only [xCost, xCostAt]
  have hc : xCount (substX (.b .z) φ) = 0 := by
    simpa [substX] using xCount_substXAt_bz 0 φ
  have h0 : xCostAt 0 (substX (.b .z) φ) = 0 :=
    xCostAt_zero_of_xCount_zero (substX (.b .z) φ) hc
  rw [show xCostAt 1 (substX (.b .z) φ) =
      xCostAt 0 (substX (.b .z) φ) + xCount (substX (.b .z) φ) from
    xCostAt_succ 0 (substX (.b .z) φ)]
  rw [show xCostAt 1 R = xCostAt 0 R + xCount R from xCostAt_succ 0 R]
  rw [h0, hc]
  omega

theorem bindPotential_bindStep (φ R : Formula) :
    bindPotential (bindStep φ R) =
      bindPotential φ + bindPotential R + 2 + xCount R := by
  unfold bindPotential
  rw [bindStep_len_potential, xCost_bindStep]
  unfold bindPotential
  omega

theorem bindPotential_zeroFormula : bindPotential zeroFormula = 8 := by
  decide

theorem bindPotential_oneFormula : bindPotential oneFormula = 66 := by
  decide

theorem bindPotential_succFormula : bindPotential succFormula = 54 := by
  decide

theorem xCount_succFormula : xCount succFormula = 2 := by
  decide

set_option maxRecDepth 100000 in
theorem bindPotential_doubleFormula : bindPotential doubleFormula = 2005 := by
  decide

theorem xCount_doubleFormula : xCount doubleFormula = 4 := by
  decide

theorem bindPotential_bindStep_double (φ : Formula) :
    bindPotential (bindStep φ doubleFormula) = bindPotential φ + 2011 := by
  rw [bindPotential_bindStep, bindPotential_doubleFormula, xCount_doubleFormula]

theorem bindPotential_bindStep_succ (φ : Formula) :
    bindPotential (bindStep φ succFormula) = bindPotential φ + 58 := by
  rw [bindPotential_bindStep, bindPotential_succFormula, xCount_succFormula]

private theorem log2_eq_half_add_one {n : ℕ} (hn : 2 ≤ n) :
    Nat.log2 n = Nat.log2 (n / 2) + 1 := by
  rw [Nat.log2_def n]
  simp only [hn, ↓reduceIte]

theorem binaryFormula_potential_le (n : ℕ) :
    bindPotential (binaryFormula n) ≤ 66 + 2069 * Nat.log2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases h0 : n = 0
      · subst n
        rw [binaryFormula_zero, bindPotential_zeroFormula]
        simp
      · by_cases h1 : n = 1
        · subst n
          rw [binaryFormula_one, bindPotential_oneFormula]
          simp
        · have hn2 : 2 ≤ n := by omega
          have hhalfpos : 0 < n / 2 := Nat.div_pos (by omega) (by decide)
          have hhalflt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
          have ih' := ih (n / 2) hhalflt
          have hlog := log2_eq_half_add_one hn2
          by_cases he : n % 2 = 0
          · have heq : n = 2 * (n / 2) := by omega
            have hfun : binaryFormula n =
                bindStep (binaryFormula (n / 2)) doubleFormula := by
              calc
                binaryFormula n = binaryFormula (2 * (n / 2)) := congrArg binaryFormula heq
                _ = bindStep (binaryFormula (n / 2)) doubleFormula :=
                  binaryFormula_even (n / 2) hhalfpos
            rw [hfun, bindPotential_bindStep_double, hlog]
            omega
          · have hmod1 : n % 2 = 1 := by omega
            have hpos2 : 1 ≤ n / 2 := by omega
            have heq : n = 2 * (n / 2) + 1 := by omega
            have hfun : binaryFormula n =
                bindStep (bindStep (binaryFormula (n / 2)) doubleFormula) succFormula := by
              calc
                binaryFormula n = binaryFormula (2 * (n / 2) + 1) := congrArg binaryFormula heq
                _ = bindStep (bindStep (binaryFormula (n / 2)) doubleFormula) succFormula :=
                  binaryFormula_odd (n / 2) hhalfpos
            rw [hfun, bindPotential_bindStep_succ, bindPotential_bindStep_double, hlog]
            omega

theorem binaryFormula_len_le (n : ℕ) :
    (binaryFormula n).len ≤ 66 + 2069 * Nat.log2 n := by
  have h := binaryFormula_potential_le n
  unfold bindPotential at h
  omega

private theorem log2_mul_4096_le_self {n : ℕ} (hn : 65536 ≤ n) :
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
        have hlog : Nat.log2 n = Nat.log2 (n / 2) + 1 :=
          log2_eq_half_add_one hn2
        have hmge : 65536 ≤ n / 2 := by
          rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
          omega
        have hmlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
        have ih' := ih (n / 2) hmlt hmge
        have h2m : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
        rw [hlog]
        omega

private theorem log2_linear_bound {n : ℕ} (hn : 65536 ≤ n) :
    66 + 2069 * Nat.log2 n ≤ n := by
  have hn0 : n ≠ 0 := by omega
  have hlogmul := log2_mul_4096_le_self hn
  have hL : 1 ≤ Nat.log2 n := by
    rw [Nat.le_log2 hn0]
    change 2 ≤ n
    omega
  have hcoeff : 2069 * Nat.log2 n + 66 ≤ 4096 * Nat.log2 n := by omega
  omega

theorem binaryFormula_len_le_self {n : ℕ} (hn : 65536 ≤ n) :
    (binaryFormula n).len ≤ n :=
  (binaryFormula_len_le n).trans (log2_linear_bound hn)

/-- `v` is transitive: elements of elements of `v` lie in `v`. -/
def isTransitiveAt (v : Var) : Formula :=
  allF (impF (.m (.b .z) (liftVar v))
    (allF (impF (.m (.b .z) (.b (.s .z)))
      (.m (.b .z) (liftVar (liftVar v))))))

/-- `v` is `∈`-connected: any two of its elements are `∈`-comparable. -/
def isEpsConnexAt (v : Var) : Formula :=
  allF (impF (.m (.b .z) (liftVar v))
    (allF (impF (.m (.b .z) (liftVar (liftVar v)))
      (orF (orF (.m (.b (.s .z)) (.b .z)) (.e (.b (.s .z)) (.b .z)))
        (.m (.b .z) (.b (.s .z)))))))

/-- `v` is empty or is the successor of one of its elements. -/
def isZeroOrSuccAt (v : Var) : Formula :=
  orF (zeroAt v)
    (.q (.c (.m (.b .z) (liftVar v))
      (succAt (liftVar v) (.b .z))))

/-- A finite von Neumann ordinal in the pure membership language. -/
def isFiniteOrdAt (v : Var) : Formula :=
  andF (isTransitiveAt v)
    (andF (isEpsConnexAt v)
      (andF (isZeroOrSuccAt v)
        (allF (impF (.m (.b .z) (liftVar v))
          (isZeroOrSuccAt (.b .z))))))

theorem isTransitiveAt_wellScoped {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) :
    WellScoped d (isTransitiveAt v) = true := by
  unfold isTransitiveAt
  apply allF_wellScoped
  apply impF_wellScoped
  · exact m_wellScoped (bound_zero_wellScoped d) (liftVar_wellScoped hv)
  · apply allF_wellScoped
    apply impF_wellScoped
    · exact m_wellScoped (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
    · exact m_wellScoped (by simp [WellScopedVar, Index.toNat])
        (liftVar_wellScoped (liftVar_wellScoped hv))

theorem isEpsConnexAt_wellScoped {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) :
    WellScoped d (isEpsConnexAt v) = true := by
  unfold isEpsConnexAt
  apply allF_wellScoped
  apply impF_wellScoped
  · exact m_wellScoped (bound_zero_wellScoped d) (liftVar_wellScoped hv)
  · apply allF_wellScoped
    apply impF_wellScoped
    · exact m_wellScoped (bound_zero_wellScoped d)
        (liftVar_wellScoped (liftVar_wellScoped hv))
    · apply orF_wellScoped
      · apply orF_wellScoped
        · exact m_wellScoped (by simp [WellScopedVar, Index.toNat])
            (by simp [WellScopedVar, Index.toNat])
        · exact e_wellScoped (by simp [WellScopedVar, Index.toNat])
            (by simp [WellScopedVar, Index.toNat])
      · exact m_wellScoped (by simp [WellScopedVar, Index.toNat])
          (by simp [WellScopedVar, Index.toNat])

theorem isZeroOrSuccAt_wellScoped {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) :
    WellScoped d (isZeroOrSuccAt v) = true := by
  unfold isZeroOrSuccAt
  apply orF_wellScoped
  · exact zeroAt_wellScoped hv
  · change WellScoped (d + 1)
        (.c (.m (.b .z) (liftVar v)) (succAt (liftVar v) (.b .z))) = true
    apply andF_wellScoped
    · exact m_wellScoped (bound_zero_wellScoped d) (liftVar_wellScoped hv)
    · exact succAt_wellScoped (liftVar_wellScoped hv) (bound_zero_wellScoped d)

theorem isFiniteOrdAt_wellScoped {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) :
    WellScoped d (isFiniteOrdAt v) = true := by
  unfold isFiniteOrdAt
  apply andF_wellScoped
  · exact isTransitiveAt_wellScoped hv
  · apply andF_wellScoped
    · exact isEpsConnexAt_wellScoped hv
    · apply andF_wellScoped
      · exact isZeroOrSuccAt_wellScoped hv
      · apply allF_wellScoped
        apply impF_wellScoped
        · exact m_wellScoped (bound_zero_wellScoped d) (liftVar_wellScoped hv)
        · exact isZeroOrSuccAt_wellScoped (by simp [WellScopedVar, Index.toNat])

theorem isFiniteOrdAt_len (v : Var) :
    (isFiniteOrdAt v).len =
      (isTransitiveAt v).len + (isEpsConnexAt v).len +
        (isZeroOrSuccAt v).len +
        (allF (impF (.m (.b .z) (liftVar v))
          (isZeroOrSuccAt (.b .z)))).len + 3 := by
  simp only [isFiniteOrdAt, andF_len]
  omega

private theorem eval_isTransitiveAt_aux {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    (h : WellScoped d (isTransitiveAt v) = true)
    (q : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (isTransitiveAt v) h q env ↔
      ∀ a : ZFSet.{u}, a ∈ EvalVar v hv q env →
        ∀ b : ZFSet.{u}, b ∈ a → b ∈ EvalVar v hv q env := by
  unfold isTransitiveAt at h ⊢
  let A : Formula := .m (.b .z) (liftVar v)
  let C : Formula := .m (.b .z) (.b (.s .z))
  let D : Formula := .m (.b .z) (liftVar (liftVar v))
  have hz : WellScopedVar (d + 1) (.b .z) = true := bound_zero_wellScoped d
  have hA : WellScoped (d + 1) A = true :=
    m_wellScoped hz (liftVar_wellScoped hv)
  have hC : WellScoped (d + 2) C = true :=
    m_wellScoped (bound_zero_wellScoped (d + 1))
      (by simp [WellScopedVar, Index.toNat])
  have hD : WellScoped (d + 2) D = true :=
    m_wellScoped (bound_zero_wellScoped (d + 1))
      (liftVar_wellScoped (liftVar_wellScoped hv))
  let B : Formula := allF (impF C D)
  have hB : WellScoped (d + 1) B = true :=
    allF_wellScoped (impF_wellScoped hC hD)
  have hbody : WellScoped (d + 1) (impF A B) = true := impF_wellScoped hA hB
  change Eval (fun x y : ZFSet.{u} => x ∈ y) (allF (impF A B))
      (allF_wellScoped hbody) q env ↔ _
  rw [eval_allF_iff (fun x y : ZFSet.{u} => x ∈ y) hbody q env]
  constructor
  · intro hh a ha b hb
    have hbodyA := hh a
    rw [eval_impF_iff (fun x y : ZFSet.{u} => x ∈ y) hA hB q (pushEnv a env)]
      at hbodyA
    have hAE : Eval (fun x y : ZFSet.{u} => x ∈ y) A hA q (pushEnv a env) := by
      rw [eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) hz (liftVar_wellScoped hv)
        q (pushEnv a env)]
      rw [evalVar_bound_zero q a env, evalVar_liftVar_any hv]
      exact ha
    have hBE := hbodyA hAE
    rw [eval_allF_iff (fun x y : ZFSet.{u} => x ∈ y) (impF_wellScoped hC hD)
      q (pushEnv a env)] at hBE
    have hCE := hBE b
    rw [eval_impF_iff (fun x y : ZFSet.{u} => x ∈ y) hC hD
      q (pushEnv b (pushEnv a env))] at hCE
    have hCEv : Eval (fun x y : ZFSet.{u} => x ∈ y) C hC
        q (pushEnv b (pushEnv a env)) := by
      rw [eval_m_iff (fun x y : ZFSet.{u} => x ∈ y)
        (bound_zero_wellScoped (d + 1)) (by simp [WellScopedVar, Index.toNat])
        q (pushEnv b (pushEnv a env))]
      rw [evalVar_bound_zero q b (pushEnv a env),
        evalVar_bound_one q b a env]
      exact hb
    have hDE := hCE hCEv
    rw [eval_m_iff (fun x y : ZFSet.{u} => x ∈ y)
      (bound_zero_wellScoped (d + 1))
      (liftVar_wellScoped (liftVar_wellScoped hv))
      q (pushEnv b (pushEnv a env))] at hDE
    rw [evalVar_bound_zero q b (pushEnv a env),
      evalVar_liftVar_any (liftVar_wellScoped hv),
      evalVar_liftVar_any hv] at hDE
    exact hDE
  · intro hprop a
    rw [eval_impF_iff (fun x y : ZFSet.{u} => x ∈ y) hA hB q (pushEnv a env)]
    intro hAE
    have ha : a ∈ EvalVar v hv q env := by
      have h' := (eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) hz
        (liftVar_wellScoped hv) q (pushEnv a env)).mp hAE
      rw [evalVar_bound_zero q a env, evalVar_liftVar_any hv] at h'
      exact h'
    apply (eval_allF_iff (fun x y : ZFSet.{u} => x ∈ y)
      (impF_wellScoped hC hD) q (pushEnv a env)).mpr
    intro b
    rw [eval_impF_iff (fun x y : ZFSet.{u} => x ∈ y) hC hD
      q (pushEnv b (pushEnv a env))]
    intro hCE
    have hb : b ∈ a := by
      have h' := (eval_m_iff (fun x y : ZFSet.{u} => x ∈ y)
        (bound_zero_wellScoped (d + 1)) (by simp [WellScopedVar, Index.toNat])
        q (pushEnv b (pushEnv a env))).mp hCE
      rw [evalVar_bound_zero q b (pushEnv a env),
        evalVar_bound_one q b a env] at h'
      exact h'
    rw [eval_m_iff (fun x y : ZFSet.{u} => x ∈ y)
      (bound_zero_wellScoped (d + 1))
      (liftVar_wellScoped (liftVar_wellScoped hv))
      q (pushEnv b (pushEnv a env))]
    rw [evalVar_bound_zero q b (pushEnv a env),
      evalVar_liftVar_any (liftVar_wellScoped hv),
      evalVar_liftVar_any hv]
    exact hprop a ha b hb

private theorem eval_isEpsConnexAt_aux {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    (h : WellScoped d (isEpsConnexAt v) = true)
    (q : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (isEpsConnexAt v) h q env ↔
      ∀ a : ZFSet.{u}, a ∈ EvalVar v hv q env →
        ∀ b : ZFSet.{u}, b ∈ EvalVar v hv q env →
          a ∈ b ∨ a = b ∨ b ∈ a := by
  unfold isEpsConnexAt at h ⊢
  let A : Formula := .m (.b .z) (liftVar v)
  let C : Formula := .m (.b .z) (liftVar (liftVar v))
  let E₁ : Formula := .m (.b (.s .z)) (.b .z)
  let E₂ : Formula := .e (.b (.s .z)) (.b .z)
  let E₃ : Formula := .m (.b .z) (.b (.s .z))
  let B : Formula := allF (impF C (orF (orF E₁ E₂) E₃))
  have hz : WellScopedVar (d + 1) (.b .z) = true := bound_zero_wellScoped d
  have hA : WellScoped (d + 1) A = true :=
    m_wellScoped hz (liftVar_wellScoped hv)
  have hz2 : WellScopedVar (d + 2) (.b .z) = true := bound_zero_wellScoped (d + 1)
  have hz1 : WellScopedVar (d + 2) (.b (.s .z)) = true := by
    simp [WellScopedVar, Index.toNat]
  have hC : WellScoped (d + 2) C = true :=
    m_wellScoped hz2 (liftVar_wellScoped (liftVar_wellScoped hv))
  have hE1 : WellScoped (d + 2) E₁ = true := m_wellScoped hz1 hz2
  have hE2 : WellScoped (d + 2) E₂ = true := e_wellScoped hz1 hz2
  have hE3 : WellScoped (d + 2) E₃ = true := m_wellScoped hz2 hz1
  have hE12 : WellScoped (d + 2) (orF E₁ E₂) = true := orF_wellScoped hE1 hE2
  have hE : WellScoped (d + 2) (orF (orF E₁ E₂) E₃) = true :=
    orF_wellScoped hE12 hE3
  have hB : WellScoped (d + 1) B = true :=
    allF_wellScoped (impF_wellScoped hC hE)
  have hbody : WellScoped (d + 1) (impF A B) = true := impF_wellScoped hA hB
  change Eval (fun x y : ZFSet.{u} => x ∈ y) (allF (impF A B))
      (allF_wellScoped hbody) q env ↔ _
  rw [eval_allF_iff (fun x y : ZFSet.{u} => x ∈ y) hbody q env]
  constructor
  · intro hh a ha b hb
    have hbodyA := hh a
    rw [eval_impF_iff (fun x y : ZFSet.{u} => x ∈ y) hA hB q (pushEnv a env)]
      at hbodyA
    have hAE : Eval (fun x y : ZFSet.{u} => x ∈ y) A hA q (pushEnv a env) := by
      rw [eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) hz (liftVar_wellScoped hv)
        q (pushEnv a env)]
      rw [evalVar_bound_zero q a env, evalVar_liftVar_any hv]
      exact ha
    have hBE := hbodyA hAE
    rw [eval_allF_iff (fun x y : ZFSet.{u} => x ∈ y) (impF_wellScoped hC hE)
      q (pushEnv a env)] at hBE
    have hCE := hBE b
    rw [eval_impF_iff (fun x y : ZFSet.{u} => x ∈ y) hC hE
      q (pushEnv b (pushEnv a env))] at hCE
    have hCEv : Eval (fun x y : ZFSet.{u} => x ∈ y) C hC
        q (pushEnv b (pushEnv a env)) := by
      rw [eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) hz2
        (liftVar_wellScoped (liftVar_wellScoped hv))
        q (pushEnv b (pushEnv a env))]
      rw [evalVar_bound_zero q b (pushEnv a env),
        evalVar_liftVar_any (liftVar_wellScoped hv),
        evalVar_liftVar_any hv]
      exact hb
    have hEE := hCE hCEv
    rw [eval_orF_iff (fun x y : ZFSet.{u} => x ∈ y) hE12 hE3
      q (pushEnv b (pushEnv a env))] at hEE
    rcases hEE with hEE | hE3E
    · rw [eval_orF_iff (fun x y : ZFSet.{u} => x ∈ y) hE1 hE2
        q (pushEnv b (pushEnv a env))] at hEE
      rcases hEE with hE1E | hE2E
      · left
        rw [eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) hz1 hz2
          q (pushEnv b (pushEnv a env))] at hE1E
        rw [evalVar_bound_one q b a env,
          evalVar_bound_zero q b (pushEnv a env)] at hE1E
        exact hE1E
      · right; left
        rw [eval_e_iff (fun x y : ZFSet.{u} => x ∈ y) hz1 hz2
          q (pushEnv b (pushEnv a env))] at hE2E
        rw [evalVar_bound_one q b a env,
          evalVar_bound_zero q b (pushEnv a env)] at hE2E
        exact hE2E
    · right; right
      rw [eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) hz2 hz1
        q (pushEnv b (pushEnv a env))] at hE3E
      rw [evalVar_bound_zero q b (pushEnv a env),
        evalVar_bound_one q b a env] at hE3E
      exact hE3E
  · intro hprop a
    rw [eval_impF_iff (fun x y : ZFSet.{u} => x ∈ y) hA hB q (pushEnv a env)]
    intro hAE
    have ha : a ∈ EvalVar v hv q env := by
      have h' := (eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) hz
        (liftVar_wellScoped hv) q (pushEnv a env)).mp hAE
      rw [evalVar_bound_zero q a env, evalVar_liftVar_any hv] at h'
      exact h'
    apply (eval_allF_iff (fun x y : ZFSet.{u} => x ∈ y)
      (impF_wellScoped hC hE) q (pushEnv a env)).mpr
    intro b
    rw [eval_impF_iff (fun x y : ZFSet.{u} => x ∈ y) hC hE
      q (pushEnv b (pushEnv a env))]
    intro hCE
    have hb : b ∈ EvalVar v hv q env := by
      have h' := (eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) hz2
        (liftVar_wellScoped (liftVar_wellScoped hv))
        q (pushEnv b (pushEnv a env))).mp hCE
      rw [evalVar_bound_zero q b (pushEnv a env),
        evalVar_liftVar_any (liftVar_wellScoped hv),
        evalVar_liftVar_any hv] at h'
      exact h'
    rw [eval_orF_iff (fun x y : ZFSet.{u} => x ∈ y) hE12 hE3
      q (pushEnv b (pushEnv a env))]
    have hcases := hprop a ha b hb
    rcases hcases with hab | heqab | hba
    · apply Or.inl
      rw [eval_orF_iff (fun x y : ZFSet.{u} => x ∈ y) hE1 hE2
        q (pushEnv b (pushEnv a env))]
      apply Or.inl
      rw [eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) hz1 hz2
        q (pushEnv b (pushEnv a env))]
      rw [evalVar_bound_one q b a env,
        evalVar_bound_zero q b (pushEnv a env)]
      exact hab
    · apply Or.inl
      rw [eval_orF_iff (fun x y : ZFSet.{u} => x ∈ y) hE1 hE2
        q (pushEnv b (pushEnv a env))]
      apply Or.inr
      rw [eval_e_iff (fun x y : ZFSet.{u} => x ∈ y) hz1 hz2
        q (pushEnv b (pushEnv a env))]
      rw [evalVar_bound_one q b a env,
        evalVar_bound_zero q b (pushEnv a env)]
      exact heqab
    · apply Or.inr
      rw [eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) hz2 hz1
        q (pushEnv b (pushEnv a env))]
      rw [evalVar_bound_zero q b (pushEnv a env),
        evalVar_bound_one q b a env]
      exact hba

theorem eval_isEpsConnexAt_iff {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) (q : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (isEpsConnexAt v) (isEpsConnexAt_wellScoped hv) q env ↔
      ∀ a : ZFSet.{u}, a ∈ EvalVar v hv q env →
        ∀ b : ZFSet.{u}, b ∈ EvalVar v hv q env →
          a ∈ b ∨ a = b ∨ b ∈ a :=
  eval_isEpsConnexAt_aux hv (isEpsConnexAt_wellScoped hv) q env

private theorem eval_isZeroOrSuccAt_aux {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    (h : WellScoped d (isZeroOrSuccAt v) = true)
    (q : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (isZeroOrSuccAt v) h q env ↔
      EvalVar v hv q env = ∅ ∨
        ∃ z : ZFSet.{u}, z ∈ EvalVar v hv q env ∧
          EvalVar v hv q env = z ∪ {z} := by
  unfold isZeroOrSuccAt at h ⊢
  have hZ : WellScoped d (zeroAt v) = true := zeroAt_wellScoped hv
  have hz : WellScopedVar (d + 1) (.b .z) = true := bound_zero_wellScoped d
  have hVm : WellScoped (d + 1) (.m (.b .z) (liftVar v)) = true :=
    m_wellScoped hz (liftVar_wellScoped hv)
  have hVs : WellScoped (d + 1) (succAt (liftVar v) (.b .z)) = true :=
    succAt_wellScoped (liftVar_wellScoped hv) hz
  let Q : Formula := .q (.c (.m (.b .z) (liftVar v))
    (succAt (liftVar v) (.b .z)))
  have hQ : WellScoped d Q = true := andF_wellScoped hVm hVs
  change Eval (fun x y : ZFSet.{u} => x ∈ y) (orF (zeroAt v) Q)
      (orF_wellScoped hZ hQ) q env ↔ _
  rw [eval_orF_iff (fun x y : ZFSet.{u} => x ∈ y) hZ hQ q env]
  constructor
  · rintro (hzero | hQe)
    · left
      exact (eval_zeroAt_aux hv hZ q env).mp hzero
    · right
      change ∃ z : ZFSet.{u}, Eval (fun x y : ZFSet.{u} => x ∈ y)
          (.c (.m (.b .z) (liftVar v)) (succAt (liftVar v) (.b .z)))
          (andF_wellScoped hVm hVs) q (pushEnv z env) at hQe
      rcases hQe with ⟨z, hc⟩
      change Eval (fun x y : ZFSet.{u} => x ∈ y)
          (.m (.b .z) (liftVar v)) hVm q (pushEnv z env) ∧
        Eval (fun x y : ZFSet.{u} => x ∈ y)
          (succAt (liftVar v) (.b .z)) hVs q (pushEnv z env) at hc
      have hmem : z ∈ EvalVar v hv q env := by
        have h1 := (eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) hz
          (liftVar_wellScoped hv) q (pushEnv z env)).mp hc.1
        rw [evalVar_bound_zero q z env, evalVar_liftVar_any hv] at h1
        exact h1
      have hsucc : EvalVar v hv q env = z ∪ {z} := by
        have h2 := (eval_succAt_aux (liftVar_wellScoped hv) hz hVs
          q (pushEnv z env)).mp hc.2
        rw [evalVar_liftVar_any hv, evalVar_bound_zero q z env] at h2
        exact h2
      exact ⟨z, hmem, hsucc⟩
  · rintro (hzero | ⟨z, hmem, hsucc⟩)
    · left
      exact (eval_zeroAt_aux hv hZ q env).mpr hzero
    · right
      change ∃ z : ZFSet.{u}, Eval (fun x y : ZFSet.{u} => x ∈ y)
          (.c (.m (.b .z) (liftVar v)) (succAt (liftVar v) (.b .z)))
          (andF_wellScoped hVm hVs) q (pushEnv z env)
      refine ⟨z, ?_⟩
      change Eval (fun x y : ZFSet.{u} => x ∈ y)
          (.m (.b .z) (liftVar v)) hVm q (pushEnv z env) ∧
        Eval (fun x y : ZFSet.{u} => x ∈ y)
          (succAt (liftVar v) (.b .z)) hVs q (pushEnv z env)
      constructor
      · rw [eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) hz
          (liftVar_wellScoped hv) q (pushEnv z env)]
        rw [evalVar_bound_zero q z env, evalVar_liftVar_any hv]
        exact hmem
      · apply (eval_succAt_aux (liftVar_wellScoped hv) hz hVs
          q (pushEnv z env)).mpr
        rw [evalVar_liftVar_any hv, evalVar_bound_zero q z env]
        exact hsucc

theorem eval_isZeroOrSuccAt_iff {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) (q : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (isZeroOrSuccAt v) (isZeroOrSuccAt_wellScoped hv) q env ↔
      EvalVar v hv q env = ∅ ∨
        ∃ z : ZFSet.{u}, z ∈ EvalVar v hv q env ∧
          EvalVar v hv q env = z ∪ {z} :=
  eval_isZeroOrSuccAt_aux hv (isZeroOrSuccAt_wellScoped hv) q env

private def IsFiniteOrdinalSet (x : ZFSet.{u}) : Prop :=
  (∀ a ∈ x, ∀ b ∈ a, b ∈ x) ∧
  (∀ a ∈ x, ∀ b ∈ x, a ∈ b ∨ a = b ∨ b ∈ a) ∧
  (x = ∅ ∨ ∃ z ∈ x, x = z ∪ {z}) ∧
  (∀ u ∈ x, u = ∅ ∨ ∃ z ∈ u, u = z ∪ {z})

private theorem isFiniteOrdinalSet_iff {x : ZFSet.{u}} :
    IsFiniteOrdinalSet x ↔ ∃ m : ℕ, x = vnNat.{u} m := by
  constructor
  · intro hx
    revert hx
    refine ZFSet.inductionOn x ?_
    intro x ih hx
    rcases hx with ⟨hT, hC, hZS, hElem⟩
    rcases hZS with hxempty | ⟨z, hz, hxeq⟩
    · exact ⟨0, by rw [hxempty, vnNat_zero]⟩
    · have hzT : ∀ a ∈ z, ∀ b ∈ a, b ∈ z := by
        intro a ha b hb
        have hax : a ∈ x := by rw [hxeq]; simp [ha]
        have hbx : b ∈ x := hT a hax b hb
        have hbzx : b ∈ z ∪ {z} := by rwa [← hxeq]
        simp only [ZFSet.mem_union, ZFSet.mem_singleton] at hbzx
        rcases hbzx with hbz | hbz
        · exact hbz
        · exfalso
          have hza : z ∈ a := by rwa [hbz] at hb
          exact (ZFSet.rank_lt_of_mem ha).asymm (ZFSet.rank_lt_of_mem hza)
      have hzC : ∀ a ∈ z, ∀ b ∈ z, a ∈ b ∨ a = b ∨ b ∈ a := by
        intro a ha b hb
        have hax : a ∈ x := by rw [hxeq]; simp [ha]
        have hbx : b ∈ x := by rw [hxeq]; simp [hb]
        exact hC a hax b hbx
      have hzfin : IsFiniteOrdinalSet z :=
        ⟨hzT, hzC, hElem z hz, fun u hu => hElem u (by rw [hxeq]; simp [hu])⟩
      rcases ih z hz hzfin with ⟨m, hm⟩
      exact ⟨m + 1, by rw [hxeq, hm, ← vnNat_succ]⟩
  · rintro ⟨m, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha b hb
      rcases mem_vnNat_iff.mp ha with ⟨i, hi, rfl⟩
      rcases mem_vnNat_iff.mp hb with ⟨j, hj, rfl⟩
      exact mem_vnNat_iff.mpr ⟨j, lt_trans hj hi, rfl⟩
    · intro a ha b hb
      rcases mem_vnNat_iff.mp ha with ⟨i, hi, rfl⟩
      rcases mem_vnNat_iff.mp hb with ⟨j, hj, rfl⟩
      rcases lt_trichotomy i j with hij | hij | hij
      · exact Or.inl (mem_vnNat_iff.mpr ⟨i, hij, rfl⟩)
      · exact Or.inr (Or.inl (by rw [hij]))
      · exact Or.inr (Or.inr (mem_vnNat_iff.mpr ⟨j, hij, rfl⟩))
    · rcases m with _ | m
      · exact Or.inl vnNat_zero
      · exact Or.inr ⟨vnNat m, (vnNat_mem_iff m (m + 1)).mpr (Nat.lt_succ_self m),
          vnNat_succ m⟩
    · intro u hu
      rcases mem_vnNat_iff.mp hu with ⟨j, hj, rfl⟩
      rcases j with _ | j
      · exact Or.inl vnNat_zero
      · exact Or.inr ⟨vnNat j, (vnNat_mem_iff j (j + 1)).mpr (Nat.lt_succ_self j),
          vnNat_succ j⟩

private theorem eval_allElemZeroOrSucc_aux {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    (h : WellScoped d (allF (impF (.m (.b .z) (liftVar v))
      (isZeroOrSuccAt (.b .z)))) = true)
    (q : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y)
        (allF (impF (.m (.b .z) (liftVar v)) (isZeroOrSuccAt (.b .z)))) h q env ↔
      ∀ u : ZFSet.{u}, u ∈ EvalVar v hv q env →
        (u = ∅ ∨ ∃ z ∈ u, u = z ∪ {z}) := by
  let A : Formula := .m (.b .z) (liftVar v)
  let C : Formula := isZeroOrSuccAt (.b .z)
  change WellScoped (d + 1) (impF A C) = true at h
  have hz : WellScopedVar (d + 1) (.b .z) = true := bound_zero_wellScoped d
  have hA : WellScoped (d + 1) A = true :=
    m_wellScoped hz (liftVar_wellScoped hv)
  have hC : WellScoped (d + 1) C = true :=
    isZeroOrSuccAt_wellScoped hz
  change Eval (fun x y : ZFSet.{u} => x ∈ y) (allF (impF A C))
      (allF_wellScoped h) q env ↔ _
  rw [eval_allF_iff (fun x y : ZFSet.{u} => x ∈ y) h q env]
  constructor
  · intro hh u hu
    have hu' := hh u
    rw [eval_impF_iff (fun x y : ZFSet.{u} => x ∈ y) hA hC q (pushEnv u env)] at hu'
    have hAE : Eval (fun x y : ZFSet.{u} => x ∈ y) A hA q (pushEnv u env) := by
      rw [eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) hz (liftVar_wellScoped hv)
        q (pushEnv u env)]
      rw [evalVar_bound_zero q u env, evalVar_liftVar_any hv]
      exact hu
    have hCE := hu' hAE
    simpa only [evalVar_bound_zero] using
      (eval_isZeroOrSuccAt_aux hz hC q (pushEnv u env)).mp hCE
  · intro hprop u
    rw [eval_impF_iff (fun x y : ZFSet.{u} => x ∈ y) hA hC q (pushEnv u env)]
    intro hAE
    have hu : u ∈ EvalVar v hv q env := by
      have h' := (eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) hz
        (liftVar_wellScoped hv) q (pushEnv u env)).mp hAE
      rw [evalVar_bound_zero q u env, evalVar_liftVar_any hv] at h'
      exact h'
    apply (eval_isZeroOrSuccAt_aux hz hC q (pushEnv u env)).mpr
    simpa only [evalVar_bound_zero] using hprop u hu

private theorem eval_isFiniteOrdAt_aux {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    (h : WellScoped d (isFiniteOrdAt v) = true)
    (q : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (isFiniteOrdAt v) h q env ↔
      ∃ m : ℕ, EvalVar v hv q env = vnNat.{u} m := by
  unfold isFiniteOrdAt at h ⊢
  let T : Formula := isTransitiveAt v
  let C : Formula := isEpsConnexAt v
  let Z : Formula := isZeroOrSuccAt v
  let E : Formula := allF (impF (.m (.b .z) (liftVar v)) (isZeroOrSuccAt (.b .z)))
  have hT : WellScoped d T = true := isTransitiveAt_wellScoped hv
  have hC : WellScoped d C = true := isEpsConnexAt_wellScoped hv
  have hZ : WellScoped d Z = true := isZeroOrSuccAt_wellScoped hv
  have hz : WellScopedVar (d + 1) (.b .z) = true := bound_zero_wellScoped d
  have hE : WellScoped d E = true :=
    allF_wellScoped (impF_wellScoped
      (m_wellScoped hz (liftVar_wellScoped hv)) (isZeroOrSuccAt_wellScoped hz))
  have hCZ : WellScoped d (andF Z E) = true := andF_wellScoped hZ hE
  have hCE : WellScoped d (andF C (andF Z E)) = true :=
    andF_wellScoped hC hCZ
  have hAll : WellScoped d (andF T (andF C (andF Z E))) = true :=
    andF_wellScoped hT hCE
  change Eval (fun x y : ZFSet.{u} => x ∈ y)
      (andF T (andF C (andF Z E))) hAll q env ↔ _
  rw [eval_andF_iff (fun x y : ZFSet.{u} => x ∈ y) hT hCE q env]
  rw [eval_andF_iff (fun x y : ZFSet.{u} => x ∈ y) hC hCZ q env]
  rw [eval_andF_iff (fun x y : ZFSet.{u} => x ∈ y) hZ hE q env]
  rw [show Eval (fun x y : ZFSet.{u} => x ∈ y) (isTransitiveAt v) hT q env ↔
      ∀ a : ZFSet.{u}, a ∈ EvalVar v hv q env →
        ∀ b : ZFSet.{u}, b ∈ a → b ∈ EvalVar v hv q env from
    eval_isTransitiveAt_aux hv hT q env]
  rw [show Eval (fun x y : ZFSet.{u} => x ∈ y) (isEpsConnexAt v) hC q env ↔
      ∀ a : ZFSet.{u}, a ∈ EvalVar v hv q env →
        ∀ b : ZFSet.{u}, b ∈ EvalVar v hv q env →
          a ∈ b ∨ a = b ∨ b ∈ a from
    eval_isEpsConnexAt_aux hv hC q env]
  rw [show Eval (fun x y : ZFSet.{u} => x ∈ y) (isZeroOrSuccAt v) hZ q env ↔
      EvalVar v hv q env = ∅ ∨
        ∃ z : ZFSet.{u}, z ∈ EvalVar v hv q env ∧
          EvalVar v hv q env = z ∪ {z} from
    eval_isZeroOrSuccAt_aux hv hZ q env]
  rw [show Eval (fun x y : ZFSet.{u} => x ∈ y) E hE q env ↔
      ∀ u : ZFSet.{u}, u ∈ EvalVar v hv q env →
        (u = ∅ ∨ ∃ z ∈ u, u = z ∪ {z}) from
    eval_allElemZeroOrSucc_aux hv hE q env]
  change IsFiniteOrdinalSet (EvalVar v hv q env) ↔ _
  exact isFiniteOrdinalSet_iff

theorem eval_isFiniteOrdAt_iff {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) (q : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (isFiniteOrdAt v) (isFiniteOrdAt_wellScoped hv) q env ↔
      ∃ m : ℕ, EvalVar v hv q env = vnNat.{u} m :=
  eval_isFiniteOrdAt_aux hv (isFiniteOrdAt_wellScoped hv) q env

end SeventhDay
