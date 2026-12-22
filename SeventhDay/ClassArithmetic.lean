/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.ClassBinary

/-!
# Finite-graph arithmetic on the true class of ZF sets

This module adapts the finite-graph construction of the Kether arithmetic
templates to the direct `ZFSet` semantics.  The addition graph has a separate
starting value; the multiplication graph iterates addition.
-/

@[expose] public section

namespace SeventhDay

universe u

private theorem bound_zero_arith (d : ℕ) :
    WellScopedVar (d + 1) (.b .z) = true := by
  simp [WellScopedVar, Index.toNat]

theorem q_ws_arith {d : ℕ} {φ : Formula} (h : WellScoped (d + 1) φ = true) :
    WellScoped d (.q φ) = true := h

theorem m_ws_arith {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true) :
    WellScoped d (.m u v) = true := by
  simp only [WellScoped, Bool.and_eq_true]
  exact ⟨hu, hv⟩

theorem c_ws_arith {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true) :
    WellScoped d (.c φ ψ) = true := by
  simp only [WellScoped, Bool.and_eq_true]
  exact ⟨hφ, hψ⟩

theorem eval_allF_any {M : Type u} (E : M → M → Prop) {d : ℕ}
    {φ : Formula} {h : WellScoped d (allF φ) = true} (a : M) (env : Fin d → M) :
    Eval E (allF φ) h a env ↔ ∀ y : M, Eval E φ
      (by simpa only [allF, WellScoped] using h) a (pushEnv y env) := by
  have hφ : WellScoped (d + 1) φ = true := by
    simpa only [allF, WellScoped] using h
  have he : (allF_wellScoped hφ : WellScoped d (allF φ) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  exact eval_allF_iff E hφ a env

theorem eval_impF_any {M : Type u} (E : M → M → Prop) {d : ℕ}
    {φ ψ : Formula} {h : WellScoped d (impF φ ψ) = true} (a : M) (env : Fin d → M) :
    Eval E (impF φ ψ) h a env ↔
      (Eval E φ (by
        have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
          simpa only [impF, WellScoped, Bool.and_eq_true] using h
        exact hb.1) a env →
       Eval E ψ (by
        have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
          simpa only [impF, WellScoped, Bool.and_eq_true] using h
        exact hb.2) a env) := by
  have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
    simpa only [impF, WellScoped, Bool.and_eq_true] using h
  have he : (impF_wellScoped hb.1 hb.2 : WellScoped d (impF φ ψ) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  exact eval_impF_iff E hb.1 hb.2 a env

theorem eval_andF_any {M : Type u} (E : M → M → Prop) {d : ℕ}
    {φ ψ : Formula} {h : WellScoped d (andF φ ψ) = true} (a : M) (env : Fin d → M) :
    Eval E (andF φ ψ) h a env ↔
      Eval E φ (by
        have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
          simpa only [andF, WellScoped, Bool.and_eq_true] using h
        exact hb.1) a env ∧
      Eval E ψ (by
        have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
          simpa only [andF, WellScoped, Bool.and_eq_true] using h
        exact hb.2) a env := by
  have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
    simpa only [andF, WellScoped, Bool.and_eq_true] using h
  have he : (andF_wellScoped hb.1 hb.2 : WellScoped d (andF φ ψ) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  exact eval_andF_iff E hb.1 hb.2 a env

private theorem eval_of_proof {M : Type u} (E : M → M → Prop) {d : ℕ}
    {φ : Formula} {h₁ h₂ : WellScoped d φ = true} {a : M} {env : Fin d → M}
    (h : Eval E φ h₁ a env) : Eval E φ h₂ a env :=
  (eval_proof_irrel E φ h₁ h₂ a env).mp h

theorem evalVar_irrel_arith {M : Type u} {d : ℕ} {v : Var}
    (h₁ h₂ : WellScopedVar d v = true) (a : M) (env : Fin d → M) :
    EvalVar v h₁ a env = EvalVar v h₂ a env := by
  cases v with
  | x => rfl
  | b i => simp only [EvalVar]

theorem evalVar_zero_any_arith {M : Type u} {d : ℕ}
    (a y : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 1) (.b .z) = true) :
    EvalVar (.b .z) hv a (pushEnv y env) = y := by
  simp only [EvalVar]
  change pushEnv y env (0 : Fin (d + 1)) = y
  rw [pushEnv_zero]

theorem evalVar_bound_under_push_arith {M : Type u} {d : ℕ} {i : Index}
    (a y : M) (env : Fin d → M)
    {hv : WellScopedVar d (.b i) = true}
    {hv' : WellScopedVar (d + 1) (.b (.s i)) = true} :
    EvalVar (.b (.s i)) hv' a (pushEnv y env) = EvalVar (.b i) hv a env := by
  simp only [EvalVar, Index.toNat]
  let j : Fin d := ⟨i.toNat, by simpa [WellScopedVar] using of_decide_eq_true hv⟩
  change pushEnv y env j.succ = env j
  rw [pushEnv_succ]

theorem evalVar_one_any_arith {M : Type u} {d : ℕ}
    (a inner outer : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 2) (.b (.s .z)) = true) :
    EvalVar (.b (.s .z)) hv a (pushEnv inner (pushEnv outer env)) = outer := by
  have h0 := evalVar_irrel_arith hv (bound_zero_arith (d + 1)) a
    (pushEnv inner (pushEnv outer env))
  rw [h0]
  exact evalVar_zero_any_arith a outer (pushEnv inner env)
    (bound_zero_arith (d + 1))

theorem evalVar_lift2_any_arith {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    (hv' : WellScopedVar (d + 2) (liftVar (liftVar v)) = true)
    (a x y : M) (env : Fin d → M) :
    EvalVar (liftVar (liftVar v)) hv' a (pushEnv y (pushEnv x env)) =
      EvalVar v hv a env := by
  have h0 := evalVar_irrel_arith hv' (liftVar_wellScoped (liftVar_wellScoped hv))
    a (pushEnv y (pushEnv x env))
  rw [h0]
  rw [evalVar_liftVar (liftVar_wellScoped hv) a y (pushEnv x env)]
  rw [evalVar_liftVar hv a x env]

theorem evalVar_lift3_any_arith {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    (hv' : WellScopedVar (d + 3) (liftVar (liftVar (liftVar v))) = true)
    (a x y z : M) (env : Fin d → M) :
    EvalVar (liftVar (liftVar (liftVar v))) hv' a
        (pushEnv z (pushEnv y (pushEnv x env))) = EvalVar v hv a env := by
  have h0 := evalVar_irrel_arith hv'
    (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hv)))
    a (pushEnv z (pushEnv y (pushEnv x env)))
  rw [h0]
  rw [evalVar_liftVar (liftVar_wellScoped (liftVar_wellScoped hv))
    a z (pushEnv y (pushEnv x env))]
  rw [evalVar_liftVar (liftVar_wellScoped hv) a y (pushEnv x env)]
  rw [evalVar_liftVar hv a x env]

theorem evalVar_lift6_any_arith {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    (hv' : WellScopedVar (d + 6)
      (liftVar (liftVar (liftVar (liftVar (liftVar (liftVar v)))))) = true)
    (a z0 z1 z2 z3 z4 z5 : M) (env : Fin d → M) :
    EvalVar
        (liftVar (liftVar (liftVar (liftVar (liftVar (liftVar v)))))) hv' a
        (pushEnv z5 (pushEnv z4 (pushEnv z3 (pushEnv z2
          (pushEnv z1 (pushEnv z0 env)))))) = EvalVar v hv a env := by
  have h0 := evalVar_irrel_arith hv'
    (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hv))))))
    a (pushEnv z5 (pushEnv z4 (pushEnv z3 (pushEnv z2
      (pushEnv z1 (pushEnv z0 env))))))
  rw [h0]
  rw [evalVar_liftVar (liftVar_wellScoped (liftVar_wellScoped
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hv)))))
    a z5 (pushEnv z4 (pushEnv z3 (pushEnv z2 (pushEnv z1 (pushEnv z0 env)))))]
  rw [evalVar_liftVar (liftVar_wellScoped (liftVar_wellScoped
      (liftVar_wellScoped (liftVar_wellScoped hv))))
    a z4 (pushEnv z3 (pushEnv z2 (pushEnv z1 (pushEnv z0 env))))]
  rw [evalVar_liftVar (liftVar_wellScoped (liftVar_wellScoped
      (liftVar_wellScoped hv)))
    a z3 (pushEnv z2 (pushEnv z1 (pushEnv z0 env)))]
  rw [evalVar_liftVar (liftVar_wellScoped (liftVar_wellScoped hv))
    a z2 (pushEnv z1 (pushEnv z0 env))]
  rw [evalVar_liftVar (liftVar_wellScoped hv) a z1 (pushEnv z0 env)]
  rw [evalVar_liftVar hv a z0 env]

theorem evalVar_lift4_any_arith {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    (hv' : WellScopedVar (d + 4)
      (liftVar (liftVar (liftVar (liftVar v)))) = true)
    (a z0 z1 z2 z3 : M) (env : Fin d → M) :
    EvalVar (liftVar (liftVar (liftVar (liftVar v)))) hv' a
        (pushEnv z3 (pushEnv z2 (pushEnv z1 (pushEnv z0 env)))) =
      EvalVar v hv a env := by
  have h0 := evalVar_irrel_arith hv'
    (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped
      (liftVar_wellScoped hv))))
    a (pushEnv z3 (pushEnv z2 (pushEnv z1 (pushEnv z0 env))))
  rw [h0]
  rw [evalVar_liftVar (liftVar_wellScoped (liftVar_wellScoped
      (liftVar_wellScoped hv))) a z3
      (pushEnv z2 (pushEnv z1 (pushEnv z0 env)))]
  rw [evalVar_liftVar (liftVar_wellScoped (liftVar_wellScoped hv))
    a z2 (pushEnv z1 (pushEnv z0 env))]
  rw [evalVar_liftVar (liftVar_wellScoped hv) a z1 (pushEnv z0 env)]
  rw [evalVar_liftVar hv a z0 env]

theorem evalVar_index3_four {M : Type u} {d : ℕ}
    (a v0 v1 v2 v3 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 4) (.b (.s (.s (.s .z)))) = true) :
    EvalVar (.b (.s (.s (.s .z)))) hv a
      (pushEnv v3 (pushEnv v2 (pushEnv v1 (pushEnv v0 env)))) = v0 := by
  simp only [EvalVar, Index.toNat]
  change pushEnv v3 (pushEnv v2 (pushEnv v1 (pushEnv v0 env)))
    ((0 : Fin (d + 1)).succ.succ.succ) = v0
  rw [pushEnv_succ, pushEnv_succ, pushEnv_succ, pushEnv_zero]

theorem evalVar_index2_four {M : Type u} {d : ℕ}
    (a v0 v1 v2 v3 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 4) (.b (.s (.s .z))) = true) :
    EvalVar (.b (.s (.s .z))) hv a
      (pushEnv v3 (pushEnv v2 (pushEnv v1 (pushEnv v0 env)))) = v1 := by
  simp only [EvalVar, Index.toNat]
  change pushEnv v3 (pushEnv v2 (pushEnv v1 (pushEnv v0 env)))
    ((0 : Fin (d + 2)).succ.succ) = v1
  rw [pushEnv_succ, pushEnv_succ, pushEnv_zero]

theorem evalVar_index1_four {M : Type u} {d : ℕ}
    (a v0 v1 v2 v3 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 4) (.b (.s .z)) = true) :
    EvalVar (.b (.s .z)) hv a
      (pushEnv v3 (pushEnv v2 (pushEnv v1 (pushEnv v0 env)))) = v2 := by
  simp only [EvalVar, Index.toNat]
  change pushEnv v3 (pushEnv v2 (pushEnv v1 (pushEnv v0 env)))
    ((0 : Fin (d + 3)).succ) = v2
  rw [pushEnv_succ, pushEnv_zero]

theorem evalVar_index0_four {M : Type u} {d : ℕ}
    (a v0 v1 v2 v3 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 4) (.b .z) = true) :
    EvalVar (.b .z) hv a
      (pushEnv v3 (pushEnv v2 (pushEnv v1 (pushEnv v0 env)))) = v3 := by
  simp only [EvalVar, Index.toNat]
  change pushEnv v3 (pushEnv v2 (pushEnv v1 (pushEnv v0 env)))
    (0 : Fin (d + 4)) = v3
  rw [pushEnv_zero]

theorem evalVar_index2_three {M : Type u} {d : ℕ}
    (a v0 v1 v2 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 3) (.b (.s (.s .z))) = true) :
    EvalVar (.b (.s (.s .z))) hv a
      (pushEnv v2 (pushEnv v1 (pushEnv v0 env))) = v0 := by
  simp only [EvalVar, Index.toNat]
  change pushEnv v2 (pushEnv v1 (pushEnv v0 env))
    ((0 : Fin (d + 1)).succ.succ) = v0
  rw [pushEnv_succ, pushEnv_succ, pushEnv_zero]

/-- Existential finite graph on `n ∪ {n}` which starts at `base`, adds one at
each successor step, and ends at `out`. -/
def addStepAt (n base out : Var) : Formula :=
  .q (andF
    (graphDomainAt (.b .z) (liftVar n))
    (andF
      (graphUniqueAt (.b .z))
      (andF
        (graphBaseAt (.b .z) (liftVar base))
        (andF
          (graphStepAt (.b .z) (liftVar n))
          (pairMemAt (.b .z) (liftVar n) (liftVar out))))))

theorem addStepAt_wellScoped {d : ℕ} {n base out : Var}
    (hn : WellScopedVar d n = true) (hb : WellScopedVar d base = true)
    (ho : WellScopedVar d out = true) :
    WellScoped d (addStepAt n base out) = true := by
  unfold addStepAt
  change WellScoped (d + 1) (andF
    (graphDomainAt (.b .z) (liftVar n))
    (andF
      (graphUniqueAt (.b .z))
      (andF
        (graphBaseAt (.b .z) (liftVar base))
        (andF
          (graphStepAt (.b .z) (liftVar n))
          (pairMemAt (.b .z) (liftVar n) (liftVar out)))))) = true
  apply andF_wellScoped
  · exact graphDomainAt_wellScoped (bound_zero_arith d) (liftVar_wellScoped hn)
  apply andF_wellScoped
  · exact graphUniqueAt_wellScoped (bound_zero_arith d)
  apply andF_wellScoped
  · exact graphBaseAt_wellScoped (bound_zero_arith d) (liftVar_wellScoped hb)
  apply andF_wellScoped
  · exact graphStepAt_wellScoped (bound_zero_arith d) (liftVar_wellScoped hn)
  · exact pairMemAt_wellScoped (bound_zero_arith d)
      (liftVar_wellScoped hn) (liftVar_wellScoped ho)

/-- Semantic successor graph with a separate initial value. -/
def AddGraph (n base out F : ZFSet.{u}) : Prop :=
  (∀ i : ZFSet.{u}, i ∈ n ∨ i = n → ∃ z : ZFSet.{u}, ZFSet.pair i z ∈ F) ∧
  (∀ i z w : ZFSet.{u}, ZFSet.pair i z ∈ F → ZFSet.pair i w ∈ F → z = w) ∧
  (∃ i : ZFSet.{u}, i = ∅ ∧ ZFSet.pair i base ∈ F) ∧
  (∀ i z w j : ZFSet.{u}, i ∈ n → ZFSet.pair i z ∈ F →
    w = z ∪ {z} → j = i ∪ {i} → ZFSet.pair j w ∈ F) ∧
  ZFSet.pair n out ∈ F

theorem eval_addStepAt_aux {d : ℕ} {n base out : Var}
    (hn : WellScopedVar d n = true) (hb : WellScopedVar d base = true)
    (ho : WellScopedVar d out = true)
    (h : WellScoped d (addStepAt n base out) = true)
    (q : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (addStepAt n base out) h q env ↔
      ∃ F : ZFSet.{u}, AddGraph (EvalVar n hn q env)
        (EvalVar base hb q env) (EvalVar out ho q env) F := by
  unfold addStepAt at h ⊢
  change WellScoped (d + 1) (andF
    (graphDomainAt (.b .z) (liftVar n))
    (andF
      (graphUniqueAt (.b .z))
      (andF
        (graphBaseAt (.b .z) (liftVar base))
        (andF
          (graphStepAt (.b .z) (liftVar n))
          (pairMemAt (.b .z) (liftVar n) (liftVar out)))))) = true at h
  dsimp only [Eval] at h ⊢
  apply exists_congr
  intro F
  have hz : WellScopedVar (d + 1) (.b .z) = true := bound_zero_arith d
  have hn1 : WellScopedVar (d + 1) (liftVar n) = true := liftVar_wellScoped hn
  have hb1 : WellScopedVar (d + 1) (liftVar base) = true := liftVar_wellScoped hb
  have ho1 : WellScopedVar (d + 1) (liftVar out) = true := liftVar_wellScoped ho
  have hD : WellScoped (d + 1) (graphDomainAt (.b .z) (liftVar n)) = true :=
    graphDomainAt_wellScoped hz hn1
  have hU : WellScoped (d + 1) (graphUniqueAt (.b .z)) = true :=
    graphUniqueAt_wellScoped hz
  have hB : WellScoped (d + 1) (graphBaseAt (.b .z) (liftVar base)) = true :=
    graphBaseAt_wellScoped hz hb1
  have hS : WellScoped (d + 1) (graphStepAt (.b .z) (liftVar n)) = true :=
    graphStepAt_wellScoped hz hn1
  have hP : WellScoped (d + 1)
      (pairMemAt (.b .z) (liftVar n) (liftVar out)) = true :=
    pairMemAt_wellScoped hz hn1 ho1
  constructor
  · rintro ⟨hD', hU', hB', hS', hP'⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hd := (eval_graphDomainAt_aux hz hn1 hD q (pushEnv F env)).mp hD'
      simpa only [evalVar_zero_any_arith q F env, evalVar_liftVar_any hn] using hd
    · have hu := (eval_graphUniqueAt_aux hz hU q (pushEnv F env)).mp hU'
      simpa only [evalVar_zero_any_arith q F env] using hu
    · have hb0 := (eval_graphBaseAt_aux hz hb1 hB q (pushEnv F env)).mp hB'
      simpa only [evalVar_zero_any_arith q F env, evalVar_liftVar_any hb] using hb0
    · have hs := (eval_graphStepAt_aux hz hn1 hS q (pushEnv F env)).mp hS'
      simpa only [evalVar_zero_any_arith q F env, evalVar_liftVar_any hn] using hs
    · have hp := (eval_pairMemAt_aux hz hn1 ho1 hP q (pushEnv F env)).mp hP'
      simpa only [evalVar_zero_any_arith q F env, evalVar_liftVar_any hn,
        evalVar_liftVar_any ho] using hp
  · rintro ⟨hD', hU', hB', hS', hP'⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · apply (eval_graphDomainAt_aux hz hn1 hD q (pushEnv F env)).mpr
      simpa only [evalVar_zero_any_arith q F env, evalVar_liftVar_any hn] using hD'
    · apply (eval_graphUniqueAt_aux hz hU q (pushEnv F env)).mpr
      simpa only [evalVar_zero_any_arith q F env] using hU'
    · apply (eval_graphBaseAt_aux hz hb1 hB q (pushEnv F env)).mpr
      simpa only [evalVar_zero_any_arith q F env, evalVar_liftVar_any hb] using hB'
    · apply (eval_graphStepAt_aux hz hn1 hS q (pushEnv F env)).mpr
      simpa only [evalVar_zero_any_arith q F env, evalVar_liftVar_any hn] using hS'
    · apply (eval_pairMemAt_aux hz hn1 ho1 hP q (pushEnv F env)).mpr
      simpa only [evalVar_zero_any_arith q F env, evalVar_liftVar_any hn,
        evalVar_liftVar_any ho] using hP'

theorem eval_addStepAt_iff {d : ℕ} {n base out : Var}
    (hn : WellScopedVar d n = true) (hb : WellScopedVar d base = true)
    (ho : WellScopedVar d out = true)
    (q : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (addStepAt n base out) (addStepAt_wellScoped hn hb ho) q env ↔
      ∃ F : ZFSet.{u}, AddGraph (EvalVar n hn q env)
        (EvalVar base hb q env) (EvalVar out ho q env) F :=
  eval_addStepAt_aux hn hb ho (addStepAt_wellScoped hn hb ho) q env

/-- The explicit finite graph of `i ↦ a + i` for `i ≤ b`. -/
noncomputable def addGraphSet (a b : ℕ) : ZFSet.{u} :=
  ZFSet.pairSep (fun i z : ZFSet.{u} =>
      ∃ m : ℕ, i = vnNat m ∧ z = vnNat (a + m))
    (vnNat (b + 1)) (vnNat (a + b + 1))

theorem pair_mem_addGraphSet_iff {a b : ℕ} {i z : ZFSet.{u}} :
    ZFSet.pair i z ∈ addGraphSet.{u} a b ↔
      ∃ m : ℕ, m ≤ b ∧ i = vnNat m ∧ z = vnNat (a + m) := by
  rw [addGraphSet, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨p, hp, q, hq, hpq, hz⟩
    rw [ZFSet.pair_inj] at hpq
    rcases hpq with ⟨rfl, rfl⟩
    rcases mem_vnNat_iff.mp hp with ⟨m, hm, rfl⟩
    rcases hz with ⟨m', hm', rfl⟩
    have hmm : m = m' := vnNat_injective hm'
    subst m'
    refine ⟨m, by omega, rfl, rfl⟩
  · rintro ⟨m, hm, rfl, rfl⟩
    refine ⟨vnNat m, ?_, vnNat (a + m), ?_, rfl, ⟨m, rfl, rfl⟩⟩
    · exact mem_vnNat_iff.mpr ⟨m, by omega, rfl⟩
    · exact mem_vnNat_iff.mpr ⟨a + m, by omega, rfl⟩

theorem exists_addGraph_iff (a b : ℕ) (c : ZFSet.{u}) :
    (∃ F : ZFSet.{u}, AddGraph (vnNat b) (vnNat a) c F) ↔
      c = vnNat (a + b) := by
  constructor
  · rintro ⟨F, hdom, huniq, hbase, hstep, hfinal⟩
    have hval : ∀ m : ℕ, m ≤ b → ∀ z : ZFSet.{u},
        ZFSet.pair (vnNat m) z ∈ F → z = vnNat (a + m) := by
      intro m
      induction m with
      | zero =>
          intro _ z hz
          rcases hbase with ⟨i₀, hi₀, hpair₀⟩
          have hpair : ZFSet.pair (vnNat 0) (vnNat a) ∈ F := by
            simpa only [vnNat_zero, hi₀] using hpair₀
          have h := huniq (vnNat 0) z (vnNat a) hz hpair
          simpa only [Nat.add_zero] using h
      | succ m ih =>
          intro hm z hz
          have hmb : m < b := by omega
          have hmem : vnNat m ∈ vnNat b := (vnNat_mem_iff m b).mpr hmb
          rcases hdom (vnNat m) (Or.inl hmem) with ⟨z₀, hz₀⟩
          have hz₀val : z₀ = vnNat (a + m) := ih (by omega) z₀ hz₀
          have hzsucc : vnNat (a + m + 1) = z₀ ∪ {z₀} := by
            rw [hz₀val]
            exact vnNat_succ (a + m)
          have hmsucc : vnNat m ∪ {vnNat m} = vnNat (m + 1) :=
            (vnNat_succ m).symm
          have hstepVal := hstep (vnNat m) z₀ (vnNat (a + m + 1)) (vnNat (m + 1))
            hmem hz₀ hzsucc hmsucc.symm
          have h := huniq (vnNat (m + 1)) z (vnNat (a + m + 1)) hz hstepVal
          simpa only [Nat.add_assoc] using h
    have h := hval b (le_refl b) c hfinal
    simpa only using h
  · intro hc
    refine ⟨addGraphSet a b, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have hi' : ∃ m : ℕ, m ≤ b ∧ i = vnNat m := by
        rcases hi with hi | rfl
        · rcases mem_vnNat_iff.mp hi with ⟨m, hm, rfl⟩
          exact ⟨m, by omega, rfl⟩
        · exact ⟨b, le_refl b, rfl⟩
      rcases hi' with ⟨m, hm, rfl⟩
      exact ⟨vnNat (a + m), (pair_mem_addGraphSet_iff).mpr ⟨m, hm, rfl, rfl⟩⟩
    · intro i z w hiz hiw
      rcases (pair_mem_addGraphSet_iff).mp hiz with ⟨m, hm, rfl, rfl⟩
      rcases (pair_mem_addGraphSet_iff).mp hiw with ⟨n, hn, hi, rfl⟩
      have hmn : m = n := vnNat_injective hi
      subst n
      rfl
    · refine ⟨vnNat 0, vnNat_zero, ?_⟩
      exact (pair_mem_addGraphSet_iff).mpr ⟨0, Nat.zero_le b, rfl, by simp⟩
    · intro i z w j hi hiz hwz hji
      rcases mem_vnNat_iff.mp hi with ⟨m, hm, rfl⟩
      rcases (pair_mem_addGraphSet_iff).mp hiz with ⟨t, ht, hi, hz⟩
      have htm : m = t := vnNat_injective hi
      subst t
      have hw : w = vnNat (a + (m + 1)) := by
        rw [hwz, hz, ← vnNat_succ, Nat.add_assoc]
      have hj : j = vnNat (m + 1) := by
        rw [hji, ← vnNat_succ]
      rw [hj, hw]
      exact (pair_mem_addGraphSet_iff).mpr ⟨m + 1, by omega, rfl, rfl⟩
    · rw [hc]
      exact (pair_mem_addGraphSet_iff).mpr ⟨b, le_refl b, rfl, rfl⟩

/-- Ternary addition relation in the object language. -/
def addRel (a b out : Var) : Formula := addStepAt b a out

theorem addRel_wellScoped {d : ℕ} {a b out : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d out = true) :
    WellScoped d (addRel a b out) = true :=
  addStepAt_wellScoped hb ha ho

theorem eval_addRel_iff {d : ℕ} {a b out : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d out = true)
    (q : ZFSet.{u}) (env : Fin d → ZFSet.{u}) {m n : ℕ}
    (hm : EvalVar a ha q env = vnNat m)
    (hn : EvalVar b hb q env = vnNat n) :
    ClassEval (addRel a b out) (addRel_wellScoped ha hb ho) q env ↔
      EvalVar out ho q env = vnNat (m + n) := by
  unfold addRel
  rw [eval_addStepAt_iff hb ha ho q env]
  rw [hm, hn]
  constructor
  · rintro ⟨F, hF⟩
    exact (exists_addGraph_iff m n _).mp ⟨F, hF⟩
  · intro hout
    exact (exists_addGraph_iff m n _).mpr hout

/-- Base clause of the multiplication graph: the empty ordinal maps to zero. -/
def mulBase : Formula :=
  .q (andF (zeroAt (.b .z))
    (pairMemAt (.b (.s (.s .z))) (.b .z) (.b .z)))

/-- Successor step clause for multiplication: each graph edge `i ↦ x` extends
to `i+1 ↦ x+a`. -/
def mulStep (a b : Var) : Formula :=
  let cond : Formula := .m (.b .z) (liftVar (liftVar (liftVar b)))
  let succPred : Formula := succAt (.b .z) (.b (.s .z))
  let antecedent : Formula :=
    .c
      (pairMemAt (.b (.s (.s (.s (.s (.s .z))))))
        (.b (.s (.s (.s .z)))) (.b (.s .z)))
      (pairMemAt (.b (.s (.s (.s (.s (.s .z))))))
        (.b (.s (.s .z))) (.b .z))
  let sum : Formula :=
    addRel
      (liftVar (liftVar (liftVar (liftVar (liftVar (liftVar a))))))
      (.b (.s .z)) (.b .z)
  allF (impF cond (allF (impF succPred (allF (allF (impF antecedent sum))))))

/-- Object-language multiplication: a finite graph on `b ∪ {b}` starts at zero
and adds `a` at every successor step. -/
def mulAt (a b out : Var) : Formula :=
  let b₂ : Var := liftVar (liftVar b)
  let out₂ : Var := liftVar (liftVar out)
  let F : Var := .b (.s .z)
  .q (.q
    (andF (graphDomainAt F b₂)
      (andF (graphUniqueAt F)
        (andF mulBase
          (andF (mulStep a b) (pairMemAt F b₂ out₂))))))

private theorem mulBase_wellScoped (d : ℕ) :
    WellScoped (d + 2) mulBase = true := by
  have hb0 : WellScopedVar (d + 3) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hF : WellScopedVar (d + 3) (.b (.s (.s .z))) = true := by
    simp [WellScopedVar, Index.toNat]
  unfold mulBase
  apply andF_wellScoped
  · exact zeroAt_wellScoped hb0
  · exact pairMemAt_wellScoped hF hb0 hb0

private theorem mulStep_wellScoped {d : ℕ} {a b : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true) :
    WellScoped (d + 2) (mulStep a b) = true := by
  have hb3 : WellScopedVar (d + 3)
      (liftVar (liftVar (liftVar b))) = true :=
    liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hb))
  have ha6 : WellScopedVar (d + 6)
      (liftVar (liftVar (liftVar (liftVar (liftVar (liftVar a)))))) = true :=
    liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped ha)))))
  have hb6 : WellScopedVar (d + 6) (.b (.s .z)) = true := by
    simp [WellScopedVar, Index.toNat]
  have hb0 : WellScopedVar (d + 6) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hAdd : WellScoped (d + 6)
      (addRel
        (liftVar (liftVar (liftVar (liftVar (liftVar (liftVar a))))))
        (.b (.s .z)) (.b .z)) = true :=
    addRel_wellScoped ha6 hb6 hb0
  unfold mulStep
  dsimp only
  apply allF_wellScoped
  apply impF_wellScoped
  · exact m_ws_arith (by simp [WellScopedVar, Index.toNat]) hb3
  apply allF_wellScoped
  apply impF_wellScoped
  · exact succAt_wellScoped (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
  apply allF_wellScoped
  apply allF_wellScoped
  apply impF_wellScoped
  · apply c_ws_arith
    · exact pairMemAt_wellScoped (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat]) (by simp [WellScopedVar, Index.toNat])
    · exact pairMemAt_wellScoped (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat]) (by simp [WellScopedVar, Index.toNat])
  · exact hAdd

theorem mulAt_wellScoped {d : ℕ} {a b out : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d out = true) :
    WellScoped d (mulAt a b out) = true := by
  have hb2 : WellScopedVar (d + 2) (liftVar (liftVar b)) = true :=
    liftVar_wellScoped (liftVar_wellScoped hb)
  have ho2 : WellScopedVar (d + 2) (liftVar (liftVar out)) = true :=
    liftVar_wellScoped (liftVar_wellScoped ho)
  have hF2 : WellScopedVar (d + 2) (.b (.s .z)) = true := by
    simp [WellScopedVar, Index.toNat]
  unfold mulAt
  dsimp only
  change WellScoped (d + 2) (andF
    (graphDomainAt (.b (.s .z)) (liftVar (liftVar b)))
    (andF (graphUniqueAt (.b (.s .z)))
      (andF mulBase
        (andF (mulStep a b)
          (pairMemAt (.b (.s .z)) (liftVar (liftVar b))
            (liftVar (liftVar out))))))) = true
  apply andF_wellScoped
  · exact graphDomainAt_wellScoped hF2 hb2
  apply andF_wellScoped
  · exact graphUniqueAt_wellScoped hF2
  apply andF_wellScoped
  · exact mulBase_wellScoped d
  apply andF_wellScoped
  · exact mulStep_wellScoped (d := d) ha hb
  · exact pairMemAt_wellScoped hF2 hb2 ho2

/-- Semantic multiplication graph on `b ∪ {b}`, with initial value zero and
successor step `x ↦ x+a`. -/
def MulGraph (a b out F : ZFSet.{u}) : Prop :=
  (∀ i : ZFSet.{u}, i ∈ b ∨ i = b → ∃ z : ZFSet.{u}, ZFSet.pair i z ∈ F) ∧
  (∀ i z w : ZFSet.{u}, ZFSet.pair i z ∈ F → ZFSet.pair i w ∈ F → z = w) ∧
  (∃ i : ZFSet.{u}, i = ∅ ∧ ZFSet.pair i ∅ ∈ F) ∧
  (∀ i z w j : ZFSet.{u}, i ∈ b → ZFSet.pair i z ∈ F →
    ZFSet.pair j w ∈ F → j = i ∪ {i} →
    ∃ G : ZFSet.{u}, AddGraph z a w G) ∧
  ZFSet.pair b out ∈ F


set_option linter.longDeclaration false in
theorem eval_mulAt_aux {d : ℕ} {a b out : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d out = true)
    (h : WellScoped d (mulAt a b out) = true)
    (q : ZFSet.{u}) (env : Fin d → ZFSet.{u}) {m n : ℕ}
    (hm : EvalVar a ha q env = vnNat m)
    (hn : EvalVar b hb q env = vnNat n) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (mulAt a b out) h q env ↔
      ∃ F : ZFSet.{u}, ∃ _D : ZFSet.{u}, MulGraph (vnNat m) (vnNat n)
        (EvalVar out ho q env) F := by
  unfold mulAt at h ⊢
  dsimp only at h ⊢
  change WellScoped (d + 2) (andF
    (graphDomainAt (.b (.s .z)) (liftVar (liftVar b)))
    (andF (graphUniqueAt (.b (.s .z)))
      (andF mulBase
        (andF (mulStep a b)
          (pairMemAt (.b (.s .z)) (liftVar (liftVar b))
            (liftVar (liftVar out))))))) = true at h
  dsimp only [Eval] at h ⊢
  apply exists_congr
  intro F
  apply exists_congr
  intro D
  have hF2 : WellScopedVar (d + 2) (.b (.s .z)) = true := by
    simp [WellScopedVar, Index.toNat]
  have hb2 : WellScopedVar (d + 2) (liftVar (liftVar b)) = true :=
    liftVar_wellScoped (liftVar_wellScoped hb)
  have ho2 : WellScopedVar (d + 2) (liftVar (liftVar out)) = true :=
    liftVar_wellScoped (liftVar_wellScoped ho)
  have hD : WellScoped (d + 2)
      (graphDomainAt (.b (.s .z)) (liftVar (liftVar b))) = true :=
    graphDomainAt_wellScoped hF2 hb2
  have hU : WellScoped (d + 2) (graphUniqueAt (.b (.s .z))) = true :=
    graphUniqueAt_wellScoped hF2
  have hB : WellScoped (d + 2) mulBase = true := mulBase_wellScoped d
  have hS : WellScoped (d + 2) (mulStep a b) = true :=
    mulStep_wellScoped (d := d) ha hb
  have hP : WellScoped (d + 2)
      (pairMemAt (.b (.s .z)) (liftVar (liftVar b))
        (liftVar (liftVar out))) = true :=
    pairMemAt_wellScoped hF2 hb2 ho2
  let stk : Fin (d + 2) → ZFSet.{u} := pushEnv D (pushEnv F env)
  have hFval : EvalVar (.b (.s .z)) hF2 q stk = F :=
    evalVar_one_any_arith q D F env hF2
  have hbval : EvalVar (liftVar (liftVar b)) hb2 q stk = vnNat n := by
    rw [evalVar_lift2_any_arith hb hb2 q F D env, hn]
  have hoval : EvalVar (liftVar (liftVar out)) ho2 q stk = EvalVar out ho q env :=
    evalVar_lift2_any_arith ho ho2 q F D env
  constructor
  · rintro ⟨hD', hU', hB', hS', hP'⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have hd := (eval_graphDomainAt_aux hF2 hb2 hD q stk).mp hD'
      have hd' := hd i (by simpa only [hbval] using hi)
      simpa only [hFval] using hd'
    · intro i z w hiz hiw
      have hu := (eval_graphUniqueAt_aux hF2 hU q stk).mp hU'
      exact hu i z w (by simpa only [hFval] using hiz)
        (by simpa only [hFval] using hiw)
    · have hzC : Eval (fun x y : ZFSet.{u} => x ∈ y) mulBase hB q stk :=
        eval_of_proof _ hB'
      unfold mulBase at hzC
      dsimp only [Eval] at hzC
      rcases hzC with ⟨i, hi0E, hipE⟩
      have hzws : WellScopedVar (d + 3) (.b .z) = true := by
        simp [WellScopedVar, Index.toNat]
      have hi0C : ClassEval (zeroAt (.b .z)) (zeroAt_wellScoped hzws)
          q (pushEnv i stk) := eval_of_proof _ hi0E
      rw [eval_zeroAt_iff hzws] at hi0C
      rw [evalVar_zero_any_arith q i stk] at hi0C
      have hF3 : WellScopedVar (d + 3) (.b (.s (.s .z))) = true := by
        simp [WellScopedVar, Index.toNat]
      have hipC : ClassEval (pairMemAt (.b (.s (.s .z))) (.b .z) (.b .z))
          (pairMemAt_wellScoped hF3 hzws hzws) q (pushEnv i stk) :=
        eval_of_proof _ hipE
      unfold ClassEval at hipC
      rw [eval_pairMemAt_iff hF3 hzws hzws] at hipC
      rw [evalVar_index2_three q F D i env hF3,
        evalVar_zero_any_arith q i stk] at hipC
      exact ⟨i, hi0C, by simpa only [hi0C] using hipC⟩
    · intro i z w j hi hiz hjw hji
      have hall := hS'
      unfold mulStep at hall
      dsimp only at hall
      have h1 := ((eval_allF_any (fun x y : ZFSet.{u} => x ∈ y) q stk).mp hall) i
      have h2 := (eval_impF_any (fun x y : ZFSet.{u} => x ∈ y)
        q (pushEnv i stk)).mp h1
      have h3ws : WellScopedVar (d + 3) (liftVar (liftVar (liftVar b))) = true :=
        liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hb))
      have hcondC : Eval (fun x y : ZFSet.{u} => x ∈ y)
          (.m (.b .z) (liftVar (liftVar (liftVar b))))
          (m_ws_arith (by simp [WellScopedVar, Index.toNat]) h3ws) q
          (pushEnv i stk) := by
        dsimp only [Eval]
        rw [evalVar_zero_any_arith q i stk,
          evalVar_lift3_any_arith hb h3ws q F D i env, hn]
        exact hi
      have h3 := h2 (eval_of_proof _ hcondC)
      have h4 := ((eval_allF_any (fun x y : ZFSet.{u} => x ∈ y)
        q (pushEnv i stk)).mp h3) j
      have h5 := (eval_impF_any (fun x y : ZFSet.{u} => x ∈ y)
        q (pushEnv j (pushEnv i stk))).mp h4
      have hw1 : WellScopedVar (d + 4) (.b .z) = true := by
        simp [WellScopedVar, Index.toNat]
      have hi1 : WellScopedVar (d + 4) (.b (.s .z)) = true := by
        simp [WellScopedVar, Index.toNat]
      have hsuccC : ClassEval
          (succAt (.b .z) (.b (.s .z))) (succAt_wellScoped hw1 hi1)
          q (pushEnv j (pushEnv i stk)) := by
        rw [eval_succAt_iff hw1 hi1]
        rw [evalVar_zero_any_arith q j (pushEnv i stk)]
        rw [evalVar_one_any_arith q j i stk]
        exact hji
      have h6 := h5 (eval_of_proof _ hsuccC)
      have h7 := ((eval_allF_any (fun x y : ZFSet.{u} => x ∈ y)
        q (pushEnv j (pushEnv i stk))).mp h6) z
      have h8 := ((eval_allF_any (fun x y : ZFSet.{u} => x ∈ y)
        q (pushEnv z (pushEnv j (pushEnv i stk)))).mp h7) w
      have h9 := (eval_impF_any (fun x y : ZFSet.{u} => x ∈ y)
        q (pushEnv w (pushEnv z (pushEnv j (pushEnv i stk))))).mp h8
      let stk4 : Fin (d + 6) → ZFSet.{u} :=
        pushEnv w (pushEnv z (pushEnv j (pushEnv i stk)))
      let Fv6 : Var := .b (.s (.s (.s (.s (.s .z)))))
      let Jv6 : Var := .b (.s (.s .z))
      let Iv6 : Var := .b (.s (.s (.s .z)))
      let Zv6 : Var := .b (.s .z)
      have hF4ws : WellScopedVar (d + 6) Fv6 = true := by
        simp [Fv6, WellScopedVar, Index.toNat]
      have hJ4ws : WellScopedVar (d + 6) Jv6 = true := by
        simp [Jv6, WellScopedVar, Index.toNat]
      have hI4ws : WellScopedVar (d + 6) Iv6 = true := by
        simp [Iv6, WellScopedVar, Index.toNat]
      have hZ4ws : WellScopedVar (d + 6) Zv6 = true := by
        simp [Zv6, WellScopedVar, Index.toNat]
      have hW4ws : WellScopedVar (d + 6) (.b .z) = true := by
        simp [WellScopedVar, Index.toNat]
      have hF4eval : EvalVar Fv6 hF4ws q stk4 = F := by
        have h0 := evalVar_lift4_any_arith hF2 hF4ws q i j z w stk
        exact h0.trans hFval
      have hI4eval : EvalVar Iv6 hI4ws q stk4 = i :=
        evalVar_index3_four q i j z w stk hI4ws
      have hJ4eval : EvalVar Jv6 hJ4ws q stk4 = j :=
        evalVar_index2_four q i j z w stk hJ4ws
      have hZ4eval : EvalVar Zv6 hZ4ws q stk4 = z :=
        evalVar_index1_four q i j z w stk hZ4ws
      have hW4eval : EvalVar (.b .z) hW4ws q stk4 = w :=
        evalVar_index0_four q i j z w stk hW4ws
      have hpair1 : ClassEval (pairMemAt Fv6 Iv6 Zv6)
          (pairMemAt_wellScoped hF4ws hI4ws hZ4ws) q stk4 := by
        unfold ClassEval
        rw [eval_pairMemAt_iff hF4ws hI4ws hZ4ws]
        rw [hF4eval, hI4eval, hZ4eval]
        exact hiz
      have hpair2 : ClassEval (pairMemAt Fv6 Jv6 (.b .z))
          (pairMemAt_wellScoped hF4ws hJ4ws hW4ws) q stk4 := by
        unfold ClassEval
        rw [eval_pairMemAt_iff hF4ws hJ4ws hW4ws]
        rw [hF4eval, hJ4eval, hW4eval]
        exact hjw
      have hanteC : Eval (fun x y : ZFSet.{u} => x ∈ y)
          (andF (pairMemAt Fv6 Iv6 Zv6)
            (pairMemAt Fv6 Jv6 (.b .z)))
          (andF_wellScoped (pairMemAt_wellScoped hF4ws hI4ws hZ4ws)
            (pairMemAt_wellScoped hF4ws hJ4ws hW4ws)) q stk4 :=
        (eval_andF_iff _ (pairMemAt_wellScoped hF4ws hI4ws hZ4ws)
          (pairMemAt_wellScoped hF4ws hJ4ws hW4ws) q stk4).mpr
            ⟨hpair1, hpair2⟩
      have h10 := h9 (eval_of_proof _ hanteC)
      let A6 : Var := liftVar (liftVar (liftVar (liftVar (liftVar (liftVar a)))))
      have hA6ws : WellScopedVar (d + 6) A6 = true := by
        simp only [A6]
        exact liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped
          (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped ha)))))
      have hsumC : ClassEval (addRel A6 Zv6 (.b .z))
          (addRel_wellScoped hA6ws hZ4ws hW4ws) q stk4 :=
        eval_of_proof _ h10
      unfold addRel at hsumC
      rw [eval_addStepAt_iff hZ4ws hA6ws hW4ws q stk4] at hsumC
      rcases hsumC with ⟨G, hG⟩
      refine ⟨G, ?_⟩
      have hA6eval : EvalVar A6 hA6ws q stk4 = vnNat m := by
        have h0 := evalVar_lift6_any_arith ha hA6ws q F D i j z w env
        exact h0.trans hm
      simpa only [hZ4eval, hA6eval, hW4eval] using hG
    · have hp : Eval (fun x y : ZFSet.{u} => x ∈ y)
          (pairMemAt (.b (.s .z)) (liftVar (liftVar b))
            (liftVar (liftVar out)))
          (pairMemAt_wellScoped hF2 hb2 ho2) q stk :=
        eval_of_proof _ hP'
      rw [eval_pairMemAt_iff hF2 hb2 ho2] at hp
      rw [hFval, hbval, hoval] at hp
      simpa only using hp
  · intro hmul
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · apply (eval_graphDomainAt_aux hF2 hb2 hD q stk).mpr
      intro i hi
      apply hmul.1 i
      simpa only [hbval] using hi
    · apply (eval_graphUniqueAt_aux hF2 hU q stk).mpr
      intro i z w hiz hiw
      exact hmul.2.1 i z w (by simpa only [hFval] using hiz)
        (by simpa only [hFval] using hiw)
    · have hzC : ClassEval mulBase hB q stk := by
        unfold mulBase
        rcases hmul.2.2.1 with ⟨i, hi0, hip⟩
        refine ⟨i, ?_⟩
        apply (eval_andF_any (fun x y : ZFSet.{u} => x ∈ y)
          q (pushEnv i stk)).mpr
        constructor
        · have hzws : WellScopedVar (d + 3) (.b .z) = true := by
            simp [WellScopedVar, Index.toNat]
          have hi0C : ClassEval (zeroAt (.b .z)) (zeroAt_wellScoped hzws)
              q (pushEnv i stk) := by
            rw [eval_zeroAt_iff hzws]
            rw [evalVar_zero_any_arith q i stk]
            exact hi0
          exact eval_of_proof _ hi0C
        · have hzws : WellScopedVar (d + 3) (.b .z) = true := by
            simp [WellScopedVar, Index.toNat]
          have hF3 : WellScopedVar (d + 3) (.b (.s (.s .z))) = true := by
            simp [WellScopedVar, Index.toNat]
          have hpairE : ClassEval (pairMemAt (.b (.s (.s .z))) (.b .z) (.b .z))
              (pairMemAt_wellScoped hF3 hzws hzws) q (pushEnv i stk) := by
            unfold ClassEval
            rw [eval_pairMemAt_iff hF3 hzws hzws]
            rw [evalVar_index2_three q F D i env hF3,
              evalVar_zero_any_arith q i stk]
            simpa only [hi0] using hip
          exact eval_of_proof _ hpairE
      exact eval_of_proof _ hzC
    · unfold mulStep
      dsimp only
      apply (eval_allF_any (fun x y : ZFSet.{u} => x ∈ y) q stk).mpr
      intro i
      apply (eval_impF_any (fun x y : ZFSet.{u} => x ∈ y) q (pushEnv i stk)).mpr
      intro hiE
      have hi' : i ∈ vnNat n := by
        have h3ws : WellScopedVar (d + 3) (liftVar (liftVar (liftVar b))) = true :=
          liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hb))
        have hc : Eval (fun x y : ZFSet.{u} => x ∈ y)
            (.m (.b .z) (liftVar (liftVar (liftVar b))))
            (m_ws_arith (bound_zero_arith (d + 2)) h3ws) q (pushEnv i stk) :=
          eval_of_proof _ hiE
        dsimp only [Eval] at hc
        rw [evalVar_zero_any_arith q i stk,
          evalVar_lift3_any_arith hb _ q F D i env, hn] at hc
        exact hc
      apply (eval_allF_any (fun x y : ZFSet.{u} => x ∈ y)
        q (pushEnv i stk)).mpr
      intro j
      apply (eval_impF_any (fun x y : ZFSet.{u} => x ∈ y)
        q (pushEnv j (pushEnv i stk))).mpr
      intro hsuccE
      have hji : j = i ∪ {i} := by
        have hw1 : WellScopedVar (d + 4) (.b .z) = true := by
          simp [WellScopedVar, Index.toNat]
        have hi1 : WellScopedVar (d + 4) (.b (.s .z)) = true := by
          simp [WellScopedVar, Index.toNat]
        have hs : ClassEval
            (succAt (.b .z) (.b (.s .z))) (succAt_wellScoped hw1 hi1) q
            (pushEnv j (pushEnv i stk)) := eval_of_proof _ hsuccE
        rw [eval_succAt_iff hw1 hi1, evalVar_zero_any_arith q j (pushEnv i stk),
          evalVar_one_any_arith q j i stk] at hs
        exact hs
      apply (eval_allF_any (fun x y : ZFSet.{u} => x ∈ y)
        q (pushEnv j (pushEnv i stk))).mpr
      intro x
      apply (eval_allF_any (fun x y : ZFSet.{u} => x ∈ y)
        q (pushEnv x (pushEnv j (pushEnv i stk)))).mpr
      intro y
      apply (eval_impF_any (fun x y : ZFSet.{u} => x ∈ y)
        q (pushEnv y (pushEnv x (pushEnv j (pushEnv i stk))))).mpr
      intro hanteE
      let stk4 : Fin (d + 6) → ZFSet.{u} :=
        pushEnv y (pushEnv x (pushEnv j (pushEnv i stk)))
      let Fv6 : Var := .b (.s (.s (.s (.s (.s .z)))))
      let Jv6 : Var := .b (.s (.s .z))
      let Iv6 : Var := .b (.s (.s (.s .z)))
      let Zv6 : Var := .b (.s .z)
      have hF4ws : WellScopedVar (d + 6) Fv6 = true := by
        simp [Fv6, WellScopedVar, Index.toNat]
      have hJ4ws : WellScopedVar (d + 6) Jv6 = true := by
        simp [Jv6, WellScopedVar, Index.toNat]
      have hI4ws : WellScopedVar (d + 6) Iv6 = true := by
        simp [Iv6, WellScopedVar, Index.toNat]
      have hZ4ws : WellScopedVar (d + 6) Zv6 = true := by
        simp [Zv6, WellScopedVar, Index.toNat]
      have hW4ws : WellScopedVar (d + 6) (.b .z) = true := by
        simp [WellScopedVar, Index.toNat]
      have hF4eval : EvalVar Fv6 hF4ws q stk4 = F := by
        have h0 := evalVar_lift4_any_arith hF2 hF4ws q i j x y stk
        exact h0.trans hFval
      have hI4eval : EvalVar Iv6 hI4ws q stk4 = i :=
        evalVar_index3_four q i j x y stk hI4ws
      have hJ4eval : EvalVar Jv6 hJ4ws q stk4 = j :=
        evalVar_index2_four q i j x y stk hJ4ws
      have hZ4eval : EvalVar Zv6 hZ4ws q stk4 = x :=
        evalVar_index1_four q i j x y stk hZ4ws
      have hW4eval : EvalVar (.b .z) hW4ws q stk4 = y :=
        evalVar_index0_four q i j x y stk hW4ws
      have hanteC : ClassEval
          (andF (pairMemAt Fv6 Iv6 Zv6)
            (pairMemAt Fv6 Jv6 (.b .z)))
          (andF_wellScoped (pairMemAt_wellScoped hF4ws hI4ws hZ4ws)
            (pairMemAt_wellScoped hF4ws hJ4ws hW4ws)) q stk4 :=
        eval_of_proof _ hanteE
      unfold ClassEval at hanteC
      rw [eval_andF_iff _ (pairMemAt_wellScoped hF4ws hI4ws hZ4ws)
        (pairMemAt_wellScoped hF4ws hJ4ws hW4ws)] at hanteC
      rcases hanteC with ⟨hp1E, hp2E⟩
      have hp1 : ClassEval (pairMemAt Fv6 Iv6 Zv6)
          (pairMemAt_wellScoped hF4ws hI4ws hZ4ws) q stk4 :=
        eval_of_proof _ hp1E
      have hp2 : ClassEval (pairMemAt Fv6 Jv6 (.b .z))
          (pairMemAt_wellScoped hF4ws hJ4ws hW4ws) q stk4 :=
        eval_of_proof _ hp2E
      unfold ClassEval at hp1 hp2
      rw [eval_pairMemAt_iff hF4ws hI4ws hZ4ws,
        hF4eval, hI4eval, hZ4eval] at hp1
      rw [eval_pairMemAt_iff hF4ws hJ4ws hW4ws,
        hF4eval, hJ4eval, hW4eval] at hp2
      have hAddex : ∃ G : ZFSet.{u}, AddGraph x (vnNat m) y G :=
        hmul.2.2.2.1 i x y j hi' hp1 hp2 hji
      let A6 : Var := liftVar (liftVar (liftVar (liftVar (liftVar (liftVar a)))))
      have hA6ws : WellScopedVar (d + 6) A6 = true := by
        simp only [A6]
        exact liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped
          (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped ha)))))
      have hA6eval : EvalVar A6 hA6ws q stk4 = vnNat m := by
        have h0 := evalVar_lift6_any_arith ha hA6ws q F D i j x y env
        exact h0.trans hm
      rcases hAddex with ⟨G, hG⟩
      have hsumC : ClassEval (addRel A6 Zv6 (.b .z))
          (addRel_wellScoped hA6ws hZ4ws hW4ws) q stk4 := by
        unfold addRel
        rw [eval_addStepAt_iff hZ4ws hA6ws hW4ws]
        refine ⟨G, ?_⟩
        simpa only [hZ4eval, hA6eval, hW4eval] using hG
      exact eval_of_proof _ hsumC
    · have hp : ClassEval
          (pairMemAt (.b (.s .z)) (liftVar (liftVar b))
            (liftVar (liftVar out)))
          (pairMemAt_wellScoped hF2 hb2 ho2) q stk := by
        unfold ClassEval
        rw [eval_pairMemAt_iff hF2 hb2 ho2]
        rw [hFval, hbval, hoval]
        exact hmul.2.2.2.2
      exact eval_of_proof _ hp

/-- The explicit finite graph of `i ↦ a * i` for `i ≤ b`. -/
noncomputable def mulGraphSet (a b : ℕ) : ZFSet.{u} :=
  ZFSet.pairSep (fun i z : ZFSet.{u} =>
      ∃ m : ℕ, i = vnNat m ∧ z = vnNat (a * m))
    (vnNat (b + 1)) (vnNat (a * b + 1))

theorem pair_mem_mulGraphSet_iff {a b : ℕ} {i z : ZFSet.{u}} :
    ZFSet.pair i z ∈ mulGraphSet.{u} a b ↔
      ∃ m : ℕ, m ≤ b ∧ i = vnNat m ∧ z = vnNat (a * m) := by
  rw [mulGraphSet, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨p, hp, q, hq, hpq, hz⟩
    rw [ZFSet.pair_inj] at hpq
    rcases hpq with ⟨rfl, rfl⟩
    rcases mem_vnNat_iff.mp hp with ⟨m, hm, rfl⟩
    rcases hz with ⟨m', hm', rfl⟩
    have hmm : m = m' := vnNat_injective hm'
    subst m'
    refine ⟨m, by omega, rfl, rfl⟩
  · rintro ⟨m, hm, rfl, rfl⟩
    refine ⟨vnNat m, ?_, vnNat (a * m), ?_, rfl, ⟨m, rfl, rfl⟩⟩
    · exact mem_vnNat_iff.mpr ⟨m, by omega, rfl⟩
    · have hle : a * m ≤ a * b := Nat.mul_le_mul_left a hm
      exact mem_vnNat_iff.mpr ⟨a * m, by omega, rfl⟩

theorem exists_mulGraph_iff (a b : ℕ) (c : ZFSet.{u}) :
    (∃ F : ZFSet.{u}, MulGraph (vnNat a) (vnNat b) c F) ↔
      c = vnNat (a * b) := by
  constructor
  · rintro ⟨F, hdom, huniq, hbase, hstep, hfinal⟩
    have hval : ∀ m : ℕ, m ≤ b → ∀ z : ZFSet.{u},
        ZFSet.pair (vnNat m) z ∈ F → z = vnNat (a * m) := by
      intro m
      induction m with
      | zero =>
          intro _ z hz
          rcases hbase with ⟨i₀, hi₀, hpair₀⟩
          have hpair : ZFSet.pair (vnNat 0) (vnNat 0) ∈ F := by
            simpa only [vnNat_zero, hi₀] using hpair₀
          have h := huniq (vnNat 0) z (vnNat 0) hz hpair
          simpa using h
      | succ m ih =>
          intro hm z hz
          have hmb : m < b := by omega
          have hmem : vnNat m ∈ vnNat b := (vnNat_mem_iff m b).mpr hmb
          rcases hdom (vnNat m) (Or.inl hmem) with ⟨z₀, hz₀⟩
          have hz₀val : z₀ = vnNat (a * m) := ih (by omega) z₀ hz₀
          have hmb' : m + 1 ≤ b := by omega
          have hjmem : vnNat (m + 1) ∈ vnNat b ∨ vnNat (m + 1) = vnNat b := by
            rcases Nat.lt_or_eq_of_le hmb' with hlt | heq
            · exact Or.inl ((vnNat_mem_iff (m + 1) b).mpr hlt)
            · exact Or.inr (congrArg vnNat heq)
          rcases hdom (vnNat (m + 1)) hjmem with ⟨y, hyMem⟩
          have hjseq : vnNat (m + 1) = vnNat m ∪ {vnNat m} :=
            vnNat_succ m
          have hadd := hstep (vnNat m) z₀ y (vnNat (m + 1)) hmem hz₀ hyMem hjseq
          rcases hadd with ⟨G, hG⟩
          have hG' : AddGraph (vnNat (a * m)) (vnNat a) y G := by
            simpa only [hz₀val] using hG
          have hyVal : y = vnNat (a + a * m) :=
            (exists_addGraph_iff a (a * m) y).mp ⟨G, hG'⟩
          have hy' : y = vnNat (a * (m + 1)) := by
            rw [hyVal, Nat.mul_succ, Nat.add_comm]
          have h := huniq (vnNat (m + 1)) z y hz hyMem
          exact h.trans hy'
    have h := hval b (le_refl b) c hfinal
    simpa only using h
  · intro hc
    refine ⟨mulGraphSet a b, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have hi' : ∃ m : ℕ, m ≤ b ∧ i = vnNat m := by
        rcases hi with hi | rfl
        · rcases mem_vnNat_iff.mp hi with ⟨m, hm, rfl⟩
          exact ⟨m, by omega, rfl⟩
        · exact ⟨b, le_refl b, rfl⟩
      rcases hi' with ⟨m, hm, rfl⟩
      exact ⟨vnNat (a * m), (pair_mem_mulGraphSet_iff).mpr ⟨m, hm, rfl, rfl⟩⟩
    · intro i z w hiz hiw
      rcases (pair_mem_mulGraphSet_iff).mp hiz with ⟨m, hm, rfl, rfl⟩
      rcases (pair_mem_mulGraphSet_iff).mp hiw with ⟨n, hn, hi, rfl⟩
      have hmn : m = n := vnNat_injective hi
      subst n
      rfl
    · refine ⟨vnNat 0, vnNat_zero, ?_⟩
      exact (pair_mem_mulGraphSet_iff).mpr
        ⟨0, Nat.zero_le b, rfl, by rw [Nat.mul_zero, vnNat_zero]⟩
    · intro i z w j hi hiz hjw hji
      rcases mem_vnNat_iff.mp hi with ⟨m, hm, rfl⟩
      rcases (pair_mem_mulGraphSet_iff).mp hiz with ⟨t, ht, hi0, rfl⟩
      have htm : m = t := vnNat_injective hi0
      subst t
      rcases (pair_mem_mulGraphSet_iff).mp hjw with ⟨u, hu, hj0, rfl⟩
      have huj : vnNat u = vnNat m ∪ {vnNat m} := by
        rw [← hj0]
        exact hji
      have hsucc : vnNat u = vnNat (m + 1) := by
        rw [huj, ← vnNat_succ]
      have hum : u = m + 1 := vnNat_injective hsucc
      subst u
      have heq : vnNat (a * (m + 1)) = vnNat (a + a * m) := by
        rw [Nat.mul_succ, Nat.add_comm]
      rcases (exists_addGraph_iff a (a * m) (vnNat (a * (m + 1)))).mpr heq with ⟨G, hG⟩
      exact ⟨G, hG⟩
    · rw [hc]
      exact (pair_mem_mulGraphSet_iff).mpr ⟨b, le_refl b, rfl, rfl⟩

end SeventhDay
