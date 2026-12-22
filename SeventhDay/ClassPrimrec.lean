/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.ClassRelations
public import Mathlib.Computability.Primrec.Basic

/-!
# Object-language primitive recursion on direct `ZFSet` semantics

This is the direct-semantics version of the finite-graph recursion builder.
The graph domain includes the endpoint, so it also contains an unconstrained
edge at the successor of the bound; that extra edge is irrelevant to the
declared output and is supplied in the completeness construction.
-/

set_option linter.style.longLine false
set_option linter.longDeclaration false

@[expose] public section

namespace SeventhDay

universe u

/-- The graph `F` maps `a` to `b`, i.e. their Kuratowski pair belongs to `F`. -/
def GraphMaps (F a b : ZFSet.{u}) : Prop :=
  ZFSet.pair a b ∈ F

/-- Total single-valued graph on the von Neumann ordinal `D`. -/
def IsFuncGraph (F D : ZFSet.{u}) : Prop :=
  (∀ i : ZFSet.{u}, i ∈ D → ∃ z : ZFSet.{u}, ZFSet.pair i z ∈ F) ∧
  (∀ i z w : ZFSet.{u}, ZFSet.pair i z ∈ F → ZFSet.pair i w ∈ F → z = w)

/-- Canonical finite graph of the first `m` values of a sequence. -/
noncomputable def natSeqGraph (g : ℕ → ℕ) : ℕ → ZFSet.{u}
  | 0 => ∅
  | k + 1 => insert (ZFSet.pair (vnNat.{u} k) (vnNat.{u} (g k))) (natSeqGraph g k)

theorem mem_natSeqGraph_iff {g : ℕ → ℕ} {m : ℕ} {p : ZFSet.{u}} :
    p ∈ natSeqGraph.{u} g m ↔
      ∃ i < m, p = ZFSet.pair (vnNat.{u} i) (vnNat.{u} (g i)) := by
  induction m with
  | zero =>
      simp only [natSeqGraph]
      constructor
      · intro hp
        exact (ZFSet.notMem_empty p hp).elim
      · rintro ⟨i, hi, _⟩
        omega
  | succ m ih =>
      simp only [natSeqGraph, ZFSet.mem_insert_iff, ih]
      constructor
      · rintro (hp | ⟨i, hi, hp⟩)
        · exact ⟨m, by omega, hp⟩
        · exact ⟨i, by omega, hp⟩
      · rintro ⟨i, hi, hp⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact Or.inr ⟨i, hlt, hp⟩
        · exact Or.inl hp

theorem graphMaps_natSeqGraph_iff {g : ℕ → ℕ} {m : ℕ} {a b : ZFSet.{u}} :
    GraphMaps (natSeqGraph.{u} g m) a b ↔
      ∃ i < m, a = vnNat.{u} i ∧ b = vnNat.{u} (g i) := by
  constructor
  · intro h
    change ZFSet.pair a b ∈ natSeqGraph.{u} g m at h
    rcases (mem_natSeqGraph_iff.mp h) with ⟨i, hi, hp⟩
    rw [ZFSet.pair_inj] at hp
    exact ⟨i, hi, hp.1, hp.2⟩
  · rintro ⟨i, hi, rfl, rfl⟩
    exact mem_natSeqGraph_iff.mpr ⟨i, hi, rfl⟩

theorem isFuncGraph_natSeqGraph (g : ℕ → ℕ) (m : ℕ) :
    IsFuncGraph (natSeqGraph.{u} g m) (vnNat.{u} m) := by
  constructor
  · intro a ha
    rcases mem_vnNat_iff.mp ha with ⟨i, hi, rfl⟩
    exact ⟨vnNat.{u} (g i), (graphMaps_natSeqGraph_iff).mpr ⟨i, hi, rfl, rfl⟩⟩
  · intro a z w hz hw
    rcases (graphMaps_natSeqGraph_iff.mp hz) with ⟨i, hi, rfl, rfl⟩
    rcases (graphMaps_natSeqGraph_iff.mp hw) with ⟨j, hj, hij, hw⟩
    have hji : j = i := vnNat_injective hij.symm
    subst j
    exact hw.symm

abbrev graphMapsAt (F a b : Var) : Formula := pairMemAt F a b

theorem graphMapsAt_wellScoped {d : ℕ} {F a b : Var}
    (hF : WellScopedVar d F = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true) :
    WellScoped d (graphMapsAt F a b) = true :=
  pairMemAt_wellScoped hF ha hb

theorem eval_graphMapsAt_any {d : ℕ} {F a b : Var}
    (hF : WellScopedVar d F = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true)
    {h : WellScoped d (graphMapsAt F a b) = true}
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (graphMapsAt F a b) h A env ↔
      ZFSet.pair (EvalVar a ha A env) (EvalVar b hb A env) ∈ EvalVar F hF A env := by
  have hp : h = pairMemAt_wellScoped hF ha hb := Subsingleton.elim _ _
  rw [hp]
  exact eval_pairMemAt_iff hF ha hb A env

/-- Functional-graph predicate used by primitive recursion. -/
def funcGraphAt (F D : Var) : Formula :=
  andF
    (allF (impF (.m (.b .z) (liftVar D)) (pairMemSomeAt (liftVar F) (.b .z))))
    (graphUniqueAt F)

theorem funcGraphAt_wellScoped {d : ℕ} {F D : Var}
    (hF : WellScopedVar d F = true) (hD : WellScopedVar d D = true) :
    WellScoped d (funcGraphAt F D) = true := by
  have hz : WellScopedVar (d + 1) (.b .z) = true := bound_zero_pair d
  apply andF_wellScoped
  · apply allF_wellScoped
    apply impF_wellScoped
    · exact m_ws_arith hz (liftVar_wellScoped hD)
    · exact pairMemSomeAt_wellScoped (liftVar_wellScoped hF) hz
  · exact graphUniqueAt_wellScoped hF

theorem eval_funcGraphAt_any {d : ℕ} {F D : Var}
    (hF : WellScopedVar d F = true) (hD : WellScopedVar d D = true)
    {h : WellScoped d (funcGraphAt F D) = true}
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (funcGraphAt F D) h A env ↔
      (∀ i : ZFSet.{u}, i ∈ EvalVar D hD A env →
        ∃ z : ZFSet.{u}, ZFSet.pair i z ∈ EvalVar F hF A env) ∧
      (∀ i z w : ZFSet.{u}, ZFSet.pair i z ∈ EvalVar F hF A env →
        ZFSet.pair i w ∈ EvalVar F hF A env → z = w) := by
  have hz : WellScopedVar (d + 1) (.b .z) = true := bound_zero_pair d
  have hm : WellScoped (d + 1) (.m (.b .z) (liftVar D)) = true :=
    m_ws_arith hz (liftVar_wellScoped hD)
  have hp : WellScoped (d + 1)
      (pairMemSomeAt (liftVar F) (.b .z)) = true :=
    pairMemSomeAt_wellScoped (liftVar_wellScoped hF) hz
  have hDws : WellScoped d
      (allF (impF (.m (.b .z) (liftVar D)) (pairMemSomeAt (liftVar F) (.b .z)))) = true :=
    allF_wellScoped (impF_wellScoped hm hp)
  have hUws : WellScoped d (graphUniqueAt F) = true := graphUniqueAt_wellScoped hF
  have hp : h = funcGraphAt_wellScoped hF hD := Subsingleton.elim _ _
  rw [hp]
  unfold funcGraphAt
  rw [eval_andF_iff _ hDws hUws]
  constructor
  · intro h
    rcases h with ⟨hAll, hUniq⟩
    rw [eval_allF_any _ A env] at hAll
    rw [eval_graphUniqueAt_aux hF hUws A env] at hUniq
    refine ⟨?_, ?_⟩
    · intro i hi
      have himp := (eval_impF_any _ A (pushEnv i env)).mp (hAll i)
      have hde : Eval (fun x y : ZFSet.{u} => x ∈ y)
          (.m (.b .z) (liftVar D)) (m_ws_arith hz (liftVar_wellScoped hD))
          A (pushEnv i env) := by
        dsimp only [Eval]
        rw [evalVar_zero_any_arith A i env, evalVar_liftVar hD]
        exact hi
      have hsome := himp hde
      rw [eval_pairMemSomeAt_iff (liftVar_wellScoped hF) hz A (pushEnv i env)] at hsome
      simpa only [evalVar_zero_any_arith A i env, evalVar_liftVar hF] using hsome
    · exact hUniq
  · rintro ⟨htot, huniq⟩
    constructor
    · apply (eval_allF_any _ A env).mpr
      intro i
      rw [eval_impF_any _ A (pushEnv i env)]
      intro hiE
      have hi : i ∈ EvalVar D hD A env := by
        have hi0 : EvalVar (liftVar D) (liftVar_wellScoped hD) A (pushEnv i env) =
            EvalVar D hD A env := evalVar_liftVar hD A i env
        dsimp only [Eval] at hiE
        exact hi0 ▸ hiE
      have hsome := htot i hi
      rw [eval_pairMemSomeAt_iff (liftVar_wellScoped hF) hz A (pushEnv i env)]
      simpa only [evalVar_zero_any_arith A i env, evalVar_liftVar hF] using hsome
    · apply (eval_graphUniqueAt_aux hF hUws A env).mpr
      exact huniq

theorem eval_leftAt_any {d : ℕ} {inp out : Var}
    (hi : WellScopedVar d inp = true) (ho : WellScopedVar d out = true)
    {h : WellScoped d (leftAt inp out) = true}
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) (n : ℕ)
    (hin : EvalVar inp hi A env = vnNat.{u} n) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (leftAt inp out) h A env ↔
      EvalVar out ho A env = vnNat.{u} (Nat.unpair n).1 := by
  rw [eval_proof_irrel _ _ _ h]
  exact leftAt_represents hi ho A env n hin

theorem eval_rightAt_any {d : ℕ} {inp out : Var}
    (hi : WellScopedVar d inp = true) (ho : WellScopedVar d out = true)
    {h : WellScoped d (rightAt inp out) = true}
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) (n : ℕ)
    (hin : EvalVar inp hi A env = vnNat.{u} n) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (rightAt inp out) h A env ↔
      EvalVar out ho A env = vnNat.{u} (Nat.unpair n).2 := by
  rw [eval_proof_irrel _ _ _ h]
  exact rightAt_represents hi ho A env n hin

/-- Base clause of primitive recursion. -/
def precBase (Rf : RelBuilder) (z F : Var) : Formula :=
  .q (.q
    (.c (zeroAt (.b (.s .z)))
      (.c (graphMapsAt (liftVar (liftVar F)) (.b (.s .z)) (.b .z))
        (Rf (liftVar (liftVar z)) (.b .z)))))

/-- Step clause of primitive recursion. -/
def precStep (Rg : RelBuilder) (z n F : Var) : Formula :=
  allF
    (impF
      (.m (.b .z) (liftVar n))
      (allF
        (impF
          (succAt (.b .z) (.b (.s .z)))
          (allF
            (allF
              (impF
                (.c
                  (graphMapsAt (liftVar (liftVar (liftVar (liftVar F))))
                    (.b (.s (.s (.s .z)))) (.b (.s .z)))
                  (graphMapsAt (liftVar (liftVar (liftVar (liftVar F))))
                    (.b (.s (.s .z))) (.b .z)))
                (.q (.q
                  (.c
                    (natPairAt
                      (.b (.s (.s (.s (.s (.s .z))))))
                      (.b (.s (.s (.s .z))))
                      (.b (.s .z)))
                    (.c
                      (natPairAt
                        (liftVar (liftVar (liftVar (liftVar (liftVar (liftVar z))))))
                        (.b (.s .z)) (.b .z))
                      (Rg (.b .z) (.b (.s (.s .z))))))))))))))

/-- Object-language primitive recursion on the code `Nat.pair z n`. -/
def precRel (Rf Rg : RelBuilder) (inp out : Var) : Formula :=
  let inp4 : Var := liftVar (liftVar (liftVar (liftVar inp)))
  let out4 : Var := liftVar (liftVar (liftVar (liftVar out)))
  let z : Var := .b (.s (.s (.s .z)))
  let n : Var := .b (.s (.s .z))
  let D : Var := .b (.s .z)
  let F : Var := .b .z
  .q (.q (.q (.q
    (.c (leftAt inp4 z)
      (.c (rightAt inp4 n)
        (.c (succAt D n)
          (.c (funcGraphAt F D)
            (.c (precBase Rf z F)
              (.c (precStep Rg z n F)
                (graphMapsAt F n out4))))))))))


private theorem evalVar_bound_zero_p {M : Type u} {d : ℕ} (a y : M) (env : Fin d → M)
    {hv : WellScopedVar (d + 1) (.b .z) = true} :
    EvalVar (.b .z) hv a (pushEnv y env) = y :=
  evalVar_zero_any_arith a y env hv

private theorem evalVar_lift4_sound {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    {hv' : WellScopedVar (d + 4) (liftVar (liftVar (liftVar (liftVar v)))) = true}
    (a : M) (y0 y1 y2 y3 : M) (env : Fin d → M) :
    EvalVar (liftVar (liftVar (liftVar (liftVar v)))) hv' a
      (pushEnv y3 (pushEnv y2 (pushEnv y1 (pushEnv y0 env)))) = EvalVar v hv a env :=
  evalVar_lift4_any_arith hv hv' a y0 y1 y2 y3 env

private theorem evalVar_lift6_sound {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    {hv' : WellScopedVar (d + 6)
      (liftVar (liftVar (liftVar (liftVar (liftVar (liftVar v)))))) = true}
    (a : M) (z1 z2 z3 z4 z5 z6 : M) (env : Fin d → M) :
    EvalVar (liftVar (liftVar (liftVar (liftVar (liftVar (liftVar v)))))) hv' a
      (pushEnv z6 (pushEnv z5 (pushEnv z4 (pushEnv z3 (pushEnv z2 (pushEnv z1 env)))))) =
        EvalVar v hv a env :=
  evalVar_lift6_any_arith hv hv' a z1 z2 z3 z4 z5 z6 env

private theorem eval_graphMapsAt_sound {d : ℕ} {F a b : Var}
    (hF : WellScopedVar d F = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true)
    {h : WellScoped d (graphMapsAt F a b) = true}
    (x : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (graphMapsAt F a b) h x env ↔
      ZFSet.pair (EvalVar a ha x env) (EvalVar b hb x env) ∈ EvalVar F hF x env :=
  eval_graphMapsAt_any hF ha hb x env

private theorem precStep_sound_aux
    
    {d : ℕ} {z n F : Var}
    (hz : WellScopedVar d z = true) (hn : WellScopedVar d n = true)
    (hF : WellScopedVar d F = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) (z0 n0 : ℕ)
    (hzv : (EvalVar z hz A env) = vnNat.{u} z0)
    (hnv : (EvalVar n hn A env) = vnNat.{u} n0)
    {Fm : ZFSet.{u}} (hFv : EvalVar F hF A env = Fm)
    {Rg : RelBuilder} {hg : RelWellScoped Rg} {g : ℕ → ℕ}
    (hrg : RelRepresents.{u} Rg hg g)
    {hws : WellScoped d (precStep Rg z n F) = true}
    (hstep : Eval (fun x y : ZFSet.{u} => x ∈ y) (precStep Rg z n F) hws A env) :
    ∀ i < n0, ∀ x y : ZFSet.{u}, GraphMaps Fm (vnNat.{u} i) x →
      GraphMaps Fm (vnNat.{u} (i + 1)) y →
      ∀ k : ℕ, x = vnNat.{u} k →
      y = vnNat.{u} (g (Nat.pair z0 (Nat.pair i k))) := by
  intro i hi x y hxmap hymap k hxval
  let iv : ZFSet.{u} := vnNat.{u} i
  let i'v : ZFSet.{u} := vnNat.{u} (i + 1)
  let xv : ZFSet.{u} := x
  let yv : ZFSet.{u} := y
  -- Instantiate `∀ i ∈ n`.
  have hstepA := (eval_allF_any (E := fun x y : ZFSet.{u} => x ∈ y)
    (d := d) (a := A) (env := env)).mp hstep
  have hstepB := (eval_impF_any (E := fun x y : ZFSet.{u} => x ∈ y) (d := d + 1)
    (a := A) (env := pushEnv iv env)).mp (hstepA iv)
  have hiv1 : EvalVar (.b .z) (d := d + 1)
      (by simp [WellScopedVar, Index.toNat]) A (pushEnv iv env) = iv :=
    evalVar_bound_zero_p A iv env
  have hn1 : (EvalVar (liftVar n) (liftVar_wellScoped hn) A
      (pushEnv iv env)) = vnNat.{u} n0 := by
    rw [evalVar_liftVar hn]; exact hnv
  have hcond : Eval (fun x y : ZFSet.{u} => x ∈ y) (.m (.b .z) (liftVar n))
      (m_ws_arith (by simp [WellScopedVar, Index.toNat]) (liftVar_wellScoped hn))
      A (pushEnv iv env) := by
    simp only [Eval]
    change iv ∈ (EvalVar (liftVar n) (liftVar_wellScoped hn) A (pushEnv iv env)); rw [hn1]
    exact (vnNat_mem_iff i n0).mpr hi
  have hstepC := (eval_allF_any (E := fun x y : ZFSet.{u} => x ∈ y) (d := d + 1)
    (a := A) (env := pushEnv iv env)).mp (hstepB hcond)
  -- Instantiate `∀ i', succAt i i'`.
  have hstepD := (eval_impF_any (E := fun x y : ZFSet.{u} => x ∈ y) (d := d + 2)
    (a := A) (env := pushEnv i'v (pushEnv iv env))).mp (hstepC i'v)
  have hiv2 : EvalVar (.b (.s .z)) (d := d + 2)
      (by simp [WellScopedVar, Index.toNat]) A (pushEnv i'v (pushEnv iv env)) = iv := by
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero_p A iv env
  have hi'v2 : EvalVar (.b .z) (d := d + 2)
      (by simp [WellScopedVar, Index.toNat]) A (pushEnv i'v (pushEnv iv env)) = i'v :=
    evalVar_bound_zero_p A i'v (pushEnv iv env)
  have hin2 : (EvalVar (.b (.s .z)) (d := d + 2)
      (by simp [WellScopedVar, Index.toNat]) A (pushEnv i'v (pushEnv iv env))) =
        vnNat.{u} i := by
    rw [hiv2]
  have hsucc : Eval (fun x y : ZFSet.{u} => x ∈ y) (succAt (.b .z) (.b (.s .z)))
      (succAt_wellScoped (d := d + 2) (w := .b .z) (v := .b (.s .z))
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat]))
      A (pushEnv i'v (pushEnv iv env)) := by
    change ClassEval (succAt (.b .z) (.b (.s .z)))
      (succAt_wellScoped (d := d + 2) (w := .b .z) (v := .b (.s .z))
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat]))
      A (pushEnv i'v (pushEnv iv env))
    rw [eval_succAt_iff (w := .b .z) (v := .b (.s .z))
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_zero_p A i'v (pushEnv iv env), hiv2]
    exact vnNat_succ i
  have hstepE := hstepD hsucc
  have hstepF := (eval_allF_any (E := fun x y : ZFSet.{u} => x ∈ y) (d := d + 2)
    (a := A) (env := pushEnv i'v (pushEnv iv env))).mp hstepE
  have hstepG := (eval_allF_any (E := fun x y : ZFSet.{u} => x ∈ y) (d := d + 3)
    (a := A) (env := pushEnv xv (pushEnv i'v (pushEnv iv env)))).mp (hstepF xv)
  have hstepH := (eval_impF_any (E := fun x y : ZFSet.{u} => x ∈ y) (d := d + 4)
    (a := A) (env := pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env))))).mp (hstepG yv)
  -- Bound-variable evaluations at depth `d + 4`.
  have hy4 : EvalVar (.b .z) (d := d + 4) (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))) = yv :=
    evalVar_bound_zero_p A yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))
  have hx4 : EvalVar (.b (.s .z)) (d := d + 4) (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))) = xv := by
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero_p A xv (pushEnv i'v (pushEnv iv env))
  have hi'4 : EvalVar (.b (.s (.s .z))) (d := d + 4) (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))) = i'v := by
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero_p A i'v (pushEnv iv env)
  have hi4 : EvalVar (.b (.s (.s (.s .z)))) (d := d + 4) (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))) = iv := by
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero_p A iv env
  have hF4 : EvalVar (liftVar (liftVar (liftVar (liftVar F)))) (d := d + 4) (by
        exact liftVar_wellScoped (liftVar_wellScoped
          (liftVar_wellScoped (liftVar_wellScoped hF)))) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))) = Fm := by
    rw [evalVar_lift4_sound (hv := hF) (a := A) (y0 := iv) (y1 := i'v)
      (y2 := xv) (y3 := yv) (env := env)]
    exact hFv
  have hante : Eval (fun x y : ZFSet.{u} => x ∈ y) (.c
        (graphMapsAt (liftVar (liftVar (liftVar (liftVar F)))) (.b (.s (.s (.s .z)))) (.b (.s .z)))
        (graphMapsAt (liftVar (liftVar (liftVar (liftVar F)))) (.b (.s (.s .z))) (.b .z)))
      (c_ws_arith (graphMapsAt_wellScoped (d := d + 4)
          (by
            exact liftVar_wellScoped (liftVar_wellScoped
              (liftVar_wellScoped (liftVar_wellScoped hF))))
          (by simp [WellScopedVar, Index.toNat])
          (by simp [WellScopedVar, Index.toNat]))
        (graphMapsAt_wellScoped (d := d + 4) (by
            exact liftVar_wellScoped (liftVar_wellScoped
              (liftVar_wellScoped (liftVar_wellScoped hF))))
          (by simp [WellScopedVar, Index.toNat])
          (by simp [WellScopedVar, Index.toNat])))
      A (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))) := by
    simp only [Eval]; constructor
    · refine (eval_graphMapsAt_sound (d := d + 4)
        (F := liftVar (liftVar (liftVar (liftVar F))))
        (a := .b (.s (.s (.s .z)))) (b := .b (.s .z))
        (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hF))))
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
        (x := A) (env := pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env))))).mpr ?_
      rw [hF4, hi4, hx4]; exact hxmap
    · refine (eval_graphMapsAt_sound (d := d + 4)
        (F := liftVar (liftVar (liftVar (liftVar F))))
        (a := .b (.s (.s .z))) (b := .b .z)
        (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hF))))
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
        (x := A) (env := pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env))))).mpr ?_
      rw [hF4, hi'4, hy4]; exact hymap
  have hstepI := hstepH hante
  simp only [Eval] at hstepI; rcases hstepI with ⟨ixv, tv, hp1, hp2, hrgEval⟩
  -- Bound-variable evaluations at depth `d + 6`.
  let env6 : Fin (d + 6) → ZFSet.{u} :=
    pushEnv tv (pushEnv ixv (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))))
  have ht6 : EvalVar (.b .z) (d := d + 6) (by simp [WellScopedVar, Index.toNat]) A env6 = tv :=
    evalVar_bound_zero_p A tv (pushEnv ixv (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))))
  have hix6 : EvalVar (.b (.s .z)) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6 = ixv := by
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero_p A ixv (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env))))
  have hy6 : EvalVar (.b (.s (.s .z))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6 = yv := by
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]; exact hy4
  have hx6 : EvalVar (.b (.s (.s (.s .z)))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6 = xv := by
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]; exact hx4
  have hi'6 : EvalVar (.b (.s (.s (.s (.s .z))))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6 = i'v := by
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]; exact hi'4
  have hi6 : EvalVar (.b (.s (.s (.s (.s (.s .z)))))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6 = iv := by
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]; exact hi4
  have hz6 : EvalVar (liftVar (liftVar (liftVar (liftVar (liftVar (liftVar z)))))) (d := d + 6)
      (by
        exact liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped
            (liftVar_wellScoped (liftVar_wellScoped hz)))))) A env6 =
      EvalVar z hz A env := by
    rw [evalVar_lift6_sound (hv := hz) (a := A) (z1 := iv) (z2 := i'v) (z3 := xv)
      (z4 := yv) (z5 := ixv) (z6 := tv) (env := env)]
  have hi6val : (EvalVar (.b (.s (.s (.s (.s (.s .z)))))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6) = vnNat.{u} i := by
    rw [hi6]
  have hx6val : (EvalVar (.b (.s (.s (.s .z)))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6) = vnNat.{u} k := by
    rw [hx6]; exact hxval
  have hixval : ixv = vnNat.{u} (Nat.pair i k) := by
    have h := (eval_natPairAt_any (d := d + 6)
      (a := .b (.s (.s (.s (.s (.s .z)))))) (b := .b (.s (.s (.s .z))))
      (o := .b (.s .z))
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      A env6 i k hi6val hx6val).mp hp1
    rw [hix6] at h; exact h
  have htval : tv = vnNat.{u} (Nat.pair z0 (Nat.pair i k)) := by
    have h := (eval_natPairAt_any (d := d + 6)
      (a := liftVar (liftVar (liftVar (liftVar (liftVar (liftVar z))))))
      (b := .b (.s .z)) (o := .b .z)
      (by
        exact liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped
            (liftVar_wellScoped (liftVar_wellScoped hz))))))
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      A env6 z0 (Nat.pair i k) (by rw [hz6]; exact hzv) (by rw [hix6]; exact hixval)).mp hp2
    rw [ht6] at h; exact h
  have hrgVal := (hrg (d := d + 6) (i := .b .z) (o := .b (.s (.s .z)))
    (by simp [WellScopedVar, Index.toNat])
    (by simp [WellScopedVar, Index.toNat]) A env6
    (Nat.pair z0 (Nat.pair i k)) (by rw [ht6]; exact htval)).mp hrgEval
  rw [hy6] at hrgVal; simpa only [yv] using hrgVal

private theorem graphMaps_prec_unique {F : ZFSet.{u}} {n : ℕ}
    (gfun : ℕ → ℕ)
    (hFG : IsFuncGraph F (vnNat.{u} (n + 1)))
    (hbase : GraphMaps F (vnNat.{u} 0) (vnNat.{u} (gfun 0)))
    (hstep : ∀ i < n, ∀ x y : ZFSet.{u},
      GraphMaps F (vnNat.{u} i) x → GraphMaps F (vnNat.{u} (i + 1)) y →
      x = vnNat.{u} (gfun i) → y = vnNat.{u} (gfun (i + 1))) :
    ∀ i ≤ n, ∀ y : ZFSet.{u}, GraphMaps F (vnNat.{u} i) y →
      y = vnNat.{u} (gfun i) := by
  intro i
  induction i with
  | zero =>
      intro _ y hy
      exact hFG.2 (vnNat.{u} 0) y (vnNat.{u} (gfun 0)) hy hbase
  | succ i ih =>
      intro hi y hy
      have hin : i < n := by omega
      have hmem : vnNat.{u} i ∈ vnNat.{u} (n + 1) :=
        (vnNat_mem_iff i (n + 1)).mpr (by omega)
      rcases hFG.1 (vnNat.{u} i) hmem with ⟨x, hx⟩
      have hxval : x = vnNat.{u} (gfun i) := ih (by omega) x hx
      have hjmem : vnNat.{u} (i + 1) ∈ vnNat.{u} (n + 1) :=
        (vnNat_mem_iff (i + 1) (n + 1)).mpr (by omega)
      rcases hFG.1 (vnNat.{u} (i + 1)) hjmem with ⟨y', hy'⟩
      have hy'val : y' = vnNat.{u} (gfun (i + 1)) :=
        hstep i hin x y' hx hy' hxval
      exact (hFG.2 (vnNat.{u} (i + 1)) y y' hy hy').trans hy'val


private theorem eval_zeroAt_any {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    {h : WellScoped d (zeroAt v) = true}
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (zeroAt v) h A env ↔
      EvalVar v hv A env = ∅ := by
  rw [eval_proof_irrel _ _ _ h]
  exact eval_zeroAt_iff hv A env

private theorem evalVar_bound4_z {M : Type u} {d : ℕ} (A z n D F : M) (env : Fin d → M) :
    EvalVar (.b (.s (.s (.s .z))))
      (by simp [WellScopedVar, Index.toNat] : WellScopedVar (d + 4) (.b (.s (.s (.s .z)))) = true)
      A (pushEnv F (pushEnv D (pushEnv n (pushEnv z env)))) = z :=
  evalVar_index3_four A z n D F env _

private theorem evalVar_bound4_n {M : Type u} {d : ℕ} (A z n D F : M) (env : Fin d → M) :
    EvalVar (.b (.s (.s .z)))
      (by simp [WellScopedVar, Index.toNat] : WellScopedVar (d + 4) (.b (.s (.s .z))) = true)
      A (pushEnv F (pushEnv D (pushEnv n (pushEnv z env)))) = n :=
  evalVar_index2_four A z n D F env _

private theorem evalVar_bound4_D {M : Type u} {d : ℕ} (A z n D F : M) (env : Fin d → M) :
    EvalVar (.b (.s .z))
      (by simp [WellScopedVar, Index.toNat] : WellScopedVar (d + 4) (.b (.s .z)) = true)
      A (pushEnv F (pushEnv D (pushEnv n (pushEnv z env)))) = D :=
  evalVar_index1_four A z n D F env _

private theorem evalVar_bound4_F {M : Type u} {d : ℕ} (A z n D F : M) (env : Fin d → M) :
    EvalVar (.b .z)
      (by simp [WellScopedVar, Index.toNat] : WellScopedVar (d + 4) (.b .z) = true)
      A (pushEnv F (pushEnv D (pushEnv n (pushEnv z env)))) = F :=
  evalVar_index0_four A z n D F env _

private theorem evalVar_bound6_index2_wrap {M : Type u} {d : ℕ}
    (A z n D F z0 y0 : M) (env : Fin d → M)
    {hv' : WellScopedVar (d + 6) (liftVar (liftVar (.b .z))) = true} :
    EvalVar (liftVar (liftVar (.b .z))) hv' A
        (pushEnv y0 (pushEnv z0 (pushEnv F (pushEnv D (pushEnv n (pushEnv z env)))))) = F := by
  let stk : Fin (d + 4) → M := pushEnv F (pushEnv D (pushEnv n (pushEnv z env)))
  have hz : WellScopedVar (d + 4) (.b .z) = true := by simp [WellScopedVar, Index.toNat]
  have hlift : WellScopedVar (d + 6) (liftVar (liftVar (.b .z))) = true :=
    liftVar_wellScoped (liftVar_wellScoped hz)
  have h0 := evalVar_lift2_any_arith (d := d + 4) (v := .b .z) hz hlift A z0 y0 stk
  have h1 : EvalVar (liftVar (liftVar (.b .z))) hv' A
      (pushEnv y0 (pushEnv z0 stk)) =
      EvalVar (liftVar (liftVar (.b .z))) hlift A (pushEnv y0 (pushEnv z0 stk)) :=
    evalVar_irrel_arith hv' hlift _ _
  rw [h1, h0]
  exact evalVar_bound4_F A z n D F env

private theorem evalVar_bound6_index5_wrap {M : Type u} {d : ℕ}
    (A z n D F z0 y0 : M) (env : Fin d → M)
    {hv' : WellScopedVar (d + 6) (.b (.s (.s (.s (.s (.s .z)))))) = true} :
    EvalVar (.b (.s (.s (.s (.s (.s .z)))))) hv' A
      (pushEnv y0 (pushEnv z0 (pushEnv F (pushEnv D (pushEnv n (pushEnv z env)))))) = z := by
  rw [evalVar_bound_under_push_arith A y0
    (pushEnv z0 (pushEnv F (pushEnv D (pushEnv n (pushEnv z env)))))
    (hv := by simp [WellScopedVar, Index.toNat])]
  rw [evalVar_bound_under_push_arith A z0
    (pushEnv F (pushEnv D (pushEnv n (pushEnv z env))))
    (hv := by simp [WellScopedVar, Index.toNat])]
  exact evalVar_bound4_z A z n D F env

private theorem precBase_wellScoped
    {Rf : RelBuilder} (hf : RelWellScoped Rf)
    {d : ℕ} {z F : Var}
    (hz : WellScopedVar d z = true) (hF : WellScopedVar d F = true) :
    WellScoped d (precBase Rf z F) = true := by
  unfold precBase
  apply q_ws_arith
  apply q_ws_arith
  apply c_ws_arith
  · exact zeroAt_wellScoped (by simp [WellScopedVar, Index.toNat])
  · apply c_ws_arith
    · apply graphMapsAt_wellScoped
      · exact liftVar_wellScoped (liftVar_wellScoped hF)
      · simp [WellScopedVar, Index.toNat]
      · simp [WellScopedVar, Index.toNat]
    · exact hf (liftVar_wellScoped (liftVar_wellScoped hz))
        (by simp [WellScopedVar, Index.toNat])

private theorem precStep_wellScoped
    {Rg : RelBuilder} (hg : RelWellScoped Rg)
    {d : ℕ} {z n F : Var}
    (hz : WellScopedVar d z = true) (hn : WellScopedVar d n = true)
    (hF : WellScopedVar d F = true) :
    WellScoped d (precStep Rg z n F) = true := by
  unfold precStep
  apply allF_wellScoped
  apply impF_wellScoped
  · exact m_ws_arith (by simp [WellScopedVar, Index.toNat]) (liftVar_wellScoped hn)
  · apply allF_wellScoped
    apply impF_wellScoped
    · exact succAt_wellScoped (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
    · apply allF_wellScoped
      apply allF_wellScoped
      apply impF_wellScoped
      · apply c_ws_arith
        · apply graphMapsAt_wellScoped
          · exact liftVar_wellScoped (liftVar_wellScoped
              (liftVar_wellScoped (liftVar_wellScoped hF)))
          · simp [WellScopedVar, Index.toNat]
          · simp [WellScopedVar, Index.toNat]
        · apply graphMapsAt_wellScoped
          · exact liftVar_wellScoped (liftVar_wellScoped
              (liftVar_wellScoped (liftVar_wellScoped hF)))
          · simp [WellScopedVar, Index.toNat]
          · simp [WellScopedVar, Index.toNat]
      · apply q_ws_arith
        apply q_ws_arith
        apply c_ws_arith
        · exact natPairAt_relWellScoped2
            (by simp [WellScopedVar, Index.toNat])
            (by simp [WellScopedVar, Index.toNat])
            (by simp [WellScopedVar, Index.toNat])
        · apply c_ws_arith
          · exact natPairAt_relWellScoped2
              (by
                exact liftVar_wellScoped (liftVar_wellScoped
                  (liftVar_wellScoped (liftVar_wellScoped
                    (liftVar_wellScoped (liftVar_wellScoped hz))))))
              (by simp [WellScopedVar, Index.toNat])
              (by simp [WellScopedVar, Index.toNat])
          · exact hg (by simp [WellScopedVar, Index.toNat])
              (by simp [WellScopedVar, Index.toNat])

theorem precRel_relWellScoped
    {Rf Rg : RelBuilder}
    (hf : RelWellScoped Rf) (hg : RelWellScoped Rg) :
    RelWellScoped (precRel Rf Rg) := by
  intro d inp out hi ho
  unfold precRel
  dsimp only
  apply q_ws_arith
  apply q_ws_arith
  apply q_ws_arith
  apply q_ws_arith
  apply c_ws_arith
  · exact leftAt_relWellScoped
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hi))))
      (by simp [WellScopedVar, Index.toNat])
  · apply c_ws_arith
    · exact rightAt_relWellScoped
        (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hi))))
        (by simp [WellScopedVar, Index.toNat])
    · apply c_ws_arith
      · exact succAt_wellScoped (by simp [WellScopedVar, Index.toNat])
          (by simp [WellScopedVar, Index.toNat])
      · apply c_ws_arith
        · exact funcGraphAt_wellScoped (by simp [WellScopedVar, Index.toNat])
            (by simp [WellScopedVar, Index.toNat])
        · apply c_ws_arith
          · exact precBase_wellScoped hf (by simp [WellScopedVar, Index.toNat])
              (by simp [WellScopedVar, Index.toNat])
          · apply c_ws_arith
            · exact precStep_wellScoped hg (by simp [WellScopedVar, Index.toNat])
                (by simp [WellScopedVar, Index.toNat])
                (by simp [WellScopedVar, Index.toNat])
            · exact graphMapsAt_wellScoped (by simp [WellScopedVar, Index.toNat])
                (by simp [WellScopedVar, Index.toNat])
                (liftVar_wellScoped (liftVar_wellScoped
                  (liftVar_wellScoped (liftVar_wellScoped ho))))

set_option linter.style.maxHeartbeats false in
set_option maxHeartbeats 1000000 in
private theorem precRel_represents_sound
    {Rf Rg : RelBuilder}
    {hf : RelWellScoped Rf} {hg : RelWellScoped Rg}
    {f g : ℕ → ℕ}
    (hrf : RelRepresents.{u} Rf hf f)
    (hrg : RelRepresents.{u} Rg hg g)
    
    {d : ℕ} {inp out : Var}
    (hi : WellScopedVar d inp = true) (ho : WellScopedVar d out = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) (m : ℕ)
    (hin : (EvalVar inp hi A env) = vnNat.{u} m)
    (h : Eval (fun x y : ZFSet.{u} => x ∈ y) (precRel Rf Rg inp out)
      (precRel_relWellScoped hf hg hi ho) A env) :
    (EvalVar out ho A env) =
      vnNat.{u} (Nat.unpaired (fun z n =>
        n.rec (f z) fun y ih => g (Nat.pair z (Nat.pair y ih))) m) := by
  let z0 : ℕ := (Nat.unpair m).1
  let n0 : ℕ := (Nat.unpair m).2
  have hp_m : Nat.pair z0 n0 = m := by
    simpa only [z0, n0] using Nat.pair_unpair m
  let inp4 : Var := liftVar (liftVar (liftVar (liftVar inp)))
  let out4 : Var := liftVar (liftVar (liftVar (liftVar out)))
  have hi4 : WellScopedVar (d + 4) inp4 = true :=
    liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hi)))
  have ho4 : WellScopedVar (d + 4) out4 = true :=
    liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped ho)))
  simp only [precRel, Eval] at h
  rcases h with ⟨zv, nv, D, F, hleft, hright, hsucc, hfunc, hbase, hstep, hfinal⟩
  have hin4 : (EvalVar inp4 hi4 A
      (pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env))))) = vnNat.{u} m := by
    dsimp only [inp4]
    rw [evalVar_lift4_sound (hv := hi) (a := A) (y0 := zv) (y1 := nv)
      (y2 := D) (y3 := F) (env := env)]
    exact hin
  have hz4 : EvalVar (.b (.s (.s (.s .z)))) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) A
      (pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env)))) = zv :=
    evalVar_bound4_z A zv nv D F env
  have hn4 : EvalVar (.b (.s (.s .z))) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) A
      (pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env)))) = nv :=
    evalVar_bound4_n A zv nv D F env
  have hD4 : EvalVar (.b (.s .z)) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) A
      (pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env)))) = D :=
    evalVar_bound4_D A zv nv D F env
  have hF4 : EvalVar (.b .z) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) A
      (pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env)))) = F :=
    evalVar_bound4_F A zv nv D F env
  have hzval : zv = vnNat.{u} z0 := by
    have hh := (eval_leftAt_any (d := d + 4)
      (inp := inp4) (out := .b (.s (.s (.s .z)))) hi4
      (by simp [WellScopedVar, Index.toNat])
      (A := A) (env := pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env))))
      (n := m) hin4).mp hleft
    rw [hz4] at hh
    exact hh
  have hnval : nv = vnNat.{u} n0 := by
    have hh := (eval_rightAt_any (d := d + 4)
      (inp := inp4) (out := .b (.s (.s .z))) hi4
      (by simp [WellScopedVar, Index.toNat])
      (A := A) (env := pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env))))
      (n := m) hin4).mp hright
    rw [hn4] at hh
    exact hh
  have hDval : D = vnNat.{u} (n0 + 1) := by
    have hh : ClassEval (succAt (.b (.s .z)) (.b (.s (.s .z))))
        (succAt_wellScoped
          (by simp [WellScopedVar, Index.toNat])
          (by simp [WellScopedVar, Index.toNat]))
        A (pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env)))) :=
      eval_of_proof_pair hsucc
    rw [eval_succAt_iff
      (w := .b (.s .z)) (v := .b (.s (.s .z)))
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])] at hh
    rw [hD4, hn4, hnval] at hh
    simpa only [vnNat_succ] using hh
  have hFG : IsFuncGraph F D := by
    have hh := (eval_funcGraphAt_any (d := d + 4)
      (F := .b .z) (D := .b (.s .z))
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      (A := A) (env := pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env))))).mp hfunc
    rw [hF4, hD4] at hh
    exact hh
  -- Base clause.
  have hbase0 : GraphMaps F (vnNat.{u} 0) (vnNat.{u} (f z0)) := by
    have hb := hbase
    simp only [precBase, Eval] at hb
    rcases hb with ⟨z0m, y0m, hzero, hmapy, hRfE⟩
    let envB : Fin (d + 6) → ZFSet.{u} :=
      pushEnv y0m (pushEnv z0m (pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env)))))
    have hz0e : EvalVar (.b (.s .z)) (d := d + 6)
        (by simp [WellScopedVar, Index.toNat]) A envB = z0m := by
      dsimp only [envB]
      rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]
      exact evalVar_bound_zero_p A z0m (pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env))))
    have hy0e : EvalVar (.b .z) (d := d + 6)
        (by simp [WellScopedVar, Index.toNat]) A envB = y0m := by
      dsimp only [envB]
      exact evalVar_bound_zero_p A y0m
        (pushEnv z0m (pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env)))))
    have hz0val : z0m = vnNat.{u} 0 := by
      have h0 := (eval_zeroAt_any (d := d + 6) (v := .b (.s .z))
        (by simp [WellScopedVar, Index.toNat]) (A := A) (env := envB)).mp hzero
      rw [hz0e] at h0
      simpa only [vnNat_zero] using h0
    have hF6 : EvalVar (liftVar (liftVar (.b .z))) (d := d + 6)
        (liftVar_wellScoped (liftVar_wellScoped
          (by simp [WellScopedVar, Index.toNat] :
            WellScopedVar (d + 4) (.b .z) = true))) A envB = F := by
      dsimp only [envB]
      simpa only [liftVar] using evalVar_bound6_index2_wrap (hv' :=
        liftVar_wellScoped (liftVar_wellScoped
          (by simp [WellScopedVar, Index.toNat] :
            WellScopedVar (d + 4) (.b .z) = true))) A zv nv D F z0m y0m env
    have hy0val : y0m = vnNat.{u} (f z0) := by
      have hzin6 : (EvalVar (.b (.s (.s (.s (.s (.s .z)))))) (d := d + 6)
          (by simp [WellScopedVar, Index.toNat]) A envB) = vnNat.{u} z0 := by
        dsimp only [envB]
        rw [evalVar_bound6_index5_wrap A zv nv D F z0m y0m env]
        exact hzval
      have hr := (hrf (d := d + 6)
        (i := .b (.s (.s (.s (.s (.s .z)))))) (o := .b .z)
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat]) A envB z0 hzin6).mp hRfE
      exact hr
    have hmapy' : GraphMaps F z0m y0m := by
      have h := (eval_graphMapsAt_sound (d := d + 6)
        (F := liftVar (liftVar (.b .z))) (a := .b (.s .z)) (b := .b .z)
        (liftVar_wellScoped (liftVar_wellScoped
          (by simp [WellScopedVar, Index.toNat] : WellScopedVar (d + 4) (.b .z) = true)))
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
        (x := A) (env := envB)).mp hmapy
      rw [hF6, hz0e, hy0e] at h
      exact h
    rw [hz0val, hy0val] at hmapy'
    exact hmapy'
  -- Step law.
  have hstepLaw := precStep_sound_aux (d := d + 4)
    (z := .b (.s (.s (.s .z)))) (n := .b (.s (.s .z))) (F := .b .z)
    (by simp [WellScopedVar, Index.toNat])
    (by simp [WellScopedVar, Index.toNat])
    (by simp [WellScopedVar, Index.toNat])
    A (pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env)))) z0 n0
    (by rw [hz4]; exact hzval) (by rw [hn4]; exact hnval) hF4
    (Rg := Rg) (hg := hg) (g := g) hrg hstep
  -- Final graph edge and uniqueness.
  have houtE : EvalVar out4 ho4 A
      (pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env)))) =
      EvalVar out ho A env := by
    dsimp only [out4]
    rw [evalVar_lift4_sound (hv := ho) (a := A) (y0 := zv) (y1 := nv)
      (y2 := D) (y3 := F) (env := env)]
  have hmapOut : GraphMaps F (vnNat.{u} n0) (EvalVar out ho A env) := by
    have h := (eval_graphMapsAt_sound (d := d + 4)
      (F := .b .z) (a := .b (.s (.s .z))) (b := out4)
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat]) ho4
      (x := A) (env := pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env))))).mp hfinal
    rw [hF4, hn4, houtE] at h
    rw [hnval] at h
    exact h
  have hFG' : IsFuncGraph F (vnNat.{u} (n0 + 1)) := by
    simpa only [hDval] using hFG
  have hrec := graphMaps_prec_unique
    (gfun := fun i => Nat.rec (f z0) (fun y ih => g (Nat.pair z0 (Nat.pair y ih))) i)
    hFG' hbase0 (by
      intro i hi x y hx hy hxval
      have hyval := hstepLaw i hi x y hx hy
        (Nat.rec (f z0) (fun y ih => g (Nat.pair z0 (Nat.pair y ih))) i) hxval
      simpa only [Nat.rec_add_one] using hyval)
    n0 le_rfl (EvalVar out ho A env) hmapOut
  simpa only [Nat.unpaired] using hrec

private theorem precStep_complete_aux
    
    {d : ℕ} {z n F : Var}
    (hz : WellScopedVar d z = true) (hn : WellScopedVar d n = true)
    (hF : WellScopedVar d F = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) (z0 n0 : ℕ)
    (hzv : (EvalVar z hz A env) = vnNat.{u} z0)
    (hnv : (EvalVar n hn A env) = vnNat.{u} n0)
    {Fm : ZFSet.{u}} (hFv : EvalVar F hF A env = Fm)
    {Rg : RelBuilder} {hg : RelWellScoped Rg} {g : ℕ → ℕ}
    (hrg : RelRepresents.{u} Rg hg g)
    (gfun : ℕ → ℕ)
    (hFgraph : Fm = natSeqGraph.{u} gfun (n0 + 1))
    (hstepval : ∀ i < n0, gfun (i + 1) = g (Nat.pair z0 (Nat.pair i (gfun i))))
    {hws : WellScoped d (precStep Rg z n F) = true} :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (precStep Rg z n F) hws A env := by
  apply (eval_allF_any (E := fun x y : ZFSet.{u} => x ∈ y) (d := d) (a := A) (env := env)).mpr; intro iv
  apply (eval_impF_any (E := fun x y : ZFSet.{u} => x ∈ y) (d := d + 1) (a := A) (env := pushEnv iv env)).mpr
  intro hpre
  have hivmem : iv ∈ (EvalVar n hn A env) := by
    have h := hpre
    simp only [Eval] at h
    change iv ∈ (EvalVar (liftVar n) (liftVar_wellScoped hn) A (pushEnv iv env)) at h
    rw [evalVar_liftVar hn] at h; simpa only using h
  have hmem : iv ∈ vnNat.{u} n0 := by
    rw [← hnv]; exact hivmem
  rcases mem_vnNat_iff.mp hmem with ⟨j, hj, hivval⟩
  apply (eval_allF_any (E := fun x y : ZFSet.{u} => x ∈ y) (d := d + 1) (a := A) (env := pushEnv iv env)).mpr
  intro i'v; apply (eval_impF_any (E := fun x y : ZFSet.{u} => x ∈ y) (d := d + 2)
    (a := A) (env := pushEnv i'v (pushEnv iv env))).mpr
  intro hsucc
  have hiv2 : EvalVar (.b (.s .z)) (d := d + 2)
      (by simp [WellScopedVar, Index.toNat]) A (pushEnv i'v (pushEnv iv env)) = iv := by
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero_p A iv env
  have hi'v2 : EvalVar (.b .z) (d := d + 2)
      (by simp [WellScopedVar, Index.toNat]) A (pushEnv i'v (pushEnv iv env)) = i'v :=
    evalVar_bound_zero_p A i'v (pushEnv iv env)
  have hin2 : (EvalVar (.b (.s .z)) (d := d + 2)
      (by simp [WellScopedVar, Index.toNat]) A (pushEnv i'v (pushEnv iv env))) =
        vnNat.{u} j := by
    rw [hiv2]; exact hivval
  have hi'vval : i'v = vnNat.{u} (j + 1) := by
    have hs : ClassEval (succAt (.b .z) (.b (.s .z)))
        (succAt_wellScoped
          (by simp [WellScopedVar, Index.toNat])
          (by simp [WellScopedVar, Index.toNat]))
        A (pushEnv i'v (pushEnv iv env)) := eval_of_proof_pair hsucc
    rw [eval_succAt_iff
      (w := .b .z) (v := .b (.s .z))
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])] at hs
    rw [hi'v2, hiv2, hivval] at hs
    rw [← vnNat_succ] at hs
    exact hs
  apply (eval_allF_any (E := fun x y : ZFSet.{u} => x ∈ y) (d := d + 2)
    (a := A) (env := pushEnv i'v (pushEnv iv env))).mpr
  intro xv; apply (eval_allF_any (E := fun x y : ZFSet.{u} => x ∈ y) (d := d + 3)
    (a := A) (env := pushEnv xv (pushEnv i'v (pushEnv iv env)))).mpr
  intro yv; apply (eval_impF_any (E := fun x y : ZFSet.{u} => x ∈ y) (d := d + 4)
    (a := A) (env := pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env))))).mpr
  intro hante
  have hante' := hante
  simp only [Eval] at hante'; rcases hante' with ⟨hgm1, hgm2⟩
  -- Bound-variable evaluations at depth `d + 4`.
  have hy4 : EvalVar (.b .z) (d := d + 4) (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))) = yv :=
    evalVar_bound_zero_p A yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))
  have hx4 : EvalVar (.b (.s .z)) (d := d + 4) (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))) = xv := by
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero_p A xv (pushEnv i'v (pushEnv iv env))
  have hi'4 : EvalVar (.b (.s (.s .z))) (d := d + 4) (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))) = i'v := by
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero_p A i'v (pushEnv iv env)
  have hi4 : EvalVar (.b (.s (.s (.s .z)))) (d := d + 4) (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))) = iv := by
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero_p A iv env
  have hF4 : EvalVar (liftVar (liftVar (liftVar (liftVar F)))) (d := d + 4) (by
        exact liftVar_wellScoped (liftVar_wellScoped
          (liftVar_wellScoped (liftVar_wellScoped hF)))) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))) = Fm := by
    rw [evalVar_lift4_sound (hv := hF) (a := A) (y0 := iv) (y1 := i'v)
      (y2 := xv) (y3 := yv) (env := env)]
    exact hFv
  have hG1 : GraphMaps Fm (vnNat.{u} j) xv := by
    have h := (eval_graphMapsAt_sound (d := d + 4)
      (F := liftVar (liftVar (liftVar (liftVar F))))
      (a := .b (.s (.s (.s .z)))) (b := .b (.s .z))
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hF))))
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      (x := A) (env := pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env))))).mp hgm1
    rw [hF4, hi4, hx4] at h; rw [hivval] at h; exact h
  have hG2 : GraphMaps Fm (vnNat.{u} (j + 1)) yv := by
    have h := (eval_graphMapsAt_sound (d := d + 4)
      (F := liftVar (liftVar (liftVar (liftVar F))))
      (a := .b (.s (.s .z))) (b := .b .z)
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hF))))
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      (x := A) (env := pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env))))).mp hgm2
    rw [hF4, hi'4, hy4] at h; rw [hi'vval] at h; exact h
  have hG1' : GraphMaps (natSeqGraph.{u} gfun (n0 + 1)) (vnNat.{u} j) xv := by
    simpa only [hFgraph] using hG1
  have hG2' : GraphMaps (natSeqGraph.{u} gfun (n0 + 1)) (vnNat.{u} (j + 1)) yv := by
    simpa only [hFgraph] using hG2
  rcases (graphMaps_natSeqGraph_iff (g := gfun) (m := n0 + 1)).mp hG1' with ⟨i0, hi0, hiv0, hx0⟩
  rcases (graphMaps_natSeqGraph_iff (g := gfun) (m := n0 + 1)).mp hG2' with ⟨i1, hi1, hi'v0, hy0⟩
  have hi0j : i0 = j := (vnNat_injective hiv0).symm
  have hi1j : i1 = j + 1 := (vnNat_injective hi'v0).symm
  rw [hi0j] at hx0; rw [hi1j] at hy0
  let ixv : ZFSet.{u} := vnNat.{u} (Nat.pair j (gfun j))
  let tv : ZFSet.{u} := vnNat.{u} (Nat.pair z0 (Nat.pair j (gfun j)))
  let env6 : Fin (d + 6) → ZFSet.{u} :=
    pushEnv tv (pushEnv ixv (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))))
  have ht6 : EvalVar (.b .z) (d := d + 6) (by simp [WellScopedVar, Index.toNat]) A env6 = tv :=
    evalVar_bound_zero_p A tv (pushEnv ixv (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))))
  have hix6 : EvalVar (.b (.s .z)) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6 = ixv := by
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero_p A ixv (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env))))
  have hy6 : EvalVar (.b (.s (.s .z))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6 = yv := by
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]; exact hy4
  have hx6 : EvalVar (.b (.s (.s (.s .z)))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6 = xv := by
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]; exact hx4
  have hi'6 : EvalVar (.b (.s (.s (.s (.s .z))))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6 = i'v := by
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]; exact hi'4
  have hi6 : EvalVar (.b (.s (.s (.s (.s (.s .z)))))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6 = iv := by
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]; exact hi4
  have hz6 : EvalVar (liftVar (liftVar (liftVar (liftVar (liftVar (liftVar z)))))) (d := d + 6)
      (by
        exact liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped
            (liftVar_wellScoped (liftVar_wellScoped hz)))))) A env6 =
      EvalVar z hz A env := by
    rw [evalVar_lift6_sound (hv := hz) (a := A) (z1 := iv) (z2 := i'v) (z3 := xv)
      (z4 := yv) (z5 := ixv) (z6 := tv) (env := env)]
  have hi6val : (EvalVar (.b (.s (.s (.s (.s (.s .z)))))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6) = vnNat.{u} j := by
    rw [hi6]; exact hivval
  have hx6val : (EvalVar (.b (.s (.s (.s .z)))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6) = vnNat.{u} (gfun j) := by
    rw [hx6]; exact hx0
  have hp1 : Eval (fun x y : ZFSet.{u} => x ∈ y) (natPairAt (.b (.s (.s (.s (.s (.s .z))))))
        (.b (.s (.s (.s .z)))) (.b (.s .z)))
      (natPairAt_relWellScoped2 (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat]))
      A env6 := by
    refine (eval_natPairAt_any (d := d + 6)
      (a := .b (.s (.s (.s (.s (.s .z)))))) (b := .b (.s (.s (.s .z))))
      (o := .b (.s .z))
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      A env6 j (gfun j) hi6val hx6val).mpr ?_
    rw [hix6]
  have hixval : ixv = vnNat.{u} (Nat.pair j (gfun j)) := rfl
  have htval : tv = vnNat.{u} (Nat.pair z0 (Nat.pair j (gfun j))) := rfl
  have hp2 : Eval (fun x y : ZFSet.{u} => x ∈ y) (natPairAt (liftVar (liftVar (liftVar (liftVar (liftVar (liftVar z))))))
        (.b (.s .z)) (.b .z))
      (natPairAt_relWellScoped2 (by
          exact liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped
              (liftVar_wellScoped (liftVar_wellScoped hz))))))
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat]))
      A env6 := by
    refine (eval_natPairAt_any (d := d + 6)
      (a := liftVar (liftVar (liftVar (liftVar (liftVar (liftVar z))))))
      (b := .b (.s .z)) (o := .b .z)
      (by
        exact liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped
            (liftVar_wellScoped (liftVar_wellScoped hz))))))
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      A env6 z0 (Nat.pair j (gfun j)) (by rw [hz6]; exact hzv) (by rw [hix6])).mpr ?_
    rw [ht6]
  have hstepj : gfun (j + 1) = g (Nat.pair z0 (Nat.pair j (gfun j))) := hstepval j hj
  have hrgval : (EvalVar (.b (.s (.s .z))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6) =
        vnNat.{u} (g (Nat.pair z0 (Nat.pair j (gfun j)))) := by
    rw [hy6]; rw [hy0, hstepj]
  have hRg : Eval (fun x y : ZFSet.{u} => x ∈ y) (Rg (.b .z) (.b (.s (.s .z)))) (hg (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])) A env6 := by
    refine (hrg (d := d + 6) (i := .b .z) (o := .b (.s (.s .z)))
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat]) A env6
      (Nat.pair z0 (Nat.pair j (gfun j))) ?_).mpr ?_
    · rw [ht6, htval]
    · exact hrgval
  simp only [Eval]; refine ⟨ixv, tv, ?_, ?_, ?_⟩
  · exact hp1
  · exact hp2
  · exact hRg

/-! ## Representation theorem for primitive recursion -/

private theorem precRel_represents_complete
    {Rf Rg : RelBuilder}
    {hf : RelWellScoped Rf} {hg : RelWellScoped Rg}
    {f g : ℕ → ℕ}
    (hrf : RelRepresents.{u} Rf hf f)
    (hrg : RelRepresents.{u} Rg hg g)
    
    {d : ℕ} {inp out : Var}
    (hi : WellScopedVar d inp = true) (ho : WellScopedVar d out = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) (m : ℕ)
    (hin : (EvalVar inp hi A env) = vnNat.{u} m)
    (hout : (EvalVar out ho A env) =
      vnNat.{u} (Nat.unpaired (fun z n =>
        n.rec (f z) fun y ih => g (Nat.pair z (Nat.pair y ih))) m)) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (precRel Rf Rg inp out)
      (precRel_relWellScoped hf hg hi ho) A env := by
  let z0 : ℕ := (Nat.unpair m).1
  let n0 : ℕ := (Nat.unpair m).2
  have hp_m : Nat.pair z0 n0 = m := by
    simpa only [z0, n0] using Nat.pair_unpair m
  let inp4 : Var := liftVar (liftVar (liftVar (liftVar inp)))
  let out4 : Var := liftVar (liftVar (liftVar (liftVar out)))
  have hi4 : WellScopedVar (d + 4) inp4 = true :=
    liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hi)))
  have ho4 : WellScopedVar (d + 4) out4 = true :=
    liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped ho)))
  let gfun : ℕ → ℕ := fun j =>
    Nat.rec (f z0) (fun y ih => g (Nat.pair z0 (Nat.pair y ih))) j
  let zv : ZFSet.{u} := vnNat.{u} z0
  let nv : ZFSet.{u} := vnNat.{u} n0
  let Dm : ZFSet.{u} := vnNat.{u} (n0 + 1)
  let Fm : ZFSet.{u} := natSeqGraph.{u} gfun (n0 + 1)
  have hzvval : zv = vnNat.{u} z0 := rfl
  let stk : Fin (d + 4) → ZFSet.{u} :=
    pushEnv Fm (pushEnv Dm (pushEnv nv (pushEnv zv env)))
  have hin4 : (EvalVar inp4 hi4 A stk) = vnNat.{u} m := by
    dsimp only [inp4]
    rw [evalVar_lift4_sound (hv := hi) (a := A) (y0 := zv) (y1 := nv)
      (y2 := Dm) (y3 := Fm) (env := env)]
    exact hin
  have hz4 : EvalVar (.b (.s (.s (.s .z)))) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) A stk = zv :=
    evalVar_bound4_z A zv nv Dm Fm env
  have hn4 : EvalVar (.b (.s (.s .z))) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) A stk = nv :=
    evalVar_bound4_n A zv nv Dm Fm env
  have hD4 : EvalVar (.b (.s .z)) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) A stk = Dm :=
    evalVar_bound4_D A zv nv Dm Fm env
  have hF4 : EvalVar (.b .z) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) A stk = Fm :=
    evalVar_bound4_F A zv nv Dm Fm env
  have hleft : Eval (fun x y : ZFSet.{u} => x ∈ y) (leftAt inp4 (.b (.s (.s (.s .z)))))
      (leftAt_relWellScoped hi4 (by simp [WellScopedVar, Index.toNat])) A stk := by
    refine (eval_leftAt_any (d := d + 4)
      (inp := inp4) (out := .b (.s (.s (.s .z)))) hi4
      (by simp [WellScopedVar, Index.toNat]) A stk m hin4).mpr ?_
    rw [hz4]
  have hright : Eval (fun x y : ZFSet.{u} => x ∈ y) (rightAt inp4 (.b (.s (.s .z))))
      (rightAt_relWellScoped hi4 (by simp [WellScopedVar, Index.toNat])) A stk := by
    refine (eval_rightAt_any (d := d + 4)
      (inp := inp4) (out := .b (.s (.s .z))) hi4
      (by simp [WellScopedVar, Index.toNat]) A stk m hin4).mpr ?_
    rw [hn4]
  have hsucc : Eval (fun x y : ZFSet.{u} => x ∈ y) (succAt (.b (.s .z)) (.b (.s (.s .z))))
      (succAt_wellScoped (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])) A stk := by
    change ClassEval (succAt (.b (.s .z)) (.b (.s (.s .z))))
      (succAt_wellScoped (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])) A stk
    rw [eval_succAt_iff
      (w := .b (.s .z)) (v := .b (.s (.s .z)))
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])]
    rw [hD4, hn4]
    exact vnNat_succ n0
  have hfunc : Eval (fun x y : ZFSet.{u} => x ∈ y) (funcGraphAt (.b .z) (.b (.s .z)))
      (funcGraphAt_wellScoped (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])) A stk := by
    refine (eval_funcGraphAt_any (d := d + 4)
      (F := .b .z) (D := .b (.s .z))
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat]) (A := A) (env := stk)).mpr ?_
    rw [hF4, hD4]
    simpa only [IsFuncGraph, Fm, Dm] using isFuncGraph_natSeqGraph (g := gfun) (n0 + 1)
  -- Base clause for the canonical graph.
  have hbase : Eval (fun x y : ZFSet.{u} => x ∈ y) (precBase Rf (.b (.s (.s (.s .z)))) (.b .z))
      (precBase_wellScoped hf (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])) A stk := by
    simp only [precBase, Eval]
    let z0m : ZFSet.{u} := vnNat.{u} 0
    let y0m : ZFSet.{u} := vnNat.{u} (f z0)
    refine ⟨z0m, y0m, ?_, ?_, ?_⟩
    · refine (eval_zeroAt_any (d := d + 6) (v := .b (.s .z))
        (by simp [WellScopedVar, Index.toNat]) (A := A)
        (env := pushEnv y0m (pushEnv z0m stk))).mpr ?_
      rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]
      rw [evalVar_bound_zero_p]
      rw [show z0m = vnNat.{u} 0 from rfl]
      exact vnNat_zero
    · refine (eval_graphMapsAt_sound (d := d + 6)
        (F := liftVar (liftVar (.b .z))) (a := .b (.s .z)) (b := .b .z)
        (liftVar_wellScoped (liftVar_wellScoped
          (by simp [WellScopedVar, Index.toNat] : WellScopedVar (d + 4) (.b .z) = true)))
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
        (x := A) (env := pushEnv y0m (pushEnv z0m stk))).mpr ?_
      have hF6 : EvalVar (liftVar (liftVar (.b .z))) (d := d + 6)
          (liftVar_wellScoped (liftVar_wellScoped
            (by simp [WellScopedVar, Index.toNat] : WellScopedVar (d + 4) (.b .z) = true))) A
          (pushEnv y0m (pushEnv z0m stk)) = Fm := by
        simpa only [liftVar] using
          evalVar_bound6_index2_wrap (hv' := liftVar_wellScoped (liftVar_wellScoped
            (by simp [WellScopedVar, Index.toNat] :
              WellScopedVar (d + 4) (.b .z) = true)))
            A zv nv Dm Fm z0m y0m env
      have hz0e : EvalVar (.b (.s .z)) (d := d + 6)
          (by simp [WellScopedVar, Index.toNat]) A
          (pushEnv y0m (pushEnv z0m stk)) = z0m := by
        rw [evalVar_bound_under_push_arith (hv := by simp [WellScopedVar, Index.toNat])]
        exact evalVar_bound_zero_p A z0m stk
      have hy0e : EvalVar (.b .z) (d := d + 6)
          (by simp [WellScopedVar, Index.toNat]) A
          (pushEnv y0m (pushEnv z0m stk)) = y0m :=
        evalVar_bound_zero_p A y0m (pushEnv z0m stk)
      rw [hF6, hz0e, hy0e]
      have hg0 : GraphMaps (natSeqGraph.{u} gfun (n0 + 1)) (vnNat.{u} 0)
          (vnNat.{u} (f z0)) := by
        refine (graphMaps_natSeqGraph_iff (g := gfun) (m := n0 + 1)).mpr
          ⟨0, Nat.succ_pos n0, rfl, ?_⟩
        rfl
      change ZFSet.pair z0m y0m ∈ Fm
      exact hg0
    · refine (hrf (d := d + 6)
        (i := .b (.s (.s (.s (.s (.s .z)))))) (o := .b .z)
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv y0m (pushEnv z0m stk)) z0 ?_).mpr ?_
      · dsimp only [y0m, z0m]
        rw [evalVar_bound6_index5_wrap A zv nv Dm Fm z0m y0m env]
      · rfl
  -- Step clause for the canonical graph.
  have hstep : Eval (fun x y : ZFSet.{u} => x ∈ y) (precStep Rg (.b (.s (.s (.s .z)))) (.b (.s (.s .z))) (.b .z))
      (precStep_wellScoped hg (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])) A stk :=
    precStep_complete_aux (d := d + 4)
      (z := .b (.s (.s (.s .z)))) (n := .b (.s (.s .z))) (F := .b .z)
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      A stk z0 n0 (by rw [hz4]) (by rw [hn4])
      (by rw [hF4]) (Rg := Rg) (hg := hg) (g := g) hrg gfun rfl (by intro i _; rfl)
  -- Final graph edge.
  have hout' : (EvalVar out ho A env) = vnNat.{u} (gfun n0) := by
    simpa only [gfun, Nat.unpaired] using hout
  have hfinal : Eval (fun x y : ZFSet.{u} => x ∈ y) (graphMapsAt (.b .z) (.b (.s (.s .z))) out4)
      (graphMapsAt_wellScoped (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat]) ho4) A stk := by
    refine (eval_graphMapsAt_sound (d := d + 4)
      (F := .b .z) (a := .b (.s (.s .z))) (b := out4)
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat]) ho4
      (x := A) (env := stk)).mpr ?_
    rw [hF4, hn4]
    have houtE : EvalVar out4 ho4 A stk = EvalVar out ho A env := by
      dsimp only [out4]
      rw [evalVar_lift4_sound (hv := ho) (a := A) (y0 := zv) (y1 := nv)
        (y2 := Dm) (y3 := Fm) (env := env)]
    rw [houtE]
    rw [hD4] at *
    have hgN : GraphMaps (natSeqGraph.{u} gfun (n0 + 1)) (vnNat.{u} n0)
        (EvalVar out ho A env) := by
      refine (graphMaps_natSeqGraph_iff (g := gfun) (m := n0 + 1)).mpr
        ⟨n0, Nat.lt_succ_self n0, rfl, ?_⟩
      exact hout'
    rw [show Fm = natSeqGraph.{u} gfun (n0 + 1) from rfl]
    rw [show nv = vnNat.{u} n0 from rfl]
    exact hgN
  simp only [precRel, Eval]
  exact ⟨zv, nv, Dm, Fm, hleft, hright, hsucc, hfunc, hbase, hstep, hfinal⟩

theorem precRel_represents
    {Rf Rg : RelBuilder}
    {hf : RelWellScoped Rf} {hg : RelWellScoped Rg}
    {f g : ℕ → ℕ}
    (hrf : RelRepresents.{u} Rf hf f)
    (hrg : RelRepresents.{u} Rg hg g) :
    RelRepresents.{u} (precRel Rf Rg) (precRel_relWellScoped hf hg)
      (Nat.unpaired fun z n =>
        n.rec (f z) fun y ih => g (Nat.pair z (Nat.pair y ih))) := by
  intro d inp out hi ho A env m hin
  constructor
  · exact precRel_represents_sound (hf := hf) (hg := hg) hrf hrg hi ho A env m hin
  · intro hout
    exact precRel_represents_complete (hf := hf) (hg := hg) hrf hrg hi ho A env m hin hout

theorem primrec_representable
    (f : ℕ → ℕ) (hf : Nat.Primrec f) :
    ∃ R : RelBuilder, ∃ hws : RelWellScoped R, RelRepresents.{u} R hws f := by
  induction hf with
  | zero =>
      exact ⟨zeroRel, zeroRel_relWellScoped, zeroRel_represents⟩
  | succ =>
      exact ⟨succRel, succRel_relWellScoped, succRel_represents⟩
  | left =>
      exact ⟨leftAt, leftAt_relWellScoped, leftAt_represents⟩
  | right =>
      exact ⟨rightAt, rightAt_relWellScoped, rightAt_represents⟩
  | pair hf hg ihf ihg =>
      rcases ihf with ⟨Rf, hwf, hrf⟩
      rcases ihg with ⟨Rg, hwg, hrg⟩
      exact ⟨pairRel Rf Rg, pairRel_relWellScoped hwf hwg,
        pairRel_represents (h₁ := hwf) (h₂ := hwg) hrf hrg⟩
  | comp hf hg ihf ihg =>
      rcases ihf with ⟨Rf, hwf, hrf⟩
      rcases ihg with ⟨Rg, hwg, hrg⟩
      exact ⟨compRel Rg Rf, compRel_relWellScoped hwg hwf,
        compRel_represents (h₁ := hwg) (h₂ := hwf) hrg hrf⟩
  | prec hf hg ihf ihg =>
      rcases ihf with ⟨Rf, hwf, hrf⟩
      rcases ihg with ⟨Rg, hwg, hrg⟩
      exact ⟨precRel Rf Rg, precRel_relWellScoped hwf hwg,
        precRel_represents (hf := hwf) (hg := hwg) hrf hrg⟩

theorem primrec_typed_representable
    {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ R : RelBuilder, ∃ hws : RelWellScoped R, RelRepresents.{u} R hws f :=
  primrec_representable f (Primrec.nat_iff.mp hf)

end SeventhDay
