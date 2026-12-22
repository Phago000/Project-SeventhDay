/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.ClassPrimrec
public import SeventhDay.MirrorHall
public import SeventhDay.MKMirrorDomination
public import SeventhDay.MKTruthLadder
public import SeventhDay.UniverseChainDomination

/-!
# The SeventhDay number

This file defines the diagonal MK truth hierarchy `SeventhDayFn n = MKHier n n`
and the flagship number obtained by iterating it seven times starting from
`10 ^ 100`.  The main new object-language formula is `mkIterTemplate`, which
binds an internal finite graph `F` approximating the orbit of `MKHier m` and
identifies its endpoint with the output.  The formula does not encode the
iteration count separately: monotonicity of the orbit makes `n` iterations
dominate every iteration `k ≤ n`.
-/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
set_option linter.style.longLine false
set_option linter.longDeclaration false

/-- The diagonal MK hierarchy: level `n` at character budget `n`. -/
noncomputable def SeventhDayFn (n : ℕ) : ℕ :=
  MKHier.{u} n n

/-- The flagship number: seven iterations of `SeventhDayFn` from `10 ^ 100`. -/
noncomputable def seventhDayNumber : ℕ :=
  (SeventhDayFn.{0})^[7] (10 ^ 100)

theorem lt_mkHier_self (m : ℕ) :
    ∃ C : ℕ, C ≤ 10 ^ 10 ∧ ∀ n : ℕ, C ≤ n → n < MKHier.{u} m n := by
  rcases lt_rayoV_self.{u} with ⟨C0, hC0, hlt⟩
  rcases mkHier_mono_level.{u} with ⟨C1, hC1, hmono⟩
  refine ⟨10 ^ 10, le_rfl, ?_⟩
  intro n hn
  calc
    n < RayoV.{u} n := hlt n (by omega)
    _ ≤ RayoMK.{u} n := rayoV_le_rayoMK n
    _ = MKHier.{u} 0 n := (mkHier_zero_eq_rayoMK n).symm
    _ ≤ MKHier.{u} m n := hmono 0 m n (by omega) (Nat.zero_le m)

private theorem mkHier_iter_ge {m x : ℕ} (hx : 10 ^ 10 ≤ x) (k : ℕ) :
    10 ^ 10 ≤ (MKHier.{u} m)^[k] x := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
      rcases lt_mkHier_self.{u} m with ⟨C, hC, hlt⟩
      have h := hlt ((MKHier.{u} m)^[k] x) (le_trans hC ih)
      rw [Function.iterate_succ_apply']
      omega

private theorem mkHier_iter_lt_step {m x : ℕ} (hx : 10 ^ 10 ≤ x) (k : ℕ) :
    (MKHier.{u} m)^[k] x < (MKHier.{u} m)^[k + 1] x := by
  rcases lt_mkHier_self.{u} m with ⟨C, hC, hlt⟩
  have h := hlt ((MKHier.{u} m)^[k] x) (le_trans hC (mkHier_iter_ge hx k))
  rwa [Function.iterate_succ_apply']

theorem mkHier_iter_mono_of_ge {m x : ℕ} (hx : 10 ^ 10 ≤ x) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) :
    (MKHier.{u} m)^[k₁] x ≤ (MKHier.{u} m)^[k₂] x := by
  revert k₁
  induction k₂ with
  | zero =>
      intro k₁ hk
      have h0 : k₁ = 0 := by omega
      subst h0
      exact le_refl _
  | succ k₂ ih =>
      intro k₁ hk
      by_cases heq : k₁ = k₂ + 1
      · subst heq
        exact le_refl _
      · exact le_trans (ih (by omega))
          (le_of_lt (mkHier_iter_lt_step (m := m) hx k₂))

theorem lt_seventhDayFn_self :
    ∃ C : ℕ, C ≤ 10 ^ 10 ∧ ∀ n : ℕ, C ≤ n → n < SeventhDayFn.{u} n := by
  refine ⟨10 ^ 10, le_rfl, fun n hn => ?_⟩
  rcases lt_mkHier_self.{u} n with ⟨C, hC, hlt⟩
  exact hlt n (le_trans hC hn)

private theorem seventhDayFn_iter_ge {x : ℕ} (hx : 10 ^ 10 ≤ x) (k : ℕ) :
    10 ^ 10 ≤ (SeventhDayFn.{u})^[k] x := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
      rcases lt_seventhDayFn_self.{u} with ⟨C, hC, hlt⟩
      have h := hlt ((SeventhDayFn.{u})^[k] x) (le_trans hC ih)
      rw [Function.iterate_succ_apply']
      omega

theorem seventhDayFn_iter_strict_mono {x : ℕ} (hx : 10 ^ 10 ≤ x) (k : ℕ) :
    (SeventhDayFn.{u})^[k] x < (SeventhDayFn.{u})^[k + 1] x := by
  rcases lt_seventhDayFn_self.{u} with ⟨C, hC, hlt⟩
  have h := hlt ((SeventhDayFn.{u})^[k] x)
    (le_trans hC (seventhDayFn_iter_ge.{u} hx k))
  rwa [Function.iterate_succ_apply']

theorem mkHier_one_lt_seventhDayFn_googol :
    MKHier.{0} 1 (10 ^ 100) < SeventhDayFn.{0} (10 ^ 100) := by
  have hpow : 10 ^ 10 ≤ 10 ^ 100 :=
    Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 10 ≤ 100)
  rcases mkHier_step_strict_lt.{0} with ⟨Cs, hCs, hstep⟩
  rcases mkHier_mono_level.{0} with ⟨Cm, hCm, hmono⟩
  have hs := hstep 1 (10 ^ 100) (le_trans hCs hpow)
  have hm : 2 ≤ 10 ^ 100 := by decide
  have hm' := hmono 2 (10 ^ 100) (10 ^ 100) (le_trans hCm hpow) hm
  exact lt_of_lt_of_le hs (by simpa [SeventhDayFn] using hm')

theorem seventhDayFn_googol_lt_seventhDayNumber :
    SeventhDayFn.{0} (10 ^ 100) < seventhDayNumber := by
  have hx : 10 ^ 10 ≤ 10 ^ 100 :=
    Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 10 ≤ 100)
  have h1 := seventhDayFn_iter_strict_mono.{0} hx 1
  have h2 := seventhDayFn_iter_strict_mono.{0} hx 2
  have h3 := seventhDayFn_iter_strict_mono.{0} hx 3
  have h4 := seventhDayFn_iter_strict_mono.{0} hx 4
  have h5 := seventhDayFn_iter_strict_mono.{0} hx 5
  have h6 := seventhDayFn_iter_strict_mono.{0} hx 6
  unfold seventhDayNumber
  calc
    SeventhDayFn.{0} (10 ^ 100) = (SeventhDayFn.{0})^[1] (10 ^ 100) := by
      rw [Function.iterate_one]
    _ < (SeventhDayFn.{0})^[2] (10 ^ 100) := h1
    _ < (SeventhDayFn.{0})^[3] (10 ^ 100) := h2
    _ < (SeventhDayFn.{0})^[4] (10 ^ 100) := h3
    _ < (SeventhDayFn.{0})^[5] (10 ^ 100) := h4
    _ < (SeventhDayFn.{0})^[6] (10 ^ 100) := h5
    _ < (SeventhDayFn.{0})^[7] (10 ^ 100) := h6

theorem concrete_flagship_chain :
    10 ^ 100 < RayoV.{0} (10 ^ 100) ∧
    RayoV.{0} (10 ^ 100) < mirrorHallNumber ∧
    mirrorHallNumber < RayoMK.{0} (10 ^ 100) ∧
    RayoMK.{0} (10 ^ 100) < MKHier.{0} 1 (10 ^ 100) ∧
    MKHier.{0} 1 (10 ^ 100) < SeventhDayFn.{0} (10 ^ 100) ∧
    SeventhDayFn.{0} (10 ^ 100) < seventhDayNumber := by
  exact ⟨googol_lt_rayoV, rayoV_lt_mirrorHallNumber, mirrorHallNumber_lt_rayoMK,
    rayoMK_lt_mkHier_one, mkHier_one_lt_seventhDayFn_googol,
    seventhDayFn_googol_lt_seventhDayNumber⟩

/-! ## The iteration template -/

def iterD : MKFormula :=
  Formula.toMK (succAt (dbVar 0) (dbVar 1))

def iterGraph : MKFormula :=
  Formula.toMK (funcGraphAt (dbVar 0) (dbVar 1))

def iterInit : MKFormula :=
  .q (Formula.toMK (andF (zeroAt (dbVar 0))
    (graphMapsAt (dbVar 1) (dbVar 0) (dbVar 3))))

def iterFinal : MKFormula :=
  Formula.toMK (graphMapsAt (dbVar 0) (dbVar 2) .x)

def iterStep : MKFormula :=
  allMK (impMK (Formula.toMK (.m (dbVar 0) (dbVar 3)))
    (allMK (impMK (Formula.toMK (succAt (dbVar 0) (dbVar 1)))
      (allMK (impMK (Formula.toMK (graphMapsAt (dbVar 3) (dbVar 2) (dbVar 0)))
        (allMK (impMK (Formula.toMK (graphMapsAt (dbVar 4) (dbVar 2) (dbVar 0)))
          (mkStepTemplateAt (dbVar 0) (dbVar 1)))))))))

/-- The unique new template: with budget `n` at bound variable `0` and output
at the free variable `x`, it existentially constructs the finite graph of the
`MKHier m` orbit of length `n` and reads its endpoint. -/
def mkIterTemplate : MKFormula :=
  .q (andMK iterD (.q (andMK iterGraph (andMK iterInit (andMK iterFinal iterStep)))))

theorem mkIterTemplate_wellScoped :
    MKFormula.WellScoped 1 0 mkIterTemplate = true := by
  decide

private theorem wsv (d k : ℕ) (h : k < d) : WellScopedVar d (dbVar k) = true :=
  bound_of_lt h

theorem eval_mkIterTemplate_iff (m n : ℕ) (A : ZFSet.{u})
    (h : MKFormula.WellScoped 1 0 mkIterTemplate = true) :
    MKEval (m + 1) mkIterTemplate h A (pushEnv (vnNat.{u} n) Fin.elim0) Fin.elim0 ↔
      A = vnNat.{u} ((MKHier.{u} m)^[n] n) := by
  let E0 : Fin 1 → ZFSet.{u} := pushEnv (vnNat.{u} n) Fin.elim0
  let a : ℕ → ℕ := fun j => (MKHier.{u} m)^[j] n
  constructor
  · intro hE
    change MKEval (m + 1) mkIterTemplate h A E0 Fin.elim0 at hE
    unfold mkIterTemplate at hE h
    change MKEvalWith (mkTruthSucc m)
      (.q (andMK iterD (.q (andMK iterGraph (andMK iterInit (andMK iterFinal iterStep))))))
      h A E0 Fin.elim0 at hE
    rcases (mkeval_q_iff (mkTruthSucc m) A E0 Fin.elim0).mp hE with ⟨D, hD⟩
    rcases (mkeval_andMK_iff (mkTruthSucc m) A (pushEnv D E0) Fin.elim0).mp hD with
      ⟨hDsucc, hDrest⟩
    have hDsuccE : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (succAt (dbVar 0) (dbVar 1))
        (succAt_wellScoped (bound_of_lt (d := 2) (k := 0) (by omega))
          (bound_of_lt (d := 2) (k := 1) (by omega))) A (pushEnv D E0) :=
      (mkeval_toMK_iff (m + 1) (succAt (dbVar 0) (dbVar 1)) _ A
        (pushEnv D E0) Fin.elim0).mp hDsucc
    have hDval := (eval_succAt_any (bound_of_lt (d := 2) (k := 0) (by omega))
      (bound_of_lt (d := 2) (k := 1) (by omega)) A (pushEnv D E0)).mp hDsuccE
    have hD0 : EvalVar (dbVar 0) (bound_of_lt (d := 2) (k := 0) (by omega)) A
        (pushEnv D E0) = D := by tower_evalVar
    have hD1 : EvalVar (dbVar 1) (bound_of_lt (d := 2) (k := 1) (by omega)) A
        (pushEnv D E0) = vnNat.{u} n := by tower_evalVar
    simp only [dbVar] at hDval hD0 hD1
    rw [hD0, hD1] at hDval
    have hDval' : D = vnNat.{u} (n + 1) := by
      rw [hDval, ← vnNat_succ]
    subst hDval'
    rcases (mkeval_q_iff (mkTruthSucc m) A
      (pushEnv (vnNat.{u} (n + 1)) E0) Fin.elim0).mp hDrest with ⟨F, hF⟩
    let E2 : Fin 3 → ZFSet.{u} := pushEnv F (pushEnv (vnNat.{u} (n + 1)) E0)
    change MKEvalWith (mkTruthSucc m)
      (andMK iterGraph (andMK iterInit (andMK iterFinal iterStep))) _ A E2 Fin.elim0 at hF
    rcases (mkeval_andMK_iff (mkTruthSucc m) A E2 Fin.elim0).mp hF with
      ⟨hGraph, hF2⟩
    rcases (mkeval_andMK_iff (mkTruthSucc m) A E2 Fin.elim0).mp hF2 with
      ⟨hInit, hF3⟩
    rcases (mkeval_andMK_iff (mkTruthSucc m) A E2 Fin.elim0).mp hF3 with
      ⟨hFinal, hStep⟩
    -- The graph predicate.
    unfold iterGraph at hGraph
    have hGraphE : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (funcGraphAt (dbVar 0) (dbVar 1)) _ A E2 :=
      (mkeval_toMK_iff (m + 1) (funcGraphAt (dbVar 0) (dbVar 1))
        (funcGraphAt_wellScoped (bound_of_lt (d := 3) (k := 0) (by omega))
          (bound_of_lt (d := 3) (k := 1) (by omega))) A
        E2 Fin.elim0).mp hGraph
    have hGraphSem := (eval_funcGraphAt_any (bound_of_lt (d := 3) (k := 0) (by omega))
      (bound_of_lt (d := 3) (k := 1) (by omega)) A E2).mp hGraphE
    have hE2F : EvalVar (dbVar 0) (bound_of_lt (d := 3) (k := 0) (by omega)) A E2 = F := by
      tower_evalVar
    have hE2D : EvalVar (dbVar 1) (bound_of_lt (d := 3) (k := 1) (by omega)) A E2 =
        vnNat.{u} (n + 1) := by
      tower_evalVar
    simp only [dbVar] at hGraphSem hE2F hE2D
    rw [hE2F, hE2D] at hGraphSem
    -- The initial value.
    unfold iterInit at hInit
    rcases (mkeval_q_iff (mkTruthSucc m) A E2 Fin.elim0).mp hInit with ⟨z0, hz0⟩
    have hz0ws : WellScoped 4
        (andF (zeroAt (dbVar 0)) (graphMapsAt (dbVar 1) (dbVar 0) (dbVar 3))) = true :=
      andF_wellScoped
        (zeroAt_wellScoped (bound_of_lt (d := 4) (k := 0) (by omega)))
        (graphMapsAt_wellScoped (bound_of_lt (d := 4) (k := 1) (by omega))
          (bound_of_lt (d := 4) (k := 0) (by omega))
          (bound_of_lt (d := 4) (k := 3) (by omega)))
    have hz0E : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (andF (zeroAt (dbVar 0)) (graphMapsAt (dbVar 1) (dbVar 0) (dbVar 3)))
        hz0ws A (pushEnv z0 E2) :=
      (mkeval_toMK_iff (m + 1) _ hz0ws A (pushEnv z0 E2) Fin.elim0).mp hz0
    rw [eval_andF_any _ A (pushEnv z0 E2)] at hz0E
    rcases hz0E with ⟨hz0zeroE, hz0graphE⟩
    have hz0zero : z0 = ∅ := by
      have h' := (eval_zeroAt_any (d := 4) (v := dbVar 0)
        (bound_of_lt (d := 4) (k := 0) (by omega)) A (pushEnv z0 E2)).mp hz0zeroE
      rwa [show EvalVar (dbVar 0) (bound_of_lt (d := 4) (k := 0) (by omega)) A
        (pushEnv z0 E2) = z0 from by tower_evalVar] at h'
    have hz0graph : ZFSet.pair (vnNat.{u} 0) (vnNat.{u} n) ∈ F := by
      have h' := (eval_graphMapsAt_any (wsv 4 1 (by omega))
        (wsv 4 0 (by omega)) (wsv 4 3 (by omega)) A (pushEnv z0 E2)).mp hz0graphE
      rw [show EvalVar (dbVar 1) (bound_of_lt (d := 4) (k := 1) (by omega)) A
            (pushEnv z0 E2) = F from by tower_evalVar,
          show EvalVar (dbVar 0) (bound_of_lt (d := 4) (k := 0) (by omega)) A
            (pushEnv z0 E2) = z0 from by tower_evalVar,
          show EvalVar (dbVar 3) (bound_of_lt (d := 4) (k := 3) (by omega)) A
            (pushEnv z0 E2) = vnNat.{u} n from by tower_evalVar] at h'
      rwa [hz0zero, ← vnNat_zero] at h'
    -- The endpoint equation.
    unfold iterFinal at hFinal
    have hFinalws : WellScoped 3 (graphMapsAt (dbVar 0) (dbVar 2) .x) = true :=
      graphMapsAt_wellScoped (bound_of_lt (d := 3) (k := 0) (by omega))
        (bound_of_lt (d := 3) (k := 2) (by omega)) rfl
    have hFinalE : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (graphMapsAt (dbVar 0) (dbVar 2) .x) hFinalws A E2 :=
      (mkeval_toMK_iff (m + 1) _ hFinalws A E2 Fin.elim0).mp hFinal
    have hFinalPair : ZFSet.pair (vnNat.{u} n) A ∈ F := by
      have h' := (eval_graphMapsAt_any (wsv 3 0 (by omega))
        (wsv 3 2 (by omega)) rfl A E2).mp hFinalE
      rw [show EvalVar (dbVar 0) (bound_of_lt (d := 3) (k := 0) (by omega)) A E2 = F from by
            tower_evalVar,
          show EvalVar (dbVar 2) (bound_of_lt (d := 3) (k := 2) (by omega)) A E2 =
            vnNat.{u} n from by tower_evalVar] at h'
      simpa only [EvalVar] using h'
    -- The step predicate on graph edges.
    unfold iterStep at hStep
    have hStepAll := (mkeval_allMK_iff (mkTruthSucc m) A E2 Fin.elim0).mp hStep
    have hInd : ∀ j : ℕ, j ≤ n →
        ZFSet.pair (vnNat.{u} j) (vnNat.{u} (a j)) ∈ F := by
      intro j
      induction j with
      | zero =>
          intro _
          have ha0 : a 0 = n := by simp [a]
          simpa [ha0] using hz0graph
      | succ j ih =>
          intro hj1
          have hj : j ≤ n := by omega
          have hprev := ih hj
          have hiMem : vnNat.{u} j ∈ vnNat.{u} n :=
            (vnNat_mem_iff j n).mpr (by omega)
          have hi1Mem : vnNat.{u} (j + 1) ∈ vnNat.{u} (n + 1) :=
            (vnNat_mem_iff (j + 1) (n + 1)).mpr (by omega)
          obtain ⟨v, hv⟩ := hGraphSem.1 (vnNat.{u} (j + 1)) hi1Mem
          let E4 : Fin 4 → ZFSet.{u} := pushEnv (vnNat.{u} j) E2
          let E5 : Fin 5 → ZFSet.{u} := pushEnv (vnNat.{u} (j + 1)) E4
          let E6 : Fin 6 → ZFSet.{u} := pushEnv (vnNat.{u} (a j)) E5
          let E7 : Fin 7 → ZFSet.{u} := pushEnv v E6
          have h4 := (mkeval_impMK_iff (mkTruthSucc m) A E4 Fin.elim0).mp
            (hStepAll (vnNat.{u} j))
          have hg1E : Eval (fun x y : ZFSet.{u} => x ∈ y)
              (.m (dbVar 0) (dbVar 3))
              (by decide : WellScoped 4 (.m (dbVar 0) (dbVar 3)) = true)
              A E4 := by
            rw [eval_m_iff (fun x y : ZFSet.{u} => x ∈ y)
              (wsv 4 0 (by omega)) (wsv 4 3 (by omega)) A E4]
            rw [show EvalVar (dbVar 0) (bound_of_lt (d := 4) (k := 0) (by omega)) A E4 =
                vnNat.{u} j from by tower_evalVar,
              show EvalVar (dbVar 3) (bound_of_lt (d := 4) (k := 3) (by omega)) A E4 =
                vnNat.{u} n from by tower_evalVar]
            exact hiMem
          have h5 := h4 ((mkeval_toMK_iff (m + 1) (.m (dbVar 0) (dbVar 3))
            (by decide : WellScoped 4 (.m (dbVar 0) (dbVar 3)) = true) A E4
            Fin.elim0).mpr hg1E)
          have h5all := (mkeval_allMK_iff (mkTruthSucc m) A E4 Fin.elim0).mp h5
          have h5' := (mkeval_impMK_iff (mkTruthSucc m) A E5 Fin.elim0).mp
            (h5all (vnNat.{u} (j + 1)))
          have hg2E : Eval (fun x y : ZFSet.{u} => x ∈ y)
              (succAt (dbVar 0) (dbVar 1))
              (succAt_wellScoped (bound_of_lt (d := 5) (k := 0) (by omega))
                (bound_of_lt (d := 5) (k := 1) (by omega))) A E5 := by
            rw [eval_succAt_any (wsv 5 0 (by omega))
                (wsv 5 1 (by omega)) A E5]
            rw [show EvalVar (dbVar 0) (bound_of_lt (d := 5) (k := 0) (by omega)) A E5 =
                vnNat.{u} (j + 1) from by tower_evalVar,
              show EvalVar (dbVar 1) (bound_of_lt (d := 5) (k := 1) (by omega)) A E5 =
                vnNat.{u} j from by tower_evalVar]
            exact vnNat_succ j
          have h6' := h5' ((mkeval_toMK_iff (m + 1) (succAt (dbVar 0) (dbVar 1)) _ A E5
            Fin.elim0).mpr hg2E)
          have h6 := (mkeval_allMK_iff (mkTruthSucc m) A E5 Fin.elim0).mp h6'
          have h7 := (mkeval_impMK_iff (mkTruthSucc m) A E6 Fin.elim0).mp
            (h6 (vnNat.{u} (a j)))
          have hg3E : Eval (fun x y : ZFSet.{u} => x ∈ y)
              (graphMapsAt (dbVar 3) (dbVar 2) (dbVar 0))
              (by decide : WellScoped 6
                (graphMapsAt (dbVar 3) (dbVar 2) (dbVar 0)) = true) A E6 := by
            rw [eval_graphMapsAt_any (wsv 6 3 (by omega))
              (wsv 6 2 (by omega)) (wsv 6 0 (by omega)) A E6]
            rw [show EvalVar (dbVar 3) (bound_of_lt (d := 6) (k := 3) (by omega)) A E6 =
                F from by tower_evalVar,
              show EvalVar (dbVar 2) (bound_of_lt (d := 6) (k := 2) (by omega)) A E6 =
                vnNat.{u} j from by tower_evalVar,
              show EvalVar (dbVar 0) (bound_of_lt (d := 6) (k := 0) (by omega)) A E6 =
                vnNat.{u} (a j) from by tower_evalVar]
            exact hprev
          have h8' := h7 ((mkeval_toMK_iff (m + 1)
            (graphMapsAt (dbVar 3) (dbVar 2) (dbVar 0))
            (by decide : WellScoped 6
              (graphMapsAt (dbVar 3) (dbVar 2) (dbVar 0)) = true) A E6
            Fin.elim0).mpr hg3E)
          have h8 := (mkeval_allMK_iff (mkTruthSucc m) A E6 Fin.elim0).mp h8'
          have h9 := (mkeval_impMK_iff (mkTruthSucc m) A E7 Fin.elim0).mp (h8 v)
          have hg4E : Eval (fun x y : ZFSet.{u} => x ∈ y)
              (graphMapsAt (dbVar 4) (dbVar 2) (dbVar 0))
              (by decide : WellScoped 7
                (graphMapsAt (dbVar 4) (dbVar 2) (dbVar 0)) = true) A E7 := by
            rw [eval_graphMapsAt_any (wsv 7 4 (by omega))
              (wsv 7 2 (by omega)) (wsv 7 0 (by omega)) A E7]
            rw [show EvalVar (dbVar 4) (bound_of_lt (d := 7) (k := 4) (by omega)) A E7 =
                F from by tower_evalVar,
              show EvalVar (dbVar 2) (bound_of_lt (d := 7) (k := 2) (by omega)) A E7 =
                vnNat.{u} (j + 1) from by tower_evalVar,
              show EvalVar (dbVar 0) (bound_of_lt (d := 7) (k := 0) (by omega)) A E7 =
                v from by tower_evalVar]
            exact hv
          have h10 := h9 ((mkeval_toMK_iff (m + 1)
            (graphMapsAt (dbVar 4) (dbVar 2) (dbVar 0))
            (by decide : WellScoped 7
              (graphMapsAt (dbVar 4) (dbVar 2) (dbVar 0)) = true) A E7
            Fin.elim0).mpr hg4E)
          have hnv7 : EvalVar (dbVar 1) (bound_of_lt (d := 7) (k := 1) (by omega)) A E7 =
              vnNat.{u} (a j) := by tower_evalVar
          have hy7 : EvalVar (dbVar 0) (bound_of_lt (d := 7) (k := 0) (by omega)) A E7 =
              vnNat.{u} (MKHier.{u} m (a j)) :=
            (eval_mkStepTemplateAt_iff (y := dbVar 0) (n := dbVar 1)
              (bound_of_lt (d := 7) (k := 0) (by omega))
              (bound_of_lt (d := 7) (k := 1) (by omega))
              m (a j) A E7 Fin.elim0 hnv7).mp h10
          have hv7 : EvalVar (dbVar 0) (bound_of_lt (d := 7) (k := 0) (by omega)) A E7 =
              v := by tower_evalVar
          have hvEq : v = vnNat.{u} (a (j + 1)) := by
            rw [← hv7, hy7]
            simp only [a, Function.iterate_succ_apply']
          rw [← hvEq]
          exact hv
    have hN := hInd n le_rfl
    exact hGraphSem.2 (vnNat.{u} n) A (vnNat.{u} (a n)) hFinalPair hN
  · intro hA
    unfold mkIterTemplate at h ⊢
    change MKEvalWith (mkTruthSucc m)
      (.q (andMK iterD (.q (andMK iterGraph (andMK iterInit (andMK iterFinal iterStep))))))
      h A E0 Fin.elim0
    rw [mkeval_q_iff (mkTruthSucc m) A E0 Fin.elim0]
    refine ⟨vnNat.{u} (n + 1), ?_⟩
    let E1 : Fin 2 → ZFSet.{u} := pushEnv (vnNat.{u} (n + 1)) E0
    have hBody1 : MKFormula.WellScoped 2 0
        (andMK iterD (.q (andMK iterGraph (andMK iterInit (andMK iterFinal iterStep))))) = true := by
      simpa only [MKFormula.WellScoped] using h
    change MKEvalWith (mkTruthSucc m)
      (andMK iterD (.q (andMK iterGraph (andMK iterInit (andMK iterFinal iterStep)))))
      hBody1 A E1 Fin.elim0
    rw [mkeval_andMK_iff (mkTruthSucc m) A E1 Fin.elim0]
    constructor
    · apply (mkeval_toMK_iff (m + 1) (succAt (dbVar 0) (dbVar 1))
        (succAt_wellScoped (bound_of_lt (d := 2) (k := 0) (by omega))
          (bound_of_lt (d := 2) (k := 1) (by omega))) A E1 Fin.elim0).mpr
      rw [eval_succAt_any (wsv 2 0 (by omega)) (wsv 2 1 (by omega)) A E1]
      rw [show EvalVar (dbVar 0) (wsv 2 0 (by omega)) A E1 = vnNat.{u} (n + 1) from by
            tower_evalVar,
          show EvalVar (dbVar 1) (wsv 2 1 (by omega)) A E1 = vnNat.{u} n from by
            tower_evalVar]
      exact vnNat_succ n
    · rw [mkeval_q_iff (mkTruthSucc m) A E1 Fin.elim0]
      let F : ZFSet.{u} := natSeqGraph (fun j => a j) (n + 1)
      refine ⟨F, ?_⟩
      let E2 : Fin 3 → ZFSet.{u} := pushEnv F E1
      have hBody2 : MKFormula.WellScoped 3 0
          (andMK iterGraph (andMK iterInit (andMK iterFinal iterStep))) = true := by
        decide
      change MKEvalWith (mkTruthSucc m)
        (andMK iterGraph (andMK iterInit (andMK iterFinal iterStep)))
        hBody2 A E2 Fin.elim0
      rw [mkeval_andMK_iff (mkTruthSucc m) A E2 Fin.elim0]
      constructor
      · apply (mkeval_toMK_iff (m + 1) (funcGraphAt (dbVar 0) (dbVar 1))
          (funcGraphAt_wellScoped (bound_of_lt (d := 3) (k := 0) (by omega))
            (bound_of_lt (d := 3) (k := 1) (by omega))) A E2 Fin.elim0).mpr
        rw [eval_funcGraphAt_any (wsv 3 0 (by omega)) (wsv 3 1 (by omega)) A E2]
        rw [show EvalVar (dbVar 0) (wsv 3 0 (by omega)) A E2 = F from by tower_evalVar,
            show EvalVar (dbVar 1) (wsv 3 1 (by omega)) A E2 = vnNat.{u} (n + 1) from by
              tower_evalVar]
        exact isFuncGraph_natSeqGraph (fun j => a j) (n + 1)
      · have hTail2 : MKFormula.WellScoped 3 0
            (andMK iterInit (andMK iterFinal iterStep)) = true := by
          decide
        change MKEvalWith (mkTruthSucc m)
          (andMK iterInit (andMK iterFinal iterStep)) hTail2 A E2 Fin.elim0
        rw [mkeval_andMK_iff (mkTruthSucc m) A E2 Fin.elim0]
        constructor
        · have hInitws : MKFormula.WellScoped 3 0 iterInit = true := by
            decide
          change MKEvalWith (mkTruthSucc m) iterInit hInitws A E2 Fin.elim0
          unfold iterInit at hInitws ⊢
          rw [mkeval_q_iff (mkTruthSucc m) A E2 Fin.elim0]
          refine ⟨(∅ : ZFSet.{u}), ?_⟩
          let E3 : Fin 4 → ZFSet.{u} := pushEnv (∅ : ZFSet.{u}) E2
          have hz0ws : WellScoped 4
              (andF (zeroAt (dbVar 0)) (graphMapsAt (dbVar 1) (dbVar 0) (dbVar 3))) = true :=
            andF_wellScoped
              (zeroAt_wellScoped (bound_of_lt (d := 4) (k := 0) (by omega)))
              (graphMapsAt_wellScoped (bound_of_lt (d := 4) (k := 1) (by omega))
                (bound_of_lt (d := 4) (k := 0) (by omega))
                (bound_of_lt (d := 4) (k := 3) (by omega)))
          change MKEvalWith (mkTruthSucc m)
            (Formula.toMK (andF (zeroAt (dbVar 0))
              (graphMapsAt (dbVar 1) (dbVar 0) (dbVar 3)))) hz0ws A E3 Fin.elim0
          apply (mkeval_toMK_iff (m + 1)
            (andF (zeroAt (dbVar 0)) (graphMapsAt (dbVar 1) (dbVar 0) (dbVar 3)))
            hz0ws A E3 Fin.elim0).mpr
          rw [eval_andF_any _ A E3]
          have hpair0 : ZFSet.pair (vnNat.{u} 0) (vnNat.{u} (a 0)) ∈ F :=
            (graphMaps_natSeqGraph_iff (g := fun j => a j) (m := n + 1)).mpr
              ⟨0, by omega, rfl, rfl⟩
          have hpair0' : ZFSet.pair (∅ : ZFSet.{u}) (vnNat.{u} n) ∈ F := by
            simpa [a, vnNat_zero] using hpair0
          constructor
          · apply (eval_zeroAt_any (wsv 4 0 (by omega)) A E3).mpr
            rw [show EvalVar (dbVar 0) (wsv 4 0 (by omega)) A E3 = (∅ : ZFSet.{u}) from by
              tower_evalVar]
          · apply (eval_graphMapsAt_any (wsv 4 1 (by omega)) (wsv 4 0 (by omega))
              (wsv 4 3 (by omega)) A E3).mpr
            rw [show EvalVar (dbVar 1) (wsv 4 1 (by omega)) A E3 = F from by tower_evalVar,
                show EvalVar (dbVar 0) (wsv 4 0 (by omega)) A E3 = (∅ : ZFSet.{u}) from by
                  tower_evalVar,
                show EvalVar (dbVar 3) (wsv 4 3 (by omega)) A E3 = vnNat.{u} n from by
                  tower_evalVar]
            exact hpair0'
        · have hTail3 : MKFormula.WellScoped 3 0 (andMK iterFinal iterStep) = true := by
            decide
          change MKEvalWith (mkTruthSucc m) (andMK iterFinal iterStep) hTail3 A E2
            Fin.elim0
          rw [mkeval_andMK_iff (mkTruthSucc m) A E2 Fin.elim0]
          constructor
          · -- iterFinal
            have hFinalws : MKFormula.WellScoped 3 0 iterFinal = true := by
              decide
            change MKEvalWith (mkTruthSucc m) iterFinal hFinalws A E2 Fin.elim0
            unfold iterFinal at hFinalws ⊢
            have hw : WellScoped 3 (graphMapsAt (dbVar 0) (dbVar 2) .x) = true :=
              graphMapsAt_wellScoped (bound_of_lt (d := 3) (k := 0) (by omega))
                (bound_of_lt (d := 3) (k := 2) (by omega)) rfl
            apply (mkeval_toMK_iff (m + 1) (graphMapsAt (dbVar 0) (dbVar 2) .x)
              hw A E2 Fin.elim0).mpr
            rw [eval_graphMapsAt_any (wsv 3 0 (by omega)) (wsv 3 2 (by omega)) rfl A E2]
            rw [show EvalVar (dbVar 0) (wsv 3 0 (by omega)) A E2 = F from by tower_evalVar,
                show EvalVar (dbVar 2) (wsv 3 2 (by omega)) A E2 = vnNat.{u} n from by
                  tower_evalVar,
                show EvalVar .x rfl A E2 = A from rfl]
            have hlast : ZFSet.pair (vnNat.{u} n) (vnNat.{u} (a n)) ∈ F :=
              (graphMaps_natSeqGraph_iff (g := fun j => a j) (m := n + 1)).mpr
                ⟨n, by omega, rfl, rfl⟩
            rw [hA]
            exact hlast
          · -- iterStep
            have hStepws : MKFormula.WellScoped 3 0 iterStep = true := by
              decide
            change MKEvalWith (mkTruthSucc m) iterStep hStepws A E2 Fin.elim0
            unfold iterStep at hStepws ⊢
            rw [mkeval_allMK_iff (mkTruthSucc m) A E2 Fin.elim0]
            intro i
            let E4 : Fin 4 → ZFSet.{u} := pushEnv i E2
            rw [mkeval_impMK_iff (mkTruthSucc m) A E4 Fin.elim0]
            intro hiE
            have hiEval : Eval (fun x y : ZFSet.{u} => x ∈ y)
                (.m (dbVar 0) (dbVar 3))
                (by decide : WellScoped 4 (.m (dbVar 0) (dbVar 3)) = true) A E4 :=
              (mkeval_toMK_iff (m + 1) (.m (dbVar 0) (dbVar 3))
                (by decide : WellScoped 4 (.m (dbVar 0) (dbVar 3)) = true) A E4 Fin.elim0).mp hiE
            have hiMem : i ∈ vnNat.{u} n := by
              rw [eval_m_iff (fun x y : ZFSet.{u} => x ∈ y) (wsv 4 0 (by omega))
                (wsv 4 3 (by omega)) A E4] at hiEval
              rw [show EvalVar (dbVar 0) (wsv 4 0 (by omega)) A E4 = i from by tower_evalVar,
                  show EvalVar (dbVar 3) (wsv 4 3 (by omega)) A E4 = vnNat.{u} n from by
                    tower_evalVar] at hiEval
              exact hiEval
            rw [mkeval_allMK_iff (mkTruthSucc m) A E4 Fin.elim0]
            intro i1
            let E5 : Fin 5 → ZFSet.{u} := pushEnv i1 E4
            rw [mkeval_impMK_iff (mkTruthSucc m) A E5 Fin.elim0]
            intro hi1E
            have hi1Eval : Eval (fun x y : ZFSet.{u} => x ∈ y)
                (succAt (dbVar 0) (dbVar 1))
                (succAt_wellScoped (bound_of_lt (d := 5) (k := 0) (by omega))
                  (bound_of_lt (d := 5) (k := 1) (by omega))) A E5 :=
              (mkeval_toMK_iff (m + 1) (succAt (dbVar 0) (dbVar 1)) _ A E5
                Fin.elim0).mp hi1E
            have hi1Val : i1 = i ∪ {i} := by
              have h := (eval_succAt_any (wsv 5 0 (by omega)) (wsv 5 1 (by omega))
                A E5).mp hi1Eval
              rw [show EvalVar (dbVar 0) (wsv 5 0 (by omega)) A E5 = i1 from by tower_evalVar,
                  show EvalVar (dbVar 1) (wsv 5 1 (by omega)) A E5 = i from by tower_evalVar] at h
              exact h
            rw [mkeval_allMK_iff (mkTruthSucc m) A E5 Fin.elim0]
            intro u
            let E6 : Fin 6 → ZFSet.{u} := pushEnv u E5
            rw [mkeval_impMK_iff (mkTruthSucc m) A E6 Fin.elim0]
            intro huE
            have huEval : Eval (fun x y : ZFSet.{u} => x ∈ y)
                (graphMapsAt (dbVar 3) (dbVar 2) (dbVar 0))
                (by decide : WellScoped 6
                  (graphMapsAt (dbVar 3) (dbVar 2) (dbVar 0)) = true) A E6 :=
              (mkeval_toMK_iff (m + 1) (graphMapsAt (dbVar 3) (dbVar 2) (dbVar 0))
                (by decide : WellScoped 6
                  (graphMapsAt (dbVar 3) (dbVar 2) (dbVar 0)) = true) A E6 Fin.elim0).mp huE
            have huVal : ZFSet.pair i u ∈ F := by
              have h := (eval_graphMapsAt_any (wsv 6 3 (by omega)) (wsv 6 2 (by omega))
                (wsv 6 0 (by omega)) A E6).mp huEval
              rw [show EvalVar (dbVar 3) (wsv 6 3 (by omega)) A E6 = F from by tower_evalVar,
                  show EvalVar (dbVar 2) (wsv 6 2 (by omega)) A E6 = i from by tower_evalVar,
                  show EvalVar (dbVar 0) (wsv 6 0 (by omega)) A E6 = u from by tower_evalVar] at h
              exact h
            rw [mkeval_allMK_iff (mkTruthSucc m) A E6 Fin.elim0]
            intro v
            let E7 : Fin 7 → ZFSet.{u} := pushEnv v E6
            rw [mkeval_impMK_iff (mkTruthSucc m) A E7 Fin.elim0]
            intro hvE
            have hvEval : Eval (fun x y : ZFSet.{u} => x ∈ y)
                (graphMapsAt (dbVar 4) (dbVar 2) (dbVar 0))
                (by decide : WellScoped 7
                  (graphMapsAt (dbVar 4) (dbVar 2) (dbVar 0)) = true) A E7 :=
              (mkeval_toMK_iff (m + 1) (graphMapsAt (dbVar 4) (dbVar 2) (dbVar 0))
                (by decide : WellScoped 7
                  (graphMapsAt (dbVar 4) (dbVar 2) (dbVar 0)) = true) A E7 Fin.elim0).mp hvE
            have hvVal : ZFSet.pair i1 v ∈ F := by
              have h := (eval_graphMapsAt_any (wsv 7 4 (by omega)) (wsv 7 2 (by omega))
                (wsv 7 0 (by omega)) A E7).mp hvEval
              rw [show EvalVar (dbVar 4) (wsv 7 4 (by omega)) A E7 = F from by tower_evalVar,
                  show EvalVar (dbVar 2) (wsv 7 2 (by omega)) A E7 = i1 from by tower_evalVar,
                  show EvalVar (dbVar 0) (wsv 7 0 (by omega)) A E7 = v from by tower_evalVar] at h
              exact h
            -- Decode the witness numbers from the two edge guards.
            rcases (mem_vnNat_iff.mp hiMem) with ⟨k, hk, rfl⟩
            have hi1Eq : i1 = vnNat.{u} (k + 1) := by
              rw [vnNat_succ]
              exact hi1Val
            rcases (graphMaps_natSeqGraph_iff (g := fun j => a j) (m := n + 1)).mp
              huVal with ⟨t, ht, htk, huEq⟩
            have ht' : t = k := (vnNat_injective htk).symm
            subst t
            have hvVal' : ZFSet.pair (vnNat.{u} (k + 1)) v ∈ F := by
              rwa [hi1Eq] at hvVal
            rcases (graphMaps_natSeqGraph_iff (g := fun j => a j) (m := n + 1)).mp
              hvVal' with ⟨t, ht, htk, hvEq⟩
            have ht'' : t = k + 1 := (vnNat_injective htk).symm
            subst t
            have hnv7 : EvalVar (dbVar 1) (wsv 7 1 (by omega)) A E7 = vnNat.{u} (a k) := by
              rw [show EvalVar (dbVar 1) (wsv 7 1 (by omega)) A E7 = u from by tower_evalVar]
              exact huEq
            have hy7 : EvalVar (dbVar 0) (wsv 7 0 (by omega)) A E7 = vnNat.{u} (MKHier.{u} m (a k)) := by
              rw [show EvalVar (dbVar 0) (wsv 7 0 (by omega)) A E7 = v from by tower_evalVar,
                  hvEq]
              simp only [a, Function.iterate_succ_apply']
            exact (eval_mkStepTemplateAt_iff (y := dbVar 0) (n := dbVar 1)
              (wsv 7 0 (by omega)) (wsv 7 1 (by omega)) m (a k) A E7 Fin.elim0 hnv7).mpr hy7

/-! ## Binding the budget and absorbing the length -/

/-- Bind the character budget `n` to the iteration template. -/
abbrev mkIterFormula (n : ℕ) : MKFormula :=
  mkBindStep (binaryFormula n) mkIterTemplate

theorem mkIterFormula_wellScoped (n : ℕ) :
    MKFormula.WellScoped 0 0 (mkIterFormula n) = true :=
  mkBindStep_wellScoped (binaryFormula_wellScoped n) mkIterTemplate_wellScoped

theorem mkIterFormula_names (m n : ℕ) :
    MKName.{u} (m + 1) (mkIterFormula n) ((MKHier.{u} m)^[n] n) := by
  have hws := mkIterFormula_wellScoped n
  have hvalid : mkValidAtLevel (m + 1) (mkIterFormula n) = true := by
    rw [mkValidAtLevel_succ_iff]
    exact hws
  refine ⟨hvalid, ?_⟩
  intro z
  have hp := mkeval_proof_irrel (m + 1) (mkIterFormula n)
    (mkValidAtLevel_wellScoped hvalid) hws z Fin.elim0 Fin.elim0
  rw [hp]
  unfold mkIterFormula
  rw [mkeval_mkBindStep_succ_iff m (binaryFormula_wellScoped n)
    mkIterTemplate_wellScoped z Fin.elim0]
  constructor
  · rintro ⟨old, hold, htemp⟩
    have holdn : old = vnNat.{u} n := (binaryFormula_names n old).mp hold
    subst old
    exact (eval_mkIterTemplate_iff.{u} m n z mkIterTemplate_wellScoped).mp htemp
  · intro hz
    exact ⟨vnNat.{u} n, (binaryFormula_names n (vnNat.{u} n)).mpr rfl,
      (eval_mkIterTemplate_iff.{u} m n z mkIterTemplate_wellScoped).mpr hz⟩

private theorem mkIter_bindStep_len (φ : Formula) (R : MKFormula) :
    (mkBindStep φ R).len = (substX (.b .z) φ).len + R.len + 2 := by
  unfold mkBindStep
  simp only [MKFormula.len, MKFormula.encode, List.length_cons,
    List.length_append]
  have hto : (Formula.toMK (substX (.b .z) φ)).encode.length =
      (substX (.b .z) φ).len := by
    rw [← MKFormula.len, toMK_len]
  rw [hto]
  omega

private theorem mkIter_substX_len (φ : Formula) :
    (substX (.b .z) φ).len = bindPotential φ := by
  unfold substX bindPotential xCost
  rw [substXAt_bz_length]

private theorem mkIterFormula_len_le (n : ℕ) :
    (mkIterFormula n).len ≤ mkIterTemplate.len + 68 + 2069 * Nat.log2 n := by
  unfold mkIterFormula
  rw [mkIter_bindStep_len, mkIter_substX_len]
  have h := binaryFormula_potential_le n
  omega

private theorem mkIter_log2_half {n : ℕ} (hn : 2 ≤ n) :
    Nat.log2 n = Nat.log2 (n / 2) + 1 := by
  rw [Nat.log2_def n]
  simp only [hn, ↓reduceIte]

private theorem mkIter_log2_mul_4096_le_self {n : ℕ} (hn : 65536 ≤ n) :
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
        have hlog := mkIter_log2_half hn2
        have hmge : 65536 ≤ n / 2 := by
          rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
          omega
        have hmlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
        have ih' := ih (n / 2) hmlt hmge
        have h2m : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
        rw [hlog]
        omega

theorem exists_mkIterFormula_len_self :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (mkIterFormula n).len ≤ n := by
  let K := mkIterTemplate.len + 68
  refine ⟨max 65536 (2 ^ (K + 1)), ?_⟩
  intro n hn
  have hnMain : 65536 ≤ n := le_trans (le_max_left _ _) hn
  have hnPow : 2 ^ (K + 1) ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : n ≠ 0 := by omega
  have hlogK : K + 1 ≤ Nat.log2 n := by
    rw [Nat.le_log2 hn0]
    exact hnPow
  have h4096 := mkIter_log2_mul_4096_le_self hnMain
  have hcoeff : 2069 * Nat.log2 n + K ≤ 4096 * Nat.log2 n := by
    have hK : K ≤ Nat.log2 n := by omega
    omega
  have hlen := mkIterFormula_len_le n
  dsimp only [K] at hcoeff hlen
  omega

/-! ## Domination theorems -/

theorem seventhDayFn_dominates_mkHier_iter (m : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, C ≤ n → ∀ k : ℕ, k ≤ n →
      (MKHier.{u} m)^[k] n < SeventhDayFn.{u} n := by
  rcases exists_mkIterFormula_len_self with ⟨N, hN⟩
  refine ⟨max N (max (10 ^ 10) (m + 1)), ?_⟩
  intro n hn k hk
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn10 : 10 ^ 10 ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnm : m + 1 ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hlen : (mkIterFormula n).len ≤ n := hN n hnN
  have hlt : (MKHier.{u} m)^[n] n < MKHier.{u} (m + 1) n :=
    lt_mkHier_of_name hlen (mkIterFormula_names m n)
  have hle_iter : (MKHier.{u} m)^[k] n ≤ (MKHier.{u} m)^[n] n :=
    mkHier_iter_mono_of_ge hn10 hk
  have hle_level : MKHier.{u} (m + 1) n ≤ MKHier.{u} n n := by
    rcases mkHier_mono_level.{u} with ⟨Cm, hCm, hmono⟩
    exact hmono (m + 1) n n (le_trans hCm hn10) hnm
  exact lt_of_le_of_lt hle_iter (lt_of_lt_of_le hlt hle_level)

theorem seventhDayFn_dominates_rayoMK :
    ∃ C : ℕ, ∀ n : ℕ, C ≤ n → RayoMK.{u} n < SeventhDayFn.{u} n := by
  refine ⟨10 ^ 10, ?_⟩
  intro n hn
  rcases mkHier_step_strict_lt.{u} with ⟨Cs, hCs, hstep⟩
  rcases mkHier_mono_level.{u} with ⟨Cm, hCm, hmono⟩
  have h1 : MKHier.{u} 0 n < MKHier.{u} 1 n := hstep 0 n (le_trans hCs hn)
  have h2 : MKHier.{u} 1 n ≤ MKHier.{u} n n :=
    hmono 1 n n (le_trans hCm hn) (by omega)
  rw [← mkHier_zero_eq_rayoMK n]
  exact lt_of_lt_of_le h1 h2

theorem seventhDayFn_dominates_rayoV :
    ∃ C : ℕ, ∀ n : ℕ, C ≤ n → RayoV.{u} n < SeventhDayFn.{u} n := by
  rcases seventhDayFn_dominates_rayoMK.{u} with ⟨C, hdom⟩
  refine ⟨C, fun n hn => lt_of_le_of_lt (rayoV_le_rayoMK n) (hdom n hn)⟩

theorem seventhDayFn_dominates_mirrorHier (m : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, C ≤ n → MirrorHier.{u} m n < SeventhDayFn.{u} n := by
  rcases rayoMK_dominates_mirrorHier.{u} m with ⟨C1, h1⟩
  rcases seventhDayFn_dominates_rayoMK.{u} with ⟨C2, h2⟩
  refine ⟨max C1 C2, fun n hn => ?_⟩
  exact lt_trans (h1 n (le_trans (le_max_left _ _) hn))
    (h2 n (le_trans (le_max_right _ _) hn))

theorem seventhDayFn_not_computable : ¬ Computable (SeventhDayFn.{u}) := by
  intro hcomp
  rcases rayoV_eventually_dominates_computable.{u} hcomp with ⟨C0, h0⟩
  rcases seventhDayFn_dominates_rayoV.{u} with ⟨C1, h1⟩
  exact lt_asymm (h0 (max C0 C1) (le_max_left _ _)) (h1 (max C0 C1) (le_max_right _ _))

theorem seventhDayNumber_pos : 0 < seventhDayNumber := by
  have hx : 10 ^ 10 ≤ 10 ^ 100 :=
    Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 10 ≤ 100)
  have h := seventhDayFn_iter_ge.{0} hx 7
  unfold seventhDayNumber
  omega

end SeventhDay
