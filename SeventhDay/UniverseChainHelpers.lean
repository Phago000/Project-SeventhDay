/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.UniverseSatExistence

/-!
# Helpers for the universe-chain diagonal

We substitute the distinguished ambient variable `x` by a bound variable, so
that the satisfaction-class formula can be evaluated while the ambient value
is reserved for the named natural number.
-/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
set_option linter.style.longLine false
set_option linter.longDeclaration false

/-- Replace the distinguished variable `x` by `v`. -/
def substXVar (v w : Var) : Var :=
  if w = .x then v else w

@[simp] theorem substXVar_x (v : Var) : substXVar v .x = v := by
  simp [substXVar]

@[simp] theorem substXVar_b (v : Var) (i : Index) :
    substXVar v (.b i) = .b i := by
  simp [substXVar]

/-- Replace `x` in an MK formula, lifting the replacement under binders. -/
def substXMK (v : Var) : MKFormula → MKFormula
  | .e u w => .e (substXVar v u) (substXVar v w)
  | .m u w => .m (substXVar v u) (substXVar v w)
  | .mc u c => .mc (substXVar v u) c
  | .n φ => .n (substXMK v φ)
  | .c φ ψ => .c (substXMK v φ) (substXMK v ψ)
  | .q φ => .q (substXMK (liftVar v) φ)
  | .qc φ => .qc (substXMK v φ)
  | .tr u w => .tr (substXVar v u) (substXVar v w)

theorem substXVar_wellScoped {k n : ℕ} {v w : Var}
    (hkn : k ≤ n) (hv : WellScopedVar n v = true)
    (hw : WellScopedVar k w = true) :
    WellScopedVar n (substXVar v w) = true := by
  cases w with
  | x =>
      rw [substXVar_x]
      exact hv
  | b i =>
      rw [substXVar_b]
      exact wellScopedVar_mono hw hkn

theorem substXMK_wellScoped {k n dc : ℕ} {v : Var} {φ : MKFormula}
    (hφ : MKFormula.WellScoped k dc φ = true) (hkn : k ≤ n)
    (hv : WellScopedVar n v = true) :
    MKFormula.WellScoped n dc (substXMK v φ) = true := by
  induction φ generalizing k n dc v with
  | e u w =>
      simp only [MKFormula.WellScoped, Bool.and_eq_true] at hφ
      simp only [substXMK, MKFormula.WellScoped, Bool.and_eq_true]
      exact ⟨substXVar_wellScoped hkn hv hφ.1,
        substXVar_wellScoped hkn hv hφ.2⟩
  | m u w =>
      simp only [MKFormula.WellScoped, Bool.and_eq_true] at hφ
      simp only [substXMK, MKFormula.WellScoped, Bool.and_eq_true]
      exact ⟨substXVar_wellScoped hkn hv hφ.1,
        substXVar_wellScoped hkn hv hφ.2⟩
  | mc u idx =>
      simp only [MKFormula.WellScoped, Bool.and_eq_true] at hφ
      simp only [substXMK, MKFormula.WellScoped, Bool.and_eq_true]
      exact ⟨substXVar_wellScoped hkn hv hφ.1, hφ.2⟩
  | n ψ ih =>
      simp only [MKFormula.WellScoped] at hφ ⊢
      exact ih hφ hkn hv
  | c ψ χ ihψ ihχ =>
      simp only [MKFormula.WellScoped, Bool.and_eq_true] at hφ
      simp only [substXMK, MKFormula.WellScoped, Bool.and_eq_true]
      exact ⟨ihψ hφ.1 hkn hv, ihχ hφ.2 hkn hv⟩
  | q ψ ih =>
      simp only [MKFormula.WellScoped] at hφ ⊢
      exact ih (k := k + 1) (n := n + 1) (dc := dc) hφ (by omega)
        (liftVar_wellScoped hv)
  | qc ψ ih =>
      simp only [MKFormula.WellScoped] at hφ ⊢
      exact ih (k := k) (n := n) (dc := dc + 1) hφ hkn hv
  | tr u w =>
      simp only [MKFormula.WellScoped, Bool.and_eq_true] at hφ
      simp only [substXMK, MKFormula.WellScoped, Bool.and_eq_true]
      exact ⟨substXVar_wellScoped hkn hv hφ.1,
        substXVar_wellScoped hkn hv hφ.2⟩

theorem substXMK_noTr (v : Var) (φ : MKFormula) :
    (substXMK v φ).noTr = φ.noTr := by
  induction φ generalizing v with
  | e u w => rfl
  | m u w => rfl
  | mc u idx => rfl
  | n ψ ih => simpa only [substXMK, MKFormula.noTr] using ih v
  | c ψ χ ihψ ihχ => simp only [substXMK, MKFormula.noTr, ihψ v, ihχ v]
  | q ψ ih => simpa only [substXMK, MKFormula.noTr] using ih (liftVar v)
  | qc ψ ih => simpa only [substXMK, MKFormula.noTr] using ih v
  | tr u w => rfl

private theorem evalVar_substXVar {n k : ℕ} {v w : Var}
    (hkn : k ≤ n) (hv : WellScopedVar n v = true)
    (hw : WellScopedVar k w = true) (a : ZFSet.{u})
    (senv : Fin n → ZFSet.{u}) (σ : Fin k → ZFSet.{u})
    (hag : ∀ (i : Fin k),
      σ i = senv ⟨i.val, by omega⟩) :
    EvalVar (substXVar v w) (substXVar_wellScoped hkn hv hw) a senv =
      EvalVar w hw (EvalVar v hv a senv) σ := by
  cases w with
  | x =>
      cases v <;> simp [substXVar, EvalVar]
  | b i =>
      have hi : i.toNat < k := by simpa only [WellScopedVar, decide_eq_true_eq] using hw
      have h := hag ⟨i.toNat, hi⟩
      have hE : EvalVar (substXVar v (.b i))
          (substXVar_wellScoped hkn hv hw) a senv =
          senv ⟨i.toNat, by omega⟩ := rfl
      rw [hE]
      exact h.symm

theorem mkevalWith_substXMK_iff
    (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {k n dc : ℕ} {v : Var} {φ : MKFormula}
    (hv : WellScopedVar n v = true) (hkn : k ≤ n)
    (hφ : MKFormula.WellScoped k dc φ = true)
    (a : ZFSet.{u}) (senv : Fin n → ZFSet.{u})
    (σ : Fin k → ZFSet.{u}) (cenv : Fin dc → (ZFSet.{u} → Prop))
    (hag : ∀ i : Fin k, σ i = senv ⟨i.val, by omega⟩) :
    MKEvalWith trPred (substXMK v φ) (substXMK_wellScoped hφ hkn hv) a senv cenv ↔
      MKEvalWith trPred φ hφ (EvalVar v hv a senv) σ cenv := by
  induction φ generalizing k n dc v a senv σ cenv with
  | e u w =>
      simp only [MKFormula.WellScoped, Bool.and_eq_true] at hφ
      simp only [substXMK, MKEvalWith]
      rw [evalVar_substXVar hkn hv hφ.1 a senv σ hag,
        evalVar_substXVar hkn hv hφ.2 a senv σ hag]
  | m u w =>
      simp only [MKFormula.WellScoped, Bool.and_eq_true] at hφ
      simp only [substXMK, MKEvalWith]
      rw [evalVar_substXVar hkn hv hφ.1 a senv σ hag,
        evalVar_substXVar hkn hv hφ.2 a senv σ hag]
  | mc u idx =>
      simp only [MKFormula.WellScoped, Bool.and_eq_true] at hφ
      simp only [substXMK, MKEvalWith]
      rw [evalVar_substXVar hkn hv hφ.1 a senv σ hag]
  | n ψ ih =>
      simp only [MKFormula.WellScoped] at hφ
      simp only [substXMK, MKEvalWith]
      exact not_congr (ih hv hkn hφ a senv σ cenv hag)
  | c ψ χ ihψ ihχ =>
      simp only [MKFormula.WellScoped, Bool.and_eq_true] at hφ
      simp only [substXMK, MKEvalWith]
      exact and_congr (ihψ hv hkn hφ.1 a senv σ cenv hag)
        (ihχ hv hkn hφ.2 a senv σ cenv hag)
  | q ψ ih =>
      simp only [MKFormula.WellScoped] at hφ
      simp only [substXMK, MKEvalWith]
      apply exists_congr
      intro y
      have hv' : WellScopedVar (n + 1) (liftVar v) = true := liftVar_wellScoped hv
      have hag' : ∀ i : Fin (k + 1),
          pushEnv y σ i = pushEnv y senv ⟨i.val, by omega⟩ := by
        intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
            simp only [pushEnv_succ]
            exact hag j
      have h := ih hv' (by omega) hφ a (pushEnv y senv) (pushEnv y σ) cenv hag'
      rw [evalVar_liftVar hv a y senv] at h
      exact h
  | qc ψ ih =>
      simp only [MKFormula.WellScoped] at hφ
      simp only [substXMK, MKEvalWith]
      apply exists_congr
      intro X
      exact ih hv hkn hφ a senv σ (pushClassEnv X cenv) hag
  | tr u w =>
      simp only [MKFormula.WellScoped, Bool.and_eq_true] at hφ
      simp only [substXMK, MKEvalWith]
      rw [evalVar_substXVar hkn hv hφ.1 a senv σ hag,
        evalVar_substXVar hkn hv hφ.2 a senv σ hag]

/-- A first-order formula identifying the canonical code of a variable. -/
def varConstX (target : Var) : Formula :=
  .q (andF (tagPairAt (liftVar target) 0 (.b .z)) (zeroAt (.b .z)))

def varConstB (i : Index) (target : Var) : Formula :=
  .q (andF (tagPairAt (liftVar target) 1 (.b .z))
    (natEqAt (.b .z) i.toNat))

def varConstAt (v : Var) (target : Var) : Formula :=
  match v with
  | .x => varConstX target
  | .b i => varConstB i target

theorem varConstAt_wellScoped {d : ℕ} {v : Var} {target : Var}
    (ht : WellScopedVar d target = true) :
    WellScoped d (varConstAt v target) = true := by
  cases v with
  | x =>
      simp only [varConstAt, varConstX]
      apply q_ws_arith
      apply andF_wellScoped
      · exact tagPairAt_wellScoped 0 (liftVar_wellScoped ht) (bound_zero_pair d)
      · exact zeroAt_wellScoped (bound_zero_pair d)
  | b i =>
      simp only [varConstAt, varConstB]
      apply q_ws_arith
      apply andF_wellScoped
      · exact tagPairAt_wellScoped 1 (liftVar_wellScoped ht) (bound_zero_pair d)
      · exact natEqAt_wellScoped (bound_zero_pair d) i.toNat

theorem eval_varConstX_iff {d : ℕ} {target : Var}
    (ht : WellScopedVar d target = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (varConstX target)
        (by
          simp only [varConstX]
          apply q_ws_arith
          apply andF_wellScoped
          · exact tagPairAt_wellScoped 0 (liftVar_wellScoped ht) (bound_zero_pair d)
          · exact zeroAt_wellScoped (bound_zero_pair d)) A env ↔
      EvalVar target ht A env = varZF.{u} .x := by
  unfold varConstX
  dsimp only [ClassEval, Eval, andF]
  constructor
  · rintro ⟨z, htag, hzero⟩
    have hz0 : z = (∅ : ZFSet.{u}) :=
      (eval_zeroAt_any (bound_zero_pair d) A (pushEnv z env)).mp hzero
    have htag' := (eval_tagPairAt_any 0 (liftVar_wellScoped ht)
      (bound_zero_pair d) A (pushEnv z env)).mp htag
    rw [evalVar_liftVar ht A z env, evalVar_zero_any_arith] at htag'
    rw [htag', hz0]
    simp only [varZF, vnNat_zero]
  · intro h
    refine ⟨∅, ?_, ?_⟩
    · apply (eval_tagPairAt_any 0 (liftVar_wellScoped ht)
        (bound_zero_pair d) A (pushEnv ∅ env)).mpr
      rw [evalVar_liftVar ht A ∅ env, evalVar_zero_any_arith, h]
      simp only [varZF, vnNat_zero]
    · apply (eval_zeroAt_any (bound_zero_pair d) A
        (pushEnv ∅ env)).mpr
      rw [evalVar_zero_any_arith]

theorem eval_varConstB_iff {d : ℕ} {i : Index} {target : Var}
    (ht : WellScopedVar d target = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (varConstB i target)
        (by
          simp only [varConstB]
          apply q_ws_arith
          apply andF_wellScoped
          · exact tagPairAt_wellScoped 1 (liftVar_wellScoped ht) (bound_zero_pair d)
          · exact natEqAt_wellScoped (bound_zero_pair d) i.toNat) A env ↔
      EvalVar target ht A env = varZF.{u} (.b i) := by
  unfold varConstB
  dsimp only [ClassEval, Eval, andF]
  constructor
  · rintro ⟨z, htag, hnat⟩
    have hzN : z = vnNat.{u} i.toNat :=
      (eval_natEqAt_iff (bound_zero_pair d) A (pushEnv z env) i.toNat).mp hnat
    have htag' := (eval_tagPairAt_any 1 (liftVar_wellScoped ht)
      (bound_zero_pair d) A (pushEnv z env)).mp htag
    rw [evalVar_liftVar ht A z env, evalVar_zero_any_arith] at htag'
    rw [htag', hzN]
    rfl
  · intro h
    refine ⟨vnNat.{u} i.toNat, ?_, ?_⟩
    · apply (eval_tagPairAt_any 1 (liftVar_wellScoped ht)
        (bound_zero_pair d) A (pushEnv (vnNat.{u} i.toNat) env)).mpr
      rw [evalVar_liftVar ht A (vnNat.{u} i.toNat) env,
        evalVar_zero_any_arith, h]
      rfl
    · apply (eval_natEqAt_iff (bound_zero_pair d) A
        (pushEnv (vnNat.{u} i.toNat) env) i.toNat).mpr
      rw [evalVar_zero_any_arith]

theorem eval_varConstAt_iff {d : ℕ} {v : Var} {target : Var}
    (ht : WellScopedVar d target = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (varConstAt v target)
        (varConstAt_wellScoped ht) A env ↔
      EvalVar target ht A env = varZF.{u} v := by
  cases v with
  | x =>
      simpa only [varConstAt] using eval_varConstX_iff ht A env
  | b i =>
      simpa only [varConstAt] using eval_varConstB_iff (i := i) ht A env

/-- A first-order formula asserting that `target` is exactly the canonical code
of the concrete MK formula `φ`. -/
def mkAstConstAt : MKFormula → Var → Formula
  | .e u v, target =>
      .q (.q (.q
        (andF (tagPairAt (liftVarPow 3 target) 0 (.b (.s (.s .z))))
          (andF (isPairAt (.b (.s (.s .z))) (.b (.s .z)) (.b .z))
            (andF (varConstAt u (.b (.s .z))) (varConstAt v (.b .z)))))))
  | .m u v, target =>
      .q (.q (.q
        (andF (tagPairAt (liftVarPow 3 target) 1 (.b (.s (.s .z))))
          (andF (isPairAt (.b (.s (.s .z))) (.b (.s .z)) (.b .z))
            (andF (varConstAt u (.b (.s .z))) (varConstAt v (.b .z)))))))
  | .mc u idx, target =>
      .q (.q (.q
        (andF (tagPairAt (liftVarPow 3 target) 2 (.b (.s (.s .z))))
          (andF (isPairAt (.b (.s (.s .z))) (.b (.s .z)) (.b .z))
            (andF (varConstAt u (.b (.s .z)))
              (natEqAt (.b .z) idx.toNat))))))
  | .n φ, target =>
      .q (andF (tagPairAt (liftVar target) 3 (.b .z))
        (mkAstConstAt φ (.b .z)))
  | .c φ ψ, target =>
      .q (.q (.q
        (andF (tagPairAt (liftVarPow 3 target) 4 (.b (.s (.s .z))))
          (andF (isPairAt (.b (.s (.s .z))) (.b (.s .z)) (.b .z))
            (andF (mkAstConstAt φ (.b (.s .z)))
              (mkAstConstAt ψ (.b .z)))))))
  | .q φ, target =>
      .q (andF (tagPairAt (liftVar target) 5 (.b .z))
        (mkAstConstAt φ (.b .z)))
  | .qc φ, target =>
      .q (andF (tagPairAt (liftVar target) 6 (.b .z))
        (mkAstConstAt φ (.b .z)))
  | .tr u v, target =>
      .q (.q (.q
        (andF (tagPairAt (liftVarPow 3 target) 7 (.b (.s (.s .z))))
          (andF (isPairAt (.b (.s (.s .z))) (.b (.s .z)) (.b .z))
            (andF (varConstAt u (.b (.s .z))) (varConstAt v (.b .z)))))))

theorem mkAstConstAt_wellScoped {d : ℕ} {φ : MKFormula} {target : Var}
    (ht : WellScopedVar d target = true) :
    WellScoped d (mkAstConstAt φ target) = true := by
  induction φ generalizing d target with
  | e u v =>
      simp only [mkAstConstAt]
      apply q_ws_arith
      apply q_ws_arith
      apply q_ws_arith
      apply andF_wellScoped
      · exact tagPairAt_wellScoped 0 (liftVarPow_wellScoped ht 3)
          (bound_of_lt (d := d + 3) (k := 2) (by omega))
      apply andF_wellScoped
      · exact isPairAt_wellScoped
          (bound_of_lt (d := d + 3) (k := 2) (by omega))
          (bound_of_lt (d := d + 3) (k := 1) (by omega))
          (bound_of_lt (d := d + 3) (k := 0) (by omega))
      apply andF_wellScoped
      · exact varConstAt_wellScoped (bound_of_lt (d := d + 3) (k := 1) (by omega))
      · exact varConstAt_wellScoped (bound_of_lt (d := d + 3) (k := 0) (by omega))
  | m u v =>
      simp only [mkAstConstAt]
      apply q_ws_arith
      apply q_ws_arith
      apply q_ws_arith
      apply andF_wellScoped
      · exact tagPairAt_wellScoped 1 (liftVarPow_wellScoped ht 3)
          (bound_of_lt (d := d + 3) (k := 2) (by omega))
      apply andF_wellScoped
      · exact isPairAt_wellScoped
          (bound_of_lt (d := d + 3) (k := 2) (by omega))
          (bound_of_lt (d := d + 3) (k := 1) (by omega))
          (bound_of_lt (d := d + 3) (k := 0) (by omega))
      apply andF_wellScoped
      · exact varConstAt_wellScoped (bound_of_lt (d := d + 3) (k := 1) (by omega))
      · exact varConstAt_wellScoped (bound_of_lt (d := d + 3) (k := 0) (by omega))
  | mc u idx =>
      simp only [mkAstConstAt]
      apply q_ws_arith
      apply q_ws_arith
      apply q_ws_arith
      apply andF_wellScoped
      · exact tagPairAt_wellScoped 2 (liftVarPow_wellScoped ht 3)
          (bound_of_lt (d := d + 3) (k := 2) (by omega))
      apply andF_wellScoped
      · exact isPairAt_wellScoped
          (bound_of_lt (d := d + 3) (k := 2) (by omega))
          (bound_of_lt (d := d + 3) (k := 1) (by omega))
          (bound_of_lt (d := d + 3) (k := 0) (by omega))
      apply andF_wellScoped
      · exact varConstAt_wellScoped (bound_of_lt (d := d + 3) (k := 1) (by omega))
      · exact natEqAt_wellScoped
          (bound_of_lt (d := d + 3) (k := 0) (by omega)) idx.toNat
  | n φ ih =>
      simp only [mkAstConstAt]
      apply q_ws_arith
      apply andF_wellScoped
      · exact tagPairAt_wellScoped 3 (liftVar_wellScoped ht) (bound_zero_pair d)
      · exact ih (bound_zero_pair d)
  | c φ ψ ihφ ihψ =>
      simp only [mkAstConstAt]
      apply q_ws_arith
      apply q_ws_arith
      apply q_ws_arith
      apply andF_wellScoped
      · exact tagPairAt_wellScoped 4 (liftVarPow_wellScoped ht 3)
          (bound_of_lt (d := d + 3) (k := 2) (by omega))
      apply andF_wellScoped
      · exact isPairAt_wellScoped
          (bound_of_lt (d := d + 3) (k := 2) (by omega))
          (bound_of_lt (d := d + 3) (k := 1) (by omega))
          (bound_of_lt (d := d + 3) (k := 0) (by omega))
      apply andF_wellScoped
      · exact ihφ (bound_of_lt (d := d + 3) (k := 1) (by omega))
      · exact ihψ (bound_of_lt (d := d + 3) (k := 0) (by omega))
  | q φ ih =>
      simp only [mkAstConstAt]
      apply q_ws_arith
      apply andF_wellScoped
      · exact tagPairAt_wellScoped 5 (liftVar_wellScoped ht) (bound_zero_pair d)
      · exact ih (bound_zero_pair d)
  | qc φ ih =>
      simp only [mkAstConstAt]
      apply q_ws_arith
      apply andF_wellScoped
      · exact tagPairAt_wellScoped 6 (liftVar_wellScoped ht) (bound_zero_pair d)
      · exact ih (bound_zero_pair d)
  | tr u v =>
      simp only [mkAstConstAt]
      apply q_ws_arith
      apply q_ws_arith
      apply q_ws_arith
      apply andF_wellScoped
      · exact tagPairAt_wellScoped 7 (liftVarPow_wellScoped ht 3)
          (bound_of_lt (d := d + 3) (k := 2) (by omega))
      apply andF_wellScoped
      · exact isPairAt_wellScoped
          (bound_of_lt (d := d + 3) (k := 2) (by omega))
          (bound_of_lt (d := d + 3) (k := 1) (by omega))
          (bound_of_lt (d := d + 3) (k := 0) (by omega))
      apply andF_wellScoped
      · exact varConstAt_wellScoped (bound_of_lt (d := d + 3) (k := 1) (by omega))
      · exact varConstAt_wellScoped (bound_of_lt (d := d + 3) (k := 0) (by omega))

def mkAstConstFormula (φ : MKFormula) : Formula :=
  mkAstConstAt φ .x

theorem mkAstConstFormula_wellScoped (φ : MKFormula) :
    WellScoped 0 (mkAstConstFormula φ) = true :=
  mkAstConstAt_wellScoped (target := .x) rfl

private theorem evalVar_db3_0 {d : ℕ} (a p cu cv : ZFSet.{u})
    (env : Fin d → ZFSet.{u})
    (hv : WellScopedVar (d + 3) (dbVar 0) = true) :
    EvalVar (dbVar 0) hv a (pushEnv cv (pushEnv cu (pushEnv p env))) = cv :=
  evalVar_zero_any_arith a cv (pushEnv cu (pushEnv p env)) hv

private theorem evalVar_db3_1 {d : ℕ} (a p cu cv : ZFSet.{u})
    (env : Fin d → ZFSet.{u})
    (hv : WellScopedVar (d + 3) (dbVar 1) = true) :
    EvalVar (dbVar 1) hv a (pushEnv cv (pushEnv cu (pushEnv p env))) = cu := by
  change EvalVar (.b (.s .z)) hv a (pushEnv cv (pushEnv cu (pushEnv p env))) = cu
  rw [evalVar_bound_under_push_arith (d := d + 2) (i := .z)
    a cv (pushEnv cu (pushEnv p env))
    (hv := bound_of_lt (d := d + 2) (k := 0) (by omega)) (hv' := hv)]
  exact evalVar_zero_any_arith a cu (pushEnv p env)
    (bound_of_lt (d := d + 1) (k := 0) (by omega))

private theorem evalVar_db3_2 {d : ℕ} (a p cu cv : ZFSet.{u})
    (env : Fin d → ZFSet.{u})
    (hv : WellScopedVar (d + 3) (dbVar 2) = true) :
    EvalVar (dbVar 2) hv a (pushEnv cv (pushEnv cu (pushEnv p env))) = p := by
  change EvalVar (.b (.s (.s .z))) hv a
    (pushEnv cv (pushEnv cu (pushEnv p env))) = p
  rw [evalVar_bound_under_push_arith (d := d + 2) (i := .s .z)
    a cv (pushEnv cu (pushEnv p env))
    (hv := bound_of_lt (d := d + 2) (k := 1) (by omega)) (hv' := hv)]
  exact evalVar_one_any_arith (d := d) a cu p env
    (bound_of_lt (d := d + 2) (k := 1) (by omega))

private theorem evalVar_db1_0 {d : ℕ} (a x : ZFSet.{u})
    (env : Fin d → ZFSet.{u})
    (hv : WellScopedVar (d + 1) (dbVar 0) = true) :
    EvalVar (dbVar 0) hv a (pushEnv x env) = x :=
  evalVar_zero_any_arith a x env hv

private theorem eval_mkAstConst_e {d : ℕ} {u v target : Var}
    (ht : WellScopedVar d target = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (mkAstConstAt (.e u v) target)
        (mkAstConstAt_wellScoped ht) A env ↔
      EvalVar target ht A env =
        ZFSet.pair (vnNat.{u} 0) (ZFSet.pair (varZF.{u} u) (varZF.{u} v)) := by
  unfold mkAstConstAt
  dsimp only [ClassEval, Eval, andF]
  constructor
  · rintro ⟨p, cu, cv, htag, hpair, hcu, hcv⟩
    have hb0 : WellScopedVar (d + 3) (dbVar 0) = true :=
      bound_of_lt (d := d + 3) (k := 0) (by omega)
    have hb1 : WellScopedVar (d + 3) (dbVar 1) = true :=
      bound_of_lt (d := d + 3) (k := 1) (by omega)
    have hb2 : WellScopedVar (d + 3) (dbVar 2) = true :=
      bound_of_lt (d := d + 3) (k := 2) (by omega)
    have htag' := (eval_tagPairAt_any 0 (liftVarPow_wellScoped ht 3) hb2
      A (pushEnv cv (pushEnv cu (pushEnv p env)))).mp htag
    rw [evalVar_liftVarPow3_any ht _ A p cu cv env, evalVar_db3_2] at htag'
    have hpair' := (eval_isPairAt_any hb2 hb1 hb0
      A (pushEnv cv (pushEnv cu (pushEnv p env)))).mp hpair
    rw [evalVar_db3_2, evalVar_db3_1, evalVar_db3_0] at hpair'
    have hcu' := (eval_varConstAt_iff (d := d + 3) (ht := hb1)
      A (pushEnv cv (pushEnv cu (pushEnv p env)))).mp hcu
    rw [evalVar_db3_1] at hcu'
    have hcv' := (eval_varConstAt_iff (d := d + 3) (ht := hb0)
      A (pushEnv cv (pushEnv cu (pushEnv p env)))).mp hcv
    rw [evalVar_db3_0] at hcv'
    rw [htag', hpair', hcu', hcv']
  · intro h
    have hb0 : WellScopedVar (d + 3) (dbVar 0) = true :=
      bound_of_lt (d := d + 3) (k := 0) (by omega)
    have hb1 : WellScopedVar (d + 3) (dbVar 1) = true :=
      bound_of_lt (d := d + 3) (k := 1) (by omega)
    have hb2 : WellScopedVar (d + 3) (dbVar 2) = true :=
      bound_of_lt (d := d + 3) (k := 2) (by omega)
    refine ⟨ZFSet.pair (varZF.{u} u) (varZF.{u} v), varZF.{u} u,
      varZF.{u} v, ?_, ?_, ?_, ?_⟩
    · apply (eval_tagPairAt_any 0 (liftVarPow_wellScoped ht 3) hb2
        A _).mpr
      rw [evalVar_liftVarPow3_any ht _ A _ _ _ env, evalVar_db3_2, h]
    · apply (eval_isPairAt_any hb2 hb1 hb0 A _).mpr
      rw [evalVar_db3_2, evalVar_db3_1, evalVar_db3_0]
    · apply (eval_varConstAt_iff (d := d + 3) (ht := hb1) A _).mpr
      rw [evalVar_db3_1]
    · apply (eval_varConstAt_iff (d := d + 3) (ht := hb0) A _).mpr
      rw [evalVar_db3_0]

private theorem eval_mkAstConst_m {d : ℕ} {u v target : Var}
    (ht : WellScopedVar d target = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (mkAstConstAt (.m u v) target)
        (mkAstConstAt_wellScoped ht) A env ↔
      EvalVar target ht A env =
        ZFSet.pair (vnNat.{u} 1) (ZFSet.pair (varZF.{u} u) (varZF.{u} v)) := by
  unfold mkAstConstAt
  dsimp only [ClassEval, Eval, andF]
  constructor
  · rintro ⟨p, cu, cv, htag, hpair, hcu, hcv⟩
    have hb0 : WellScopedVar (d + 3) (dbVar 0) = true :=
      bound_of_lt (d := d + 3) (k := 0) (by omega)
    have hb1 : WellScopedVar (d + 3) (dbVar 1) = true :=
      bound_of_lt (d := d + 3) (k := 1) (by omega)
    have hb2 : WellScopedVar (d + 3) (dbVar 2) = true :=
      bound_of_lt (d := d + 3) (k := 2) (by omega)
    have htag' := (eval_tagPairAt_any 1 (liftVarPow_wellScoped ht 3) hb2
      A (pushEnv cv (pushEnv cu (pushEnv p env)))).mp htag
    rw [evalVar_liftVarPow3_any ht _ A p cu cv env, evalVar_db3_2] at htag'
    have hpair' := (eval_isPairAt_any hb2 hb1 hb0
      A (pushEnv cv (pushEnv cu (pushEnv p env)))).mp hpair
    rw [evalVar_db3_2, evalVar_db3_1, evalVar_db3_0] at hpair'
    have hcu' := (eval_varConstAt_iff (d := d + 3) (ht := hb1)
      A (pushEnv cv (pushEnv cu (pushEnv p env)))).mp hcu
    rw [evalVar_db3_1] at hcu'
    have hcv' := (eval_varConstAt_iff (d := d + 3) (ht := hb0)
      A (pushEnv cv (pushEnv cu (pushEnv p env)))).mp hcv
    rw [evalVar_db3_0] at hcv'
    rw [htag', hpair', hcu', hcv']
  · intro h
    have hb0 : WellScopedVar (d + 3) (dbVar 0) = true :=
      bound_of_lt (d := d + 3) (k := 0) (by omega)
    have hb1 : WellScopedVar (d + 3) (dbVar 1) = true :=
      bound_of_lt (d := d + 3) (k := 1) (by omega)
    have hb2 : WellScopedVar (d + 3) (dbVar 2) = true :=
      bound_of_lt (d := d + 3) (k := 2) (by omega)
    refine ⟨ZFSet.pair (varZF.{u} u) (varZF.{u} v), varZF.{u} u,
      varZF.{u} v, ?_, ?_, ?_, ?_⟩
    · apply (eval_tagPairAt_any 1 (liftVarPow_wellScoped ht 3) hb2 A _).mpr
      rw [evalVar_liftVarPow3_any ht _ A _ _ _ env, evalVar_db3_2, h]
    · apply (eval_isPairAt_any hb2 hb1 hb0 A _).mpr
      rw [evalVar_db3_2, evalVar_db3_1, evalVar_db3_0]
    · apply (eval_varConstAt_iff (d := d + 3) (ht := hb1) A _).mpr
      rw [evalVar_db3_1]
    · apply (eval_varConstAt_iff (d := d + 3) (ht := hb0) A _).mpr
      rw [evalVar_db3_0]

private theorem eval_mkAstConst_tr {d : ℕ} {u v target : Var}
    (ht : WellScopedVar d target = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (mkAstConstAt (.tr u v) target)
        (mkAstConstAt_wellScoped ht) A env ↔
      EvalVar target ht A env =
        ZFSet.pair (vnNat.{u} 7) (ZFSet.pair (varZF.{u} u) (varZF.{u} v)) := by
  unfold mkAstConstAt
  dsimp only [ClassEval, Eval, andF]
  constructor
  · rintro ⟨p, cu, cv, htag, hpair, hcu, hcv⟩
    have hb0 : WellScopedVar (d + 3) (dbVar 0) = true :=
      bound_of_lt (d := d + 3) (k := 0) (by omega)
    have hb1 : WellScopedVar (d + 3) (dbVar 1) = true :=
      bound_of_lt (d := d + 3) (k := 1) (by omega)
    have hb2 : WellScopedVar (d + 3) (dbVar 2) = true :=
      bound_of_lt (d := d + 3) (k := 2) (by omega)
    have htag' := (eval_tagPairAt_any 7 (liftVarPow_wellScoped ht 3) hb2
      A (pushEnv cv (pushEnv cu (pushEnv p env)))).mp htag
    rw [evalVar_liftVarPow3_any ht _ A p cu cv env, evalVar_db3_2] at htag'
    have hpair' := (eval_isPairAt_any hb2 hb1 hb0
      A (pushEnv cv (pushEnv cu (pushEnv p env)))).mp hpair
    rw [evalVar_db3_2, evalVar_db3_1, evalVar_db3_0] at hpair'
    have hcu' := (eval_varConstAt_iff (d := d + 3) (ht := hb1)
      A (pushEnv cv (pushEnv cu (pushEnv p env)))).mp hcu
    rw [evalVar_db3_1] at hcu'
    have hcv' := (eval_varConstAt_iff (d := d + 3) (ht := hb0)
      A (pushEnv cv (pushEnv cu (pushEnv p env)))).mp hcv
    rw [evalVar_db3_0] at hcv'
    rw [htag', hpair', hcu', hcv']
  · intro h
    have hb0 : WellScopedVar (d + 3) (dbVar 0) = true :=
      bound_of_lt (d := d + 3) (k := 0) (by omega)
    have hb1 : WellScopedVar (d + 3) (dbVar 1) = true :=
      bound_of_lt (d := d + 3) (k := 1) (by omega)
    have hb2 : WellScopedVar (d + 3) (dbVar 2) = true :=
      bound_of_lt (d := d + 3) (k := 2) (by omega)
    refine ⟨ZFSet.pair (varZF.{u} u) (varZF.{u} v), varZF.{u} u,
      varZF.{u} v, ?_, ?_, ?_, ?_⟩
    · apply (eval_tagPairAt_any 7 (liftVarPow_wellScoped ht 3) hb2 A _).mpr
      rw [evalVar_liftVarPow3_any ht _ A _ _ _ env, evalVar_db3_2, h]
    · apply (eval_isPairAt_any hb2 hb1 hb0 A _).mpr
      rw [evalVar_db3_2, evalVar_db3_1, evalVar_db3_0]
    · apply (eval_varConstAt_iff (d := d + 3) (ht := hb1) A _).mpr
      rw [evalVar_db3_1]
    · apply (eval_varConstAt_iff (d := d + 3) (ht := hb0) A _).mpr
      rw [evalVar_db3_0]

private theorem eval_mkAstConst_mc {d : ℕ} {u : Var} {idx : Index} {target : Var}
    (ht : WellScopedVar d target = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (mkAstConstAt (.mc u idx) target)
        (mkAstConstAt_wellScoped ht) A env ↔
      EvalVar target ht A env =
        ZFSet.pair (vnNat.{u} 2)
          (ZFSet.pair (varZF.{u} u) (vnNat.{u} idx.toNat)) := by
  unfold mkAstConstAt
  dsimp only [ClassEval, Eval, andF]
  constructor
  · rintro ⟨p, cu, cn, htag, hpair, hcu, hnat⟩
    have hb0 : WellScopedVar (d + 3) (dbVar 0) = true :=
      bound_of_lt (d := d + 3) (k := 0) (by omega)
    have hb1 : WellScopedVar (d + 3) (dbVar 1) = true :=
      bound_of_lt (d := d + 3) (k := 1) (by omega)
    have hb2 : WellScopedVar (d + 3) (dbVar 2) = true :=
      bound_of_lt (d := d + 3) (k := 2) (by omega)
    have htag' := (eval_tagPairAt_any 2 (liftVarPow_wellScoped ht 3) hb2
      A (pushEnv cn (pushEnv cu (pushEnv p env)))).mp htag
    rw [evalVar_liftVarPow3_any ht _ A p cu cn env, evalVar_db3_2] at htag'
    have hpair' := (eval_isPairAt_any hb2 hb1 hb0
      A (pushEnv cn (pushEnv cu (pushEnv p env)))).mp hpair
    rw [evalVar_db3_2, evalVar_db3_1, evalVar_db3_0] at hpair'
    have hcu' := (eval_varConstAt_iff (d := d + 3) (ht := hb1)
      A (pushEnv cn (pushEnv cu (pushEnv p env)))).mp hcu
    rw [evalVar_db3_1] at hcu'
    have hnat' := (eval_natEqAt_iff hb0 A
      (pushEnv cn (pushEnv cu (pushEnv p env))) idx.toNat).mp hnat
    rw [evalVar_db3_0] at hnat'
    rw [htag', hpair', hcu', hnat']
  · intro h
    have hb0 : WellScopedVar (d + 3) (dbVar 0) = true :=
      bound_of_lt (d := d + 3) (k := 0) (by omega)
    have hb1 : WellScopedVar (d + 3) (dbVar 1) = true :=
      bound_of_lt (d := d + 3) (k := 1) (by omega)
    have hb2 : WellScopedVar (d + 3) (dbVar 2) = true :=
      bound_of_lt (d := d + 3) (k := 2) (by omega)
    refine ⟨ZFSet.pair (varZF.{u} u) (vnNat.{u} idx.toNat), varZF.{u} u,
      vnNat.{u} idx.toNat, ?_, ?_, ?_, ?_⟩
    · apply (eval_tagPairAt_any 2 (liftVarPow_wellScoped ht 3) hb2 A _).mpr
      rw [evalVar_liftVarPow3_any ht _ A _ _ _ env, evalVar_db3_2, h]
    · apply (eval_isPairAt_any hb2 hb1 hb0 A _).mpr
      rw [evalVar_db3_2, evalVar_db3_1, evalVar_db3_0]
    · apply (eval_varConstAt_iff (d := d + 3) (ht := hb1) A _).mpr
      rw [evalVar_db3_1]
    · apply (eval_natEqAt_iff hb0 A _ idx.toNat).mpr
      rw [evalVar_db3_0]

theorem eval_mkAstConstAt_iff {d : ℕ} {φ : MKFormula} {target : Var}
    (ht : WellScopedVar d target = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (mkAstConstAt φ target)
        (mkAstConstAt_wellScoped ht) A env ↔
      EvalVar target ht A env = mkAstZF.{u} φ := by
  induction φ generalizing d target A env with
  | e u v =>
      simpa only [mkAstZF] using eval_mkAstConst_e (u := u) (v := v) ht A env
  | m u v =>
      simpa only [mkAstZF] using eval_mkAstConst_m (u := u) (v := v) ht A env
  | mc u idx =>
      simpa only [mkAstZF] using eval_mkAstConst_mc (u := u) (idx := idx) ht A env
  | n ψ ih =>
      unfold mkAstConstAt
      dsimp only [ClassEval, Eval, andF]
      have hb0 : WellScopedVar (d + 1) (dbVar 0) = true :=
        bound_of_lt (d := d + 1) (k := 0) (by omega)
      constructor
      · rintro ⟨p, htag, hchild⟩
        have htag' := (eval_tagPairAt_any 3 (liftVar_wellScoped ht) hb0
          A (pushEnv p env)).mp htag
        rw [evalVar_liftVar ht A p env, evalVar_db1_0] at htag'
        have hchild' := (ih (target := dbVar 0) hb0 A (pushEnv p env)).mp hchild
        rw [evalVar_db1_0] at hchild'
        rw [htag', hchild']
        rfl
      · intro h
        refine ⟨mkAstZF.{u} ψ, ?_, ?_⟩
        · apply (eval_tagPairAt_any 3 (liftVar_wellScoped ht) hb0
            A (pushEnv (mkAstZF.{u} ψ) env)).mpr
          rw [evalVar_liftVar ht A _ env, evalVar_db1_0]
          exact h
        · apply (ih (target := dbVar 0) hb0 A (pushEnv (mkAstZF.{u} ψ) env)).mpr
          rw [evalVar_db1_0]
  | c φ ψ ihφ ihψ =>
      unfold mkAstConstAt
      dsimp only [ClassEval, Eval, andF]
      have hb0 : WellScopedVar (d + 3) (dbVar 0) = true :=
        bound_of_lt (d := d + 3) (k := 0) (by omega)
      have hb1 : WellScopedVar (d + 3) (dbVar 1) = true :=
        bound_of_lt (d := d + 3) (k := 1) (by omega)
      have hb2 : WellScopedVar (d + 3) (dbVar 2) = true :=
        bound_of_lt (d := d + 3) (k := 2) (by omega)
      constructor
      · rintro ⟨p, cf, cg, htag, hpair, hcf, hcg⟩
        have htag' := (eval_tagPairAt_any 4 (liftVarPow_wellScoped ht 3) hb2
          A (pushEnv cg (pushEnv cf (pushEnv p env)))).mp htag
        rw [evalVar_liftVarPow3_any ht _ A p cf cg env, evalVar_db3_2] at htag'
        have hpair' := (eval_isPairAt_any hb2 hb1 hb0 A
          (pushEnv cg (pushEnv cf (pushEnv p env)))).mp hpair
        rw [evalVar_db3_2, evalVar_db3_1, evalVar_db3_0] at hpair'
        have hcf' := (ihφ (target := dbVar 1) hb1 A
          (pushEnv cg (pushEnv cf (pushEnv p env)))).mp hcf
        rw [evalVar_db3_1] at hcf'
        have hcg' := (ihψ (target := dbVar 0) hb0 A
          (pushEnv cg (pushEnv cf (pushEnv p env)))).mp hcg
        rw [evalVar_db3_0] at hcg'
        rw [htag', hpair', hcf', hcg']
        rfl
      · intro h
        refine ⟨ZFSet.pair (mkAstZF.{u} φ) (mkAstZF.{u} ψ), mkAstZF.{u} φ,
          mkAstZF.{u} ψ, ?_, ?_, ?_, ?_⟩
        · apply (eval_tagPairAt_any 4 (liftVarPow_wellScoped ht 3) hb2 A _).mpr
          rw [evalVar_liftVarPow3_any ht _ A _ _ _ env, evalVar_db3_2, h]
          rfl
        · apply (eval_isPairAt_any hb2 hb1 hb0 A _).mpr
          rw [evalVar_db3_2, evalVar_db3_1, evalVar_db3_0]
        · apply (ihφ (target := dbVar 1) hb1 A _).mpr
          rw [evalVar_db3_1]
        · apply (ihψ (target := dbVar 0) hb0 A _).mpr
          rw [evalVar_db3_0]
  | q ψ ih =>
      unfold mkAstConstAt
      dsimp only [ClassEval, Eval, andF]
      have hb0 : WellScopedVar (d + 1) (dbVar 0) = true :=
        bound_of_lt (d := d + 1) (k := 0) (by omega)
      constructor
      · rintro ⟨p, htag, hchild⟩
        have htag' := (eval_tagPairAt_any 5 (liftVar_wellScoped ht) hb0
          A (pushEnv p env)).mp htag
        rw [evalVar_liftVar ht A p env, evalVar_db1_0] at htag'
        have hchild' := (ih (target := dbVar 0) hb0 A (pushEnv p env)).mp hchild
        rw [evalVar_db1_0] at hchild'
        rw [htag', hchild']
        rfl
      · intro h
        refine ⟨mkAstZF.{u} ψ, ?_, ?_⟩
        · apply (eval_tagPairAt_any 5 (liftVar_wellScoped ht) hb0
            A (pushEnv (mkAstZF.{u} ψ) env)).mpr
          rw [evalVar_liftVar ht A _ env, evalVar_db1_0]
          exact h
        · apply (ih (target := dbVar 0) hb0 A (pushEnv (mkAstZF.{u} ψ) env)).mpr
          rw [evalVar_db1_0]
  | qc ψ ih =>
      unfold mkAstConstAt
      dsimp only [ClassEval, Eval, andF]
      have hb0 : WellScopedVar (d + 1) (dbVar 0) = true :=
        bound_of_lt (d := d + 1) (k := 0) (by omega)
      constructor
      · rintro ⟨p, htag, hchild⟩
        have htag' := (eval_tagPairAt_any 6 (liftVar_wellScoped ht) hb0
          A (pushEnv p env)).mp htag
        rw [evalVar_liftVar ht A p env, evalVar_db1_0] at htag'
        have hchild' := (ih (target := dbVar 0) hb0 A (pushEnv p env)).mp hchild
        rw [evalVar_db1_0] at hchild'
        rw [htag', hchild']
        rfl
      · intro h
        refine ⟨mkAstZF.{u} ψ, ?_, ?_⟩
        · apply (eval_tagPairAt_any 6 (liftVar_wellScoped ht) hb0
            A (pushEnv (mkAstZF.{u} ψ) env)).mpr
          rw [evalVar_liftVar ht A _ env, evalVar_db1_0]
          exact h
        · apply (ih (target := dbVar 0) hb0 A (pushEnv (mkAstZF.{u} ψ) env)).mpr
          rw [evalVar_db1_0]
  | tr u v =>
      simpa only [mkAstZF] using eval_mkAstConst_tr (u := u) (v := v) ht A env

theorem eval_mkAstConstFormula_iff {φ : MKFormula} {A : ZFSet.{u}}
    {env : Fin 0 → ZFSet.{u}} :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (mkAstConstFormula φ)
        (mkAstConstFormula_wellScoped φ) A env ↔ A = mkAstZF.{u} φ := by
  have h := eval_mkAstConstAt_iff (d := 0) (φ := φ) (target := .x) rfl A env
  simpa only [mkAstConstFormula, EvalVar] using h

end SeventhDay
