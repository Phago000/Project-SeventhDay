/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.MirrorValidator

/-!
# Extra reverse clauses for the MK syntax tree validator

The first-order validator has clauses for tags `0,1,5` (binary), `2,4`
(unary), and `3` (conjunction).  The MK syntax tree adds the class-membership
tag `2` and moves conjunction to tag `4`.  This file supplies the two new
clauses and their semantic characterisations.
-/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
set_option linter.style.longLine false
set_option linter.longDeclaration false

/-! ## The class-membership tag `mc` -/

/-- Reverse clause for `mc`: the payload is a variable code and a finite index,
and the length is `1 + len(var) + (index + 1)`. -/
def mkMcClauseAt (u ell : Var) : Formula :=
  .q (.q (.q (.q
    (andF (termLenAt (.b (.s (.s (.s .z)))) (.b (.s (.s .z))))
      (andF (isFiniteOrdAt (.b (.s .z)))
        (andF (tripleTagAt (liftVarPow 4 u) 2
            (.b (.s (.s (.s .z)))) (.b (.s .z)))
          (andF (succAt (.b .z) (.b (.s .z)))
            (addSuccAt (.b (.s (.s .z))) (.b .z) (liftVarPow 4 ell)))))))))

theorem mkMcClauseAt_wellScoped {d : ℕ} {u ell : Var}
    (hu : WellScopedVar d u = true) (hl : WellScopedVar d ell = true) :
    WellScoped d (mkMcClauseAt u ell) = true := by
  unfold mkMcClauseAt
  apply q_ws_arith
  apply q_ws_arith
  apply q_ws_arith
  apply q_ws_arith
  apply andF_wellScoped
  · exact termLenAt_wellScoped (bound_of_lt (d := d + 4) (k := 3) (by omega))
      (bound_of_lt (d := d + 4) (k := 2) (by omega))
  apply andF_wellScoped
  · exact isFiniteOrdAt_wellScoped
      (bound_of_lt (d := d + 4) (k := 1) (by omega))
  apply andF_wellScoped
  · exact tripleTagAt_wellScoped 2 (liftVarPow_wellScoped hu 4)
      (bound_of_lt (d := d + 4) (k := 3) (by omega))
      (bound_of_lt (d := d + 4) (k := 1) (by omega))
  apply andF_wellScoped
  · exact succAt_wellScoped (bound_of_lt (d := d + 4) (k := 0) (by omega))
      (bound_of_lt (d := d + 4) (k := 1) (by omega))
  · exact addSuccAt_wellScoped (bound_of_lt (d := d + 4) (k := 2) (by omega))
      (bound_of_lt (d := d + 4) (k := 0) (by omega))
      (liftVarPow_wellScoped hl 4)

/-- Semantic characterisation of the `mc` tag. -/
def MKMcClause (u ell : ZFSet.{u}) : Prop :=
  ∃ v : ZFSet.{u}, ∃ idx len : ℕ,
    TermLen v len ∧ u = ZFSet.pair (vnNat.{u} 2) (ZFSet.pair v (vnNat.{u} idx)) ∧
      ell = vnNat.{u} (len + (idx + 1) + 1)

theorem eval_mkMcClauseAt_forward {d : ℕ} {u ell : Var}
    (hu : WellScopedVar d u = true) (hl : WellScopedVar d ell = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (mkMcClauseAt u ell) (mkMcClauseAt_wellScoped hu hl) A env →
      MKMcClause (EvalVar u hu A env) (EvalVar ell hl A env) := by
  unfold mkMcClauseAt
  dsimp only [ClassEval, Eval, andF]
  rintro ⟨v, l, c, s, hTL, hFin, hShape, hSucc, hAdd⟩
  let E4 : Fin (d + 4) → ZFSet.{u} :=
    pushEnv s (pushEnv c (pushEnv l (pushEnv v env)))
  let hb0 : WellScopedVar (d + 4) (.b .z) = true :=
    bound_of_lt (d := d + 4) (k := 0) (by omega)
  let hb1 : WellScopedVar (d + 4) (.b (.s .z)) = true :=
    bound_of_lt (d := d + 4) (k := 1) (by omega)
  let hb2 : WellScopedVar (d + 4) (.b (.s (.s .z))) = true :=
    bound_of_lt (d := d + 4) (k := 2) (by omega)
  let hb3 : WellScopedVar (d + 4) (.b (.s (.s (.s .z)))) = true :=
    bound_of_lt (d := d + 4) (k := 3) (by omega)
  have hv : EvalVar (.b (.s (.s (.s .z)))) hb3 A E4 = v :=
    evalVar_push4_three v l c s env hb3
  have hlV : EvalVar (.b (.s (.s .z))) hb2 A E4 = l :=
    evalVar_push4_two v l c s env hb2
  have hcV : EvalVar (.b (.s .z)) hb1 A E4 = c :=
    evalVar_push4_one v l c s env hb1
  have hsV : EvalVar (.b .z) hb0 A E4 = s :=
    evalVar_push4_zero v l c s env hb0
  have ht := (eval_termLenAt_any hb3 hb2 A E4).mp hTL
  rw [hv, hlV] at ht
  rcases ht with ⟨m, hm, hml⟩
  have hfin := (eval_isFiniteOrdAt_any hb1 A E4).mp hFin
  rw [hcV] at hfin
  rcases hfin with ⟨idx, hidx⟩
  have hsucc := (eval_succAt_any hb0 hb1 A E4).mp hSucc
  rw [hsV, hcV, hidx, ← vnNat_succ] at hsucc
  have hadd := (eval_addSuccAt_nat_any hb2 hb0 (liftVarPow_wellScoped hl 4)
    A E4 hml hsucc).mp hAdd
  have hell : EvalVar ell hl A env = vnNat.{u} (m + (idx + 1) + 1) := by
    rw [evalVar_liftVarPow4_any hl _ A v l c s env] at hadd
    exact hadd
  have hs := (eval_tripleTagAt_any 2 (liftVarPow_wellScoped hu 4) hb3 hb1 A E4).mp hShape
  rw [evalVar_liftVarPow4_any hu _ A v l c s env, hv, hcV, hidx] at hs
  exact ⟨v, idx, m, hm, hs, hell⟩

/-- Complete an `mc` clause from its semantic data. -/
theorem eval_mkMcClauseAt_complete {d : ℕ} {u ell : Var}
    (hu : WellScopedVar d u = true) (hl : WellScopedVar d ell = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u})
    (hC : MKMcClause (EvalVar u hu A env) (EvalVar ell hl A env)) :
    ClassEval (mkMcClauseAt u ell) (mkMcClauseAt_wellScoped hu hl) A env := by
  unfold mkMcClauseAt
  dsimp only [ClassEval, Eval, andF]
  rcases hC with ⟨v, idx, m, hm, hshape, hell⟩
  let E4 : Fin (d + 4) → ZFSet.{u} :=
    pushEnv (vnNat.{u} (idx + 1)) (pushEnv (vnNat.{u} idx)
      (pushEnv (vnNat.{u} m) (pushEnv v env)))
  let hb0 : WellScopedVar (d + 4) (.b .z) = true :=
    bound_of_lt (d := d + 4) (k := 0) (by omega)
  let hb1 : WellScopedVar (d + 4) (.b (.s .z)) = true :=
    bound_of_lt (d := d + 4) (k := 1) (by omega)
  let hb2 : WellScopedVar (d + 4) (.b (.s (.s .z))) = true :=
    bound_of_lt (d := d + 4) (k := 2) (by omega)
  let hb3 : WellScopedVar (d + 4) (.b (.s (.s (.s .z)))) = true :=
    bound_of_lt (d := d + 4) (k := 3) (by omega)
  have hv : EvalVar (.b (.s (.s (.s .z)))) hb3 A E4 = v :=
    evalVar_push4_three v (vnNat.{u} m) (vnNat.{u} idx) (vnNat.{u} (idx + 1)) env hb3
  have hlV : EvalVar (.b (.s (.s .z))) hb2 A E4 = vnNat.{u} m :=
    evalVar_push4_two v (vnNat.{u} m) (vnNat.{u} idx) (vnNat.{u} (idx + 1)) env hb2
  have hcV : EvalVar (.b (.s .z)) hb1 A E4 = vnNat.{u} idx :=
    evalVar_push4_one v (vnNat.{u} m) (vnNat.{u} idx) (vnNat.{u} (idx + 1)) env hb1
  have hsV : EvalVar (.b .z) hb0 A E4 = vnNat.{u} (idx + 1) :=
    evalVar_push4_zero v (vnNat.{u} m) (vnNat.{u} idx) (vnNat.{u} (idx + 1)) env hb0
  refine ⟨v, vnNat.{u} m, vnNat.{u} idx, vnNat.{u} (idx + 1), ?_, ?_, ?_, ?_, ?_⟩
  · rw [eval_termLenAt_any hb3 hb2 A E4, hv, hlV]
    exact ⟨m, hm, rfl⟩
  · rw [eval_isFiniteOrdAt_any hb1 A E4, hcV]
    exact ⟨idx, rfl⟩
  · rw [eval_tripleTagAt_any 2 (liftVarPow_wellScoped hu 4) hb3 hb1 A E4]
    rw [evalVar_liftVarPow4_any hu _ A v (vnNat.{u} m) (vnNat.{u} idx)
      (vnNat.{u} (idx + 1)) env, hv, hcV]
    exact hshape
  · rw [eval_succAt_any hb0 hb1 A E4, hsV, hcV, ← vnNat_succ]
  · rw [eval_addSuccAt_nat_any hb2 hb0 (liftVarPow_wellScoped hl 4) A E4 hlV hsV]
    rw [evalVar_liftVarPow4_any hl _ A v (vnNat.{u} m) (vnNat.{u} idx)
      (vnNat.{u} (idx + 1)) env]
    rw [hell]

theorem eval_mkMcClauseAt_iff {d : ℕ} {u ell : Var}
    (hu : WellScopedVar d u = true) (hl : WellScopedVar d ell = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (mkMcClauseAt u ell) (mkMcClauseAt_wellScoped hu hl) A env ↔
      MKMcClause (EvalVar u hu A env) (EvalVar ell hl A env) :=
  ⟨eval_mkMcClauseAt_forward hu hl A env,
    eval_mkMcClauseAt_complete hu hl A env⟩

theorem eval_mkMcClauseAt_any {d : ℕ} {u ell : Var}
    (hu : WellScopedVar d u = true) (hl : WellScopedVar d ell = true)
    {h : WellScoped d (mkMcClauseAt u ell) = true}
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (mkMcClauseAt u ell) h A env ↔
      MKMcClause (EvalVar u hu A env) (EvalVar ell hl A env) := by
  have hp : h = mkMcClauseAt_wellScoped hu hl := Subsingleton.elim _ _
  rw [hp]
  exact eval_mkMcClauseAt_iff hu hl A env

/-! ## The conjunction tag `4` -/

/-- Reverse clause for the MK conjunction tag `4`. -/
def mkConjClauseAt (F u ell : Var) : Formula :=
  .q (.q (.q (.q
    (andF (isFiniteOrdAt (.b (.s .z)))
      (andF (isFiniteOrdAt (.b .z))
        (andF (pairMemAt (liftVarPow 4 F)
            (.b (.s (.s (.s .z)))) (.b (.s .z)))
          (andF (pairMemAt (liftVarPow 4 F)
              (.b (.s (.s .z))) (.b .z))
            (andF (tripleTagAt (liftVarPow 4 u) 4
                (.b (.s (.s (.s .z)))) (.b (.s (.s .z))))
              (addSuccAt (.b (.s .z)) (.b .z) (liftVarPow 4 ell))))))))))

theorem mkConjClauseAt_wellScoped {d : ℕ} {F u ell : Var}
    (hF : WellScopedVar d F = true) (hu : WellScopedVar d u = true)
    (hl : WellScopedVar d ell = true) :
    WellScoped d (mkConjClauseAt F u ell) = true := by
  unfold mkConjClauseAt
  apply q_ws_arith
  apply q_ws_arith
  apply q_ws_arith
  apply q_ws_arith
  apply andF_wellScoped
  · exact isFiniteOrdAt_wellScoped
      (bound_of_lt (d := d + 4) (k := 1) (by omega))
  apply andF_wellScoped
  · exact isFiniteOrdAt_wellScoped
      (bound_of_lt (d := d + 4) (k := 0) (by omega))
  apply andF_wellScoped
  · exact pairMemAt_wellScoped (liftVarPow_wellScoped hF 4)
      (bound_of_lt (d := d + 4) (k := 3) (by omega))
      (bound_of_lt (d := d + 4) (k := 1) (by omega))
  apply andF_wellScoped
  · exact pairMemAt_wellScoped (liftVarPow_wellScoped hF 4)
      (bound_of_lt (d := d + 4) (k := 2) (by omega))
      (bound_of_lt (d := d + 4) (k := 0) (by omega))
  apply andF_wellScoped
  · exact tripleTagAt_wellScoped 4 (liftVarPow_wellScoped hu 4)
      (bound_of_lt (d := d + 4) (k := 3) (by omega))
      (bound_of_lt (d := d + 4) (k := 2) (by omega))
  · exact addSuccAt_wellScoped (bound_of_lt (d := d + 4) (k := 1) (by omega))
      (bound_of_lt (d := d + 4) (k := 0) (by omega))
      (liftVarPow_wellScoped hl 4)

/-- Semantic characterisation of the MK conjunction tag `4`. -/
def MKConjClause (F u ell : ZFSet.{u}) : Prop :=
  ∃ u1 u2 : ZFSet.{u}, ∃ l1 l2 : ℕ,
    ZFSet.pair u1 (vnNat.{u} l1) ∈ F ∧
      ZFSet.pair u2 (vnNat.{u} l2) ∈ F ∧
        u = ZFSet.pair (vnNat.{u} 4) (ZFSet.pair u1 u2) ∧
          ell = vnNat.{u} (l1 + l2 + 1)

theorem eval_mkConjClauseAt_forward {d : ℕ} {F u ell : Var}
    (hF : WellScopedVar d F = true) (hu : WellScopedVar d u = true)
    (hl : WellScopedVar d ell = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (mkConjClauseAt F u ell) (mkConjClauseAt_wellScoped hF hu hl) A env →
      MKConjClause (EvalVar F hF A env) (EvalVar u hu A env)
        (EvalVar ell hl A env) := by
  unfold mkConjClauseAt
  dsimp only [ClassEval, Eval, andF]
  rintro ⟨u1, u2, l1, l2, hfin1, hfin2, hmem1, hmem2, hshape, hadd⟩
  let E4 : Fin (d + 4) → ZFSet.{u} :=
    pushEnv l2 (pushEnv l1 (pushEnv u2 (pushEnv u1 env)))
  let hb0 : WellScopedVar (d + 4) (.b .z) = true :=
    bound_of_lt (d := d + 4) (k := 0) (by omega)
  let hb1 : WellScopedVar (d + 4) (.b (.s .z)) = true :=
    bound_of_lt (d := d + 4) (k := 1) (by omega)
  let hb2 : WellScopedVar (d + 4) (.b (.s (.s .z))) = true :=
    bound_of_lt (d := d + 4) (k := 2) (by omega)
  let hb3 : WellScopedVar (d + 4) (.b (.s (.s (.s .z)))) = true :=
    bound_of_lt (d := d + 4) (k := 3) (by omega)
  have hl1raw := evalVar_push4_one u1 u2 l1 l2 env hb1
  have hl2raw := evalVar_push4_zero u1 u2 l1 l2 env hb0
  change EvalVar (.b (.s .z)) hb1 A E4 = l1 at hl1raw
  change EvalVar (.b .z) hb0 A E4 = l2 at hl2raw
  have hf1 := (eval_isFiniteOrdAt_any hb1 A E4).mp hfin1
  rw [hl1raw] at hf1
  rcases hf1 with ⟨m1, hm1⟩
  have hf2 := (eval_isFiniteOrdAt_any hb0 A E4).mp hfin2
  rw [hl2raw] at hf2
  rcases hf2 with ⟨m2, hm2⟩
  let E5 : Fin (d + 4) → ZFSet.{u} :=
    pushEnv l2 (pushEnv l1 (pushEnv u2 (pushEnv u1 env)))
  have hv1 : EvalVar (.b (.s (.s (.s .z)))) hb3 A E5 = u1 :=
    evalVar_push4_three u1 u2 l1 l2 env hb3
  have hv2 : EvalVar (.b (.s (.s .z))) hb2 A E5 = u2 :=
    evalVar_push4_two u1 u2 l1 l2 env hb2
  have hl1v : EvalVar (.b (.s .z)) hb1 A E5 = vnNat.{u} m1 :=
    (evalVar_push4_one u1 u2 l1 l2 env hb1).trans hm1
  have hl2v : EvalVar (.b .z) hb0 A E5 = vnNat.{u} m2 :=
    (evalVar_push4_zero u1 u2 l1 l2 env hb0).trans hm2
  have hm1' := (eval_pairMemAt_any (liftVarPow_wellScoped hF 4)
    hb3 hb1 A E5).mp hmem1
  rw [evalVar_liftVarPow4_any hF _ A u1 u2 l1 l2 env,
    hv1, hl1v] at hm1'
  have hm2' := (eval_pairMemAt_any (liftVarPow_wellScoped hF 4)
    hb2 hb0 A E5).mp hmem2
  rw [evalVar_liftVarPow4_any hF _ A u1 u2 l1 l2 env,
    hv2, hl2v] at hm2'
  have hs := (eval_tripleTagAt_any 4 (liftVarPow_wellScoped hu 4)
    hb3 hb2 A E5).mp hshape
  rw [evalVar_liftVarPow4_any hu _ A u1 u2 l1 l2 env,
    hv1, hv2] at hs
  have ha := (eval_addSuccAt_nat_any hb1 hb0 (liftVarPow_wellScoped hl 4)
    A E5 hl1v hl2v).mp hadd
  rw [evalVar_liftVarPow4_any hl _ A u1 u2 l1 l2 env] at ha
  exact ⟨u1, u2, m1, m2, hm1', hm2', hs, ha⟩

theorem eval_mkConjClauseAt_complete {d : ℕ} {F u ell : Var}
    (hF : WellScopedVar d F = true) (hu : WellScopedVar d u = true)
    (hl : WellScopedVar d ell = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u})
    (hC : MKConjClause (EvalVar F hF A env) (EvalVar u hu A env)
      (EvalVar ell hl A env)) :
    ClassEval (mkConjClauseAt F u ell) (mkConjClauseAt_wellScoped hF hu hl) A env := by
  unfold mkConjClauseAt
  dsimp only [ClassEval, Eval, andF]
  rcases hC with ⟨u1, u2, m1, m2, hMem1, hMem2, hs, hell⟩
  let E4 : Fin (d + 4) → ZFSet.{u} :=
    pushEnv (vnNat.{u} m2) (pushEnv (vnNat.{u} m1) (pushEnv u2 (pushEnv u1 env)))
  let hb0 : WellScopedVar (d + 4) (.b .z) = true :=
    bound_of_lt (d := d + 4) (k := 0) (by omega)
  let hb1 : WellScopedVar (d + 4) (.b (.s .z)) = true :=
    bound_of_lt (d := d + 4) (k := 1) (by omega)
  let hb2 : WellScopedVar (d + 4) (.b (.s (.s .z))) = true :=
    bound_of_lt (d := d + 4) (k := 2) (by omega)
  let hb3 : WellScopedVar (d + 4) (.b (.s (.s (.s .z)))) = true :=
    bound_of_lt (d := d + 4) (k := 3) (by omega)
  have hv1 : EvalVar (.b (.s (.s (.s .z)))) hb3 A E4 = u1 :=
    evalVar_push4_three u1 u2 (vnNat.{u} m1) (vnNat.{u} m2) env hb3
  have hv2 : EvalVar (.b (.s (.s .z))) hb2 A E4 = u2 :=
    evalVar_push4_two u1 u2 (vnNat.{u} m1) (vnNat.{u} m2) env hb2
  have hl1v : EvalVar (.b (.s .z)) hb1 A E4 = vnNat.{u} m1 :=
    evalVar_push4_one u1 u2 (vnNat.{u} m1) (vnNat.{u} m2) env hb1
  have hl2v : EvalVar (.b .z) hb0 A E4 = vnNat.{u} m2 :=
    evalVar_push4_zero u1 u2 (vnNat.{u} m1) (vnNat.{u} m2) env hb0
  refine ⟨u1, u2, vnNat.{u} m1, vnNat.{u} m2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eval_isFiniteOrdAt_any hb1 A E4]
    exact ⟨m1, hl1v⟩
  · rw [eval_isFiniteOrdAt_any hb0 A E4]
    exact ⟨m2, hl2v⟩
  · rw [eval_pairMemAt_any (liftVarPow_wellScoped hF 4) hb3 hb1 A E4]
    rw [evalVar_liftVarPow4_any hF _ A u1 u2 (vnNat.{u} m1) (vnNat.{u} m2) env,
      hv1, hl1v]
    exact hMem1
  · rw [eval_pairMemAt_any (liftVarPow_wellScoped hF 4) hb2 hb0 A E4]
    rw [evalVar_liftVarPow4_any hF _ A u1 u2 (vnNat.{u} m1) (vnNat.{u} m2) env,
      hv2, hl2v]
    exact hMem2
  · rw [eval_tripleTagAt_any 4 (liftVarPow_wellScoped hu 4) hb3 hb2 A E4]
    rw [evalVar_liftVarPow4_any hu _ A u1 u2 (vnNat.{u} m1) (vnNat.{u} m2) env,
      hv1, hv2]
    exact hs
  · rw [eval_addSuccAt_nat_any hb1 hb0 (liftVarPow_wellScoped hl 4) A E4 hl1v hl2v]
    rw [evalVar_liftVarPow4_any hl _ A u1 u2 (vnNat.{u} m1) (vnNat.{u} m2) env]
    exact hell

theorem eval_mkConjClauseAt_iff {d : ℕ} {F u ell : Var}
    (hF : WellScopedVar d F = true) (hu : WellScopedVar d u = true)
    (hl : WellScopedVar d ell = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (mkConjClauseAt F u ell) (mkConjClauseAt_wellScoped hF hu hl) A env ↔
      MKConjClause (EvalVar F hF A env) (EvalVar u hu A env)
        (EvalVar ell hl A env) :=
  ⟨eval_mkConjClauseAt_forward hF hu hl A env,
    eval_mkConjClauseAt_complete hF hu hl A env⟩

theorem eval_mkConjClauseAt_any {d : ℕ} {F u ell : Var}
    (hF : WellScopedVar d F = true) (hu : WellScopedVar d u = true)
    (hl : WellScopedVar d ell = true)
    {h : WellScoped d (mkConjClauseAt F u ell) = true}
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (mkConjClauseAt F u ell) h A env ↔
      MKConjClause (EvalVar F hF A env) (EvalVar u hu A env)
        (EvalVar ell hl A env) := by
  have hp : h = mkConjClauseAt_wellScoped hF hu hl := Subsingleton.elim _ _
  rw [hp]
  exact eval_mkConjClauseAt_iff hF hu hl A env

end SeventhDay
