/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.UniverseChainCandEval
public import SeventhDay.UniverseChainCandEvalTr

/-! Top-level diagonal templates for the finite superset. -/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
set_option linter.style.longLine false
set_option linter.longDeclaration false

/-- The body of the superset diagonal, with an abstract candidate formula.
The unique finite ordinal `M` is the first bound variable and the ambient
value `y` is `M + 1`. -/
def superDiagBody (C : Var → Var → MKFormula) (y n : Var) : MKFormula :=
  andMK (Formula.toMK (isFiniteOrdAt (.b .z)))
    (andMK (Formula.toMK (succAt (liftVar y) (.b .z)))
      (andMK
        (allMK (impMK (Formula.toMK (isFiniteOrdAt (.b .z)))
          (impMK (C (liftVar (liftVar n)) (.b .z))
            (Formula.toMK (ordLeAt (.b .z) (.b (.s .z)))))))
        (orMK (Formula.toMK (zeroAt (.b .z)))
          (C (liftVar n) (.b .z)))))

theorem superDiagBody_wellScoped {ds : ℕ}
    {C : Var → Var → MKFormula} {y n : Var}
    (hy : WellScopedVar ds y = true) (hn : WellScopedVar ds n = true)
    (hCws : ∀ {ds : ℕ} {nVar cVar : Var},
      WellScopedVar ds nVar = true → WellScopedVar ds cVar = true →
        MKFormula.WellScoped ds 0 (C nVar cVar) = true) :
    MKFormula.WellScoped (ds + 1) 0 (superDiagBody C y n) = true := by
  unfold superDiagBody
  apply andMK_wellScoped
  · apply toMK_wellScoped
    exact isFiniteOrdAt_wellScoped (bound_zero_pair ds)
  apply andMK_wellScoped
  · apply toMK_wellScoped
    exact succAt_wellScoped (liftVar_wellScoped hy) (bound_zero_pair ds)
  apply andMK_wellScoped
  · apply allMK_wellScoped
    apply impMK_wellScoped
    · exact toMK_wellScoped
        (isFiniteOrdAt_wellScoped (bound_zero_pair (ds + 1)))
    apply impMK_wellScoped
    · exact hCws (liftVar_wellScoped (liftVar_wellScoped hn))
        (bound_zero_pair (ds + 1))
    · exact toMK_wellScoped
        (ordLeAt_wellScoped (bound_zero_pair (ds + 1)) (bound_one_scoped ds))
  · apply orMK_wellScoped
    · exact toMK_wellScoped (zeroAt_wellScoped (bound_zero_pair ds))
    · exact hCws (liftVar_wellScoped hn) (bound_zero_pair ds)

/-- The ambient-value template for the superset diagonal. -/
def superDiagTemplateAt (C : Var → Var → MKFormula) (y n : Var) : MKFormula :=
  andMK (Formula.toMK (isFiniteOrdAt y)) (.q (superDiagBody C y n))

theorem superDiagTemplateAt_wellScoped {ds : ℕ}
    {C : Var → Var → MKFormula} {y n : Var}
    (hy : WellScopedVar ds y = true) (hn : WellScopedVar ds n = true)
    (hCws : ∀ {ds : ℕ} {nVar cVar : Var},
      WellScopedVar ds nVar = true → WellScopedVar ds cVar = true →
        MKFormula.WellScoped ds 0 (C nVar cVar) = true) :
    MKFormula.WellScoped ds 0 (superDiagTemplateAt C y n) = true := by
  unfold superDiagTemplateAt
  apply andMK_wellScoped
  · exact toMK_wellScoped (isFiniteOrdAt_wellScoped hy)
  · simpa only [superDiagTemplateAt, MKFormula.WellScoped] using
      superDiagBody_wellScoped (C := C) hy hn hCws

/-- The closed template before the budget is bound. -/
def superDiagTemplate (C : Var → Var → MKFormula) : MKFormula :=
  superDiagTemplateAt C .x (.b .z)

theorem superDiagTemplate_wellScoped
    {C : Var → Var → MKFormula}
    (hCws : ∀ {ds : ℕ} {nVar cVar : Var},
      WellScopedVar ds nVar = true → WellScopedVar ds cVar = true →
        MKFormula.WellScoped ds 0 (C nVar cVar) = true) :
    MKFormula.WellScoped 1 0 (superDiagTemplate C) = true :=
  superDiagTemplateAt_wellScoped (C := C) rfl (bound_zero_pair 0) hCws

theorem superDiagBody_noTr (C : Var → Var → MKFormula) (y n : Var)
    (hCno : ∀ nVar cVar : Var, (C nVar cVar).noTr = true) :
    (superDiagBody C y n).noTr = true := by
  unfold superDiagBody
  simp [andMK, orMK, impMK, allMK, MKFormula.noTr, toMK_noTr, hCno]

theorem superDiagTemplateAt_noTr (C : Var → Var → MKFormula) (y n : Var)
    (hCno : ∀ nVar cVar : Var, (C nVar cVar).noTr = true) :
    (superDiagTemplateAt C y n).noTr = true := by
  unfold superDiagTemplateAt
  simp [andMK, MKFormula.noTr, toMK_noTr, superDiagBody_noTr C y n hCno]

theorem superDiagTemplate_noTr (C : Var → Var → MKFormula)
    (hCno : ∀ nVar cVar : Var, (C nVar cVar).noTr = true) :
    (superDiagTemplate C).noTr = true :=
  superDiagTemplateAt_noTr C .x (.b .z) hCno

/-- The budget-bound closed diagonal formula for an abstract candidate family. -/
noncomputable def superDiagFormula (C : Var → Var → MKFormula) (n : ℕ) : MKFormula :=
  mkBindStep (binaryFormula n) (superDiagTemplate C)

theorem superDiagFormula_wellScoped
    {C : Var → Var → MKFormula}
    (hCws : ∀ {ds : ℕ} {nVar cVar : Var},
      WellScopedVar ds nVar = true → WellScopedVar ds cVar = true →
        MKFormula.WellScoped ds 0 (C nVar cVar) = true) (n : ℕ) :
    MKFormula.WellScoped 0 0 (superDiagFormula C n) = true :=
  mkBindStep_wellScoped (binaryFormula_wellScoped n)
    (superDiagTemplate_wellScoped hCws)

theorem superDiagFormula_noTr {C : Var → Var → MKFormula}
    (hCno : ∀ nVar cVar : Var, (C nVar cVar).noTr = true) (n : ℕ) :
    (superDiagFormula C n).noTr = true := by
  unfold superDiagFormula mkBindStep
  simp [MKFormula.noTr, toMK_noTr, superDiagTemplate_noTr C hCno]

theorem eval_superDiagTemplateAt_iff
    (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {C : Var → Var → MKFormula} {R : ℕ → Set ℕ}
    (hCws : ∀ {ds : ℕ} {nVar cVar : Var},
      WellScopedVar ds nVar = true → WellScopedVar ds cVar = true →
        MKFormula.WellScoped ds 0 (C nVar cVar) = true)
    (hCiff : ∀ {ds : ℕ} {nVar cVar : Var}
        (hn : WellScopedVar ds nVar = true)
        (hc : WellScopedVar ds cVar = true)
        (hC : MKFormula.WellScoped ds 0 (C nVar cVar) = true)
        (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u}) {n0 r : ℕ},
      EvalVar nVar hn A senv = vnNat.{u} n0 →
      EvalVar cVar hc A senv = vnNat.{u} r →
        (MKEvalWith trPred (C nVar cVar) hC A senv Fin.elim0 ↔
          r ∈ R n0))
    {d : ℕ} {y n : Var}
    (hy : WellScopedVar d y = true) (hn : WellScopedVar d n = true)
    (n0 : ℕ) (A : ZFSet.{u}) (senv : Fin d → ZFSet.{u})
    (hnv : EvalVar n hn A senv = vnNat.{u} n0)
    (hRfin : (R n0).Finite) :
    MKEvalWith trPred (superDiagTemplateAt C y n)
        (superDiagTemplateAt_wellScoped (C := C) hy hn hCws)
        A senv Fin.elim0 ↔
      EvalVar y hy A senv =
        vnNat.{u} (1 + sSup (insert 0 (R n0))) := by
  let bodyExpr := andMK (Formula.toMK (isFiniteOrdAt y))
    (.q (superDiagBody C y n))
  have hTemplateCanon : MKFormula.WellScoped d 0 bodyExpr = true :=
    superDiagTemplateAt_wellScoped (C := C) hy hn hCws
  constructor
  · intro hE
    change MKEvalWith trPred bodyExpr hTemplateCanon A senv Fin.elim0 at hE
    rw [mkeval_andMK_iff trPred A senv Fin.elim0] at hE
    rcases hE with ⟨hyFin, hQ⟩
    have hyFinE := (mkevalWith_toMK_iff trPred (isFiniteOrdAt y)
      (isFiniteOrdAt_wellScoped hy)
      (toMK_wellScoped (isFiniteOrdAt_wellScoped hy))
      A senv Fin.elim0).mp hyFin
    rcases (eval_isFiniteOrdAt_any hy A senv).mp hyFinE with ⟨y0, hy0⟩
    rw [mkeval_q_iff trPred A senv Fin.elim0] at hQ
    rcases hQ with ⟨MVal, hBot⟩
    have hBotE : MKFormula.WellScoped (d + 1) 0
        (superDiagBody C y n) = true :=
      superDiagBody_wellScoped (C := C) hy hn hCws
    change MKEvalWith trPred (superDiagBody C y n) hBotE A
      (pushEnv MVal senv) Fin.elim0 at hBot
    let bodyU :=
      andMK (Formula.toMK (isFiniteOrdAt (.b .z)))
        (andMK (Formula.toMK (succAt (liftVar y) (.b .z)))
          (andMK
            (allMK (impMK (Formula.toMK (isFiniteOrdAt (.b .z)))
              (impMK (C (liftVar (liftVar n)) (.b .z))
                (Formula.toMK (ordLeAt (.b .z) (.b (.s .z)))))))
            (orMK (Formula.toMK (zeroAt (.b .z)))
              (C (liftVar n) (.b .z)))))
    have hBotU : MKFormula.WellScoped (d + 1) 0 bodyU = true := by
      simpa only [bodyU, superDiagBody] using hBotE
    have hBot' : MKEvalWith trPred bodyU hBotU A
        (pushEnv MVal senv) Fin.elim0 := hBot
    change MKEvalWith trPred
      (andMK (Formula.toMK (isFiniteOrdAt (.b .z)))
        (andMK (Formula.toMK (succAt (liftVar y) (.b .z)))
          (andMK
            (allMK (impMK (Formula.toMK (isFiniteOrdAt (.b .z)))
              (impMK (C (liftVar (liftVar n)) (.b .z))
                (Formula.toMK (ordLeAt (.b .z) (.b (.s .z)))))))
            (orMK (Formula.toMK (zeroAt (.b .z)))
              (C (liftVar n) (.b .z))))))
      hBotU A (pushEnv MVal senv) Fin.elim0 at hBot'
    rw [mkeval_andMK_iff trPred A (pushEnv MVal senv) Fin.elim0] at hBot'
    rcases hBot' with ⟨hMFin, hRest1⟩
    rw [mkeval_andMK_iff trPred A (pushEnv MVal senv) Fin.elim0] at hRest1
    rcases hRest1 with ⟨hSucc, hRest2⟩
    rw [mkeval_andMK_iff trPred A (pushEnv MVal senv) Fin.elim0] at hRest2
    rcases hRest2 with ⟨hAll, hLast⟩
    have hMFinE := (mkevalWith_toMK_iff trPred (isFiniteOrdAt (.b .z))
      (isFiniteOrdAt_wellScoped (bound_zero_pair d))
      (toMK_wellScoped (isFiniteOrdAt_wellScoped (bound_zero_pair d)))
      A (pushEnv MVal senv) Fin.elim0).mp hMFin
    rcases (eval_isFiniteOrdAt_any (bound_zero_pair d) A
      (pushEnv MVal senv)).mp hMFinE with ⟨m0, hM0⟩
    rw [evalVar_zero_any_arith] at hM0
    subst MVal
    let E1 : Fin (d + 1) → ZFSet.{u} := pushEnv (vnNat.{u} m0) senv
    have hLiftY : EvalVar (liftVar y) (liftVar_wellScoped hy) A E1 =
        vnNat.{u} y0 := by
      rw [evalVar_liftVar hy A (vnNat.{u} m0) senv]
      exact hy0
    have hMVal : EvalVar (.b .z) (bound_zero_pair d) A E1 =
        vnNat.{u} m0 := evalVar_zero_any_arith A (vnNat.{u} m0) senv _
    have hSuccE := (mkevalWith_toMK_iff trPred
      (succAt (liftVar y) (.b .z))
      (succAt_wellScoped (liftVar_wellScoped hy) (bound_zero_pair d))
      (toMK_wellScoped (succAt_wellScoped (liftVar_wellScoped hy)
        (bound_zero_pair d))) A E1 Fin.elim0).mp hSucc
    have hsuccVal := (eval_succAt_any (liftVar_wellScoped hy)
      (bound_zero_pair d) A E1).mp hSuccE
    rw [hLiftY, hMVal, ← vnNat_succ] at hsuccVal
    have hySucc : y0 = m0 + 1 := vnNat_injective hsuccVal
    rw [mkeval_allMK_iff trPred A E1 Fin.elim0] at hAll
    have hAllBound : ∀ k0 : ℕ, k0 ∈ R n0 → k0 ≤ m0 := by
      intro k0 hk0
      let E2 : Fin (d + 2) → ZFSet.{u} := pushEnv (vnNat.{u} k0) E1
      have hkImp := hAll (vnNat.{u} k0)
      rw [mkeval_impMK_iff trPred A E2 Fin.elim0] at hkImp
      have hkFin : MKEvalWith trPred (Formula.toMK (isFiniteOrdAt (.b .z)))
          (toMK_wellScoped (isFiniteOrdAt_wellScoped
            (bound_zero_pair (d + 1)))) A E2 Fin.elim0 :=
        (mkevalWith_toMK_iff trPred (isFiniteOrdAt (.b .z))
          (isFiniteOrdAt_wellScoped (bound_zero_pair (d + 1)))
          (toMK_wellScoped (isFiniteOrdAt_wellScoped
            (bound_zero_pair (d + 1)))) A E2 Fin.elim0).mpr
          (by
            apply (eval_isFiniteOrdAt_any (bound_zero_pair (d + 1)) A E2).mpr
            refine ⟨k0, ?_⟩
            rw [evalVar_zero_any_arith])
      have hkCandImp := hkImp hkFin
      rw [mkeval_impMK_iff trPred A E2 Fin.elim0] at hkCandImp
      have hnv2 : EvalVar (liftVar (liftVar n))
          (liftVar_wellScoped (liftVar_wellScoped hn)) A E2 =
          vnNat.{u} n0 := by
        rw [evalVar_lift2_any_arith hn _ A (vnNat.{u} m0)
          (vnNat.{u} k0) senv]
        exact hnv
      have hkv2 : EvalVar (.b .z) (bound_zero_pair (d + 1)) A E2 =
          vnNat.{u} k0 := by
        rw [evalVar_zero_any_arith]
      have hkC : MKEvalWith trPred
          (C (liftVar (liftVar n)) (.b .z))
          (hCws (liftVar_wellScoped (liftVar_wellScoped hn))
            (bound_zero_pair (d + 1))) A E2 Fin.elim0 :=
        (hCiff (liftVar_wellScoped (liftVar_wellScoped hn))
          (bound_zero_pair (d + 1))
          (hCws (liftVar_wellScoped (liftVar_wellScoped hn))
            (bound_zero_pair (d + 1))) A E2 hnv2 hkv2).mpr hk0
      have hkOrd := hkCandImp hkC
      have hkOrdE := (mkevalWith_toMK_iff trPred
        (ordLeAt (.b .z) (.b (.s .z)))
        (ordLeAt_wellScoped (bound_zero_pair (d + 1)) (bound_one_scoped d))
        (toMK_wellScoped (ordLeAt_wellScoped (bound_zero_pair (d + 1))
          (bound_one_scoped d))) A E2 Fin.elim0).mp hkOrd
      have hkv : EvalVar (.b .z) (bound_zero_pair (d + 1)) A E2 =
          vnNat.{u} k0 := by
        rw [evalVar_zero_any_arith]
      have hMv : EvalVar (.b (.s .z)) (bound_one_scoped d) A E2 =
          vnNat.{u} m0 :=
        evalVar_one_any_arith A (vnNat.{u} k0) (vnNat.{u} m0) senv _
      exact (eval_ordLeAt_nat_iff (bound_zero_pair (d + 1))
        (bound_one_scoped d) A E2 hkv hMv).mp hkOrdE
    have hLastE := (mkeval_orMK_iff trPred A E1 Fin.elim0).mp hLast
    have hMax : m0 = 0 ∨ m0 ∈ R n0 := by
      rcases hLastE with hz | hcand
      · left
        have hzEval := (mkevalWith_toMK_iff trPred (zeroAt (.b .z))
          (zeroAt_wellScoped (bound_zero_pair d))
          (toMK_wellScoped (zeroAt_wellScoped (bound_zero_pair d)))
          A E1 Fin.elim0).mp hz
        have hzVal := (eval_zeroAt_any (bound_zero_pair d) A E1).mp hzEval
        rw [evalVar_zero_any_arith] at hzVal
        apply vnNat_injective
        rw [hzVal, ← vnNat_zero]
      · right
        have hnv1 : EvalVar (liftVar n) (liftVar_wellScoped hn) A E1 =
            vnNat.{u} n0 := by
          rw [evalVar_liftVar hn A (vnNat.{u} m0) senv]
          exact hnv
        have hkv1 : EvalVar (.b .z) (bound_zero_pair d) A E1 =
            vnNat.{u} m0 := by
          rw [evalVar_zero_any_arith]
        exact (hCiff (liftVar_wellScoped hn) (bound_zero_pair d)
          (hCws (liftVar_wellScoped hn) (bound_zero_pair d)) A E1
          hnv1 hkv1).mp hcand
    let S := insert 0 (R n0)
    have hSne : S.Nonempty := ⟨0, Set.mem_insert 0 _⟩
    have hSfin : S.Finite := hRfin.insert 0
    have hSbd : BddAbove S := hSfin.bddAbove
    have hSup : sSup S = m0 := by
      apply le_antisymm
      · apply csSup_le hSne
        intro a ha
        rcases ha with rfl | haR
        · omega
        · exact hAllBound a haR
      · rcases hMax with h0 | hm
        · rw [h0]
          exact le_csSup hSbd (Set.mem_insert 0 _)
        · exact le_csSup hSbd (Set.mem_insert_of_mem 0 hm)
    rw [hy0]
    have hyFinal : y0 = 1 + sSup S := by
      rw [hySucc, hSup]
      omega
    rw [hyFinal]
  · intro hyVal
    change MKEvalWith trPred bodyExpr hTemplateCanon A senv Fin.elim0
    rw [mkeval_andMK_iff trPred A senv Fin.elim0]
    constructor
    · apply (mkevalWith_toMK_iff trPred (isFiniteOrdAt y)
        (isFiniteOrdAt_wellScoped hy)
        (toMK_wellScoped (isFiniteOrdAt_wellScoped hy))
        A senv Fin.elim0).mpr
      apply (eval_isFiniteOrdAt_any hy A senv).mpr
      exact ⟨1 + sSup (insert 0 (R n0)), hyVal⟩
    · let S := insert 0 (R n0)
      let smax := sSup S
      have hSne : S.Nonempty := ⟨0, Set.mem_insert 0 _⟩
      have hSfin : S.Finite := hRfin.insert 0
      have hSbd : BddAbove S := hSfin.bddAbove
      have hSmaxMem : smax ∈ S := Nat.sSup_mem hSne hSbd
      let E1 : Fin (d + 1) → ZFSet.{u} := pushEnv (vnNat.{u} smax) senv
      rw [mkeval_q_iff trPred A senv Fin.elim0]
      refine ⟨vnNat.{u} smax, ?_⟩
      have hBotE : MKFormula.WellScoped (d + 1) 0
          (superDiagBody C y n) = true :=
        superDiagBody_wellScoped (C := C) hy hn hCws
      change MKEvalWith trPred (superDiagBody C y n) hBotE A E1 Fin.elim0
      let bodyU :=
        andMK (Formula.toMK (isFiniteOrdAt (.b .z)))
          (andMK (Formula.toMK (succAt (liftVar y) (.b .z)))
            (andMK
              (allMK (impMK (Formula.toMK (isFiniteOrdAt (.b .z)))
                (impMK (C (liftVar (liftVar n)) (.b .z))
                  (Formula.toMK (ordLeAt (.b .z) (.b (.s .z)))))))
              (orMK (Formula.toMK (zeroAt (.b .z)))
                (C (liftVar n) (.b .z)))))
      have hBotU : MKFormula.WellScoped (d + 1) 0 bodyU = true := by
        simpa only [bodyU, superDiagBody] using hBotE
      change MKEvalWith trPred bodyU hBotU A E1 Fin.elim0
      change MKEvalWith trPred
        (andMK (Formula.toMK (isFiniteOrdAt (.b .z)))
          (andMK (Formula.toMK (succAt (liftVar y) (.b .z)))
            (andMK
              (allMK (impMK (Formula.toMK (isFiniteOrdAt (.b .z)))
                (impMK (C (liftVar (liftVar n)) (.b .z))
                  (Formula.toMK (ordLeAt (.b .z) (.b (.s .z)))))))
              (orMK (Formula.toMK (zeroAt (.b .z)))
                (C (liftVar n) (.b .z))))))
        hBotU A E1 Fin.elim0
      rw [mkeval_andMK_iff trPred A E1 Fin.elim0]
      constructor
      · apply (mkevalWith_toMK_iff trPred (isFiniteOrdAt (.b .z))
          (isFiniteOrdAt_wellScoped (bound_zero_pair d))
          (toMK_wellScoped (isFiniteOrdAt_wellScoped (bound_zero_pair d)))
          A E1 Fin.elim0).mpr
        apply (eval_isFiniteOrdAt_any (bound_zero_pair d) A E1).mpr
        exact ⟨smax, by rw [evalVar_zero_any_arith]⟩
      · rw [mkeval_andMK_iff trPred A E1 Fin.elim0]
        constructor
        · apply (mkevalWith_toMK_iff trPred
            (succAt (liftVar y) (.b .z))
            (succAt_wellScoped (liftVar_wellScoped hy) (bound_zero_pair d))
            (toMK_wellScoped (succAt_wellScoped (liftVar_wellScoped hy)
              (bound_zero_pair d))) A E1 Fin.elim0).mpr
          apply (eval_succAt_any (liftVar_wellScoped hy)
            (bound_zero_pair d) A E1).mpr
          rw [evalVar_liftVar hy A (vnNat.{u} smax) senv, hyVal,
            evalVar_zero_any_arith]
          rw [← vnNat_succ]
          congr 1
          dsimp only [S, smax]
          omega
        · rw [mkeval_andMK_iff trPred A E1 Fin.elim0]
          constructor
          · rw [mkeval_allMK_iff trPred A E1 Fin.elim0]
            intro kVal
            let E2 : Fin (d + 2) → ZFSet.{u} :=
              pushEnv kVal (pushEnv (vnNat.{u} smax) senv)
            rw [mkeval_impMK_iff trPred A E2 Fin.elim0]
            intro hkFinJump
            rw [mkeval_impMK_iff trPred A E2 Fin.elim0]
            intro hkCandJump
            have hkFinEval := (mkevalWith_toMK_iff trPred
              (isFiniteOrdAt (.b .z))
              (isFiniteOrdAt_wellScoped (bound_zero_pair (d + 1)))
              (toMK_wellScoped (isFiniteOrdAt_wellScoped
                (bound_zero_pair (d + 1)))) A E2 Fin.elim0).mp hkFinJump
            rcases (eval_isFiniteOrdAt_any (bound_zero_pair (d + 1))
              A E2).mp hkFinEval with ⟨k0, hk0⟩
            rw [evalVar_zero_any_arith] at hk0
            have hkv2 : EvalVar (.b .z) (bound_zero_pair (d + 1)) A E2 =
                vnNat.{u} k0 := by
              rw [evalVar_zero_any_arith]
              exact hk0
            have hnv2 : EvalVar (liftVar (liftVar n))
                (liftVar_wellScoped (liftVar_wellScoped hn)) A E2 =
                vnNat.{u} n0 := by
              rw [evalVar_lift2_any_arith hn _ A (vnNat.{u} smax) kVal senv]
              exact hnv
            have hkMem : k0 ∈ R n0 :=
              (hCiff (liftVar_wellScoped (liftVar_wellScoped hn))
                (bound_zero_pair (d + 1))
                (hCws (liftVar_wellScoped (liftVar_wellScoped hn))
                  (bound_zero_pair (d + 1))) A E2 hnv2 hkv2).mp hkCandJump
            have hkLe : k0 ≤ smax :=
              le_csSup hSbd (Set.mem_insert_of_mem 0 hkMem)
            apply (mkevalWith_toMK_iff trPred
              (ordLeAt (.b .z) (.b (.s .z)))
              (ordLeAt_wellScoped (bound_zero_pair (d + 1))
                (bound_one_scoped d))
              (toMK_wellScoped (ordLeAt_wellScoped (bound_zero_pair (d + 1))
                (bound_one_scoped d))) A E2 Fin.elim0).mpr
            have hMv : EvalVar (.b (.s .z)) (bound_one_scoped d) A E2 =
                vnNat.{u} smax :=
              evalVar_one_any_arith A kVal (vnNat.{u} smax) senv _
            exact (eval_ordLeAt_nat_iff (bound_zero_pair (d + 1))
              (bound_one_scoped d) A E2 hkv2 hMv).mpr hkLe
          · rw [mkeval_orMK_iff trPred A E1 Fin.elim0]
            rcases hSmaxMem with hzero | hmem
            · left
              apply (mkevalWith_toMK_iff trPred (zeroAt (.b .z))
                (zeroAt_wellScoped (bound_zero_pair d))
                (toMK_wellScoped (zeroAt_wellScoped (bound_zero_pair d)))
                A E1 Fin.elim0).mpr
              apply (eval_zeroAt_any (bound_zero_pair d) A E1).mpr
              rw [evalVar_zero_any_arith]
              rw [show smax = 0 from hzero, vnNat_zero]
            · right
              have hnv1 : EvalVar (liftVar n) (liftVar_wellScoped hn) A E1 =
                  vnNat.{u} n0 := by
                rw [evalVar_liftVar hn A (vnNat.{u} smax) senv]
                exact hnv
              have hkv1 : EvalVar (.b .z) (bound_zero_pair d) A E1 =
                  vnNat.{u} smax := by
                rw [evalVar_zero_any_arith]
              exact (hCiff (liftVar_wellScoped hn) (bound_zero_pair d)
                (hCws (liftVar_wellScoped hn) (bound_zero_pair d)) A E1
                hnv1 hkv1).mpr hmem

end SeventhDay
