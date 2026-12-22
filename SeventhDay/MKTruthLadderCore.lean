/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.MKMirrorDomination
public import SeventhDay.MKValidator

/-!
# Core evaluation lemmas for the MK truth ladder

This file proves the MK counterparts of the mirror-hall evaluation lemmas:
truth-jump unfolding, candidate membership, and the level-independent strict
ladder template.
-/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
set_option linter.style.longLine false
set_option linter.longDeclaration false

/-- The truth-jump interpretation at level `m + 1`. -/
noncomputable def mkTruthSucc (m : ℕ) : ZFSet.{u} → ZFSet.{u} → Prop :=
  fun a v => ∃ ψ : MKFormula, ∃ hvalid : mkValidAtLevel m ψ = true,
    a = mkAstZF.{u} ψ ∧
      MKEval m ψ (mkValidAtLevel_wellScoped hvalid) v Fin.elim0 Fin.elim0

theorem mkeval_toMK_iff (m : ℕ) {ds dc : ℕ} (φ : Formula)
    (hφ : WellScoped ds φ = true)
    {hMK : MKFormula.WellScoped ds dc (Formula.toMK φ) = true}
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) :
    MKEval m (Formula.toMK φ) hMK A senv cenv ↔
      Eval (fun x y : ZFSet.{u} => x ∈ y) φ hφ A senv := by
  cases m with
  | zero => exact mkevalWith_toMK_iff _ φ hφ hMK A senv cenv
  | succ m => exact mkevalWith_toMK_iff _ φ hφ hMK A senv cenv

theorem mkeval_tr_succ_iff (m : ℕ) {ds dc : ℕ} {u v : Var}
    (hu : WellScopedVar ds u = true) (hv : WellScopedVar ds v = true)
    {h : MKFormula.WellScoped ds dc (.tr u v) = true}
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) :
    MKEval (m + 1) (.tr u v) h A senv cenv ↔
      ∃ ψ : MKFormula, ∃ hvalid : mkValidAtLevel m ψ = true,
        EvalVar u hu A senv = mkAstZF.{u} ψ ∧
        MKEval m ψ (mkValidAtLevel_wellScoped hvalid)
          (EvalVar v hv A senv) Fin.elim0 Fin.elim0 := by
  change MKEvalWith (mkTruthSucc m) (.tr u v) h A senv cenv ↔ _
  dsimp only [MKEvalWith]
  have hb : WellScopedVar ds u = true ∧ WellScopedVar ds v = true := by
    simpa only [MKFormula.WellScoped, Bool.and_eq_true] using h
  rw [evalVar_irrel_arith hb.1 hu A senv,
    evalVar_irrel_arith hb.2 hv A senv]
  rfl

theorem mkeval_e_succ_iff (m : ℕ) {ds dc : ℕ} {u v : Var}
    (hu : WellScopedVar ds u = true) (hv : WellScopedVar ds v = true)
    {h : MKFormula.WellScoped ds dc (.e u v) = true}
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) :
    MKEval (m + 1) (.e u v) h A senv cenv ↔
      EvalVar u hu A senv = EvalVar v hv A senv := by
  change MKEvalWith (mkTruthSucc m) (.e u v) h A senv cenv ↔ _
  dsimp only [MKEvalWith]
  have hb : WellScopedVar ds u = true ∧ WellScopedVar ds v = true := by
    simpa only [MKFormula.WellScoped, Bool.and_eq_true] using h
  rw [evalVar_irrel_arith hb.1 hu A senv,
    evalVar_irrel_arith hb.2 hv A senv]

theorem eval_mkAstLenLeAt_nat_any {d : ℕ} {aVar nVar : Var}
    (ha : WellScopedVar d aVar = true) (hn : WellScopedVar d nVar = true)
    {h : WellScoped d (mkAstLenLeAt aVar nVar) = true}
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) {n0 : ℕ}
    (hnv : EvalVar nVar hn A env = vnNat.{u} n0) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (mkAstLenLeAt aVar nVar) h A env ↔
      MKAstLenLeTable (EvalVar aVar ha A env) n0 := by
  have hp : h = mkAstLenLeAt_wellScoped ha hn := Subsingleton.elim _ _
  rw [hp]
  exact eval_mkAstLenLeAt_nat_iff ha hn A env hnv

abbrev mkNamedLeBody (nVar kVar : Var) : MKFormula :=
  andMK
    (Formula.toMK (mkAstLenLeAt (.b .z) (liftVar nVar)))
    (andMK (.tr (.b .z) (liftVar kVar))
      (allMK (impMK (.tr (.b (.s .z)) (.b .z))
        (.e (.b .z) (liftVar (liftVar kVar))))))

abbrev mkNamedLeAt (nVar kVar : Var) : MKFormula :=
  .q (mkNamedLeBody nVar kVar)

theorem mkNamedLeAt_wellScoped {ds dc : ℕ} {nVar kVar : Var}
    (hn : WellScopedVar ds nVar = true) (hk : WellScopedVar ds kVar = true) :
    MKFormula.WellScoped ds dc (mkNamedLeAt nVar kVar) = true := by
  unfold mkNamedLeAt mkNamedLeBody
  change MKFormula.WellScoped (ds + 1) dc
    (.c (Formula.toMK (mkAstLenLeAt (.b .z) (liftVar nVar)))
      (.c (.tr (.b .z) (liftVar kVar))
        (allMK (impMK (.tr (.b (.s .z)) (.b .z))
          (.e (.b .z) (liftVar (liftVar kVar))))))) = true
  apply andMK_wellScoped
  · exact toMK_wellScoped (mkAstLenLeAt_wellScoped (bound_zero_pair ds)
      (liftVar_wellScoped hn))
  apply andMK_wellScoped
  · simp only [MKFormula.WellScoped, Bool.and_eq_true]
    exact ⟨bound_zero_pair ds, liftVar_wellScoped hk⟩
  apply allMK_wellScoped
  apply impMK_wellScoped
  · simp only [MKFormula.WellScoped, Bool.and_eq_true]
    exact ⟨bound_one_scoped ds, bound_zero_pair (ds + 1)⟩
  · simp only [MKFormula.WellScoped, Bool.and_eq_true]
    exact ⟨bound_zero_pair (ds + 1), liftVar_wellScoped (liftVar_wellScoped hk)⟩

theorem eval_mkNamedLeAt_iff (m : ℕ) {d dc : ℕ} {nVar kVar : Var}
    (hn : WellScopedVar d nVar = true) (hk : WellScopedVar d kVar = true)
    (n0 k0 : ℕ) (A : ZFSet.{u}) (senv : Fin d → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop))
    (hnv : EvalVar nVar hn A senv = vnNat.{u} n0)
    (hkv : EvalVar kVar hk A senv = vnNat.{u} k0) :
    MKEval (m + 1) (mkNamedLeAt nVar kVar)
        (mkNamedLeAt_wellScoped hn hk) A senv cenv ↔
      k0 ∈ MKCandidates.{u} m n0 := by
  unfold mkNamedLeAt
  let hQ : MKFormula.WellScoped d dc (.q (mkNamedLeBody nVar kVar)) = true := by
    simpa only [mkNamedLeAt] using mkNamedLeAt_wellScoped hn hk
  change MKEvalWith (mkTruthSucc m) (.q (mkNamedLeBody nVar kVar))
    hQ A senv cenv ↔ k0 ∈ MKCandidates.{u} m n0
  rw [mkeval_q_iff]
  constructor
  · rintro ⟨aVal, hbody⟩
    have hBody : MKFormula.WellScoped (d + 1) dc (mkNamedLeBody nVar kVar) = true := hQ
    change MKEvalWith (mkTruthSucc m) (mkNamedLeBody nVar kVar) hBody A
      (pushEnv aVal senv) cenv at hbody
    unfold mkNamedLeBody at hbody
    rw [mkeval_andMK_iff (mkTruthSucc m) A (pushEnv aVal senv) cenv] at hbody
    rcases hbody with ⟨hLen, hrest⟩
    rw [mkeval_andMK_iff (mkTruthSucc m) A (pushEnv aVal senv) cenv] at hrest
    rcases hrest with ⟨hTr, hUniq⟩
    have hF0 : EvalVar (.b .z) (bound_zero_pair d) A (pushEnv aVal senv) = aVal :=
      evalVar_zero_any_arith A aVal senv _
    have hnv1 : EvalVar (liftVar nVar) (liftVar_wellScoped hn) A
        (pushEnv aVal senv) = vnNat.{u} n0 := by
      rw [evalVar_liftVar hn A aVal senv, hnv]
    rw [mkevalWith_toMK_iff (mkTruthSucc m)
      (mkAstLenLeAt (.b .z) (liftVar nVar))
      (mkAstLenLeAt_wellScoped (bound_zero_pair d) (liftVar_wellScoped hn))
      _ A (pushEnv aVal senv) cenv] at hLen
    rw [eval_mkAstLenLeAt_nat_any (bound_zero_pair d) (liftVar_wellScoped hn)
      A (pushEnv aVal senv) hnv1, hF0] at hLen
    have htrEval := (mkeval_tr_succ_iff m (bound_zero_pair d)
      (liftVar_wellScoped hk) A (pushEnv aVal senv) cenv).mp hTr
    rw [hF0, evalVar_liftVar hk A aVal senv, hkv] at htrEval
    rw [mkeval_allMK_iff (mkTruthSucc m) A (pushEnv aVal senv) cenv] at hUniq
    have hUniqTr : ∀ zVal : ZFSet.{u},
        (∃ ψ : MKFormula, ∃ hvalid : mkValidAtLevel m ψ = true,
          aVal = mkAstZF.{u} ψ ∧
            MKEval m ψ (mkValidAtLevel_wellScoped hvalid) zVal Fin.elim0 Fin.elim0) →
          zVal = vnNat.{u} k0 := by
      intro zVal htr
      have hzImp := hUniq zVal
      rw [mkeval_impMK_iff (mkTruthSucc m) A
        (pushEnv zVal (pushEnv aVal senv)) cenv] at hzImp
      let E2 : Fin (d + 2) → ZFSet.{u} := pushEnv zVal (pushEnv aVal senv)
      have he := hzImp (by
        change MKEvalWith (mkTruthSucc m) (.tr (.b (.s .z)) (.b .z)) _ A E2 cenv
        change MKEval (m + 1) (.tr (.b (.s .z)) (.b .z)) _ A E2 cenv
        apply (mkeval_tr_succ_iff m (bound_one_scoped d)
          (bound_zero_pair (d + 1)) A E2 cenv).mpr
        rw [evalVar_one_any_arith A zVal aVal senv _,
          evalVar_zero_any_arith A zVal (pushEnv aVal senv) _]
        exact htr)
      change MKEval (m + 1) (.e (.b .z) (liftVar (liftVar kVar))) _ A E2 cenv at he
      rw [mkeval_e_succ_iff m (bound_zero_pair (d + 1))
        (liftVar_wellScoped (liftVar_wellScoped hk)) A E2 cenv] at he
      rw [evalVar_zero_any_arith,
        evalVar_lift2_any_arith hk _ A aVal zVal senv, hkv] at he
      exact he
    rcases mkAstLenLeTable_exists_mkAstZF hLen with ⟨φ, hφa, hφlen⟩
    rcases htrEval with ⟨ψ, hvalidψ, hψa, hψk⟩
    have hψφ : ψ = φ := mkAstZF_injective (hψa.symm.trans hφa)
    subst ψ
    refine ⟨φ, hφlen, hvalidψ, ?_⟩
    intro z
    constructor
    · intro hz
      exact hUniqTr z ⟨φ, hvalidψ, hφa, hz⟩
    · intro hz
      subst z
      exact hψk
  · rintro ⟨φ, hφlen, hvalid, htruth⟩
    refine ⟨mkAstZF.{u} φ, ?_⟩
    have hBody : MKFormula.WellScoped (d + 1) dc (mkNamedLeBody nVar kVar) = true := by
      have h := mkNamedLeAt_wellScoped (dc := dc) hn hk
      simpa only [mkNamedLeAt, MKFormula.WellScoped] using h
    change MKEvalWith (mkTruthSucc m) (mkNamedLeBody nVar kVar) hBody A
      (pushEnv (mkAstZF.{u} φ) senv) cenv
    unfold mkNamedLeBody
    rw [mkeval_andMK_iff (mkTruthSucc m) A (pushEnv (mkAstZF.{u} φ) senv) cenv]
    constructor
    · rw [mkevalWith_toMK_iff (mkTruthSucc m)
        (mkAstLenLeAt (.b .z) (liftVar nVar))
        (mkAstLenLeAt_wellScoped (bound_zero_pair d) (liftVar_wellScoped hn))
        _ A (pushEnv (mkAstZF.{u} φ) senv) cenv]
      have hnv1 : EvalVar (liftVar nVar) (liftVar_wellScoped hn) A
          (pushEnv (mkAstZF.{u} φ) senv) = vnNat.{u} n0 := by
        rw [evalVar_liftVar hn A (mkAstZF.{u} φ) senv, hnv]
      rw [eval_mkAstLenLeAt_nat_any (bound_zero_pair d) (liftVar_wellScoped hn)
        A (pushEnv (mkAstZF.{u} φ) senv) hnv1, evalVar_zero_any_arith]
      exact mkAstLenLeTable_complete hφlen
    · rw [mkeval_andMK_iff (mkTruthSucc m) A (pushEnv (mkAstZF.{u} φ) senv) cenv]
      constructor
      · change MKEval (m + 1) (.tr (.b .z) (liftVar kVar)) _ A
          (pushEnv (mkAstZF.{u} φ) senv) cenv
        rw [mkeval_tr_succ_iff m (bound_zero_pair d) (liftVar_wellScoped hk)
          A (pushEnv (mkAstZF.{u} φ) senv) cenv]
        refine ⟨φ, hvalid, rfl, ?_⟩
        rw [evalVar_liftVar hk A (mkAstZF.{u} φ) senv, hkv]
        exact (htruth (vnNat.{u} k0)).mpr rfl
      · rw [mkeval_allMK_iff (mkTruthSucc m) A
          (pushEnv (mkAstZF.{u} φ) senv) cenv]
        intro zVal
        rw [mkeval_impMK_iff (mkTruthSucc m) A
          (pushEnv zVal (pushEnv (mkAstZF.{u} φ) senv)) cenv]
        intro htr
        let E2 : Fin (d + 2) → ZFSet.{u} :=
          pushEnv zVal (pushEnv (mkAstZF.{u} φ) senv)
        have htrws : MKFormula.WellScoped (d + 2) dc
            (.tr (.b (.s .z)) (.b .z)) = true := by
          simp only [MKFormula.WellScoped, Bool.and_eq_true]
          exact ⟨bound_one_scoped d, bound_zero_pair (d + 1)⟩
        have htr' : MKEval (m + 1) (.tr (.b (.s .z)) (.b .z)) htrws A E2 cenv := by
          exact (mkeval_tr_succ_iff m (bound_one_scoped d)
            (bound_zero_pair (d + 1)) A E2 cenv).mpr htr
        rw [mkeval_tr_succ_iff m (bound_one_scoped d)
          (bound_zero_pair (d + 1)) A E2 cenv] at htr'
        rcases htr' with ⟨ψ, hvalidψ, hψa, hψz⟩
        have hφψ : φ = ψ := mkAstZF_injective hψa
        subst ψ
        have hzeq : zVal = vnNat.{u} k0 := (htruth zVal).mp hψz
        have hews : MKFormula.WellScoped (d + 2) dc
            (.e (.b .z) (liftVar (liftVar kVar))) = true := by
          simp only [MKFormula.WellScoped, Bool.and_eq_true]
          exact ⟨bound_zero_pair (d + 1), liftVar_wellScoped (liftVar_wellScoped hk)⟩
        change MKEval (m + 1) (.e (.b .z) (liftVar (liftVar kVar))) hews A E2 cenv
        rw [mkeval_e_succ_iff m (bound_zero_pair (d + 1))
          (liftVar_wellScoped (liftVar_wellScoped hk)) A E2 cenv]
        rw [evalVar_zero_any_arith,
          evalVar_lift2_any_arith hk _ A (mkAstZF.{u} φ) zVal senv, hkv]
        exact hzeq

abbrev mkStepBody (y n : Var) : MKFormula :=
  andMK (Formula.toMK (isFiniteOrdAt (.b .z)))
        (andMK (Formula.toMK (succAt (liftVar y) (.b .z)))
          (andMK
            (allMK (impMK
              (Formula.toMK (isFiniteOrdAt (.b .z)))
              (impMK
                (mkNamedLeAt (liftVar (liftVar n)) (.b .z))
                (Formula.toMK (ordLeAt (.b .z) (.b (.s .z)))))))
            (orMK
              (Formula.toMK (zeroAt (.b .z)))
              (mkNamedLeAt (liftVar n) (.b .z)))))

abbrev mkStepTemplateAt (y n : Var) : MKFormula :=
  andMK (Formula.toMK (isFiniteOrdAt y)) (.q (mkStepBody y n))

theorem mkStepBody_wellScoped {d dc : ℕ} {y n : Var}
    (hy : WellScopedVar d y = true) (hn : WellScopedVar d n = true) :
    MKFormula.WellScoped (d + 1) dc (mkStepBody y n) = true := by
  unfold mkStepBody
  apply andMK_wellScoped
  · exact toMK_wellScoped (isFiniteOrdAt_wellScoped (bound_zero_pair d))
  apply andMK_wellScoped
  · exact toMK_wellScoped
      (succAt_wellScoped (liftVar_wellScoped hy) (bound_zero_pair d))
  apply andMK_wellScoped
  · apply allMK_wellScoped
    apply impMK_wellScoped
    · exact toMK_wellScoped
        (isFiniteOrdAt_wellScoped (bound_zero_pair (d + 1)))
    apply impMK_wellScoped
    · exact mkNamedLeAt_wellScoped (dc := dc)
        (liftVar_wellScoped (liftVar_wellScoped hn))
        (bound_zero_pair (d + 1))
    · exact toMK_wellScoped (ordLeAt_wellScoped (bound_zero_pair (d + 1))
        (bound_one_scoped d))
  · apply orMK_wellScoped
    · exact toMK_wellScoped (zeroAt_wellScoped (bound_zero_pair d))
    · exact mkNamedLeAt_wellScoped (dc := dc)
        (liftVar_wellScoped hn) (bound_zero_pair d)

theorem mkStepTemplateAt_wellScoped {d dc : ℕ} {y n : Var}
    (hy : WellScopedVar d y = true) (hn : WellScopedVar d n = true) :
    MKFormula.WellScoped d dc (mkStepTemplateAt y n) = true := by
  unfold mkStepTemplateAt
  apply andMK_wellScoped
  · exact toMK_wellScoped (isFiniteOrdAt_wellScoped hy)
  · simpa only [mkStepTemplateAt, MKFormula.WellScoped] using
      mkStepBody_wellScoped (d := d) (dc := dc) hy hn

abbrev mkStepTemplate : MKFormula := mkStepTemplateAt .x (.b .z)

theorem mkStepTemplate_wellScoped :
    MKFormula.WellScoped 1 0 mkStepTemplate = true := by
  unfold mkStepTemplate
  exact mkStepTemplateAt_wellScoped rfl (bound_zero_pair 0)

theorem eval_mkStepTemplateAt_forward {d dc : ℕ} {y n : Var}
    (hy : WellScopedVar d y = true) (hn : WellScopedVar d n = true)
    (m n0 : ℕ) (A : ZFSet.{u}) (senv : Fin d → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop))
    (hnv : EvalVar n hn A senv = vnNat.{u} n0) :
    MKEval (m + 1) (mkStepTemplateAt y n)
        (mkStepTemplateAt_wellScoped hy hn) A senv cenv →
      EvalVar y hy A senv = vnNat.{u} (MKHier.{u} m n0) := by
  change MKEvalWith (mkTruthSucc m) (mkStepTemplateAt y n)
    (mkStepTemplateAt_wellScoped hy hn) A senv cenv →
      EvalVar y hy A senv = vnNat.{u} (MKHier.{u} m n0)
  unfold mkStepTemplateAt
  rw [mkeval_andMK_iff (mkTruthSucc m) A senv cenv]
  rintro ⟨hyFin, hQ⟩
  have hyFin' : Eval (fun x y : ZFSet.{u} => x ∈ y)
      (isFiniteOrdAt y) (isFiniteOrdAt_wellScoped hy) A senv :=
    (mkeval_toMK_iff (m + 1) (isFiniteOrdAt y)
      (isFiniteOrdAt_wellScoped hy) A senv cenv).mp hyFin
  rcases (eval_isFiniteOrdAt_any hy A senv).mp hyFin' with ⟨y0, hy0⟩
  rw [mkeval_q_iff (mkTruthSucc m) A senv cenv] at hQ
  rcases hQ with ⟨MVal, hBot⟩
  have hBotE : MKFormula.WellScoped (d + 1) dc (mkStepBody y n) = true :=
    mkStepBody_wellScoped (dc := dc) hy hn
  change MKEvalWith (mkTruthSucc m) (mkStepBody y n) hBotE A
    (pushEnv MVal senv) cenv at hBot
  unfold mkStepBody at hBot
  rw [mkeval_andMK_iff (mkTruthSucc m) A (pushEnv MVal senv) cenv] at hBot
  rcases hBot with ⟨hMFin, hrest1⟩
  rw [mkeval_andMK_iff (mkTruthSucc m) A (pushEnv MVal senv) cenv] at hrest1
  rcases hrest1 with ⟨hSucc, hrest2⟩
  rw [mkeval_andMK_iff (mkTruthSucc m) A (pushEnv MVal senv) cenv] at hrest2
  rcases hrest2 with ⟨hAll, hLast⟩
  have hMFin' : Eval (fun x y : ZFSet.{u} => x ∈ y)
      (isFiniteOrdAt (.b .z))
      (isFiniteOrdAt_wellScoped (bound_zero_pair d)) A (pushEnv MVal senv) :=
    (mkeval_toMK_iff (m + 1) (isFiniteOrdAt (.b .z))
      (isFiniteOrdAt_wellScoped (bound_zero_pair d)) A
      (pushEnv MVal senv) cenv).mp hMFin
  rcases (eval_isFiniteOrdAt_any (bound_zero_pair d) A
    (pushEnv MVal senv)).mp hMFin' with ⟨m0, hMValEq⟩
  rw [evalVar_zero_any_arith] at hMValEq
  subst MVal
  let E1 : Fin (d + 1) → ZFSet.{u} := pushEnv (vnNat.{u} m0) senv
  have hLiftY : EvalVar (liftVar y) (liftVar_wellScoped hy) A E1 =
      vnNat.{u} y0 := by
    rw [evalVar_liftVar hy A (vnNat.{u} m0) senv]
    exact hy0
  have hMVal : EvalVar (.b .z) (bound_zero_pair d) A E1 = vnNat.{u} m0 :=
    evalVar_zero_any_arith A (vnNat.{u} m0) senv _
  have hSucc' : Eval (fun x y : ZFSet.{u} => x ∈ y)
      (succAt (liftVar y) (.b .z))
      (succAt_wellScoped (liftVar_wellScoped hy) (bound_zero_pair d)) A E1 :=
    (mkeval_toMK_iff (m + 1) (succAt (liftVar y) (.b .z))
      (succAt_wellScoped (liftVar_wellScoped hy) (bound_zero_pair d))
      A E1 cenv).mp hSucc
  have hsuccVal := (eval_succAt_any (liftVar_wellScoped hy) (bound_zero_pair d)
    A E1).mp hSucc'
  rw [hLiftY, hMVal, ← vnNat_succ] at hsuccVal
  have hySucc : y0 = m0 + 1 := vnNat_injective hsuccVal
  rw [mkeval_allMK_iff (mkTruthSucc m) A E1 cenv] at hAll
  have hAllBound : ∀ k0 : ℕ, k0 ∈ MKCandidates.{u} m n0 → k0 ≤ m0 := by
    intro k0 hk0
    let E2 : Fin (d + 2) → ZFSet.{u} := pushEnv (vnNat.{u} k0) E1
    have hkImp := hAll (vnNat.{u} k0)
    rw [mkeval_impMK_iff (mkTruthSucc m) A E2 cenv] at hkImp
    have hkFin : MKEval (m + 1) (Formula.toMK (isFiniteOrdAt (.b .z)))
        (toMK_wellScoped (isFiniteOrdAt_wellScoped
          (bound_zero_pair (d + 1)))) A E2 cenv :=
      (mkeval_toMK_iff (m + 1) (isFiniteOrdAt (.b .z))
        (isFiniteOrdAt_wellScoped (bound_zero_pair (d + 1))) A E2 cenv).mpr
        (by
          apply (eval_isFiniteOrdAt_any (bound_zero_pair (d + 1)) A E2).mpr
          refine ⟨k0, ?_⟩
          rw [evalVar_zero_any_arith])
    have hkNamed := hkImp hkFin
    rw [mkeval_impMK_iff (mkTruthSucc m) A E2 cenv] at hkNamed
    have hnv2 : EvalVar (liftVar (liftVar n))
        (liftVar_wellScoped (liftVar_wellScoped hn)) A E2 = vnNat.{u} n0 := by
      rw [evalVar_lift2_any_arith hn _ A (vnNat.{u} m0) (vnNat.{u} k0) senv]
      exact hnv
    have hkv2 : EvalVar (.b .z) (bound_zero_pair (d + 1)) A E2 =
        vnNat.{u} k0 := by
      rw [evalVar_zero_any_arith]
    have hNamedTrue : MKEval (m + 1)
        (mkNamedLeAt (liftVar (liftVar n)) (.b .z))
        (mkNamedLeAt_wellScoped (dc := dc)
          (liftVar_wellScoped (liftVar_wellScoped hn))
          (bound_zero_pair (d + 1))) A E2 cenv :=
      (eval_mkNamedLeAt_iff (dc := dc) m
        (liftVar_wellScoped (liftVar_wellScoped hn))
        (bound_zero_pair (d + 1)) n0 k0 A E2 cenv hnv2 hkv2).mpr hk0
    have hkOrd := hkNamed hNamedTrue
    have hkOrd' : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (ordLeAt (.b .z) (.b (.s .z)))
        (ordLeAt_wellScoped (bound_zero_pair (d + 1)) (bound_one_scoped d))
        A E2 :=
      (mkeval_toMK_iff (m + 1) (ordLeAt (.b .z) (.b (.s .z)))
        (ordLeAt_wellScoped (bound_zero_pair (d + 1)) (bound_one_scoped d))
        A E2 cenv).mp hkOrd
    have hkv : EvalVar (.b .z) (bound_zero_pair (d + 1)) A E2 =
        vnNat.{u} k0 := by
      rw [evalVar_zero_any_arith]
    have hMv : EvalVar (.b (.s .z)) (bound_one_scoped d) A E2 =
        vnNat.{u} m0 :=
      evalVar_one_any_arith A (vnNat.{u} k0) (vnNat.{u} m0) senv _
    exact (eval_ordLeAt_nat_iff (bound_zero_pair (d + 1)) (bound_one_scoped d)
      A E2 hkv hMv).mp hkOrd'
  have hLast' := (mkeval_orMK_iff (mkTruthSucc m) A E1 cenv).mp hLast
  have hMax : m0 = 0 ∨ m0 ∈ MKCandidates.{u} m n0 := by
    rcases hLast' with hz | hnamed
    · left
      have hzEval : Eval (fun x y : ZFSet.{u} => x ∈ y)
          (zeroAt (.b .z)) (zeroAt_wellScoped (bound_zero_pair d)) A E1 :=
        (mkeval_toMK_iff (m + 1) (zeroAt (.b .z))
          (zeroAt_wellScoped (bound_zero_pair d)) A E1 cenv).mp hz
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
      exact (eval_mkNamedLeAt_iff (dc := dc) m
        (liftVar_wellScoped hn) (bound_zero_pair d) n0 m0 A E1 cenv
        hnv1 hkv1).mp hnamed
  have hSup : sSup (insert 0 (MKCandidates.{u} m n0)) = m0 := by
    apply le_antisymm
    · apply csSup_le (mkHierSet_nonempty m n0)
      intro a ha
      rcases ha with rfl | haC
      · omega
      · exact hAllBound a haC
    · rcases hMax with h0 | hm
      · rw [h0]
        exact le_csSup (mkHierSet_bddAbove m n0) (Set.mem_insert 0 _)
      · exact le_csSup (mkHierSet_bddAbove m n0) (Set.mem_insert_of_mem 0 hm)
  rw [hy0]
  have hyFinal : y0 = 1 + m0 := by omega
  rw [hyFinal]
  unfold MKHier
  rw [hSup]

theorem eval_mkStepTemplateAt_complete {d dc : ℕ} {y n : Var}
    (hy : WellScopedVar d y = true) (hn : WellScopedVar d n = true)
    (m n0 : ℕ) (A : ZFSet.{u}) (senv : Fin d → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop))
    (hnv : EvalVar n hn A senv = vnNat.{u} n0)
    (hyVal : EvalVar y hy A senv = vnNat.{u} (MKHier.{u} m n0)) :
    MKEval (m + 1) (mkStepTemplateAt y n)
      (mkStepTemplateAt_wellScoped hy hn) A senv cenv := by
  change MKEvalWith (mkTruthSucc m) (mkStepTemplateAt y n)
    (mkStepTemplateAt_wellScoped hy hn) A senv cenv
  unfold mkStepTemplateAt
  rw [mkeval_andMK_iff (mkTruthSucc m) A senv cenv]
  constructor
  · apply (mkeval_toMK_iff (m + 1) (isFiniteOrdAt y)
      (isFiniteOrdAt_wellScoped hy) A senv cenv).mpr
    apply (eval_isFiniteOrdAt_any hy A senv).mpr
    exact ⟨MKHier.{u} m n0, hyVal⟩
  · let C := MKCandidates.{u} m n0
    let S := insert 0 C
    let smax := sSup S
    have hSnon : S.Nonempty := mkHierSet_nonempty m n0
    have hSbd : BddAbove S := mkHierSet_bddAbove m n0
    have hSmaxMem : smax ∈ S := Nat.sSup_mem hSnon hSbd
    have hMaxBound : ∀ a ∈ C, a ≤ smax := fun a ha =>
      le_csSup hSbd (Set.mem_insert_of_mem 0 ha)
    let E1 : Fin (d + 1) → ZFSet.{u} := pushEnv (vnNat.{u} smax) senv
    rw [mkeval_q_iff (mkTruthSucc m) A senv cenv]
    refine ⟨vnNat.{u} smax, ?_⟩
    have hBotE : MKFormula.WellScoped (d + 1) dc (mkStepBody y n) = true :=
      mkStepBody_wellScoped (dc := dc) hy hn
    change MKEvalWith (mkTruthSucc m) (mkStepBody y n) hBotE A E1 cenv
    unfold mkStepBody
    rw [mkeval_andMK_iff (mkTruthSucc m) A E1 cenv]
    constructor
    · apply (mkeval_toMK_iff (m + 1) (isFiniteOrdAt (.b .z))
        (isFiniteOrdAt_wellScoped (bound_zero_pair d)) A E1 cenv).mpr
      apply (eval_isFiniteOrdAt_any (bound_zero_pair d) A E1).mpr
      exact ⟨smax, by rw [evalVar_zero_any_arith]⟩
    · rw [mkeval_andMK_iff (mkTruthSucc m) A E1 cenv]
      constructor
      · apply (mkeval_toMK_iff (m + 1)
          (succAt (liftVar y) (.b .z))
          (succAt_wellScoped (liftVar_wellScoped hy) (bound_zero_pair d))
          A E1 cenv).mpr
        apply (eval_succAt_any (liftVar_wellScoped hy) (bound_zero_pair d)
          A E1).mpr
        rw [evalVar_liftVar hy A (vnNat.{u} smax) senv, hyVal,
          evalVar_zero_any_arith]
        unfold MKHier
        rw [← vnNat_succ]
        congr 1
        dsimp only [smax, S, C]
        omega
      · rw [mkeval_andMK_iff (mkTruthSucc m) A E1 cenv]
        constructor
        · rw [mkeval_allMK_iff (mkTruthSucc m) A E1 cenv]
          intro kVal
          let E2 : Fin (d + 2) → ZFSet.{u} :=
            pushEnv kVal (pushEnv (vnNat.{u} smax) senv)
          rw [mkeval_impMK_iff (mkTruthSucc m) A E2 cenv]
          intro hkFinJump
          rw [mkeval_impMK_iff (mkTruthSucc m) A E2 cenv]
          intro hkNamedJump
          have hkFinEval : Eval (fun x y : ZFSet.{u} => x ∈ y)
              (isFiniteOrdAt (.b .z))
              (isFiniteOrdAt_wellScoped (bound_zero_pair (d + 1))) A E2 :=
            (mkeval_toMK_iff (m + 1) (isFiniteOrdAt (.b .z))
              (isFiniteOrdAt_wellScoped (bound_zero_pair (d + 1)))
              A E2 cenv).mp hkFinJump
          rcases (eval_isFiniteOrdAt_any (bound_zero_pair (d + 1)) A E2).mp
            hkFinEval with ⟨k0, hk0⟩
          rw [evalVar_zero_any_arith] at hk0
          have hkv2 : EvalVar (.b .z) (bound_zero_pair (d + 1)) A E2 =
              vnNat.{u} k0 := by
            rw [evalVar_zero_any_arith]
            exact hk0
          have hnv2 : EvalVar (liftVar (liftVar n))
              (liftVar_wellScoped (liftVar_wellScoped hn)) A E2 = vnNat.{u} n0 := by
            rw [evalVar_lift2_any_arith hn _ A (vnNat.{u} smax) kVal senv]
            exact hnv
          have hkMem : k0 ∈ C :=
            (eval_mkNamedLeAt_iff (dc := dc) m
              (liftVar_wellScoped (liftVar_wellScoped hn))
              (bound_zero_pair (d + 1)) n0 k0 A E2 cenv hnv2 hkv2).mp hkNamedJump
          have hkLe : k0 ≤ smax := hMaxBound k0 hkMem
          apply (mkeval_toMK_iff (m + 1)
            (ordLeAt (.b .z) (.b (.s .z)))
            (ordLeAt_wellScoped (bound_zero_pair (d + 1))
              (bound_one_scoped d)) A E2 cenv).mpr
          have hMv : EvalVar (.b (.s .z)) (bound_one_scoped d) A E2 =
              vnNat.{u} smax :=
            evalVar_one_any_arith A kVal (vnNat.{u} smax) senv _
          exact (eval_ordLeAt_nat_iff (bound_zero_pair (d + 1))
            (bound_one_scoped d) A E2 hkv2 hMv).mpr hkLe
        · rw [mkeval_orMK_iff (mkTruthSucc m) A E1 cenv]
          rcases hSmaxMem with hzero | hmem
          · left
            apply (mkeval_toMK_iff (m + 1) (zeroAt (.b .z))
              (zeroAt_wellScoped (bound_zero_pair d)) A E1 cenv).mpr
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
            exact (eval_mkNamedLeAt_iff (dc := dc) m
              (liftVar_wellScoped hn) (bound_zero_pair d) n0 smax A E1 cenv
              hnv1 hkv1).mpr hmem

end SeventhDay
