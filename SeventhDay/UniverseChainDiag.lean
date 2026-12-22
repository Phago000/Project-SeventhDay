/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.UniverseChainTr
public import SeventhDay.MKTruthLadderCore

/-! Semantic reduction of universal candidates and the diagonal template. -/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.style.longLine false
set_option linter.longDeclaration false

theorem diag_evalVar_db4_0 {d : ℕ} (a e dv J q : ZFSet.{u})
    (senv : Fin d → ZFSet.{u})
    (hv : WellScopedVar (d + 4) (.b .z) = true) :
    EvalVar (.b .z) hv a
      (pushEnv e (pushEnv dv (pushEnv J (pushEnv q senv)))) = e :=
  evalVar_zero_any_arith a e (pushEnv dv (pushEnv J (pushEnv q senv))) hv

theorem diag_evalVar_db4_1 {d : ℕ} (a e dv J q : ZFSet.{u})
    (senv : Fin d → ZFSet.{u})
    (hv : WellScopedVar (d + 4) (.b (.s .z)) = true) :
    EvalVar (.b (.s .z)) hv a
      (pushEnv e (pushEnv dv (pushEnv J (pushEnv q senv)))) = dv := by
  rw [evalVar_bound_under_push_arith (d := d + 3) (i := .z)
    a e (pushEnv dv (pushEnv J (pushEnv q senv)))
    (hv := bound_of_lt (d := d + 3) (k := 0) (by omega)) (hv' := hv)]
  exact evalVar_zero_any_arith a dv (pushEnv J (pushEnv q senv))
    (bound_of_lt (d := d + 2) (k := 0) (by omega))

theorem diag_evalVar_db4_2 {d : ℕ} (a e dv J q : ZFSet.{u})
    (senv : Fin d → ZFSet.{u})
    (hv : WellScopedVar (d + 4) (.b (.s (.s .z))) = true) :
    EvalVar (.b (.s (.s .z))) hv a
      (pushEnv e (pushEnv dv (pushEnv J (pushEnv q senv)))) = J := by
  rw [evalVar_bound_under_push_arith (d := d + 3) (i := .s .z)
    a e (pushEnv dv (pushEnv J (pushEnv q senv)))
    (hv := bound_of_lt (d := d + 3) (k := 1) (by omega)) (hv' := hv)]
  rw [evalVar_bound_under_push_arith (d := d + 2) (i := .z)
    a dv (pushEnv J (pushEnv q senv))
    (hv := bound_of_lt (d := d + 2) (k := 0) (by omega))
    (hv' := bound_of_lt (d := d + 3) (k := 1) (by omega))]
  exact evalVar_zero_any_arith a J (pushEnv q senv)
    (bound_of_lt (d := d + 1) (k := 0) (by omega))

theorem diag_evalVar_db4_3 {d : ℕ} (a e dv J q : ZFSet.{u})
    (senv : Fin d → ZFSet.{u})
    (hv : WellScopedVar (d + 4) (.b (.s (.s (.s .z)))) = true) :
    EvalVar (.b (.s (.s (.s .z)))) hv a
      (pushEnv e (pushEnv dv (pushEnv J (pushEnv q senv)))) = q := by
  rw [evalVar_bound_under_push_arith (d := d + 3) (i := .s (.s .z))
    a e (pushEnv dv (pushEnv J (pushEnv q senv)))
    (hv := bound_of_lt (d := d + 3) (k := 2) (by omega)) (hv' := hv)]
  rw [evalVar_bound_under_push_arith (d := d + 2) (i := .s .z)
    a dv (pushEnv J (pushEnv q senv))
    (hv := bound_of_lt (d := d + 2) (k := 1) (by omega))
    (hv' := bound_of_lt (d := d + 3) (k := 2) (by omega))]
  rw [evalVar_bound_under_push_arith (d := d + 1) (i := .z)
    a J (pushEnv q senv)
    (hv := bound_of_lt (d := d + 1) (k := 0) (by omega))
    (hv' := bound_of_lt (d := d + 2) (k := 1) (by omega))]
  exact evalVar_zero_any_arith a q senv
    (bound_of_lt (d := d + 1) (k := 0) (by omega))

theorem mkevalWith_uniNamedAt_iff
    (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {T_idx : Index} {aVar valVar : Var}
    (ha : WellScopedVar ds aVar = true)
    (hv : WellScopedVar ds valVar = true) (hT : T_idx.toNat < dc)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped ds dc (uniNamedAt T_idx aVar valVar) = true} :
    MKEvalWith trPred (uniNamedAt T_idx aVar valVar) h A senv cenv ↔
      cenv ⟨T_idx.toNat, hT⟩
        (SetSatTuple.{u} (EvalVar aVar ha A senv) 0 0
          (EvalVar valVar hv A senv) (∅ : ZFSet.{u}) (∅ : ZFSet.{u})) := by
  unfold uniNamedAt at h ⊢
  dsimp only [MKEvalWith] at h ⊢
  constructor
  · rintro ⟨q, J, dv, e, htuple, hzJ, hzdv, hpair, hS⟩
    have hb0 : WellScopedVar (ds + 4) (.b .z) = true :=
      bound_of_lt (d := ds + 4) (k := 0) (by omega)
    have hb1 : WellScopedVar (ds + 4) (.b (.s .z)) = true :=
      bound_of_lt (d := ds + 4) (k := 1) (by omega)
    have hb2 : WellScopedVar (ds + 4) (.b (.s (.s .z))) = true :=
      bound_of_lt (d := ds + 4) (k := 2) (by omega)
    have hb3 : WellScopedVar (ds + 4) (.b (.s (.s (.s .z)))) = true :=
      bound_of_lt (d := ds + 4) (k := 3) (by omega)
    let henv := pushEnv e (pushEnv dv (pushEnv J (pushEnv q senv)))
    have htE := (mkevalWith_toMK_iff trPred
      (towerTupleAtF (dbVar 3) (dbVar 2) (liftVarPow 4 aVar) (dbVar 1)
        (liftVarPow 4 valVar) (dbVar 0))
      (towerTupleAtF_wellScoped hb3 hb2 (liftVarPow_wellScoped ha 4)
        hb1 (liftVarPow_wellScoped hv 4) hb0)
      (toMK_wellScoped (towerTupleAtF_wellScoped hb3 hb2
        (liftVarPow_wellScoped ha 4) hb1 (liftVarPow_wellScoped hv 4) hb0))
      A henv Fin.elim0).mp htuple
    have ht := (eval_towerTupleAtF_iff hb3 hb2 (liftVarPow_wellScoped ha 4)
      hb1 (liftVarPow_wellScoped hv 4) hb0 A henv).mp htE
    rw [evalVar_liftVarPow4_any ha _ A q J dv e senv,
      evalVar_liftVarPow4_any hv _ A q J dv e senv] at ht
    have hJ0 : J = (∅ : ZFSet.{u}) := by
      have hzJE := (mkevalWith_toMK_iff trPred (zeroAt (dbVar 2))
        (zeroAt_wellScoped hb2) (toMK_wellScoped (zeroAt_wellScoped hb2))
        A henv Fin.elim0).mp hzJ
      have h := (eval_zeroAt_any hb2 A henv).mp hzJE
      rw [diag_evalVar_db4_2] at h
      exact h
    have hdv0 : dv = (∅ : ZFSet.{u}) := by
      have hzdvE := (mkevalWith_toMK_iff trPred (zeroAt (dbVar 1))
        (zeroAt_wellScoped hb1) (toMK_wellScoped (zeroAt_wellScoped hb1))
        A henv Fin.elim0).mp hzdv
      have h := (eval_zeroAt_any hb1 A henv).mp hzdvE
      rw [diag_evalVar_db4_1] at h
      exact h
    have hpE := (mkevalWith_toMK_iff trPred
      (isPairAt (dbVar 0) (dbVar 1) (dbVar 2))
      (isPairAt_wellScoped hb0 hb1 hb2)
      (toMK_wellScoped (isPairAt_wellScoped hb0 hb1 hb2))
      A henv Fin.elim0).mp hpair
    have hp := (eval_isPairAt_any hb0 hb1 hb2 A henv).mp hpE
    rw [diag_evalVar_db4_1, diag_evalVar_db4_2] at hp
    have he0 : e = ZFSet.pair (∅ : ZFSet.{u}) (∅ : ZFSet.{u}) := by
      have h0 := evalVar_zero_any_arith A e (pushEnv dv (pushEnv J (pushEnv q senv))) hb0
      rw [hp, hdv0, hJ0] at h0
      exact h0.symm
    dsimp only [MKEvalWith] at hS
    change cenv ⟨T_idx.toNat, hT⟩
      (EvalVar (.b (.s (.s (.s .z)))) hb3 A
        (pushEnv e (pushEnv dv (pushEnv J (pushEnv q senv))))) at hS
    rw [diag_evalVar_db4_3] at hS
    rw [diag_evalVar_db4_3, diag_evalVar_db4_2, diag_evalVar_db4_1,
      evalVar_zero_any_arith A e _ hb0] at ht
    rw [hJ0, hdv0, he0] at ht
    subst J
    subst dv
    subst e
    unfold SetSatTuple
    simp only [vnNat_zero]
    rw [← ht]
    exact hS
  · intro hS
    let aVal := EvalVar aVar ha A senv
    let valVal := EvalVar valVar hv A senv
    let q := SetSatTuple.{u} aVal 0 0 valVal (∅ : ZFSet.{u}) (∅ : ZFSet.{u})
    have hb0 : WellScopedVar (ds + 4) (.b .z) = true :=
      bound_of_lt (d := ds + 4) (k := 0) (by omega)
    have hb1 : WellScopedVar (ds + 4) (.b (.s .z)) = true :=
      bound_of_lt (d := ds + 4) (k := 1) (by omega)
    have hb2 : WellScopedVar (ds + 4) (.b (.s (.s .z))) = true :=
      bound_of_lt (d := ds + 4) (k := 2) (by omega)
    have hb3 : WellScopedVar (ds + 4) (.b (.s (.s (.s .z)))) = true :=
      bound_of_lt (d := ds + 4) (k := 3) (by omega)
    refine ⟨q, ∅, ∅, ZFSet.pair (∅ : ZFSet.{u}) (∅ : ZFSet.{u}), ?_, ?_, ?_, ?_, ?_⟩
    · let henv := pushEnv (ZFSet.pair (∅ : ZFSet.{u}) (∅ : ZFSet.{u}))
        (pushEnv (∅ : ZFSet.{u}) (pushEnv (∅ : ZFSet.{u}) (pushEnv q senv)))
      apply (mkevalWith_toMK_iff trPred
        (towerTupleAtF (dbVar 3) (dbVar 2) (liftVarPow 4 aVar) (dbVar 1)
          (liftVarPow 4 valVar) (dbVar 0))
        (towerTupleAtF_wellScoped hb3 hb2 (liftVarPow_wellScoped ha 4)
          hb1 (liftVarPow_wellScoped hv 4) hb0)
        (toMK_wellScoped (towerTupleAtF_wellScoped hb3 hb2
          (liftVarPow_wellScoped ha 4) hb1 (liftVarPow_wellScoped hv 4) hb0))
        A henv Fin.elim0).mpr
      apply (eval_towerTupleAtF_iff hb3 hb2 (liftVarPow_wellScoped ha 4)
        hb1 (liftVarPow_wellScoped hv 4) hb0 A henv).mpr
      rw [evalVar_liftVarPow4_any ha _ A q ∅ ∅ _ senv,
        evalVar_liftVarPow4_any hv _ A q ∅ ∅ _ senv]
      rw [diag_evalVar_db4_3, diag_evalVar_db4_2, diag_evalVar_db4_1]
      have he : EvalVar (.b .z) hb0 A henv =
          ZFSet.pair (∅ : ZFSet.{u}) (∅ : ZFSet.{u}) :=
        evalVar_zero_any_arith A _ _ hb0
      rw [he]
      simp only [q, SetSatTuple, vnNat_zero, aVal, valVal]
    · apply (mkevalWith_toMK_iff trPred (zeroAt (dbVar 2))
        (zeroAt_wellScoped hb2) (toMK_wellScoped (zeroAt_wellScoped hb2))
        A _ Fin.elim0).mpr
      apply (eval_zeroAt_any hb2 A _).mpr
      rw [diag_evalVar_db4_2]
    · apply (mkevalWith_toMK_iff trPred (zeroAt (dbVar 1))
        (zeroAt_wellScoped hb1) (toMK_wellScoped (zeroAt_wellScoped hb1))
        A _ Fin.elim0).mpr
      apply (eval_zeroAt_any hb1 A _).mpr
      rw [diag_evalVar_db4_1]
    · apply (mkevalWith_toMK_iff trPred
        (isPairAt (dbVar 0) (dbVar 1) (dbVar 2))
        (isPairAt_wellScoped hb0 hb1 hb2)
        (toMK_wellScoped (isPairAt_wellScoped hb0 hb1 hb2))
        A _ Fin.elim0).mpr
      apply (eval_isPairAt_any hb0 hb1 hb2 A _).mpr
      rw [evalVar_zero_any_arith, diag_evalVar_db4_1, diag_evalVar_db4_2]
    · dsimp only [MKEvalWith]
      exact hS

theorem mkevalWith_allClassMK_iff
    (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {φ : MKFormula}
    (h : MKFormula.WellScoped ds dc (allClassMK φ) = true)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) :
    MKEvalWith trPred (allClassMK φ) h A senv cenv ↔
      ∀ X : ZFSet.{u} → Prop, MKEvalWith trPred φ
        (by simpa only [allClassMK, MKFormula.WellScoped] using h)
        A senv (pushClassEnv X cenv) := by
  unfold allClassMK at h ⊢
  dsimp only [MKEvalWith] at h ⊢
  constructor
  · intro hn X
    by_contra hx
    exact hn ⟨X, hx⟩
  · intro hh hx
    rcases hx with ⟨X, hX⟩
    exact hX (hh X)

theorem mkevalWith_uniCandidateAt_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {T_idx : Index} {nVar cVar : Var}
    (hn : WellScopedVar ds nVar = true)
    (hc : WellScopedVar ds cVar = true) (hT : T_idx.toNat < dc)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) {n0 : ℕ}
    (hnv : EvalVar nVar hn A senv = vnNat.{u} n0)
    {h : MKFormula.WellScoped ds dc (uniCandidateAt T_idx nVar cVar) = true} :
    MKEvalWith trPred (uniCandidateAt T_idx nVar cVar) h A senv cenv ↔
      ∃ a : ZFSet.{u}, MKAstLenLeTable.{u} a n0 ∧
        ∀ k : ZFSet.{u}, cenv ⟨T_idx.toNat, hT⟩
            (SetSatTuple.{u} a 0 0 k (∅ : ZFSet.{u}) (∅ : ZFSet.{u})) ↔
          k = EvalVar cVar hc A senv := by
  have hbodyW : MKFormula.WellScoped (ds + 1) dc
      (andMK (Formula.toMK (mkAstLenLeAt (dbVar 0) (liftVar nVar)))
        (allMK (iffMK
          (uniNamedAt T_idx (liftVar (dbVar 0)) (dbVar 0))
          (.e (dbVar 0) (liftVarPow 2 cVar))))) = true := by
    simpa only [uniCandidateAt, MKFormula.WellScoped] using h
  unfold uniCandidateAt at h ⊢
  dsimp only [MKEvalWith] at h ⊢
  constructor
  · rintro ⟨a, hbody⟩
    have hbody' : MKEvalWith trPred
        (andMK (Formula.toMK (mkAstLenLeAt (dbVar 0) (liftVar nVar)))
          (allMK (iffMK
            (uniNamedAt T_idx (liftVar (dbVar 0)) (dbVar 0))
            (.e (dbVar 0) (liftVarPow 2 cVar))))) hbodyW
        A (pushEnv a senv) cenv :=
      (mkevalWith_proof_irrel trPred _ _ hbodyW A _ _).mp hbody
    rw [mkeval_andMK_iff trPred A (pushEnv a senv) cenv] at hbody'
    rcases hbody' with ⟨hlen, hall⟩
    have hb0 : WellScopedVar (ds + 1) (dbVar 0) = true :=
      bound_of_lt (d := ds + 1) (k := 0) (by omega)
    have hnL : WellScopedVar (ds + 1) (liftVar nVar) = true :=
      liftVar_wellScoped hn
    have hnvL : EvalVar (liftVar nVar) hnL A (pushEnv a senv) = vnNat.{u} n0 := by
      rw [evalVar_liftVar hn A a senv, hnv]
    have hlenE := (mkevalWith_toMK_iff trPred
      (mkAstLenLeAt (dbVar 0) (liftVar nVar))
      (mkAstLenLeAt_wellScoped hb0 hnL)
      (toMK_wellScoped (mkAstLenLeAt_wellScoped hb0 hnL))
      A (pushEnv a senv) cenv).mp hlen
    have hlenT := (eval_mkAstLenLeAt_nat_any hb0 hnL A (pushEnv a senv)
      (n0 := n0) hnvL).mp hlenE
    refine ⟨a, hlenT, ?_⟩
    rw [mkeval_allMK_iff trPred A (pushEnv a senv) cenv] at hall
    intro k
    have hk := hall k
    have hb0s : WellScopedVar (ds + 1) (dbVar 0) = true := hb0
    have hb02 : WellScopedVar (ds + 2) (dbVar 0) = true :=
      bound_of_lt (d := ds + 2) (k := 0) (by omega)
    have hliftA : WellScopedVar (ds + 2) (liftVar (dbVar 0)) = true :=
      liftVar_wellScoped hb0
    have hUni := uniNamedAt_wellScoped (T_idx := T_idx)
      (aVar := liftVar (dbVar 0)) (valVar := dbVar 0) hliftA hb02 hT
    have hEqW : MKFormula.WellScoped (ds + 2) dc
        (.e (dbVar 0) (liftVarPow 2 cVar)) = true := by
      simp only [MKFormula.WellScoped, Bool.and_eq_true]
      exact ⟨hb02, liftVarPow_wellScoped hc 2⟩
    rw [mkeval_iffMK_iff trPred hUni hEqW A
      (pushEnv k (pushEnv a senv)) cenv] at hk
    rw [mkevalWith_uniNamedAt_iff trPred hliftA hb02 hT
      A (pushEnv k (pushEnv a senv)) cenv] at hk
    rw [evalVar_liftVar hb0 A k (pushEnv a senv)] at hk
    dsimp only [MKEvalWith] at hk
    change cenv ⟨T_idx.toNat, hT⟩
      (SetSatTuple (EvalVar (.b .z) hb0 A (pushEnv a senv)) 0 0
        (EvalVar (.b .z) hb02 A (pushEnv k (pushEnv a senv)))
        (∅ : ZFSet.{u}) (∅ : ZFSet.{u})) ↔
      EvalVar (.b .z) hb02 A (pushEnv k (pushEnv a senv)) =
        EvalVar (liftVarPow 2 cVar) (liftVarPow_wellScoped hc 2)
          A (pushEnv k (pushEnv a senv)) at hk
    rw [evalVar_zero_any_arith (d := ds) A a senv hb0,
      evalVar_zero_any_arith (d := ds + 1) A k (pushEnv a senv) hb02,
      evalVar_liftVarPow2_any (d := ds) hc (liftVarPow_wellScoped hc 2)
        A a k senv] at hk
    exact hk
  · rintro ⟨a, hlenT, hname⟩
    refine ⟨a, ?_⟩
    apply (mkevalWith_proof_irrel trPred _ _ hbodyW A _ _).mpr
    rw [mkeval_andMK_iff trPred A (pushEnv a senv) cenv]
    constructor
    · have hb0 : WellScopedVar (ds + 1) (dbVar 0) = true :=
        bound_of_lt (d := ds + 1) (k := 0) (by omega)
      have hnL : WellScopedVar (ds + 1) (liftVar nVar) = true :=
        liftVar_wellScoped hn
      have hnvL : EvalVar (liftVar nVar) hnL A (pushEnv a senv) = vnNat.{u} n0 := by
        rw [evalVar_liftVar hn A a senv, hnv]
      apply (mkevalWith_toMK_iff trPred
        (mkAstLenLeAt (dbVar 0) (liftVar nVar))
        (mkAstLenLeAt_wellScoped hb0 hnL)
        (toMK_wellScoped (mkAstLenLeAt_wellScoped hb0 hnL))
        A (pushEnv a senv) cenv).mpr
      apply (eval_mkAstLenLeAt_nat_any hb0 hnL A (pushEnv a senv)
        (n0 := n0) hnvL).mpr
      exact hlenT
    · rw [mkeval_allMK_iff trPred A (pushEnv a senv) cenv]
      intro k
      have hb0 : WellScopedVar (ds + 1) (dbVar 0) = true :=
        bound_of_lt (d := ds + 1) (k := 0) (by omega)
      have hb02 : WellScopedVar (ds + 2) (dbVar 0) = true :=
        bound_of_lt (d := ds + 2) (k := 0) (by omega)
      have hliftA : WellScopedVar (ds + 2) (liftVar (dbVar 0)) = true :=
        liftVar_wellScoped hb0
      have hUni := uniNamedAt_wellScoped (T_idx := T_idx)
        (aVar := liftVar (dbVar 0)) (valVar := dbVar 0) hliftA hb02 hT
      have hEqW : MKFormula.WellScoped (ds + 2) dc
          (.e (dbVar 0) (liftVarPow 2 cVar)) = true := by
        simp only [MKFormula.WellScoped, Bool.and_eq_true]
        exact ⟨hb02, liftVarPow_wellScoped hc 2⟩
      change MKEvalWith trPred
        (iffMK (uniNamedAt T_idx (liftVar (dbVar 0)) (dbVar 0))
          (.e (dbVar 0) (liftVarPow 2 cVar))) (iffMK_wellScoped hUni hEqW)
        A (pushEnv k (pushEnv a senv)) cenv
      rw [mkeval_iffMK_iff trPred hUni hEqW A
        (pushEnv k (pushEnv a senv)) cenv]
      rw [mkevalWith_uniNamedAt_iff trPred hliftA hb02 hT A
        (pushEnv k (pushEnv a senv)) cenv]
      rw [evalVar_liftVar hb0 A k (pushEnv a senv)]
      dsimp only [MKEvalWith]
      change cenv ⟨T_idx.toNat, hT⟩
        (SetSatTuple (EvalVar (.b .z) hb0 A (pushEnv a senv)) 0 0
          (EvalVar (.b .z) hb02 A (pushEnv k (pushEnv a senv)))
          (∅ : ZFSet.{u}) (∅ : ZFSet.{u})) ↔
        EvalVar (.b .z) hb02 A (pushEnv k (pushEnv a senv)) =
          EvalVar (liftVarPow 2 cVar) (liftVarPow_wellScoped hc 2)
            A (pushEnv k (pushEnv a senv))
      rw [evalVar_zero_any_arith (d := ds) A a senv hb0,
        evalVar_zero_any_arith (d := ds + 1) A k (pushEnv a senv) hb02,
        evalVar_liftVarPow2_any (d := ds) hc (liftVarPow_wellScoped hc 2)
          A a k senv]
      exact hname k

private theorem pushClassEnv_zero {dc : ℕ} (X : ZFSet.{u} → Prop)
    (cenv : Fin dc → (ZFSet.{u} → Prop)) :
    pushClassEnv X cenv ⟨0, Nat.succ_pos dc⟩ = X := by
  have hfin : (⟨0, Nat.succ_pos dc⟩ : Fin (dc + 1)) = (0 : Fin (dc + 1)) := by
    apply Fin.ext
    rfl
  rw [hfin]
  exact Fin.cases_zero

theorem mkevalWith_universalCandidateAt_iff
    (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {nVar cVar uVar : Var}
    (hn : WellScopedVar ds nVar = true)
    (hc : WellScopedVar ds cVar = true)
    (hu : WellScopedVar ds uVar = true)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) {n0 : ℕ}
    (hnv : EvalVar nVar hn A senv = vnNat.{u} n0)
    {h : MKFormula.WellScoped ds dc
      (universalCandidateAt nVar cVar uVar) = true} :
    MKEvalWith trPred (universalCandidateAt nVar cVar uVar) h A senv cenv ↔
      ∀ X : ZFSet.{u} → Prop, SetSatAxioms (EvalVar uVar hu A senv) X →
        ∃ a : ZFSet.{u}, MKAstLenLeTable.{u} a n0 ∧
          ∀ k : ZFSet.{u}, X
            (SetSatTuple.{u} a 0 0 k (∅ : ZFSet.{u}) (∅ : ZFSet.{u})) ↔
              k = EvalVar cVar hc A senv := by
  unfold universalCandidateAt at h ⊢
  rw [mkevalWith_allClassMK_iff trPred h A senv cenv]
  constructor
  · intro H X hX
    have hAll := H X
    rw [mkeval_impMK_iff trPred A senv (pushClassEnv X cenv)] at hAll
    have hSat := (mkeval_isSetSatClassAt_iff trPred (T_idx := .z)
      (ds := ds) (dc := dc + 1) (by simp) (EvalVar uVar hu A senv)
      senv (pushClassEnv X cenv) (h := isSetSatClassAt_wellScoped (T_idx := .z) (by simp))).mpr
      (by simpa only [Index.toNat_z, pushClassEnv_zero] using hX)
    have hAnt := (mkevalWith_substXMK_iff trPred (v := uVar)
      (k := ds) (n := ds) (dc := dc + 1) hu (le_refl ds)
      (isSetSatClassAt_wellScoped (T_idx := .z) (by simp))
      A senv senv (pushClassEnv X cenv) (fun _ => rfl)).mpr hSat
    have hCand := hAll hAnt
    simpa only [Index.toNat_z, pushClassEnv_zero] using
      (mkevalWith_uniCandidateAt_iff trPred (dc := dc + 1)
        (T_idx := .z) hn hc (by simp) A senv (pushClassEnv X cenv)
        (hnv := hnv)).mp hCand
  · intro H X
    rw [mkeval_impMK_iff trPred A senv (pushClassEnv X cenv)]
    intro hAnt
    have hSat := (mkevalWith_substXMK_iff trPred (v := uVar)
      (k := ds) (n := ds) (dc := dc + 1) hu (le_refl ds)
      (isSetSatClassAt_wellScoped (T_idx := .z) (by simp))
      A senv senv (pushClassEnv X cenv) (fun _ => rfl)).mp hAnt
    have hX : SetSatAxioms (EvalVar uVar hu A senv) X := by
      have hE := (mkeval_isSetSatClassAt_iff trPred (T_idx := .z)
        (ds := ds) (dc := dc + 1) (by simp) (EvalVar uVar hu A senv)
        senv (pushClassEnv X cenv)).mp hSat
      simpa only [Index.toNat_z, pushClassEnv_zero] using hE
    have hCand := (mkevalWith_uniCandidateAt_iff trPred (dc := dc + 1)
      (T_idx := .z) hn hc (by simp) A senv (pushClassEnv X cenv)
      (hnv := hnv) (h := uniCandidateAt_wellScoped hn hc (by simp))).mpr
      (by simpa only [Index.toNat_z, pushClassEnv_zero] using H X hX)
    simpa only [Index.toNat_z, pushClassEnv_zero] using hCand

theorem mem_universalChainCandidates_iff
    (U : ℕ → ZFSet.{u}) (n0 r : ℕ) :
    r ∈ universalChainCandidates.{u} U n0 ↔
      ∃ k0 : ℕ, k0 ≤ n0 ∧ ∀ X : ZFSet.{u} → Prop,
        SetSatAxioms (U k0) X →
          ∃ a : ZFSet.{u}, MKAstLenLeTable.{u} a n0 ∧
            ∀ v : ZFSet.{u}, X
              (SetSatTuple.{u} a 0 0 v
                (∅ : ZFSet.{u}) (∅ : ZFSet.{u})) ↔
              v = vnNat.{u} r := by
  constructor
  · rintro ⟨k0, hk0, H⟩
    refine ⟨k0, hk0, ?_⟩
    intro X hX
    rcases H X hX with ⟨φ, hlen, hname⟩
    exact ⟨mkAstZF.{u} φ, mkAstLenLeTable_complete hlen, hname⟩
  · rintro ⟨k0, hk0, H⟩
    refine ⟨k0, hk0, ?_⟩
    intro X hX
    rcases H X hX with ⟨a, htable, hname⟩
    rcases mkAstLenLeTable_exists_mkAstZF htable with ⟨φ, ha, hlen⟩
    refine ⟨φ, hlen, ?_⟩
    intro v
    rw [← ha]
    exact hname v

end SeventhDay
