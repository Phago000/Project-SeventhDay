/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.MKMirrorTowerExistence

/-!
# MK domination of the mirror diagonal

The fixed pure MK template existentially quantifies a class `T` satisfying the
guarded truth-tower axioms.  It uses `T` to spell out the level-`n` Rayo-style
truth predicate for codes validated at length `n`, and then says that the
output is exactly the von Neumann ordinal `MirrorHier n n`.
-/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
set_option linter.style.longLine false
set_option linter.longDeclaration false

/-- `T` applied to the canonical tuple for code `a`, value `val`, level `n`.
The existential variables bind the tuple value, the depth code `∅`, and the
empty environment. -/
def towerNamedAt (T_idx : Index) (nVar aVar valVar : Var) : MKFormula :=
  .q (.q (.q
    (andMK
      (Formula.toMK (towerTupleAtF (dbVar 2) (liftVarPow 3 nVar)
        (liftVarPow 3 aVar) (dbVar 1) (liftVarPow 3 valVar) (dbVar 0)))
      (andMK (Formula.toMK (zeroAt (dbVar 1)))
        (andMK (Formula.toMK (zeroAt (dbVar 0)))
          (andMK (memW1At (liftVarPow 3 aVar) (dbVar 1))
            (.mc (dbVar 2) T_idx)))))))

/-- `c` is a value named by a level-`n` code accepted by the reverse length
validator.  The class variable `T` supplies level-`n` jump truth. -/
def towerCandidateAt (T_idx : Index) (nVar cVar : Var) : MKFormula :=
  .q
    (andMK
      (Formula.toMK (astLenLeAt (dbVar 0) (liftVar nVar)))
      (allMK
        (iffMK
          (towerNamedAt T_idx (liftVarPow 2 nVar) (liftVar (dbVar 0)) (dbVar 0))
          (.e (dbVar 0) (liftVarPow 2 cVar)))))

/-- The membership part of the diagonal template. -/
def mkMirrorDiagZ : MKFormula :=
  allMK
    (iffMK (.m (dbVar 0) .x)
      (orMK
        (Formula.toMK (zeroAt (dbVar 0)))
        (.q
          (andMK
            (towerCandidateAt .z (liftVarPow 2 (dbVar 0)) (dbVar 0))
            (Formula.toMK (ordLeAt (dbVar 1) (dbVar 0)))))))

/-- Body of the diagonal template, before binding the budget `n`. -/
def mkMirrorDiagTemplate : MKFormula :=
  .qc (andMK (isTowerClassAt .z) mkMirrorDiagZ)

/-- Pure MK sentence naming `MirrorHier n n`.
At small budgets the binary template is used directly; above the cutoff the
fixed second-order diagonal template is bound to the budget. -/
noncomputable def mkMirrorDiagFormula (n : ℕ) : MKFormula :=
  if n < 10 ^ 10 then
    Formula.toMK (binaryFormula (MirrorHier.{u} n n))
  else
    mkBindStep (binaryFormula n) mkMirrorDiagTemplate

theorem mkeval_q_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {φ : MKFormula}
    {h : MKFormula.WellScoped ds dc (.q φ) = true}
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) :
    MKEvalWith trPred (.q φ) h A senv cenv ↔
      ∃ y : ZFSet.{u}, MKEvalWith trPred φ
        (by simpa only [MKFormula.WellScoped] using h) A (pushEnv y senv) cenv :=
  Iff.rfl

theorem mkeval_qc_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {φ : MKFormula}
    {h : MKFormula.WellScoped ds dc (.qc φ) = true}
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) :
    MKEvalWith trPred (.qc φ) h A senv cenv ↔
      ∃ X : ZFSet.{u} → Prop, MKEvalWith trPred φ
        (by simpa only [MKFormula.WellScoped] using h) A senv (pushClassEnv X cenv) :=
  Iff.rfl

theorem towerNamedAt_wellScoped {ds dc : ℕ} {T_idx : Index}
    {nVar aVar valVar : Var}
    (hn : WellScopedVar ds nVar = true)
    (ha : WellScopedVar ds aVar = true)
    (hv : WellScopedVar ds valVar = true)
    (hT : T_idx.toNat < dc) :
    MKFormula.WellScoped ds dc (towerNamedAt T_idx nVar aVar valVar) = true := by
  unfold towerNamedAt
  change MKFormula.WellScoped (ds + 3) dc
    (.c
      (Formula.toMK (towerTupleAtF (dbVar 2) (liftVarPow 3 nVar)
        (liftVarPow 3 aVar) (dbVar 1) (liftVarPow 3 valVar) (dbVar 0)))
      (.c
        (Formula.toMK (zeroAt (dbVar 1)))
        (.c
          (Formula.toMK (zeroAt (dbVar 0)))
          (.c (memW1At (liftVarPow 3 aVar) (dbVar 1))
            (.mc (dbVar 2) T_idx))))) = true
  apply andMK_wellScoped
  · exact toMK_wellScoped (towerTupleAtF_wellScoped
      (bound_of_lt (d := ds + 3) (k := 2) (by omega))
      (liftVarPow_wellScoped hn 3) (liftVarPow_wellScoped ha 3)
      (bound_of_lt (d := ds + 3) (k := 1) (by omega))
      (liftVarPow_wellScoped hv 3)
      (bound_of_lt (d := ds + 3) (k := 0) (by omega)))
  apply andMK_wellScoped
  · exact toMK_wellScoped (zeroAt_wellScoped
      (bound_of_lt (d := ds + 3) (k := 1) (by omega)))
  apply andMK_wellScoped
  · exact toMK_wellScoped (zeroAt_wellScoped
      (bound_of_lt (d := ds + 3) (k := 0) (by omega)))
  apply andMK_wellScoped
  · exact memW1At_wellScoped (liftVarPow_wellScoped ha 3)
      (bound_of_lt (d := ds + 3) (k := 1) (by omega))
  · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨bound_of_lt (d := ds + 3) (k := 2) (by omega), hT⟩

set_option maxHeartbeats 1600000 in -- dependent candidate evaluation needs elaboration headroom
theorem mkeval_towerNamedAt_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {T_idx : Index} {nVar aVar valVar : Var}
    (hn : WellScopedVar ds nVar = true)
    (ha : WellScopedVar ds aVar = true)
    (hv : WellScopedVar ds valVar = true)
    (hT : T_idx.toNat < dc)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped ds dc (towerNamedAt T_idx nVar aVar valVar) = true} :
    MKEvalWith trPred (towerNamedAt T_idx nVar aVar valVar) h A senv cenv ↔
      ∃ (q dv envP : ZFSet.{u}),
        q = TowerTupleSet (EvalVar nVar hn A senv) (EvalVar aVar ha A senv) dv
              (EvalVar valVar hv A senv) envP ∧
          dv = ∅ ∧ envP = ∅ ∧ MemW1 (EvalVar aVar ha A senv) dv ∧
            cenv ⟨T_idx.toNat, hT⟩ q := by
  have hb0 : WellScopedVar (ds + 3) (dbVar 0) = true := bound_of_lt (d := ds + 3) (k := 0) (by omega)
  have hb1 : WellScopedVar (ds + 3) (dbVar 1) = true := bound_of_lt (d := ds + 3) (k := 1) (by omega)
  have hb2 : WellScopedVar (ds + 3) (dbVar 2) = true := bound_of_lt (d := ds + 3) (k := 2) (by omega)
  have hb0' : WellScopedVar (ds + 3) (Var.b (Index.ofNat 0)) = true := by
    simpa only [dbVar] using hb0
  have hb1' : WellScopedVar (ds + 3) (Var.b (Index.ofNat 1)) = true := by
    simpa only [dbVar] using hb1
  have hb2' : WellScopedVar (ds + 3) (Var.b (Index.ofNat 2)) = true := by
    simpa only [dbVar] using hb2
  unfold towerNamedAt at ⊢
  simp only [MKEvalWith]
  constructor
  · rintro ⟨q, hq⟩
    rcases hq with ⟨dv, hq⟩
    rcases hq with ⟨envP, hq⟩
    let E10 : Fin (ds + 3) → ZFSet.{u} :=
      pushEnv envP (pushEnv dv (pushEnv q senv))
    have hqW : MKFormula.WellScoped (ds + 3) dc
        (andMK (Formula.toMK (towerTupleAtF (dbVar 2) (liftVarPow 3 nVar)
          (liftVarPow 3 aVar) (dbVar 1) (liftVarPow 3 valVar) (dbVar 0)))
          (andMK (Formula.toMK (zeroAt (dbVar 1)))
            (andMK (Formula.toMK (zeroAt (dbVar 0)))
              (andMK (memW1At (liftVarPow 3 aVar) (dbVar 1))
                (.mc (dbVar 2) T_idx))))) = true := by
      simpa only [towerNamedAt, MKFormula.WellScoped] using h
    change MKEvalWith trPred
      (andMK (Formula.toMK (towerTupleAtF (dbVar 2) (liftVarPow 3 nVar)
        (liftVarPow 3 aVar) (dbVar 1) (liftVarPow 3 valVar) (dbVar 0)))
        (andMK (Formula.toMK (zeroAt (dbVar 1)))
          (andMK (Formula.toMK (zeroAt (dbVar 0)))
            (andMK (memW1At (liftVarPow 3 aVar) (dbVar 1))
              (.mc (dbVar 2) T_idx))))) hqW A E10 cenv at hq
    rw [mkeval_andMK_iff trPred A E10 cenv] at hq
    rcases hq with ⟨htup, hq⟩
    rw [mkeval_andMK_iff trPred A E10 cenv] at hq
    rcases hq with ⟨hdz, hq⟩
    rw [mkeval_andMK_iff trPred A E10 cenv] at hq
    rcases hq with ⟨henz, hq⟩
    rw [mkeval_andMK_iff trPred A E10 cenv] at hq
    rcases hq with ⟨hmw, hq⟩
    have htupE := (mkevalWith_toMK_iff trPred
      (towerTupleAtF (dbVar 2) (liftVarPow 3 nVar)
        (liftVarPow 3 aVar) (dbVar 1) (liftVarPow 3 valVar) (dbVar 0))
      (towerTupleAtF_wellScoped
        (bound_of_lt (d := ds + 3) (k := 2) (by omega))
        (liftVarPow_wellScoped hn 3) (liftVarPow_wellScoped ha 3)
        (bound_of_lt (d := ds + 3) (k := 1) (by omega))
        (liftVarPow_wellScoped hv 3)
        (bound_of_lt (d := ds + 3) (k := 0) (by omega)))
      (toMK_wellScoped (towerTupleAtF_wellScoped
        (bound_of_lt (d := ds + 3) (k := 2) (by omega))
        (liftVarPow_wellScoped hn 3) (liftVarPow_wellScoped ha 3)
        (bound_of_lt (d := ds + 3) (k := 1) (by omega))
        (liftVarPow_wellScoped hv 3)
        (bound_of_lt (d := ds + 3) (k := 0) (by omega))))
      A E10 cenv).mp htup
    simp only [dbVar] at htupE
    rw [eval_towerTupleAtF_iff
      (bound_of_lt (d := ds + 3) (k := 2) (by omega))
      (liftVarPow_wellScoped hn 3) (liftVarPow_wellScoped ha 3)
      (bound_of_lt (d := ds + 3) (k := 1) (by omega))
      (liftVarPow_wellScoped hv 3)
      (bound_of_lt (d := ds + 3) (k := 0) (by omega)) A E10] at htupE
    have hqEv : EvalVar (dbVar 2) hb2 A E10 = q := by simp only [E10]; tower_evalVar
    have hdvEv : EvalVar (dbVar 1) hb1 A E10 = dv := by simp only [E10]; tower_evalVar
    have henvEv : EvalVar (dbVar 0) hb0 A E10 = envP := by simp only [E10]; tower_evalVar
    have hnEv : EvalVar (liftVarPow 3 nVar) (liftVarPow_wellScoped hn 3) A E10 =
        EvalVar nVar hn A senv := by
      simpa only [E10] using evalVar_liftVarPow3_any hn _ A q dv envP senv
    have haEv : EvalVar (liftVarPow 3 aVar) (liftVarPow_wellScoped ha 3) A E10 =
        EvalVar aVar ha A senv := by
      simpa only [E10] using evalVar_liftVarPow3_any ha _ A q dv envP senv
    have hvEv : EvalVar (liftVarPow 3 valVar) (liftVarPow_wellScoped hv 3) A E10 =
        EvalVar valVar hv A senv := by
      simpa only [E10] using evalVar_liftVarPow3_any hv _ A q dv envP senv
    have hqEv' : EvalVar (Var.b (Index.ofNat 2)) hb2' A E10 = q := by
      simpa only [dbVar] using hqEv
    have hdvEv' : EvalVar (Var.b (Index.ofNat 1)) hb1' A E10 = dv := by
      simpa only [dbVar] using hdvEv
    have henvEv' : EvalVar (Var.b (Index.ofNat 0)) hb0' A E10 = envP := by
      simpa only [dbVar] using henvEv
    rw [hqEv', hdvEv', henvEv', hnEv, haEv, hvEv] at htupE
    have hdzE := (eval_zeroAt_any
      (bound_of_lt (d := ds + 3) (k := 1) (by omega)) A E10).mp
      ((mkevalWith_toMK_iff trPred (zeroAt (dbVar 1))
        (zeroAt_wellScoped (bound_of_lt (d := ds + 3) (k := 1) (by omega)))
        (toMK_wellScoped (zeroAt_wellScoped
          (bound_of_lt (d := ds + 3) (k := 1) (by omega)))) A E10 cenv).mp hdz)
    have henzE := (eval_zeroAt_any
      (bound_of_lt (d := ds + 3) (k := 0) (by omega)) A E10).mp
      ((mkevalWith_toMK_iff trPred (zeroAt (dbVar 0))
        (zeroAt_wellScoped (bound_of_lt (d := ds + 3) (k := 0) (by omega)))
        (toMK_wellScoped (zeroAt_wellScoped
          (bound_of_lt (d := ds + 3) (k := 0) (by omega)))) A E10 cenv).mp henz)
    have hmwE := (mkeval_memW1At_iff trPred
      (liftVarPow_wellScoped ha 3)
      (bound_of_lt (d := ds + 3) (k := 1) (by omega)) A E10 cenv).mp hmw
    have hmcE := (mkeval_mc_iff trPred hT A E10 cenv).mp hq
    rw [hdvEv', haEv] at hmwE
    have hmcE' : cenv ⟨T_idx.toNat, hT⟩ q := by
      convert hmcE using 1
      simpa only [dbVar] using hqEv.symm
    exact ⟨q, dv, envP, htupE, hdzE, henzE, hmwE, hmcE'⟩
  · rintro ⟨q, dv, envP, htuple, hdz, henv, hmw, hmc⟩
    refine ⟨q, ?_⟩
    refine ⟨dv, ?_⟩
    refine ⟨envP, ?_⟩
    let E10 : Fin (ds + 3) → ZFSet.{u} :=
      pushEnv envP (pushEnv dv (pushEnv q senv))
    have hqWr : MKFormula.WellScoped (ds + 3) dc
        (andMK (Formula.toMK (towerTupleAtF (dbVar 2) (liftVarPow 3 nVar)
          (liftVarPow 3 aVar) (dbVar 1) (liftVarPow 3 valVar) (dbVar 0)))
          (andMK (Formula.toMK (zeroAt (dbVar 1)))
            (andMK (Formula.toMK (zeroAt (dbVar 0)))
              (andMK (memW1At (liftVarPow 3 aVar) (dbVar 1))
                (.mc (dbVar 2) T_idx))))) = true := by
      simpa only [towerNamedAt, MKFormula.WellScoped] using h
    change MKEvalWith trPred
      (andMK (Formula.toMK (towerTupleAtF (dbVar 2) (liftVarPow 3 nVar)
        (liftVarPow 3 aVar) (dbVar 1) (liftVarPow 3 valVar) (dbVar 0)))
      (andMK (Formula.toMK (zeroAt (dbVar 1)))
        (andMK (Formula.toMK (zeroAt (dbVar 0)))
          (andMK (memW1At (liftVarPow 3 aVar) (dbVar 1))
            (.mc (dbVar 2) T_idx))))) hqWr A E10 cenv
    have hqEv : EvalVar (dbVar 2) hb2 A E10 = q := by simp only [E10]; tower_evalVar
    have hdvEv : EvalVar (dbVar 1) hb1 A E10 = dv := by simp only [E10]; tower_evalVar
    have henvEv : EvalVar (dbVar 0) hb0 A E10 = envP := by simp only [E10]; tower_evalVar
    have hnEv : EvalVar (liftVarPow 3 nVar) (liftVarPow_wellScoped hn 3) A E10 =
        EvalVar nVar hn A senv := by
      simpa only [E10] using evalVar_liftVarPow3_any hn _ A q dv envP senv
    have haEv : EvalVar (liftVarPow 3 aVar) (liftVarPow_wellScoped ha 3) A E10 =
        EvalVar aVar ha A senv := by
      simpa only [E10] using evalVar_liftVarPow3_any ha _ A q dv envP senv
    have hvEv : EvalVar (liftVarPow 3 valVar) (liftVarPow_wellScoped hv 3) A E10 =
        EvalVar valVar hv A senv := by
      simpa only [E10] using evalVar_liftVarPow3_any hv _ A q dv envP senv
    have hqEv' : EvalVar (Var.b (Index.ofNat 2)) hb2' A E10 = q := by
      simpa only [dbVar] using hqEv
    have hdvEv' : EvalVar (Var.b (Index.ofNat 1)) hb1' A E10 = dv := by
      simpa only [dbVar] using hdvEv
    have henvEv' : EvalVar (Var.b (Index.ofNat 0)) hb0' A E10 = envP := by
      simpa only [dbVar] using henvEv
    rw [mkeval_andMK_iff trPred A E10 cenv]
    constructor
    · apply (mkevalWith_toMK_iff trPred
        (towerTupleAtF (dbVar 2) (liftVarPow 3 nVar)
          (liftVarPow 3 aVar) (dbVar 1) (liftVarPow 3 valVar) (dbVar 0))
        (towerTupleAtF_wellScoped
          (bound_of_lt (d := ds + 3) (k := 2) (by omega))
          (liftVarPow_wellScoped hn 3) (liftVarPow_wellScoped ha 3)
          (bound_of_lt (d := ds + 3) (k := 1) (by omega))
          (liftVarPow_wellScoped hv 3)
          (bound_of_lt (d := ds + 3) (k := 0) (by omega)))
        (toMK_wellScoped (towerTupleAtF_wellScoped
          (bound_of_lt (d := ds + 3) (k := 2) (by omega))
          (liftVarPow_wellScoped hn 3) (liftVarPow_wellScoped ha 3)
          (bound_of_lt (d := ds + 3) (k := 1) (by omega))
          (liftVarPow_wellScoped hv 3)
          (bound_of_lt (d := ds + 3) (k := 0) (by omega))))
        A E10 cenv).mpr
      simp only [dbVar]
      rw [eval_towerTupleAtF_iff
        (bound_of_lt (d := ds + 3) (k := 2) (by omega))
        (liftVarPow_wellScoped hn 3) (liftVarPow_wellScoped ha 3)
        (bound_of_lt (d := ds + 3) (k := 1) (by omega))
        (liftVarPow_wellScoped hv 3)
        (bound_of_lt (d := ds + 3) (k := 0) (by omega)) A E10]
      rw [hqEv', hdvEv', henvEv', hnEv, haEv, hvEv]
      exact htuple
    rw [mkeval_andMK_iff trPred A E10 cenv]
    constructor
    · apply (mkevalWith_toMK_iff trPred (zeroAt (dbVar 1))
        (zeroAt_wellScoped (bound_of_lt (d := ds + 3) (k := 1) (by omega)))
        (toMK_wellScoped (zeroAt_wellScoped
          (bound_of_lt (d := ds + 3) (k := 1) (by omega)))) A E10 cenv).mpr
      simp only [dbVar]
      rw [eval_zeroAt_any hb1' A E10]
      rw [hdvEv']
      exact hdz
    rw [mkeval_andMK_iff trPred A E10 cenv]
    constructor
    · apply (mkevalWith_toMK_iff trPred (zeroAt (dbVar 0))
        (zeroAt_wellScoped (bound_of_lt (d := ds + 3) (k := 0) (by omega)))
        (toMK_wellScoped (zeroAt_wellScoped
          (bound_of_lt (d := ds + 3) (k := 0) (by omega)))) A E10 cenv).mpr
      simp only [dbVar]
      rw [eval_zeroAt_any hb0' A E10]
      rw [henvEv']
      exact henv
    rw [mkeval_andMK_iff trPred A E10 cenv]
    constructor
    · apply (mkeval_memW1At_iff trPred
        (liftVarPow_wellScoped ha 3)
        (bound_of_lt (d := ds + 3) (k := 1) (by omega)) A E10 cenv).mpr
      rw [haEv, hdvEv']
      exact hmw
    · apply (mkeval_mc_iff trPred hT A E10 cenv).mpr
      simp only [dbVar]
      rw [hqEv']
      exact hmc

theorem mkeval_iffMK_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {φ ψ : MKFormula}
    (hφ : MKFormula.WellScoped ds dc φ = true)
    (hψ : MKFormula.WellScoped ds dc ψ = true)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) :
    MKEvalWith trPred (iffMK φ ψ) (iffMK_wellScoped hφ hψ) A senv cenv ↔
      (MKEvalWith trPred φ hφ A senv cenv ↔
        MKEvalWith trPred ψ hψ A senv cenv) := by
  unfold iffMK impMK
  simp only [MKEvalWith]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · intro hp
      by_contra hn
      exact h1 ⟨hp, hn⟩
    · intro hp
      by_contra hn
      exact h2 ⟨hp, hn⟩
  · intro hiff
    constructor
    · rintro ⟨hp, hn⟩
      exact hn (hiff.mp hp)
    · rintro ⟨hp, hn⟩
      exact hn (hiff.mpr hp)

theorem towerCandidateAt_wellScoped {ds dc : ℕ} {T_idx : Index}
    {nVar cVar : Var}
    (hn : WellScopedVar ds nVar = true)
    (hc : WellScopedVar ds cVar = true)
    (hT : T_idx.toNat < dc) :
    MKFormula.WellScoped ds dc (towerCandidateAt T_idx nVar cVar) = true := by
  unfold towerCandidateAt
  change MKFormula.WellScoped (ds + 1) dc
    (.c (Formula.toMK (astLenLeAt (dbVar 0) (liftVar nVar)))
      (allMK (iffMK
        (towerNamedAt T_idx (liftVarPow 2 nVar) (liftVar (dbVar 0)) (dbVar 0))
        (.e (dbVar 0) (liftVarPow 2 cVar))))) = true
  apply andMK_wellScoped
  · exact toMK_wellScoped (astLenLeAt_wellScoped
      (bound_of_lt (d := ds + 1) (k := 0) (by omega))
      (liftVar_wellScoped hn))
  apply allMK_wellScoped
  apply iffMK_wellScoped
  · exact towerNamedAt_wellScoped
      (liftVarPow_wellScoped hn 2)
      (bound_of_lt (d := ds + 2) (k := 1) (by omega))
      (bound_of_lt (d := ds + 2) (k := 0) (by omega)) hT
  · simp only [MKFormula.WellScoped, Bool.and_eq_true]
    exact ⟨bound_of_lt (d := ds + 2) (k := 0) (by omega),
      liftVarPow_wellScoped hc 2⟩

set_option maxHeartbeats 3000000 in -- dependent candidate normalisation needs elaboration headroom
theorem mkeval_towerCandidateAt_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {T_idx : Index} {nVar cVar : Var}
    (hn : WellScopedVar ds nVar = true)
    (hc : WellScopedVar ds cVar = true)
    (hT : T_idx.toNat < dc) (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) {n0 : ℕ}
    (hnv : EvalVar nVar hn A senv = vnNat.{u} n0)
    {h : MKFormula.WellScoped ds dc (towerCandidateAt T_idx nVar cVar) = true} :
    MKEvalWith trPred (towerCandidateAt T_idx nVar cVar) h A senv cenv ↔
      ∃ a : ZFSet.{u},
        AstLenLe.{u} a (vnNat.{u} n0) ∧
        ∀ k : ZFSet.{u},
          ((∃ (q dv envP : ZFSet.{u}),
            q = TowerTupleSet (EvalVar nVar hn A senv) a dv k envP ∧
              dv = ∅ ∧ envP = ∅ ∧ MemW1 a dv ∧ cenv ⟨T_idx.toNat, hT⟩ q) ↔
            k = EvalVar cVar hc A senv) := by
  have hb0 : WellScopedVar (ds + 2) (dbVar 0) = true :=
    bound_of_lt (d := ds + 2) (k := 0) (by omega)
  have hb1 : WellScopedVar (ds + 2) (dbVar 1) = true :=
    bound_of_lt (d := ds + 2) (k := 1) (by omega)
  have hs0 : WellScopedVar (ds + 1) (dbVar 0) = true :=
    bound_of_lt (d := ds + 1) (k := 0) (by omega)
  have hlift0 : WellScopedVar (ds + 2) (liftVar (dbVar 0)) = true :=
    liftVar_wellScoped hs0
  unfold towerCandidateAt at ⊢
  simp only [MKEvalWith]
  constructor
  · rintro ⟨a, ha⟩
    let cb : MKFormula :=
      andMK (Formula.toMK (astLenLeAt (dbVar 0) (liftVar nVar)))
        (allMK (iffMK
          (towerNamedAt T_idx (liftVarPow 2 nVar) (liftVar (dbVar 0)) (dbVar 0))
          (.e (dbVar 0) (liftVarPow 2 cVar))))
    have haW : MKFormula.WellScoped (ds + 1) dc cb = true := by
      simpa only [towerCandidateAt, cb, MKFormula.WellScoped] using h
    change MKEvalWith trPred cb haW A (pushEnv a senv) cenv at ha
    dsimp only [cb] at ha
    rw [mkeval_andMK_iff trPred A (pushEnv a senv) cenv] at ha
    rcases ha with ⟨hlen, hall⟩
    have h0 : WellScopedVar (ds + 1) (dbVar 0) = true :=
      bound_of_lt (d := ds + 1) (k := 0) (by omega)
    have hnLift : WellScopedVar (ds + 1) (liftVar nVar) = true :=
      liftVar_wellScoped hn
    have hnVal : EvalVar (liftVar nVar) hnLift A (pushEnv a senv) =
        vnNat.{u} n0 := by
      rw [evalVar_liftVar hn A a senv, hnv]
    have hlenE := (mkevalWith_toMK_iff trPred
      (astLenLeAt (dbVar 0) (liftVar nVar))
      (astLenLeAt_wellScoped h0 hnLift)
      (toMK_wellScoped (astLenLeAt_wellScoped h0 hnLift))
      A (pushEnv a senv) cenv).mp hlen
    have hlenT := (eval_astLenLeAt_nat_any h0 hnLift A (pushEnv a senv)
      (n0 := n0) hnVal).mp hlenE
    have hlenA : AstLenLe.{u} a (vnNat.{u} n0) :=
      astLenLe_iff_table.mpr hlenT
    refine ⟨a, hlenA, ?_⟩
    rw [mkeval_allMK_iff trPred A (pushEnv a senv) cenv] at hall
    intro k
    have hk := hall k
    have hφN : MKFormula.WellScoped (ds + 2) dc
        (towerNamedAt T_idx (liftVarPow 2 nVar) (liftVar (dbVar 0)) (dbVar 0)) = true :=
      towerNamedAt_wellScoped (liftVarPow_wellScoped hn 2)
        (bound_of_lt (d := ds + 2) (k := 1) (by omega))
        (bound_of_lt (d := ds + 2) (k := 0) (by omega)) hT
    have hψN : MKFormula.WellScoped (ds + 2) dc
        (.e (dbVar 0) (liftVarPow 2 cVar)) = true := by
      simp only [MKFormula.WellScoped, Bool.and_eq_true]
      exact ⟨bound_of_lt (d := ds + 2) (k := 0) (by omega),
        liftVarPow_wellScoped hc 2⟩
    have hiffproj := mkeval_iffMK_iff
      (φ := towerNamedAt T_idx (liftVarPow 2 nVar) (liftVar (dbVar 0)) (dbVar 0))
      (ψ := .e (dbVar 0) (liftVarPow 2 cVar)) trPred hφN hψN
      A (pushEnv k (pushEnv a senv)) cenv
    rw [mkevalWith_proof_irrel trPred
      (iffMK (towerNamedAt T_idx (liftVarPow 2 nVar) (liftVar (dbVar 0)) (dbVar 0))
        (.e (dbVar 0) (liftVarPow 2 cVar))) _ (iffMK_wellScoped hφN hψN)
      A (pushEnv k (pushEnv a senv)) cenv] at hk
    rw [hiffproj] at hk
    have hnvLift : EvalVar (liftVarPow 2 nVar) (liftVarPow_wellScoped hn 2)
        A (pushEnv k (pushEnv a senv)) = EvalVar nVar hn A senv := by
      rw [evalVar_liftVarPow2_any hn _ A a k senv]
    have haVar : EvalVar (liftVar (dbVar 0))
        hlift0 A (pushEnv k (pushEnv a senv)) = a := by
      rw [evalVar_liftVar hs0 A k (pushEnv a senv)]
      exact evalVar_zero_any_arith A a senv hs0
    have hkVar : EvalVar (dbVar 0) hb0 A (pushEnv k (pushEnv a senv)) = k :=
      evalVar_zero_any_arith a k (pushEnv a senv) hb0
    rw [mkeval_towerNamedAt_iff trPred (liftVarPow_wellScoped hn 2)
      hlift0 hb0 hT A (pushEnv k (pushEnv a senv)) cenv] at hk
    rw [mkeval_e_iff trPred A (pushEnv k (pushEnv a senv)) cenv] at hk
    rw [hnvLift, haVar, hkVar, evalVar_liftVarPow2_any hc _ A a k senv] at hk
    exact hk
  · rintro ⟨a, hlenA, hall⟩
    refine ⟨a, ?_⟩
    let cb : MKFormula :=
      andMK (Formula.toMK (astLenLeAt (dbVar 0) (liftVar nVar)))
        (allMK (iffMK
          (towerNamedAt T_idx (liftVarPow 2 nVar) (liftVar (dbVar 0)) (dbVar 0))
          (.e (dbVar 0) (liftVarPow 2 cVar))))
    have haW : MKFormula.WellScoped (ds + 1) dc cb = true := by
      simpa only [towerCandidateAt, cb, MKFormula.WellScoped] using h
    change MKEvalWith trPred cb haW A (pushEnv a senv) cenv
    dsimp only [cb]
    rw [mkeval_andMK_iff trPred A (pushEnv a senv) cenv]
    constructor
    · have h0 : WellScopedVar (ds + 1) (dbVar 0) = true :=
        bound_of_lt (d := ds + 1) (k := 0) (by omega)
      have hnLift : WellScopedVar (ds + 1) (liftVar nVar) = true :=
        liftVar_wellScoped hn
      have hnVal : EvalVar (liftVar nVar) hnLift A (pushEnv a senv) =
          vnNat.{u} n0 := by
        rw [evalVar_liftVar hn A a senv, hnv]
      apply (mkevalWith_toMK_iff trPred
        (astLenLeAt (dbVar 0) (liftVar nVar))
        (astLenLeAt_wellScoped h0 hnLift)
        (toMK_wellScoped (astLenLeAt_wellScoped h0 hnLift))
        A (pushEnv a senv) cenv).mpr
      apply (eval_astLenLeAt_nat_any h0 hnLift A (pushEnv a senv) hnVal).mpr
      exact astLenLe_iff_table.mp hlenA
    · rw [mkeval_allMK_iff trPred A (pushEnv a senv) cenv]
      intro k
      have hφN : MKFormula.WellScoped (ds + 2) dc
          (towerNamedAt T_idx (liftVarPow 2 nVar) (liftVar (dbVar 0)) (dbVar 0)) = true :=
        towerNamedAt_wellScoped (liftVarPow_wellScoped hn 2)
          (bound_of_lt (d := ds + 2) (k := 1) (by omega))
          (bound_of_lt (d := ds + 2) (k := 0) (by omega)) hT
      have hψN : MKFormula.WellScoped (ds + 2) dc
          (.e (dbVar 0) (liftVarPow 2 cVar)) = true := by
        simp only [MKFormula.WellScoped, Bool.and_eq_true]
        exact ⟨bound_of_lt (d := ds + 2) (k := 0) (by omega),
          liftVarPow_wellScoped hc 2⟩
      have hiffproj := mkeval_iffMK_iff
        (φ := towerNamedAt T_idx (liftVarPow 2 nVar) (liftVar (dbVar 0)) (dbVar 0))
        (ψ := .e (dbVar 0) (liftVarPow 2 cVar)) trPred hφN hψN
        A (pushEnv k (pushEnv a senv)) cenv
      change MKEvalWith trPred
        (iffMK (towerNamedAt T_idx (liftVarPow 2 nVar) (liftVar (dbVar 0)) (dbVar 0))
          (.e (dbVar 0) (liftVarPow 2 cVar))) (iffMK_wellScoped hφN hψN)
        A (pushEnv k (pushEnv a senv)) cenv
      rw [hiffproj]
      have hnvLift : EvalVar (liftVarPow 2 nVar) (liftVarPow_wellScoped hn 2)
          A (pushEnv k (pushEnv a senv)) = EvalVar nVar hn A senv := by
        rw [evalVar_liftVarPow2_any hn _ A a k senv]
      have haVar : EvalVar (liftVar (dbVar 0))
          hlift0 A (pushEnv k (pushEnv a senv)) = a := by
        rw [evalVar_liftVar hs0 A k (pushEnv a senv)]
        exact evalVar_zero_any_arith A a senv hs0
      have hkVar : EvalVar (dbVar 0) hb0 A (pushEnv k (pushEnv a senv)) = k :=
        evalVar_zero_any_arith a k (pushEnv a senv) hb0
      rw [mkeval_towerNamedAt_iff trPred (liftVarPow_wellScoped hn 2)
        hlift0 hb0 hT A (pushEnv k (pushEnv a senv)) cenv]
      rw [mkeval_e_iff trPred A (pushEnv k (pushEnv a senv)) cenv]
      rw [hnvLift, haVar, hkVar, evalVar_liftVarPow2_any hc _ A a k senv]
      exact hall k

theorem towerCandidateAt_iff_mirrorCandidates
    (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {T_idx : Index} {nVar cVar : Var}
    (hn : WellScopedVar ds nVar = true) (hc : WellScopedVar ds cVar = true)
    (hT : T_idx.toNat < dc) (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) {n0 : ℕ}
    (hnv : EvalVar nVar hn A senv = vnNat.{u} n0)
    (hTower : TowerAxioms (cenv ⟨T_idx.toNat, hT⟩))
    (hn0 : 0 < n0)
    (hcFin : ∃ k : ℕ, EvalVar cVar hc A senv = vnNat.{u} k)
    {h : MKFormula.WellScoped ds dc (towerCandidateAt T_idx nVar cVar) = true} :
    MKEvalWith trPred (towerCandidateAt T_idx nVar cVar) h A senv cenv ↔
      ∃ k : ℕ, EvalVar cVar hc A senv = vnNat.{u} k ∧
        k ∈ MirrorCandidates.{u} n0 n0 := by
  have hTower' : TowerAxioms (cenv ⟨T_idx.toNat, hT⟩) := hTower
  have hClosed : ClosedTower (cenv ⟨T_idx.toNat, hT⟩) :=
    towerAxioms_closedTower hTower
  have hUnique := closedTower_unique hClosed
  rw [mkeval_towerCandidateAt_iff trPred hn hc hT A senv cenv hnv]
  constructor
  · rintro ⟨a, hlenA, hall⟩
    rcases astLenLe_exists_astZF hlenA with ⟨φ, ha, hlenφ⟩
    have hAtC := (hall (EvalVar cVar hc A senv)).mpr rfl
    rcases hAtC with ⟨q, dv, envP, htuple, hdz, henv, hmw, hqT⟩
    rcases memW1_iff.mp hmw with ⟨ψ, d, hψ, hdvW, hwsW⟩
    have hd0 : d = 0 := by
      have hW : vnNat.{u} d = vnNat.{u} 0 := by
        rw [vnNat_zero, ← hdvW, hdz]
      exact vnNat_injective hW
    subst d
    have hφψ : φ = ψ := astZF_injective (ha.symm.trans hψ)
    subst ψ
    have hws0 : JumpFormula.WellScoped 0 φ = true := hwsW
    have hdv0 : dv = vnNat.{u} 0 := by rw [hdz, vnNat_zero]
    have htuple' : q = TowerTuple.{u} n0 (astZF.{u} φ) (vnNat.{u} 0)
        (EvalVar cVar hc A senv) ∅ := by
      rw [htuple, hnv, ha, hdv0, henv]
      exact (TowerTuple_eq_set.{u} n0 _ _ _ _).symm
    have hno : (n0 = 0 → φ.noTr = true) := by intro h0; omega
    have hJ0 : cenv ⟨T_idx.toNat, hT⟩ q ↔
        JumpEval n0 φ hws0 (EvalVar cVar hc A senv) Fin.elim0 := by
      rw [htuple']
      exact hUnique n0 φ hws0 (EvalVar cVar hc A senv) Fin.elim0 hno
    have hjumpAll : ∀ z : ZFSet.{u},
        JumpEval n0 φ hws0 z Fin.elim0 ↔ z = EvalVar cVar hc A senv := by
      intro z
      have hJz : cenv ⟨T_idx.toNat, hT⟩
          (TowerTuple.{u} n0 (astZF.{u} φ) (vnNat.{u} 0) z ∅) ↔
          JumpEval n0 φ hws0 z Fin.elim0 :=
        hUnique n0 φ hws0 z Fin.elim0 hno
      constructor
      · intro hz
        have hTz := hJz.mpr hz
        exact (hall z).mp (by
          refine ⟨TowerTuple.{u} n0 (astZF.{u} φ) (vnNat.{u} 0) z ∅,
            ∅, ∅, ?_, rfl, rfl, ?_, hTz⟩
          · rw [hnv, ha]
            simpa only [vnNat_zero] using
              (TowerTuple_eq_set.{u} n0 (astZF.{u} φ) (vnNat.{u} 0) z ∅)
          · simpa only [hdz] using hmw)
      · intro hz
        subst hz
        exact hJ0.mp hqT
    rcases hcFin with ⟨k, hk⟩
    refine ⟨k, hk, ?_⟩
    have hvalid : validAtLevel n0 φ = true := by
      unfold validAtLevel
      simp only [hws0, Bool.true_and]
      have : decide (n0 > 0) = true := by simp [hn0]
      rw [this]
      rfl
    refine ⟨φ, hlenφ, hvalid, ?_⟩
    intro z
    have := hjumpAll z
    rw [hk] at this
    exact this
  · rintro ⟨k, hk, hkC⟩
    rcases hkC with ⟨φ, hlenφ, hvalid, hname⟩
    have hws0 : JumpFormula.WellScoped 0 φ = true := validAtLevel_wellScoped hvalid
    have ha : astZF.{u} φ = astZF.{u} φ := rfl
    have hmem : MemW1 (astZF.{u} φ) ∅ := by
      apply memW1_iff.mpr
      exact ⟨φ, 0, rfl, by rw [vnNat_zero], hws0⟩
    have hno : (n0 = 0 → φ.noTr = true) := by intro h0; omega
    refine ⟨astZF.{u} φ, ?_, ?_⟩
    · exact astLenLe_complete φ hlenφ
    · intro z
      have hJz : cenv ⟨T_idx.toNat, hT⟩
          (TowerTuple.{u} n0 (astZF.{u} φ) (vnNat.{u} 0) z ∅) ↔
          JumpEval n0 φ hws0 z Fin.elim0 :=
        hUnique n0 φ hws0 z Fin.elim0 hno
      constructor
      · rintro ⟨q, dv, envP, htuple, hdz, henv, hmw, hqT⟩
        have hdv0 : dv = vnNat.{u} 0 := by rw [hdz, vnNat_zero]
        have htuple' : q = TowerTuple.{u} n0 (astZF.{u} φ) (vnNat.{u} 0) z ∅ := by
          rw [htuple, hnv, hdv0, henv]
          exact (TowerTuple_eq_set.{u} n0 _ _ _ _).symm
        have hq' : cenv ⟨T_idx.toNat, hT⟩
            (TowerTuple.{u} n0 (astZF.{u} φ) (vnNat.{u} 0) z ∅) := by
          rwa [htuple'] at hqT
        rw [hk]
        exact (hname z).mp (hJz.mp hq')
      · intro hz
        have hJ: JumpEval n0 φ hws0 z Fin.elim0 := (hname z).mpr (by rw [hz, hk])
        have hqT : cenv ⟨T_idx.toNat, hT⟩
            (TowerTuple.{u} n0 (astZF.{u} φ) (vnNat.{u} 0) z ∅) := hJz.mpr hJ
        refine ⟨TowerTuple.{u} n0 (astZF.{u} φ) (vnNat.{u} 0) z ∅,
          ∅, ∅, ?_, rfl, rfl, hmem, hqT⟩
        rw [hnv]
        simpa only [vnNat_zero] using
          (TowerTuple_eq_set.{u} n0 (astZF.{u} φ) (vnNat.{u} 0) z ∅)

theorem mem_vnNat_mirrorHier_iff {n k : ℕ} (_hn : 0 < n) :
    vnNat.{u} k ∈ vnNat.{u} (MirrorHier.{u} n n) ↔
      k = 0 ∨ ∃ c ∈ MirrorCandidates.{u} n n, k ≤ c := by
  let S := insert 0 (MirrorCandidates.{u} n n)
  have hne : S.Nonempty := mirrorSet_nonempty n n
  have hbd : BddAbove S := mirrorSet_bddAbove n n
  have hsup : sSup S ∈ S := Nat.sSup_mem hne hbd
  have hlt : k < MirrorHier.{u} n n ↔ k ≤ sSup S := by
    unfold MirrorHier
    dsimp only [S]
    omega
  constructor
  · intro hk
    have hk' : ∃ j, j < MirrorHier.{u} n n ∧ vnNat.{u} k = vnNat.{u} j :=
      mem_vnNat_iff.mp hk
    rcases hk' with ⟨j, hj, hkj⟩
    have hkj' : k = j := vnNat_injective hkj
    subst j
    have hle : k ≤ sSup S := hlt.mp hj
    rcases hsup with hzero | hcand
    · left
      rw [hzero] at hle
      omega
    · exact Or.inr ⟨sSup S, hcand, hle⟩
  · rintro (rfl | ⟨c, hc, hkc⟩)
    · have hpos : 0 < MirrorHier.{u} n n := by
        unfold MirrorHier
        omega
      exact mem_vnNat_iff.mpr ⟨0, hpos, rfl⟩
    · have hcS : c ∈ S := Set.mem_insert_of_mem 0 hc
      have hle : c ≤ sSup S := le_csSup hbd hcS
      have hk' : k ≤ sSup S := le_trans hkc hle
      exact mem_vnNat_iff.mpr ⟨k, hlt.mpr hk', rfl⟩

theorem eval_ordLeAt_imp_finite {d : ℕ} {x y : Var}
    (hx : WellScopedVar d x = true) (hy : WellScopedVar d y = true)
    {h : WellScoped d (ordLeAt x y) = true} (A : ZFSet.{u})
    (env : Fin d → ZFSet.{u})
    (hle : Eval (fun p q : ZFSet.{u} => p ∈ q) (ordLeAt x y) h A env) :
    ∃ a b : ℕ, EvalVar x hx A env = vnNat.{u} a ∧
      EvalVar y hy A env = vnNat.{u} b := by
  unfold ordLeAt at h hle
  rcases (eval_andF_any (fun p q : ZFSet.{u} => p ∈ q) A env).mp hle with ⟨hxfin, hq⟩
  rcases (eval_isFiniteOrdAt_any hx A env).mp hxfin with ⟨a, ha⟩
  rw [eval_q_any] at hq
  rcases hq with ⟨z, hz⟩
  rcases (eval_andF_any (fun p q : ZFSet.{u} => p ∈ q) A (pushEnv z env)).mp hz with
    ⟨hzfin, hadd⟩
  rcases (eval_isFiniteOrdAt_any (bound_zero_pair d) A (pushEnv z env)).mp hzfin with ⟨b, hb⟩
  have hxLift : EvalVar (liftVar x) (liftVar_wellScoped hx) A (pushEnv z env) =
      vnNat.{u} a := by rw [evalVar_liftVar hx A z env, ha]
  have hadd' := (eval_addAt_nat_any (liftVar_wellScoped hx) (bound_zero_pair d)
    (liftVar_wellScoped hy) A (pushEnv z env) hxLift hb).mp hadd
  have hyVal : EvalVar (liftVar y) (liftVar_wellScoped hy) A (pushEnv z env) =
      vnNat.{u} (a + b) := hadd'
  refine ⟨a, a + b, ha, ?_⟩
  rw [evalVar_liftVar hy A z env] at hyVal
  exact hyVal

theorem mkMirrorDiagZ_wellScoped {dc : ℕ} (hT : 0 < dc) :
    MKFormula.WellScoped 1 dc mkMirrorDiagZ = true := by
  unfold mkMirrorDiagZ
  apply allMK_wellScoped
  apply iffMK_wellScoped
  · simp only [MKFormula.WellScoped, Bool.and_eq_true]
    exact ⟨bound_of_lt (d := 2) (k := 0) (by omega), rfl⟩
  · apply orMK_wellScoped
    · exact toMK_wellScoped (zeroAt_wellScoped
        (bound_of_lt (d := 2) (k := 0) (by omega)))
    · change MKFormula.WellScoped 3 dc
        (andMK
          (towerCandidateAt .z (liftVarPow 2 (dbVar 0)) (dbVar 0))
          (Formula.toMK (ordLeAt (dbVar 1) (dbVar 0)))) = true
      apply andMK_wellScoped
      · exact towerCandidateAt_wellScoped
          (liftVarPow_wellScoped
            (bound_of_lt (d := 1) (k := 0) (by omega)) 2)
          (bound_of_lt (d := 3) (k := 0) (by omega)) hT
      · exact toMK_wellScoped (ordLeAt_wellScoped
          (bound_of_lt (d := 3) (k := 1) (by omega))
          (bound_of_lt (d := 3) (k := 0) (by omega)))

theorem mkMirrorDiagTemplate_wellScoped :
    MKFormula.WellScoped 1 0 mkMirrorDiagTemplate = true := by
  unfold mkMirrorDiagTemplate
  change MKFormula.WellScoped 1 1
    (andMK (isTowerClassAt .z) mkMirrorDiagZ) = true
  apply andMK_wellScoped
  · exact isTowerClassAt_wellScoped (ds := 1) (dc := 1) (by decide)
  · exact mkMirrorDiagZ_wellScoped (dc := 1) (by omega)

theorem mkMirrorDiagTemplate_noTr :
    mkMirrorDiagTemplate.noTr = true := by
  decide

theorem mkeval_mkBindStep_iff
    (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {dc : ℕ} {φ : Formula} (hφ : WellScoped 0 φ = true)
    {R : MKFormula} (hR : MKFormula.WellScoped 1 dc R = true)
    (A : ZFSet.{u}) (cenv : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped 0 dc (mkBindStep φ R) = true} :
    MKEvalWith trPred (mkBindStep φ R) h A Fin.elim0 cenv ↔
      ∃ old : ZFSet.{u}, Eval (fun x y : ZFSet.{u} => x ∈ y) φ hφ old Fin.elim0 ∧
        MKEvalWith trPred R hR A (pushEnv old Fin.elim0) cenv := by
  unfold mkBindStep at h ⊢
  have hb : WellScopedVar 1 (.b .z) = true := by
    simpa only [dbVar, Index.ofNat] using
      (bound_of_lt (d := 1) (k := 0) (by omega))
  have hSub : WellScoped 1 (substX (.b .z) φ) = true :=
    substX_wellScoped hb hφ
  have hSubMK : MKFormula.WellScoped 1 dc
      (Formula.toMK (substX (.b .z) φ)) = true :=
    toMK_wellScoped hSub
  have hBody : MKFormula.WellScoped 1 dc
      (andMK (Formula.toMK (substX (.b .z) φ)) R) = true :=
    andMK_wellScoped hSubMK hR
  change MKEvalWith trPred
      (.q (.c (Formula.toMK (substX (.b .z) φ)) R)) h A Fin.elim0 cenv ↔ _
  rw [mkeval_q_iff]
  change (∃ old : ZFSet.{u}, MKEvalWith trPred
      (andMK (Formula.toMK (substX (.b .z) φ)) R) hBody A
      (pushEnv old Fin.elim0) cenv) ↔ _
  apply exists_congr
  intro old
  rw [mkeval_andMK_iff trPred A (pushEnv old Fin.elim0) cenv]
  rw [mkevalWith_toMK_iff trPred (substX (.b .z) φ) hSub hSubMK A
    (pushEnv old Fin.elim0) cenv]
  rw [eval_substX_iff (fun x y : ZFSet.{u} => x ∈ y) hb hφ A
    (pushEnv old Fin.elim0)]
  rw [evalVar_zero_any_arith (d := 0) A old Fin.elim0 hb]

private theorem mkMirrorDiagMember_wellScoped {dc : ℕ} :
    MKFormula.WellScoped 2 dc (.m (dbVar 0) .x) = true := by
  simp only [MKFormula.WellScoped, Bool.and_eq_true]
  exact ⟨bound_of_lt (d := 2) (k := 0) (by omega), rfl⟩

private theorem pushClassEnv_z (X : ZFSet.{u} → Prop) :
    pushClassEnv X Fin.elim0 ⟨0, by decide⟩ = X := by
  have hfin : (⟨0, by decide⟩ : Fin 1) = (0 : Fin 1) := by
    apply Fin.ext
    rfl
  rw [hfin]
  exact Fin.cases_zero

private theorem mkMirrorDiagRight_wellScoped {dc : ℕ} (hT : 0 < dc) :
    MKFormula.WellScoped 2 dc
      (orMK (Formula.toMK (zeroAt (dbVar 0)))
        (.q (andMK
          (towerCandidateAt .z (liftVarPow 2 (dbVar 0)) (dbVar 0))
          (Formula.toMK (ordLeAt (dbVar 1) (dbVar 0)))))) = true := by
  apply orMK_wellScoped
  · exact toMK_wellScoped (zeroAt_wellScoped
      (bound_of_lt (d := 2) (k := 0) (by omega)))
  · change MKFormula.WellScoped 3 dc
      (andMK
        (towerCandidateAt .z (liftVarPow 2 (dbVar 0)) (dbVar 0))
        (Formula.toMK (ordLeAt (dbVar 1) (dbVar 0)))) = true
    apply andMK_wellScoped
    · exact towerCandidateAt_wellScoped
        (liftVarPow_wellScoped
          (bound_of_lt (d := 1) (k := 0) (by omega)) 2)
        (bound_of_lt (d := 3) (k := 0) (by omega)) hT
    · exact toMK_wellScoped (ordLeAt_wellScoped
        (bound_of_lt (d := 3) (k := 1) (by omega))
        (bound_of_lt (d := 3) (k := 0) (by omega)))

private theorem mkeval_mirrorDiagZero_iff
    (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {dc : ℕ} {cenv : Fin dc → (ZFSet.{u} → Prop)}
    {n0 : ℕ} {A k : ZFSet.{u}}
    {hZ : MKFormula.WellScoped 2 dc
      (Formula.toMK (zeroAt (dbVar 0))) = true} :
    MKEvalWith trPred (Formula.toMK (zeroAt (dbVar 0))) hZ A
        (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0)) cenv ↔
      k = ∅ := by
  have hb0 : WellScopedVar 2 (dbVar 0) = true :=
    bound_of_lt (d := 2) (k := 0) (by omega)
  have hzw : WellScoped 2 (zeroAt (dbVar 0)) = true := zeroAt_wellScoped hb0
  have hzMK : MKFormula.WellScoped 2 dc
      (Formula.toMK (zeroAt (dbVar 0))) = true := toMK_wellScoped hzw
  rw [mkevalWith_proof_irrel trPred (Formula.toMK (zeroAt (dbVar 0)))
    hZ hzMK A (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0)) cenv]
  rw [mkevalWith_toMK_iff trPred (zeroAt (dbVar 0)) hzw hzMK A
    (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0)) cenv]
  rw [eval_zeroAt_any hb0 A (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0))]
  have hz2 : WellScopedVar (1 + 1) (.b .z) = true := by
    simpa only [dbVar, Index.ofNat] using hb0
  have hev : EvalVar (dbVar 0) hb0 A
      (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0)) = k := by
    simpa only [dbVar, Index.ofNat] using
      (evalVar_zero_any_arith (d := 1) A k
        (pushEnv (vnNat.{u} n0) Fin.elim0) hz2)
  rw [hev]

private theorem mkeval_mirrorDiagMember_iff
    (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {dc : ℕ} {cenv : Fin dc → (ZFSet.{u} → Prop)}
    {n0 : ℕ} {A k : ZFSet.{u}}
    {hM : MKFormula.WellScoped 2 dc (.m (dbVar 0) .x) = true} :
    MKEvalWith trPred (.m (dbVar 0) .x) hM A
        (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0)) cenv ↔
      k ∈ A := by
  rw [mkeval_m_iff trPred A
    (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0)) cenv]
  have hb0 : WellScopedVar 2 (dbVar 0) = true :=
    bound_of_lt (d := 2) (k := 0) (by omega)
  have hz2 : WellScopedVar (1 + 1) (.b .z) = true := by
    simpa only [dbVar, Index.ofNat] using hb0
  have hev : ∀ hv : WellScopedVar 2 (dbVar 0) = true,
      EvalVar (dbVar 0) hv A
        (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0)) = k := by
    intro hv
    simpa only [dbVar, Index.ofNat] using
      (evalVar_zero_any_arith (d := 1) A k
        (pushEnv (vnNat.{u} n0) Fin.elim0) hz2)
  rw [hev]
  rfl

private theorem mkeval_mirrorDiagQ_iff
    (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {T : ZFSet.{u} → Prop} (hTower : TowerAxioms T)
    {n0 : ℕ} (hn0 : 0 < n0) {A k : ZFSet.{u}}
    {hQ : MKFormula.WellScoped 2 1
      (.q
        (andMK
          (towerCandidateAt .z (liftVarPow 2 (dbVar 0)) (dbVar 0))
          (Formula.toMK (ordLeAt (dbVar 1) (dbVar 0))))) = true} :
    MKEvalWith trPred
        (.q
          (andMK
            (towerCandidateAt .z (liftVarPow 2 (dbVar 0)) (dbVar 0))
            (Formula.toMK (ordLeAt (dbVar 1) (dbVar 0))))) hQ A
        (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0))
        (pushClassEnv T Fin.elim0) ↔
      ∃ b : ℕ, b ∈ MirrorCandidates.{u} n0 n0 ∧
        ∃ a : ℕ, k = vnNat.{u} a ∧ a ≤ b := by
  have hz0 : WellScopedVar 1 (.b .z) = true := by
    simpa only [dbVar, Index.ofNat] using
      (bound_of_lt (d := 1) (k := 0) (by omega))
  have hz1 : WellScopedVar 2 (.b .z) = true := by
    simpa only [dbVar, Index.ofNat] using
      (bound_of_lt (d := 2) (k := 0) (by omega))
  have hz2 : WellScopedVar 3 (.b .z) = true := by
    simpa only [dbVar, Index.ofNat] using
      (bound_of_lt (d := 3) (k := 0) (by omega))
  have hz3 : WellScopedVar 3 (.b (.s .z)) = true := by
    simpa only [dbVar, Index.ofNat] using
      (bound_of_lt (d := 3) (k := 1) (by omega))
  have hdb0 : WellScopedVar 3 (dbVar 0) = true :=
    bound_of_lt (d := 3) (k := 0) (by omega)
  have hdb1 : WellScopedVar 3 (dbVar 1) = true :=
    bound_of_lt (d := 3) (k := 1) (by omega)
  have hnVar : WellScopedVar 3 (liftVarPow 2 (dbVar 0)) = true := by
    simpa only [dbVar, Index.ofNat] using liftVarPow_wellScoped hz0 2
  have hT : Index.z.toNat < 1 := by decide
  have hTower' : TowerAxioms
      (pushClassEnv T Fin.elim0 ⟨Index.z.toNat, hT⟩) := by
    have hidx : (⟨Index.z.toNat, hT⟩ : Fin 1) = (0 : Fin 1) := by
      apply Fin.ext
      simp only [Index.toNat_z, Fin.val_zero]
    simpa only [hidx, pushClassEnv, Fin.cases_zero] using hTower
  let env1 : Fin 1 → ZFSet.{u} := pushEnv (vnNat.{u} n0) Fin.elim0
  let env2 : Fin 2 → ZFSet.{u} := pushEnv k env1
  have hCandWS : MKFormula.WellScoped 3 1
      (towerCandidateAt .z (liftVarPow 2 (dbVar 0)) (dbVar 0)) = true :=
    towerCandidateAt_wellScoped hnVar hdb0 hT
  have hOrdWS : MKFormula.WellScoped 3 1
      (Formula.toMK (ordLeAt (dbVar 1) (dbVar 0))) = true :=
    toMK_wellScoped (ordLeAt_wellScoped hdb1 hdb0)
  have hBodyWS : MKFormula.WellScoped (2 + 1) 1
      (andMK
        (towerCandidateAt .z (liftVarPow 2 (dbVar 0)) (dbVar 0))
        (Formula.toMK (ordLeAt (dbVar 1) (dbVar 0)))) = true :=
    andMK_wellScoped hCandWS hOrdWS
  have hkEval (c : ZFSet.{u}) :
      EvalVar (dbVar 1) hdb1 A
        (pushEnv c (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0))) = k := by
    have hinner : EvalVar (.b .z) hz1 A
        (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0)) = k := by
      simpa only [dbVar, Index.ofNat] using
        (evalVar_zero_any_arith (d := 1) A k
          (pushEnv (vnNat.{u} n0) Fin.elim0) hz1)
    have hlift := evalVar_liftVar_any (d := 2) (v := .b .z)
      hz1 hz3 A c (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0))
    simpa only [dbVar, Index.ofNat, liftVar] using hlift.trans hinner
  have hcEval (c : ZFSet.{u}) :
      EvalVar (dbVar 0) hdb0 A
        (pushEnv c (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0))) = c := by
    simpa only [dbVar, Index.ofNat] using
      (evalVar_zero_any_arith (d := 2) A c
        (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0)) hz2)
  have hnEval (c : ZFSet.{u}) :
      EvalVar (liftVarPow 2 (dbVar 0)) hnVar A
        (pushEnv c (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0))) =
          vnNat.{u} n0 := by
    have hbase : EvalVar (.b .z) hz0 A
        (pushEnv (vnNat.{u} n0) Fin.elim0) = vnNat.{u} n0 := by
      simpa only [dbVar, Index.ofNat] using
        (evalVar_zero_any_arith (d := 0) A (vnNat.{u} n0) Fin.elim0 hz0)
    have hlift := evalVar_liftVarPow2_any (v := .b .z)
      hz0 hnVar A k c (pushEnv (vnNat.{u} n0) Fin.elim0)
    exact hlift.trans hbase
  rw [mkeval_q_iff]
  change (∃ c : ZFSet.{u}, MKEvalWith trPred
      (andMK
        (towerCandidateAt .z (liftVarPow 2 (dbVar 0)) (dbVar 0))
        (Formula.toMK (ordLeAt (dbVar 1) (dbVar 0)))) hBodyWS A
      (pushEnv c (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0)))
      (pushClassEnv T Fin.elim0)) ↔
    ∃ b : ℕ, b ∈ MirrorCandidates.{u} n0 n0 ∧
      ∃ a : ℕ, k = vnNat.{u} a ∧ a ≤ b
  constructor
  · rintro ⟨c, hc⟩
    rw [mkeval_andMK_iff trPred A
      (pushEnv c (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0)))
      (pushClassEnv T Fin.elim0)] at hc
    rcases hc with ⟨hcand, hord⟩
    have hordNat : WellScoped 3 (ordLeAt (dbVar 1) (dbVar 0)) = true :=
      ordLeAt_wellScoped hdb1 hdb0
    have hordMK : MKFormula.WellScoped 3 1
        (Formula.toMK (ordLeAt (dbVar 1) (dbVar 0))) = true :=
      toMK_wellScoped hordNat
    rw [mkevalWith_proof_irrel trPred
      (Formula.toMK (ordLeAt (dbVar 1) (dbVar 0)))
      _ hordMK A
      (pushEnv c (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0)))
      (pushClassEnv T Fin.elim0)] at hord
    rw [mkevalWith_toMK_iff trPred (ordLeAt (dbVar 1) (dbVar 0))
      hordNat hordMK A
      (pushEnv c (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0)))
      (pushClassEnv T Fin.elim0)] at hord
    rcases eval_ordLeAt_imp_finite hdb1 hdb0 A
        (pushEnv c (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0))) hord with
      ⟨a, b, ha, hb⟩
    have hcandMem :=
      (towerCandidateAt_iff_mirrorCandidates trPred
        hnVar hdb0 hT A
        (pushEnv c (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0)))
        (pushClassEnv T Fin.elim0) (hnEval c) hTower' hn0 ⟨b, hb⟩).mp hcand
    rcases hcandMem with ⟨b', hb'val, hb'C⟩
    have hbEq : b' = b := vnNat_injective (hb'val.symm.trans hb)
    subst b'
    exact ⟨b, hb'C, a, (hkEval c).symm.trans ha,
      (eval_ordLeAt_nat_iff hdb1 hdb0 A
        (pushEnv c (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0))) ha hb).mp hord⟩
  · rintro ⟨b, hbC, a, hka, hab⟩
    refine ⟨vnNat.{u} b, ?_⟩
    rw [mkeval_andMK_iff trPred A
      (pushEnv (vnNat.{u} b) (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0)))
      (pushClassEnv T Fin.elim0)]
    constructor
    · have hbVal : EvalVar (dbVar 0) hdb0 A
          (pushEnv (vnNat.{u} b)
            (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0))) =
            vnNat.{u} b := by
        simpa only [dbVar, Index.ofNat] using hcEval (vnNat.{u} b)
      exact (towerCandidateAt_iff_mirrorCandidates trPred
        hnVar hdb0 hT A
        (pushEnv (vnNat.{u} b)
          (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0)))
        (pushClassEnv T Fin.elim0) (hnEval (vnNat.{u} b)) hTower' hn0
        ⟨b, hbVal⟩).mpr ⟨b, hbVal, hbC⟩
    · have hbVal : EvalVar (dbVar 0) hdb0 A
          (pushEnv (vnNat.{u} b)
            (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0))) =
            vnNat.{u} b := by
        simpa only [dbVar, Index.ofNat] using hcEval (vnNat.{u} b)
      have haVal : EvalVar (dbVar 1) hdb1 A
          (pushEnv (vnNat.{u} b)
            (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0))) =
            vnNat.{u} a := by
        rw [hkEval (vnNat.{u} b), hka]
      have hordNat : WellScoped 3 (ordLeAt (dbVar 1) (dbVar 0)) = true :=
        ordLeAt_wellScoped hdb1 hdb0
      have hordMK : MKFormula.WellScoped 3 1
          (Formula.toMK (ordLeAt (dbVar 1) (dbVar 0))) = true :=
        toMK_wellScoped hordNat
      rw [mkevalWith_proof_irrel trPred
        (Formula.toMK (ordLeAt (dbVar 1) (dbVar 0)))
        _ hordMK A
        (pushEnv (vnNat.{u} b)
          (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0)))
        (pushClassEnv T Fin.elim0)]
      rw [mkevalWith_toMK_iff trPred (ordLeAt (dbVar 1) (dbVar 0))
        hordNat hordMK A
        (pushEnv (vnNat.{u} b)
          (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0)))
        (pushClassEnv T Fin.elim0)]
      exact (eval_ordLeAt_nat_iff hdb1 hdb0 A
        (pushEnv (vnNat.{u} b)
          (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0))) haVal hbVal).mpr hab

private theorem mkeval_mkMirrorDiagR_iff
    (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {T : ZFSet.{u} → Prop} (hTower : TowerAxioms T)
    {n0 : ℕ} (hn0 : 0 < n0) (A k : ZFSet.{u})
    {hR : MKFormula.WellScoped 2 1
      (orMK (Formula.toMK (zeroAt (dbVar 0)))
        (.q
          (andMK
            (towerCandidateAt .z (liftVarPow 2 (dbVar 0)) (dbVar 0))
            (Formula.toMK (ordLeAt (dbVar 1) (dbVar 0)))))) = true} :
    MKEvalWith trPred
        (orMK (Formula.toMK (zeroAt (dbVar 0)))
          (.q
            (andMK
              (towerCandidateAt .z (liftVarPow 2 (dbVar 0)) (dbVar 0))
              (Formula.toMK (ordLeAt (dbVar 1) (dbVar 0)))))) hR A
        (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0))
        (pushClassEnv T Fin.elim0) ↔
      k ∈ vnNat.{u} (MirrorHier.{u} n0 n0) := by
  rw [mkeval_orMK_iff trPred A
    (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0))
    (pushClassEnv T Fin.elim0)]
  rw [mkeval_mirrorDiagZero_iff trPred (n0 := n0) (k := k)]
  rw [mkeval_mirrorDiagQ_iff trPred hTower hn0 (A := A) (k := k)]
  constructor
  · rintro (hk | ⟨b, hbC, a, hka, hab⟩)
    · subst hk
      rw [← vnNat_zero]
      exact (mem_vnNat_mirrorHier_iff hn0).mpr (Or.inl rfl)
    · rw [hka]
      exact (mem_vnNat_mirrorHier_iff hn0).mpr (Or.inr ⟨b, hbC, hab⟩)
  · intro hkmem
    rcases mem_vnNat_iff.mp hkmem with ⟨a, haLt, hka⟩
    have haMem : vnNat.{u} a ∈ vnNat.{u} (MirrorHier.{u} n0 n0) := by
      rw [← hka]
      exact hkmem
    rcases (mem_vnNat_mirrorHier_iff hn0).mp haMem with ha0 | ⟨b, hbC, hab⟩
    · left
      rw [hka, ha0, vnNat_zero]
    · right
      exact ⟨b, hbC, a, hka, hab⟩

set_option maxHeartbeats 3000000 in -- finite-set extensionality evaluation needs elaboration headroom
theorem mkeval_mkMirrorDiagZ_iff
    (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {T : ZFSet.{u} → Prop} (hTower : TowerAxioms T)
    {n0 : ℕ} (hn0 : 0 < n0) (z : ZFSet.{u})
    {hZ : MKFormula.WellScoped 1 1 mkMirrorDiagZ = true} :
    MKEvalWith trPred mkMirrorDiagZ hZ z
        (pushEnv (vnNat.{u} n0) Fin.elim0)
        (pushClassEnv T Fin.elim0) ↔
      z = vnNat.{u} (MirrorHier.{u} n0 n0) := by
  unfold mkMirrorDiagZ at hZ ⊢
  rw [mkeval_allMK_iff]
  constructor
  · intro hkAll
    rw [ZFSet.ext_iff]
    intro k
    have hL : MKFormula.WellScoped 2 1 (.m (dbVar 0) .x) = true :=
      mkMirrorDiagMember_wellScoped (dc := 1)
    have hR : MKFormula.WellScoped 2 1
        (orMK (Formula.toMK (zeroAt (dbVar 0)))
          (.q (andMK
            (towerCandidateAt .z (liftVarPow 2 (dbVar 0)) (dbVar 0))
            (Formula.toMK (ordLeAt (dbVar 1) (dbVar 0)))))) = true :=
      mkMirrorDiagRight_wellScoped (dc := 1) (by decide)
    have hBody : MKFormula.WellScoped 2 1
        (iffMK (.m (dbVar 0) .x)
          (orMK (Formula.toMK (zeroAt (dbVar 0)))
            (.q (andMK
              (towerCandidateAt .z (liftVarPow 2 (dbVar 0)) (dbVar 0))
              (Formula.toMK (ordLeAt (dbVar 1) (dbVar 0))))))) = true :=
      iffMK_wellScoped hL hR
    have hiffEval := hkAll k
    rw [mkevalWith_proof_irrel trPred
      (iffMK (.m (dbVar 0) .x)
        (orMK (Formula.toMK (zeroAt (dbVar 0)))
          (.q (andMK
            (towerCandidateAt .z (liftVarPow 2 (dbVar 0)) (dbVar 0))
            (Formula.toMK (ordLeAt (dbVar 1) (dbVar 0)))))))
      _ hBody z
      (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0))
      (pushClassEnv T Fin.elim0)] at hiffEval
    rw [mkeval_iffMK_iff trPred hL hR z
      (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0))
      (pushClassEnv T Fin.elim0)] at hiffEval
    rw [mkeval_mirrorDiagMember_iff trPred (n0 := n0) (A := z) (k := k)] at hiffEval
    rw [mkeval_mkMirrorDiagR_iff trPred hTower hn0 z k] at hiffEval
    exact hiffEval
  · intro hz
    subst hz
    intro k
    have hL : MKFormula.WellScoped 2 1 (.m (dbVar 0) .x) = true :=
      mkMirrorDiagMember_wellScoped (dc := 1)
    have hR : MKFormula.WellScoped 2 1
        (orMK (Formula.toMK (zeroAt (dbVar 0)))
          (.q (andMK
            (towerCandidateAt .z (liftVarPow 2 (dbVar 0)) (dbVar 0))
            (Formula.toMK (ordLeAt (dbVar 1) (dbVar 0)))))) = true :=
      mkMirrorDiagRight_wellScoped (dc := 1) (by decide)
    have hBody : MKFormula.WellScoped 2 1
        (iffMK (.m (dbVar 0) .x)
          (orMK (Formula.toMK (zeroAt (dbVar 0)))
            (.q (andMK
              (towerCandidateAt .z (liftVarPow 2 (dbVar 0)) (dbVar 0))
              (Formula.toMK (ordLeAt (dbVar 1) (dbVar 0))))))) = true :=
      iffMK_wellScoped hL hR
    rw [mkevalWith_proof_irrel trPred
      (iffMK (.m (dbVar 0) .x)
        (orMK (Formula.toMK (zeroAt (dbVar 0)))
          (.q (andMK
            (towerCandidateAt .z (liftVarPow 2 (dbVar 0)) (dbVar 0))
            (Formula.toMK (ordLeAt (dbVar 1) (dbVar 0)))))))
      _ hBody (vnNat.{u} (MirrorHier.{u} n0 n0))
      (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0))
      (pushClassEnv T Fin.elim0)]
    rw [mkeval_iffMK_iff trPred hL hR (vnNat.{u} (MirrorHier.{u} n0 n0))
      (pushEnv k (pushEnv (vnNat.{u} n0) Fin.elim0))
      (pushClassEnv T Fin.elim0)]
    rw [mkeval_mirrorDiagMember_iff trPred (n0 := n0)
      (A := vnNat.{u} (MirrorHier.{u} n0 n0)) (k := k)]
    rw [mkeval_mkMirrorDiagR_iff trPred hTower hn0
      (vnNat.{u} (MirrorHier.{u} n0 n0)) k]

set_option maxHeartbeats 3000000 in -- class existence and template evaluation need elaboration headroom
theorem mkeval_mkMirrorDiagTemplate_iff
    (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {n0 : ℕ} (hn0 : 0 < n0) (z : ZFSet.{u})
    {h : MKFormula.WellScoped 1 0 mkMirrorDiagTemplate = true} :
    MKEvalWith trPred mkMirrorDiagTemplate h z
        (pushEnv (vnNat.{u} n0) Fin.elim0) Fin.elim0 ↔
      z = vnNat.{u} (MirrorHier.{u} n0 n0) := by
  unfold mkMirrorDiagTemplate at h ⊢
  rw [mkeval_qc_iff]
  have hTws : MKFormula.WellScoped 1 1 (isTowerClassAt .z) = true :=
    isTowerClassAt_wellScoped (ds := 1) (dc := 1) (by decide)
  have hZws : MKFormula.WellScoped 1 1 mkMirrorDiagZ = true :=
    mkMirrorDiagZ_wellScoped (dc := 1) (by omega)
  have hBody : MKFormula.WellScoped 1 1
      (andMK (isTowerClassAt .z) mkMirrorDiagZ) = true :=
    andMK_wellScoped hTws hZws
  change (∃ X : ZFSet.{u} → Prop, MKEvalWith trPred
      (andMK (isTowerClassAt .z) mkMirrorDiagZ) hBody z
      (pushEnv (vnNat.{u} n0) Fin.elim0) (pushClassEnv X Fin.elim0)) ↔
    z = vnNat.{u} (MirrorHier.{u} n0 n0)
  constructor
  · rintro ⟨X, hX⟩
    rw [mkeval_andMK_iff trPred z
      (pushEnv (vnNat.{u} n0) Fin.elim0) (pushClassEnv X Fin.elim0)] at hX
    rcases hX with ⟨hTowerEval, hZEval⟩
    have hXeq : TowerAxioms X := by
      have hc := (mkeval_isTowerClassAt_iff trPred
        (by decide : Index.z.toNat < 1) z
        (pushEnv (vnNat.{u} n0) Fin.elim0)
        (pushClassEnv X Fin.elim0)).mp hTowerEval
      simpa only [Index.toNat_z, pushClassEnv_z] using hc
    exact (mkeval_mkMirrorDiagZ_iff trPred hXeq hn0 z).mp hZEval
  · intro hz
    refine ⟨MirrorTowerClassExt.{u}, ?_⟩
    rw [mkeval_andMK_iff trPred z
      (pushEnv (vnNat.{u} n0) Fin.elim0)
      (pushClassEnv MirrorTowerClassExt.{u} Fin.elim0)]
    constructor
    · apply (mkeval_isTowerClassAt_iff trPred
        (by decide : Index.z.toNat < 1) z
        (pushEnv (vnNat.{u} n0) Fin.elim0)
        (pushClassEnv MirrorTowerClassExt.{u} Fin.elim0)).mpr
      simpa only [Index.toNat_z, pushClassEnv_z] using
        (towerAxioms_mirrorTowerClassExt.{u})
    · exact (mkeval_mkMirrorDiagZ_iff trPred
        towerAxioms_mirrorTowerClassExt.{u} hn0 z).mpr hz

theorem mkMirrorDiagFormula_wellScoped (n : ℕ) :
    MKFormula.WellScoped 0 0 (mkMirrorDiagFormula.{u} n) = true := by
  unfold mkMirrorDiagFormula
  split_ifs with h
  · exact toMK_wellScoped (binaryFormula_wellScoped _)
  · exact mkBindStep_wellScoped (binaryFormula_wellScoped n)
      (mkMirrorDiagTemplate_wellScoped)

theorem mkMirrorDiagFormula_noTr (n : ℕ) :
    (mkMirrorDiagFormula.{u} n).noTr = true := by
  unfold mkMirrorDiagFormula
  split_ifs with h
  · exact toMK_noTr _
  · unfold mkBindStep
    simp only [MKFormula.noTr, Bool.and_eq_true]
    exact ⟨toMK_noTr _, mkMirrorDiagTemplate_noTr⟩

set_option maxHeartbeats 3000000 in -- formula congruence through the bind step needs elaboration headroom
theorem mkeval_mkMirrorDiagFormula_large {n : ℕ} (hn : 10 ^ 10 ≤ n)
    (z : ZFSet.{u})
    {h : MKFormula.WellScoped 0 0 (mkMirrorDiagFormula.{u} n) = true} :
    PureMKEval (mkMirrorDiagFormula.{u} n) h z Fin.elim0 Fin.elim0 ↔
      z = vnNat.{u} (MirrorHier.{u} n n) := by
  change MKEvalWith (fun _ _ : ZFSet.{u} => False)
    (mkMirrorDiagFormula.{u} n) h z Fin.elim0 Fin.elim0 ↔ _
  have hnlt : ¬ n < 10 ^ 10 := by omega
  have h' := h
  unfold mkMirrorDiagFormula at h'
  rw [ite_eq_right hnlt] at h'
  have hformula : mkMirrorDiagFormula.{u} n =
      mkBindStep (binaryFormula n) mkMirrorDiagTemplate := by
    unfold mkMirrorDiagFormula
    exact ite_eq_right hnlt
  rw [mkevalWith_formula_congr (trPred := fun _ _ : ZFSet.{u} => False)
    h h' hformula z Fin.elim0 Fin.elim0]
  rw [mkeval_mkBindStep_iff (trPred := fun _ _ : ZFSet.{u} => False)
    (φ := binaryFormula n) (hφ := binaryFormula_wellScoped n)
    (R := mkMirrorDiagTemplate) (hR := mkMirrorDiagTemplate_wellScoped)
    (A := z) (cenv := Fin.elim0)]
  constructor
  · rintro ⟨old, hold, ht⟩
    have heq : old = vnNat.{u} n := (binaryFormula_names n old).mp hold
    subst old
    exact (mkeval_mkMirrorDiagTemplate_iff
      (fun _ _ : ZFSet.{u} => False) (by omega) z).mp ht
  · intro hz
    refine ⟨vnNat.{u} n, (binaryFormula_names n (vnNat.{u} n)).mpr rfl, ?_⟩
    exact (mkeval_mkMirrorDiagTemplate_iff
      (fun _ _ : ZFSet.{u} => False) (by omega) z).mpr hz

theorem mkMirrorDiagFormula_pureMKName (n : ℕ) :
    PureMKName.{u} (mkMirrorDiagFormula.{u} n) (MirrorHier.{u} n n) := by
  by_cases hsmall : n < 10 ^ 10
  · unfold mkMirrorDiagFormula
    rw [ite_eq_left hsmall]
    exact className_to_pureMKName
      (binaryFormula_ClassName (MirrorHier.{u} n n))
  · have hlarge : 10 ^ 10 ≤ n := by omega
    exact ⟨mkMirrorDiagFormula_wellScoped n, mkMirrorDiagFormula_noTr n,
      fun z => mkeval_mkMirrorDiagFormula_large hlarge z⟩

private theorem mkBindStep_treeLen (φ : Formula) (R : MKFormula) :
    mkLenTree (mkBindStep φ R) =
      (substX (.b .z) φ).len + mkLenTree R + 2 := by
  unfold mkBindStep
  simp only [mkLenTree]
  have hto : mkLenTree (Formula.toMK (substX (.b .z) φ)) =
      (substX (.b .z) φ).len := by
    rw [mkLenTree_eq_len, toMK_len]
  rw [hto]
  omega

private theorem substX_bz_len_eq_bindPotential_diag (φ : Formula) :
    (substX (.b .z) φ).len = bindPotential φ := by
  unfold substX bindPotential xCost
  rw [substXAt_bz_length]

set_option maxRecDepth 200000 in
private theorem mkMirrorDiagTemplate_treeLen :
    mkLenTree mkMirrorDiagTemplate = 743746 := by
  decide

private theorem log2_half_add_one_md {n : ℕ} (hn : 2 ≤ n) :
    Nat.log2 n = Nat.log2 (n / 2) + 1 := by
  rw [Nat.log2_def n]
  simp only [hn, ↓reduceIte]

private theorem log2_mul_4096_le_self_md {n : ℕ} (hn : 65536 ≤ n) :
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
        have hlog := log2_half_add_one_md hn2
        have hmge : 65536 ≤ n / 2 := by
          rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
          omega
        have hmlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
        have ih' := ih (n / 2) hmlt hmge
        have h2m : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
        rw [hlog]
        omega

private theorem mkMirrorDiagFormula_treeLen_le_large {n : ℕ}
    (hn : 10 ^ 10 ≤ n) :
    mkLenTree (mkMirrorDiagFormula.{u} n) ≤ n := by
  have hnlt : ¬ n < 10 ^ 10 := by omega
  have hformula : mkMirrorDiagFormula.{u} n =
      mkBindStep (binaryFormula n) mkMirrorDiagTemplate := by
    unfold mkMirrorDiagFormula
    exact ite_eq_right hnlt
  have hlen : mkLenTree (mkMirrorDiagFormula.{u} n) =
      bindPotential (binaryFormula n) + 743746 + 2 := by
    rw [hformula, mkBindStep_treeLen, substX_bz_len_eq_bindPotential_diag,
      mkMirrorDiagTemplate_treeLen]
  rw [hlen]
  have hpot := binaryFormula_potential_le n
  have hlogmul := log2_mul_4096_le_self_md (n := n) (by omega)
  have hlin : 2069 * Nat.log2 n + 743814 ≤ n := by omega
  omega

private theorem rayoMK_dominates_mirrorDiag_at {n : ℕ}
    (hn : 10 ^ 10 ≤ n) :
    MirrorHier.{u} n n < RayoMK.{u} n := by
  have htree := mkMirrorDiagFormula_treeLen_le_large (n := n) hn
  have hlen : (mkMirrorDiagFormula.{u} n).len ≤ n := by
    rw [← mkLenTree_eq_len]
    exact htree
  exact lt_rayoMK_of_name hlen (mkMirrorDiagFormula_pureMKName n)

theorem rayoMK_dominates_mirrorDiag :
    ∃ C : ℕ, C ≤ 10 ^ 10 ∧
      ∀ n : ℕ, C ≤ n → MirrorHier.{u} n n < RayoMK.{u} n := by
  exact ⟨10 ^ 10, by decide,
    fun n hn => rayoMK_dominates_mirrorDiag_at.{u} hn⟩

theorem rayoMK_dominates_mirrorHier (m : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, C ≤ n →
      MirrorHier.{u} m n < RayoMK.{u} n := by
  rcases mirrorHier_mono_level.{u} with ⟨Cm, _hCm, hmono⟩
  refine ⟨10 ^ 10 + Cm + m, ?_⟩
  intro n hn
  have h10 : 10 ^ 10 ≤ n := by omega
  have hCmn : Cm ≤ n := by omega
  have hmn : m ≤ n := by omega
  exact lt_of_le_of_lt (hmono m n n hCmn hmn)
    (rayoMK_dominates_mirrorDiag_at.{u} h10)

theorem mirrorHallNumber_lt_rayoMK_googol :
    mirrorHallNumber < RayoMK.{0} (10 ^ 100) := by
  have hpow : 10 ^ 10 ≤ 10 ^ 100 :=
    Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 10 ≤ 100)
  have hdiag : MirrorHier.{0} (10 ^ 100) (10 ^ 100) <
      RayoMK.{0} (10 ^ 100) :=
    rayoMK_dominates_mirrorDiag_at.{0} hpow
  rcases mirrorHier_mono_level.{0} with ⟨Cm, hCm, hmono⟩
  have hCmpow : Cm ≤ 10 ^ 100 := hCm.trans hpow
  have h1pow : 1 ≤ 10 ^ 100 := by simp
  have hle : MirrorHier.{0} 1 (10 ^ 100) ≤
      MirrorHier.{0} (10 ^ 100) (10 ^ 100) :=
    hmono 1 (10 ^ 100) (10 ^ 100) hCmpow h1pow
  simpa only [mirrorHallNumber] using lt_of_le_of_lt hle hdiag

theorem mirrorHallNumber_lt_rayoMK :
    mirrorHallNumber < RayoMK.{0} (10 ^ 100) :=
  mirrorHallNumber_lt_rayoMK_googol

end SeventhDay
