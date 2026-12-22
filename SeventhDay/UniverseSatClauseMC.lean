/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.UniverseSatClauseM

/-! The class-membership clause of the MK satisfaction class. -/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
set_option linter.style.longLine false
set_option linter.longDeclaration false

/-- `val` is a member of the class coded by the environment lookup at `idx`. -/
def classLookupContainsMK (cenv idx val : Var) : MKFormula :=
  .q (andMK (Formula.toMK (envLookupAt (liftVar cenv) (liftVar idx) (dbVar 0)))
    (.m (liftVar val) (dbVar 0)))

theorem classLookupContainsMK_wellScoped {ds dc : ℕ} {cenv idx val : Var}
    (hc : WellScopedVar ds cenv = true) (hi : WellScopedVar ds idx = true)
    (hv : WellScopedVar ds val = true) :
    MKFormula.WellScoped ds dc (classLookupContainsMK cenv idx val) = true := by
  unfold classLookupContainsMK
  change MKFormula.WellScoped (ds + 1) dc
    (andMK (Formula.toMK (envLookupAt (liftVar cenv) (liftVar idx) (dbVar 0)))
      (.m (liftVar val) (dbVar 0))) = true
  apply andMK_wellScoped
  · exact toMK_wellScoped (envLookupAt_wellScoped (liftVar_wellScoped hc)
      (liftVar_wellScoped hi) (bound_of_lt (d := ds + 1) (k := 0) (by omega)))
  · simp only [MKFormula.WellScoped, Bool.and_eq_true]
    exact ⟨liftVar_wellScoped hv, bound_of_lt (d := ds + 1) (k := 0) (by omega)⟩

theorem mkeval_classLookupContainsMK_iff
    (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {cenv idx val : Var}
    (hc : WellScopedVar ds cenv = true) (hi : WellScopedVar ds idx = true)
    (hv : WellScopedVar ds val = true)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenvVal : Fin dc → (ZFSet.{u} → Prop)) {k : ℕ}
    (hk : EvalVar idx hi A senv = vnNat.{u} k)
    {h : MKFormula.WellScoped ds dc (classLookupContainsMK cenv idx val) = true} :
    MKEvalWith trPred (classLookupContainsMK cenv idx val) h A senv cenvVal ↔
      ∃ (F classVal : ZFSet.{u}),
        GraphLookupValue.{u} F (EvalVar cenv hc A senv) classVal k ∧
          EvalVar val hv A senv ∈ classVal := by
  unfold classLookupContainsMK
  -- Keep a copy of the hypothesis with the head constructor exposed; dependent
  -- proof erasure in `MKEvalWith` needs this syntactic form for `.q`.
  unfold classLookupContainsMK at h
  have hBodyW : MKFormula.WellScoped (ds + 1) dc
      (andMK (Formula.toMK (envLookupAt (liftVar cenv) (liftVar idx) (dbVar 0)))
        (.m (liftVar val) (dbVar 0))) = true := by
    simpa only [MKFormula.WellScoped] using h
  constructor
  · intro hE
    rw [mkeval_q_iff trPred A senv cenvVal] at hE
    rcases hE with ⟨classVal, hBody⟩
    have hBody' : MKEvalWith trPred
        (andMK (Formula.toMK (envLookupAt (liftVar cenv) (liftVar idx) (dbVar 0)))
          (.m (liftVar val) (dbVar 0))) hBodyW A (pushEnv classVal senv) cenvVal :=
      (mkevalWith_proof_irrel trPred
        (andMK (Formula.toMK (envLookupAt (liftVar cenv) (liftVar idx) (dbVar 0)))
          (.m (liftVar val) (dbVar 0))) _ hBodyW A (pushEnv classVal senv) cenvVal).mp hBody
    rw [mkeval_andMK_iff trPred A (pushEnv classVal senv) cenvVal] at hBody'
    rcases hBody' with ⟨hLook, hMem⟩
    have h0 : WellScopedVar (ds + 1) (dbVar 0) = true :=
      bound_of_lt (d := ds + 1) (k := 0) (by omega)
    have hk' : EvalVar (liftVar idx) (liftVar_wellScoped hi) A
        (pushEnv classVal senv) = vnNat.{u} k := by
      rw [evalVar_liftVar hi A classVal senv, hk]
    have hL := (mkevalWith_toMK_iff trPred
      (envLookupAt (liftVar cenv) (liftVar idx) (dbVar 0))
      (envLookupAt_wellScoped (liftVar_wellScoped hc) (liftVar_wellScoped hi) h0)
      (toMK_wellScoped (envLookupAt_wellScoped (liftVar_wellScoped hc)
        (liftVar_wellScoped hi) h0)) A (pushEnv classVal senv) cenvVal).mp hLook
    rw [eval_envLookupAt_iff_graph (liftVar_wellScoped hc) (liftVar_wellScoped hi) h0
      A (pushEnv classVal senv) hk'] at hL
    rcases hL with ⟨F, hF⟩
    have h0Ev : EvalVar (dbVar 0) h0 A (pushEnv classVal senv) = classVal :=
      evalVar_zero_any_arith A classVal senv h0
    have hcLift : EvalVar (liftVar cenv) (liftVar_wellScoped hc) A
        (pushEnv classVal senv) = EvalVar cenv hc A senv :=
      evalVar_liftVar hc A classVal senv
    have hF' : GraphLookupValue F (EvalVar cenv hc A senv) classVal k := by
      simpa only [hcLift, h0Ev] using hF
    rw [mkeval_m_iff trPred A (pushEnv classVal senv) cenvVal] at hMem
    have hvalLift : EvalVar (liftVar val) (liftVar_wellScoped hv) A
        (pushEnv classVal senv) = EvalVar val hv A senv :=
      evalVar_liftVar hv A classVal senv
    have hMem' : EvalVar val hv A senv ∈ classVal := by
      simpa only [hvalLift, h0Ev] using hMem
    exact ⟨F, classVal, hF', hMem'⟩
  · rintro ⟨F, classVal, hF, hMem⟩
    apply (mkeval_q_iff trPred A senv cenvVal).mpr
    refine ⟨classVal, ?_⟩
    apply (mkevalWith_proof_irrel trPred
      (andMK (Formula.toMK (envLookupAt (liftVar cenv) (liftVar idx) (dbVar 0)))
        (.m (liftVar val) (dbVar 0))) hBodyW _ A (pushEnv classVal senv) cenvVal).mp
    rw [mkeval_andMK_iff trPred A (pushEnv classVal senv) cenvVal]
    let h0 : WellScopedVar (ds + 1) (dbVar 0) = true :=
      bound_of_lt (d := ds + 1) (k := 0) (by omega)
    have h0Ev : EvalVar (dbVar 0) (bound_of_lt (d := ds + 1) (k := 0) (by omega))
        A (pushEnv classVal senv) = classVal :=
      evalVar_zero_any_arith A classVal senv
        (bound_of_lt (d := ds + 1) (k := 0) (by omega))
    have hcLift : EvalVar (liftVar cenv) (liftVar_wellScoped hc) A
        (pushEnv classVal senv) = EvalVar cenv hc A senv :=
      evalVar_liftVar hc A classVal senv
    have hvalLift : EvalVar (liftVar val) (liftVar_wellScoped hv) A
        (pushEnv classVal senv) = EvalVar val hv A senv :=
      evalVar_liftVar hv A classVal senv
    constructor
    · apply (mkevalWith_toMK_iff trPred
        (envLookupAt (liftVar cenv) (liftVar idx) (dbVar 0))
        (envLookupAt_wellScoped (liftVar_wellScoped hc) (liftVar_wellScoped hi)
          (bound_of_lt (d := ds + 1) (k := 0) (by omega)))
        (toMK_wellScoped (envLookupAt_wellScoped (liftVar_wellScoped hc)
          (liftVar_wellScoped hi) (bound_of_lt (d := ds + 1) (k := 0) (by omega))))
        A (pushEnv classVal senv) cenvVal).mpr
      exact (eval_envLookupAt_iff_graph (liftVar_wellScoped hc) (liftVar_wellScoped hi)
        h0 A (pushEnv classVal senv)
        (by rw [evalVar_liftVar hi A classVal senv, hk])).mpr
        ⟨F, by simpa only [hcLift, h0Ev] using hF⟩
    · rw [mkeval_m_iff trPred A (pushEnv classVal senv) cenvVal]
      simpa only [hvalLift, h0Ev] using hMem

def setClauseMCBody (T_idx : Index)
    (q J a dv x env senv cenv u idx valU : Var) : MKFormula :=
  impMK (setSatGuardMK q J a dv x env senv cenv)
    (impMK (Formula.toMK (tripleTagAt a 2 u idx))
      (impMK (Formula.toMK (isVarZFAt u J))
        (impMK (Formula.toMK (isFiniteOrdAt idx))
          (impMK (Formula.toMK (ordLtAt idx dv))
            (impMK (Formula.toMK (evalTermAt u x senv valU))
              (iffMK (.mc q T_idx) (classLookupContainsMK cenv idx valU)))))))

def setClauseMC (T_idx : Index) : MKFormula :=
  allMKN 11 (setClauseMCBody T_idx (dbVar 10) (dbVar 9) (dbVar 8)
    (dbVar 7) (dbVar 6) (dbVar 5) (dbVar 4) (dbVar 3)
    (dbVar 2) (dbVar 1) (dbVar 0))

theorem setClauseMC_wellScoped {ds dc : ℕ} {T_idx : Index}
    (hC : T_idx.toNat < dc) :
    MKFormula.WellScoped ds dc (setClauseMC T_idx) = true := by
  unfold setClauseMC
  apply allMKN_wellScoped
  unfold setClauseMCBody
  have h0 : WellScopedVar (ds + 11) (dbVar 0) = true := bound_of_lt (d := ds + 11) (k := 0) (by omega)
  have h1 : WellScopedVar (ds + 11) (dbVar 1) = true := bound_of_lt (d := ds + 11) (k := 1) (by omega)
  have h2 : WellScopedVar (ds + 11) (dbVar 2) = true := bound_of_lt (d := ds + 11) (k := 2) (by omega)
  have h3 : WellScopedVar (ds + 11) (dbVar 3) = true := bound_of_lt (d := ds + 11) (k := 3) (by omega)
  have h4 : WellScopedVar (ds + 11) (dbVar 4) = true := bound_of_lt (d := ds + 11) (k := 4) (by omega)
  have h5 : WellScopedVar (ds + 11) (dbVar 5) = true := bound_of_lt (d := ds + 11) (k := 5) (by omega)
  have h6 : WellScopedVar (ds + 11) (dbVar 6) = true := bound_of_lt (d := ds + 11) (k := 6) (by omega)
  have h7 : WellScopedVar (ds + 11) (dbVar 7) = true := bound_of_lt (d := ds + 11) (k := 7) (by omega)
  have h8 : WellScopedVar (ds + 11) (dbVar 8) = true := bound_of_lt (d := ds + 11) (k := 8) (by omega)
  have h9 : WellScopedVar (ds + 11) (dbVar 9) = true := bound_of_lt (d := ds + 11) (k := 9) (by omega)
  have h10 : WellScopedVar (ds + 11) (dbVar 10) = true := bound_of_lt (d := ds + 11) (k := 10) (by omega)
  apply impMK_wellScoped
  · exact setSatGuardMK_wellScoped h10 h9 h8 h7 h6 h5 h4 h3
  apply impMK_wellScoped
  · exact toMK_wellScoped (tripleTagAt_wellScoped 2 h8 h2 h1)
  apply impMK_wellScoped
  · exact toMK_wellScoped (isVarZFAt_wellScoped h2 h9)
  apply impMK_wellScoped
  · exact toMK_wellScoped (isFiniteOrdAt_wellScoped h1)
  apply impMK_wellScoped
  · exact toMK_wellScoped (ordLtAt_wellScoped h1 h7)
  apply impMK_wellScoped
  · exact toMK_wellScoped (evalTermAt_wellScoped h2 h6 h4 h0)
  apply iffMK_wellScoped
  · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h10, hC⟩
  · exact classLookupContainsMK_wellScoped h3 h1 h0

set_option maxHeartbeats 2200000 in
-- The dependent eleven-quantifier clause needs additional elaboration headroom.
theorem mkeval_setClauseMC_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {T_idx : Index} (hC : T_idx.toNat < dc)
    (A : ZFSet.{u}) (senv0 : Fin ds → ZFSet.{u})
    (cenv0 : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped ds dc (setClauseMC T_idx) = true} :
    MKEvalWith trPred (setClauseMC T_idx) h A senv0 cenv0 ↔
      ∀ (q J a dv x env senv cenv u idx valU : ZFSet.{u}) (dS dC idxN : ℕ),
        SetSatGuard q J a dv x env senv cenv dS dC →
        a = ZFSet.pair (vnNat.{u} 2) (ZFSet.pair u idx) →
        IsVarCodeAt dS u → idx = vnNat.{u} idxN → idxN < dC →
        TermCodeVal.{u} u x senv valU →
        (cenv0 ⟨T_idx.toNat, hC⟩ q ↔ ∃ (F classVal : ZFSet.{u}),
          GraphLookupValue.{u} F cenv classVal idxN ∧ valU ∈ classVal) := by
  unfold setClauseMC at h ⊢
  simp only [allMKN] at h ⊢
  constructor
  · intro hE q J a dv x env senv cenv u idx valU dS dC idxN hg hshape hvU hidx hidxC htU
    let E11 : Fin (ds + 11) → ZFSet.{u} :=
      pushEnv valU (pushEnv idx (pushEnv u (pushEnv cenv (pushEnv senv (pushEnv env
        (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0))))))))))
    have h0 : WellScopedVar (ds + 11) (dbVar 0) = true := bound_of_lt (d := ds + 11) (k := 0) (by omega)
    have h1 : WellScopedVar (ds + 11) (dbVar 1) = true := bound_of_lt (d := ds + 11) (k := 1) (by omega)
    have h2 : WellScopedVar (ds + 11) (dbVar 2) = true := bound_of_lt (d := ds + 11) (k := 2) (by omega)
    have h3 : WellScopedVar (ds + 11) (dbVar 3) = true := bound_of_lt (d := ds + 11) (k := 3) (by omega)
    have h4 : WellScopedVar (ds + 11) (dbVar 4) = true := bound_of_lt (d := ds + 11) (k := 4) (by omega)
    have h5 : WellScopedVar (ds + 11) (dbVar 5) = true := bound_of_lt (d := ds + 11) (k := 5) (by omega)
    have h6 : WellScopedVar (ds + 11) (dbVar 6) = true := bound_of_lt (d := ds + 11) (k := 6) (by omega)
    have h7 : WellScopedVar (ds + 11) (dbVar 7) = true := bound_of_lt (d := ds + 11) (k := 7) (by omega)
    have h8 : WellScopedVar (ds + 11) (dbVar 8) = true := bound_of_lt (d := ds + 11) (k := 8) (by omega)
    have h9 : WellScopedVar (ds + 11) (dbVar 9) = true := bound_of_lt (d := ds + 11) (k := 9) (by omega)
    have h10 : WellScopedVar (ds + 11) (dbVar 10) = true := bound_of_lt (d := ds + 11) (k := 10) (by omega)
    have hqEv : EvalVar (dbVar 10) h10 A E11 = q := by simp only [E11]; tower_evalVar
    have hJEv : EvalVar (dbVar 9) h9 A E11 = J := by simp only [E11]; tower_evalVar
    have hAEv : EvalVar (dbVar 8) h8 A E11 = a := by simp only [E11]; tower_evalVar
    have hDvEv : EvalVar (dbVar 7) h7 A E11 = dv := by simp only [E11]; tower_evalVar
    have hXEv : EvalVar (dbVar 6) h6 A E11 = x := by simp only [E11]; tower_evalVar
    have hEnvEv : EvalVar (dbVar 5) h5 A E11 = env := by simp only [E11]; tower_evalVar
    have hSenvEv : EvalVar (dbVar 4) h4 A E11 = senv := by simp only [E11]; tower_evalVar
    have hCenvEv : EvalVar (dbVar 3) h3 A E11 = cenv := by simp only [E11]; tower_evalVar
    have hUEv : EvalVar (dbVar 2) h2 A E11 = u := by simp only [E11]; tower_evalVar
    have hIdxEv : EvalVar (dbVar 1) h1 A E11 = idx := by simp only [E11]; tower_evalVar
    have hValUEv : EvalVar (dbVar 0) h0 A E11 = valU := by simp only [E11]; tower_evalVar
    rw [mkeval_allMK_iff trPred A senv0 cenv0] at hE
    have hE := hE q
    rw [mkeval_allMK_iff trPred A (pushEnv q senv0) cenv0] at hE
    have hE := hE J
    rw [mkeval_allMK_iff trPred A (pushEnv J (pushEnv q senv0)) cenv0] at hE
    have hE := hE a
    rw [mkeval_allMK_iff trPred A (pushEnv a (pushEnv J (pushEnv q senv0))) cenv0] at hE
    have hE := hE dv
    rw [mkeval_allMK_iff trPred A (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0)))) cenv0] at hE
    have hE := hE x
    rw [mkeval_allMK_iff trPred A (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0))))) cenv0] at hE
    have hE := hE env
    rw [mkeval_allMK_iff trPred A (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0)))))) cenv0] at hE
    have hE := hE senv
    rw [mkeval_allMK_iff trPred A (pushEnv senv (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0))))))) cenv0] at hE
    have hE := hE cenv
    rw [mkeval_allMK_iff trPred A (pushEnv cenv (pushEnv senv (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0)))))))) cenv0] at hE
    have hE := hE u
    rw [mkeval_allMK_iff trPred A (pushEnv u (pushEnv cenv (pushEnv senv (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0))))))))) cenv0] at hE
    have hE := hE idx
    rw [mkeval_allMK_iff trPred A (pushEnv idx (pushEnv u (pushEnv cenv (pushEnv senv (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0)))))))))) cenv0] at hE
    have hE := hE valU
    change MKEvalWith trPred (setClauseMCBody T_idx (dbVar 10) (dbVar 9) (dbVar 8)
      (dbVar 7) (dbVar 6) (dbVar 5) (dbVar 4) (dbVar 3)
      (dbVar 2) (dbVar 1) (dbVar 0)) _ A E11 cenv0 at hE
    unfold setClauseMCBody at hE
    rw [mkeval_impMK_iff trPred A E11 cenv0] at hE
    rw [mkeval_impMK_iff trPred A E11 cenv0] at hE
    rw [mkeval_impMK_iff trPred A E11 cenv0] at hE
    rw [mkeval_impMK_iff trPred A E11 cenv0] at hE
    rw [mkeval_impMK_iff trPred A E11 cenv0] at hE
    rw [mkeval_impMK_iff trPred A E11 cenv0] at hE
    rcases hg with ⟨hgq,hgJ,hgDv,hgEnv,hgPreS,hgPreC⟩
    have hGuardM : MKEvalWith trPred
        (setSatGuardMK (dbVar 10) (dbVar 9) (dbVar 8) (dbVar 7)
          (dbVar 6) (dbVar 5) (dbVar 4) (dbVar 3))
        (setSatGuardMK_wellScoped h10 h9 h8 h7 h6 h5 h4 h3) A E11 cenv0 := by
      apply (mkeval_setSatGuardMK_iff trPred h10 h9 h8 h7 h6 h5 h4 h3 A E11 cenv0).mpr
      refine ⟨dS, dC, ?_⟩
      simpa only [hqEv,hJEv,hAEv,hDvEv,hXEv,hEnvEv,hSenvEv,hCenvEv] using
        (show SetSatGuard q J a dv x env senv cenv dS dC from ⟨hgq,hgJ,hgDv,hgEnv,hgPreS,hgPreC⟩)
    have hTripleM : MKEvalWith trPred
        (Formula.toMK (tripleTagAt (dbVar 8) 2 (dbVar 2) (dbVar 1)))
        (toMK_wellScoped (tripleTagAt_wellScoped 2 h8 h2 h1)) A E11 cenv0 := by
      apply (mkevalWith_toMK_iff trPred (tripleTagAt (dbVar 8) 2 (dbVar 2) (dbVar 1))
        (tripleTagAt_wellScoped 2 h8 h2 h1)
        (toMK_wellScoped (tripleTagAt_wellScoped 2 h8 h2 h1)) A E11 cenv0).mpr
      rw [eval_tripleTagAt_any 2 h8 h2 h1 A E11]
      simpa only [hAEv,hUEv,hIdxEv] using hshape
    have hVarUM : MKEvalWith trPred (Formula.toMK (isVarZFAt (dbVar 2) (dbVar 9)))
        (toMK_wellScoped (isVarZFAt_wellScoped h2 h9)) A E11 cenv0 := by
      apply (mkevalWith_toMK_iff trPred (isVarZFAt (dbVar 2) (dbVar 9))
        (isVarZFAt_wellScoped h2 h9)
        (toMK_wellScoped (isVarZFAt_wellScoped h2 h9)) A E11 cenv0).mpr
      rw [eval_isVarZFAt_iff h2 h9 A E11 (by rw [hJEv, hgJ])]
      simpa only [IsVarCodeAt, hUEv] using hvU
    have hFinM : MKEvalWith trPred (Formula.toMK (isFiniteOrdAt (dbVar 1)))
        (toMK_wellScoped (isFiniteOrdAt_wellScoped h1)) A E11 cenv0 := by
      apply (mkevalWith_toMK_iff trPred (isFiniteOrdAt (dbVar 1))
        (isFiniteOrdAt_wellScoped h1) (toMK_wellScoped (isFiniteOrdAt_wellScoped h1))
        A E11 cenv0).mpr
      exact (eval_isFiniteOrdAt_any h1 A E11).mpr ⟨idxN, by rw [hIdxEv, hidx]⟩
    have hLtM : MKEvalWith trPred (Formula.toMK (ordLtAt (dbVar 1) (dbVar 7)))
        (toMK_wellScoped (ordLtAt_wellScoped h1 h7)) A E11 cenv0 := by
      apply (mkevalWith_toMK_iff trPred (ordLtAt (dbVar 1) (dbVar 7))
        (ordLtAt_wellScoped h1 h7) (toMK_wellScoped (ordLtAt_wellScoped h1 h7))
        A E11 cenv0).mpr
      rw [eval_ordLtAt_any h1 h7 A E11 (by rw [hIdxEv, hidx]) (by rw [hDvEv, hgDv])]
      exact hidxC
    have hTermM : MKEvalWith trPred
        (Formula.toMK (evalTermAt (dbVar 2) (dbVar 6) (dbVar 4) (dbVar 0)))
        (toMK_wellScoped (evalTermAt_wellScoped h2 h6 h4 h0)) A E11 cenv0 := by
      apply (mkevalWith_toMK_iff trPred (evalTermAt (dbVar 2) (dbVar 6) (dbVar 4) (dbVar 0))
        (evalTermAt_wellScoped h2 h6 h4 h0)
        (toMK_wellScoped (evalTermAt_wellScoped h2 h6 h4 h0)) A E11 cenv0).mpr
      rw [eval_evalTermAt_iff_graph h2 h6 h4 h0 A E11]
      simpa only [hUEv,hXEv,hSenvEv,hValUEv] using htU
    have hCon := hE hGuardM hTripleM hVarUM hFinM hLtM hTermM
    have hmcW : MKFormula.WellScoped (ds + 11) dc (.mc (dbVar 10) T_idx) = true := by
      simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h10, hC⟩
    have hrW : MKFormula.WellScoped (ds + 11) dc
        (classLookupContainsMK (dbVar 3) (dbVar 1) (dbVar 0)) = true :=
      classLookupContainsMK_wellScoped h3 h1 h0
    rw [mkevalWith_proof_irrel trPred
      (iffMK (.mc (dbVar 10) T_idx) (classLookupContainsMK (dbVar 3) (dbVar 1) (dbVar 0)))
      _ (iffMK_wellScoped hmcW hrW) A E11 cenv0] at hCon
    rw [mkeval_iffMK_iff (φ := .mc (dbVar 10) T_idx)
      (ψ := classLookupContainsMK (dbVar 3) (dbVar 1) (dbVar 0))
      trPred hmcW hrW A E11 cenv0] at hCon
    rw [mkeval_mc_iff trPred hC A E11 cenv0,
      mkeval_classLookupContainsMK_iff trPred h3 h1 h0 A E11 cenv0
        (by rw [hIdxEv, hidx]), hqEv] at hCon
    have hCon' := hCon
    rw [hCenvEv, hValUEv] at hCon'
    exact hCon'
  · intro hR
    rw [mkeval_allMK_iff trPred A senv0 cenv0]; intro q
    rw [mkeval_allMK_iff trPred A (pushEnv q senv0) cenv0]; intro J
    rw [mkeval_allMK_iff trPred A (pushEnv J (pushEnv q senv0)) cenv0]; intro a
    rw [mkeval_allMK_iff trPred A (pushEnv a (pushEnv J (pushEnv q senv0))) cenv0]; intro dv
    rw [mkeval_allMK_iff trPred A (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0)))) cenv0]; intro x
    rw [mkeval_allMK_iff trPred A (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0))))) cenv0]; intro env
    rw [mkeval_allMK_iff trPred A (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0)))))) cenv0]; intro senv
    rw [mkeval_allMK_iff trPred A (pushEnv senv (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0))))))) cenv0]; intro cenv
    rw [mkeval_allMK_iff trPred A (pushEnv cenv (pushEnv senv (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0)))))))) cenv0]; intro u
    rw [mkeval_allMK_iff trPred A (pushEnv u (pushEnv cenv (pushEnv senv (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0))))))))) cenv0]; intro idx
    rw [mkeval_allMK_iff trPred A (pushEnv idx (pushEnv u (pushEnv cenv (pushEnv senv (pushEnv env (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0)))))))))) cenv0]; intro valU
    let E11 : Fin (ds + 11) → ZFSet.{u} :=
      pushEnv valU (pushEnv idx (pushEnv u (pushEnv cenv (pushEnv senv (pushEnv env
        (pushEnv x (pushEnv dv (pushEnv a (pushEnv J (pushEnv q senv0))))))))))
    change MKEvalWith trPred (setClauseMCBody T_idx (dbVar 10) (dbVar 9) (dbVar 8)
      (dbVar 7) (dbVar 6) (dbVar 5) (dbVar 4) (dbVar 3)
      (dbVar 2) (dbVar 1) (dbVar 0)) _ A E11 cenv0
    have h0 : WellScopedVar (ds + 11) (dbVar 0) = true := bound_of_lt (d := ds + 11) (k := 0) (by omega)
    have h1 : WellScopedVar (ds + 11) (dbVar 1) = true := bound_of_lt (d := ds + 11) (k := 1) (by omega)
    have h2 : WellScopedVar (ds + 11) (dbVar 2) = true := bound_of_lt (d := ds + 11) (k := 2) (by omega)
    have h3 : WellScopedVar (ds + 11) (dbVar 3) = true := bound_of_lt (d := ds + 11) (k := 3) (by omega)
    have h4 : WellScopedVar (ds + 11) (dbVar 4) = true := bound_of_lt (d := ds + 11) (k := 4) (by omega)
    have h5 : WellScopedVar (ds + 11) (dbVar 5) = true := bound_of_lt (d := ds + 11) (k := 5) (by omega)
    have h6 : WellScopedVar (ds + 11) (dbVar 6) = true := bound_of_lt (d := ds + 11) (k := 6) (by omega)
    have h7 : WellScopedVar (ds + 11) (dbVar 7) = true := bound_of_lt (d := ds + 11) (k := 7) (by omega)
    have h8 : WellScopedVar (ds + 11) (dbVar 8) = true := bound_of_lt (d := ds + 11) (k := 8) (by omega)
    have h9 : WellScopedVar (ds + 11) (dbVar 9) = true := bound_of_lt (d := ds + 11) (k := 9) (by omega)
    have h10 : WellScopedVar (ds + 11) (dbVar 10) = true := bound_of_lt (d := ds + 11) (k := 10) (by omega)
    have hqEv : EvalVar (dbVar 10) h10 A E11 = q := by simp only [E11]; tower_evalVar
    have hJEv : EvalVar (dbVar 9) h9 A E11 = J := by simp only [E11]; tower_evalVar
    have hAEv : EvalVar (dbVar 8) h8 A E11 = a := by simp only [E11]; tower_evalVar
    have hDvEv : EvalVar (dbVar 7) h7 A E11 = dv := by simp only [E11]; tower_evalVar
    have hXEv : EvalVar (dbVar 6) h6 A E11 = x := by simp only [E11]; tower_evalVar
    have hEnvEv : EvalVar (dbVar 5) h5 A E11 = env := by simp only [E11]; tower_evalVar
    have hSenvEv : EvalVar (dbVar 4) h4 A E11 = senv := by simp only [E11]; tower_evalVar
    have hCenvEv : EvalVar (dbVar 3) h3 A E11 = cenv := by simp only [E11]; tower_evalVar
    have hUEv : EvalVar (dbVar 2) h2 A E11 = u := by simp only [E11]; tower_evalVar
    have hIdxEv : EvalVar (dbVar 1) h1 A E11 = idx := by simp only [E11]; tower_evalVar
    have hValUEv : EvalVar (dbVar 0) h0 A E11 = valU := by simp only [E11]; tower_evalVar
    unfold setClauseMCBody
    rw [mkeval_impMK_iff trPred A E11 cenv0]
    rw [mkeval_impMK_iff trPred A E11 cenv0]
    rw [mkeval_impMK_iff trPred A E11 cenv0]
    rw [mkeval_impMK_iff trPred A E11 cenv0]
    rw [mkeval_impMK_iff trPred A E11 cenv0]
    rw [mkeval_impMK_iff trPred A E11 cenv0]
    have hmcW : MKFormula.WellScoped (ds + 11) dc (.mc (dbVar 10) T_idx) = true := by
      simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h10, hC⟩
    have hrW : MKFormula.WellScoped (ds + 11) dc
        (classLookupContainsMK (dbVar 3) (dbVar 1) (dbVar 0)) = true :=
      classLookupContainsMK_wellScoped h3 h1 h0
    rw [mkeval_iffMK_iff (φ := .mc (dbVar 10) T_idx)
      (ψ := classLookupContainsMK (dbVar 3) (dbVar 1) (dbVar 0))
      trPred hmcW hrW A E11 cenv0]
    rw [mkeval_mc_iff trPred hC A E11 cenv0, hqEv]
    rw [mkeval_setSatGuardMK_iff trPred h10 h9 h8 h7 h6 h5 h4 h3 A E11 cenv0]
    rw [mkevalWith_toMK_iff trPred (tripleTagAt (dbVar 8) 2 (dbVar 2) (dbVar 1))
      (tripleTagAt_wellScoped 2 h8 h2 h1)
      (toMK_wellScoped (tripleTagAt_wellScoped 2 h8 h2 h1)) A E11 cenv0]
    rw [eval_tripleTagAt_any 2 h8 h2 h1 A E11]
    rw [hAEv, hUEv, hIdxEv]
    rw [mkevalWith_toMK_iff trPred (isVarZFAt (dbVar 2) (dbVar 9))
      (isVarZFAt_wellScoped h2 h9)
      (toMK_wellScoped (isVarZFAt_wellScoped h2 h9)) A E11 cenv0]
    rw [mkevalWith_toMK_iff trPred (isFiniteOrdAt (dbVar 1))
      (isFiniteOrdAt_wellScoped h1)
      (toMK_wellScoped (isFiniteOrdAt_wellScoped h1)) A E11 cenv0]
    rw [mkevalWith_toMK_iff trPred (ordLtAt (dbVar 1) (dbVar 7))
      (ordLtAt_wellScoped h1 h7)
      (toMK_wellScoped (ordLtAt_wellScoped h1 h7)) A E11 cenv0]
    rw [mkevalWith_toMK_iff trPred (evalTermAt (dbVar 2) (dbVar 6) (dbVar 4) (dbVar 0))
      (evalTermAt_wellScoped h2 h6 h4 h0)
      (toMK_wellScoped (evalTermAt_wellScoped h2 h6 h4 h0)) A E11 cenv0]
    rw [eval_evalTermAt_iff_graph h2 h6 h4 h0 A E11]
    rw [hUEv, hXEv, hSenvEv, hValUEv]
    intro hg hshape hvUM hFinM hLtM htU
    rcases hg with ⟨dS, dC, hg⟩
    rcases hg with ⟨hgq, hgJ, hgDv, hgEnv, hgPreS, hgPreC⟩
    have hg' : SetSatGuard q J a dv x env senv cenv dS dC := by
      simpa only [hqEv, hJEv, hAEv, hDvEv, hXEv, hEnvEv, hSenvEv, hCenvEv] using
        (show SetSatGuard (EvalVar (dbVar 10) h10 A E11)
            (EvalVar (dbVar 9) h9 A E11) (EvalVar (dbVar 8) h8 A E11)
            (EvalVar (dbVar 7) h7 A E11) (EvalVar (dbVar 6) h6 A E11)
            (EvalVar (dbVar 5) h5 A E11) (EvalVar (dbVar 4) h4 A E11)
            (EvalVar (dbVar 3) h3 A E11) dS dC from
          ⟨hgq, hgJ, hgDv, hgEnv, hgPreS, hgPreC⟩)
    have hVarU : IsVarCodeAt dS u := by
      have h := (eval_isVarZFAt_iff h2 h9 A E11 hgJ).mp hvUM
      simpa only [IsVarCodeAt, hUEv] using h
    rcases (eval_isFiniteOrdAt_any h1 A E11).mp hFinM with ⟨idxN, hidxN⟩
    have hidx' : idx = vnNat idxN := by rw [← hIdxEv, hidxN]
    have hLt : idxN < dC :=
      (eval_ordLtAt_any h1 h7 A E11 hidxN hgDv).mp hLtM
    rw [mkeval_classLookupContainsMK_iff trPred h3 h1 h0 A E11 cenv0
      (by rw [hIdxEv, hidx'])]
    exact hR q J a dv x env senv cenv u idx valU dS dC idxN hg'
      hshape hVarU hidx' hLt htU

end SeventhDay
