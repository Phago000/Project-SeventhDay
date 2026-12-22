/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.MKMirrorTower

/-! Evaluation of finite environment prefixes and the guarded truth-tower layer. -/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false

def EnvPrefixVal (E : ZFSet.{u}) (d : ℕ) : Prop :=
  ∀ i < d, ∃ V F : ZFSet.{u}, GraphLookupValue F E V i

def envPrefixAt (env dv : Var) : MKFormula :=
  andMK (Formula.toMK (isFiniteOrdAt dv))
    (allMKN 1
      (impMK (Formula.toMK (isFiniteOrdAt (dbVar 0)))
        (impMK (Formula.toMK (ordLtAt (dbVar 0) (liftVar dv)))
          (notMK (allMKN 1
            (notMK (Formula.toMK
              (envLookupAt (liftVar (liftVar env)) (dbVar 1) (dbVar 0)))))))))

theorem envPrefixAt_wellScoped {ds dc : ℕ} {env dv : Var}
    (henv : WellScopedVar ds env = true) (hdv : WellScopedVar ds dv = true) :
    MKFormula.WellScoped ds dc (envPrefixAt env dv) = true := by
  unfold envPrefixAt
  apply andMK_wellScoped
  · exact toMK_wellScoped (isFiniteOrdAt_wellScoped hdv)
  apply allMKN_wellScoped
  apply impMK_wellScoped
  · exact toMK_wellScoped (isFiniteOrdAt_wellScoped (bound_zero_pair ds))
  apply impMK_wellScoped
  · exact toMK_wellScoped
      (ordLtAt_wellScoped (bound_zero_pair ds) (liftVar_wellScoped hdv))
  apply notMK_wellScoped
  apply allMKN_wellScoped
  apply notMK_wellScoped
  exact toMK_wellScoped
    (envLookupAt_wellScoped (liftVarPow_wellScoped henv 2)
      (bound_one_scoped ds) (bound_zero_pair (ds + 1)))


theorem index_ofNat_succ (i : ℕ) :
    Index.ofNat (Nat.succ i) = .s (Index.ofNat i) := rfl

theorem evalVar_dbVar_succ {M : Type u} {d : ℕ} (i : ℕ) (hi : i < d)
    (y : M) (a : M) (env : Fin d → M) :
    EvalVar (dbVar (Nat.succ i))
        (bound_of_lt (d := d + 1) (k := Nat.succ i) (by omega)) a (pushEnv y env) =
      EvalVar (dbVar i) (bound_of_lt (d := d) (k := i) (by omega)) a env := by
  simpa only [dbVar, index_ofNat_succ] using
    evalVar_bound_under_push_arith (d := d) (i := Index.ofNat i) a y env
      (hv := bound_of_lt (d := d) (k := i) (by omega))
      (hv' := bound_of_lt (d := d + 1) (k := Nat.succ i) (by omega))

theorem evalVar_dbVar_zero {M : Type u} {d : ℕ} (y : M) (env : Fin d → M)
    (a : M) (hv : WellScopedVar (d + 1) (dbVar 0) = true) :
    EvalVar (dbVar 0) hv a (pushEnv y env) = y := by
  change EvalVar (.b .z) _ a (pushEnv y env) = y
  exact evalVar_zero_any_arith a y env _

theorem index_ofNat_zero : Index.ofNat 0 = Index.z := rfl
theorem index_ofNat_one : Index.ofNat 1 = Index.s Index.z := rfl

macro "tower_evalVar" : tactic => `(tactic|
  (repeat (first | rw [evalVar_dbVar_succ (i := _) (by omega)] | exact evalVar_dbVar_zero _ _ _ _)))


set_option maxHeartbeats 1800000 in -- dependent tower evaluation needs elaboration headroom
theorem mkeval_envPrefixAt_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {env dv : Var}
    (henv : WellScopedVar ds env = true) (hdv : WellScopedVar ds dv = true)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped ds dc (envPrefixAt env dv) = true} :
    MKEvalWith trPred (envPrefixAt env dv) h A senv cenv ↔
      ∃ d : ℕ, EvalVar dv hdv A senv = vnNat.{u} d ∧
        EnvPrefixVal (EvalVar env henv A senv) d := by
  unfold envPrefixAt at h ⊢
  rw [mkeval_andMK_iff trPred A senv cenv]
  constructor
  · rintro ⟨hf, hrest⟩
    have hfE := (mkevalWith_toMK_iff trPred (isFiniteOrdAt dv) (isFiniteOrdAt_wellScoped hdv)
      (toMK_wellScoped (isFiniteOrdAt_wellScoped hdv)) A senv cenv).mp hf
    rcases (eval_isFiniteOrdAt_any hdv A senv).mp hfE with ⟨d, hdvEq⟩
    refine ⟨d, hdvEq, ?_⟩
    simp only [allMKN] at hrest
    rw [mkeval_allMK_iff trPred A senv cenv] at hrest
    intro i hi
    let iVal : ZFSet.{u} := vnNat.{u} i
    let E10 : Fin (ds + 1) → ZFSet.{u} := pushEnv iVal senv
    have h0 : WellScopedVar (ds + 1) (dbVar 0) = true :=
      bound_of_lt (d := ds + 1) (k := 0) (by omega)
    have hdvLift : WellScopedVar (ds + 1) (liftVar dv) = true :=
      liftVar_wellScoped hdv
    have hiEv : EvalVar (dbVar 0) h0 A E10 = iVal := by
      simp only [E10]
      tower_evalVar
    have hbody := hrest iVal
    rw [mkeval_impMK_iff trPred A E10 cenv] at hbody
    have hfinM : MKEvalWith trPred (Formula.toMK (isFiniteOrdAt (dbVar 0)))
        (toMK_wellScoped (isFiniteOrdAt_wellScoped h0)) A E10 cenv := by
      apply (mkevalWith_toMK_iff trPred (isFiniteOrdAt (dbVar 0))
        (isFiniteOrdAt_wellScoped h0)
        (toMK_wellScoped (isFiniteOrdAt_wellScoped h0)) A E10 cenv).mpr
      exact (eval_isFiniteOrdAt_any h0 A E10).mpr ⟨i, by simpa only [iVal] using hiEv⟩
    have hbody1 := hbody hfinM
    rw [mkeval_impMK_iff trPred A E10 cenv] at hbody1
    have hdvEv : EvalVar (liftVar dv) hdvLift A E10 = vnNat.{u} d := by
      rw [evalVar_liftVar hdv A iVal senv, hdvEq]
    have hordM : MKEvalWith trPred
        (Formula.toMK (ordLtAt (dbVar 0) (liftVar dv)))
        (toMK_wellScoped (ordLtAt_wellScoped h0 hdvLift)) A E10 cenv := by
      apply (mkevalWith_toMK_iff trPred (ordLtAt (dbVar 0) (liftVar dv))
        (ordLtAt_wellScoped h0 hdvLift)
        (toMK_wellScoped (ordLtAt_wellScoped h0 hdvLift)) A E10 cenv).mpr
      exact (eval_ordLtAt_iff h0 hdvLift A E10 hiEv hdvEv).mpr hi
    have hbody2 := hbody1 hordM
    rw [mkeval_notMK_iff trPred A E10 cenv] at hbody2
    rw [mkeval_allMK_iff trPred A E10 cenv] at hbody2
    by_contra hnone
    apply hbody2
    intro valV
    rw [mkeval_notMK_iff trPred A (pushEnv valV E10) cenv]
    intro hlook
    let E2 : Fin (ds + 2) → ZFSet.{u} := pushEnv valV E10
    have h0' : WellScopedVar (ds + 2) (dbVar 0) = true :=
      bound_of_lt (d := ds + 2) (k := 0) (by omega)
    have h1' : WellScopedVar (ds + 2) (dbVar 1) = true :=
      bound_of_lt (d := ds + 2) (k := 1) (by omega)
    have hvalEv : EvalVar (dbVar 0) h0' A E2 = valV := by
      simp only [E2]
      simpa only [dbVar] using
        (evalVar_dbVar_zero valV E10 A h0')
    have hidxEv : EvalVar (dbVar 1) h1' A E2 = vnNat.{u} i := by
      change EvalVar (.b (.s .z)) _ A E2 = vnNat.{u} i
      exact evalVar_one_any_arith (M := ZFSet.{u}) (d := ds) A valV iVal senv
        (bound_one_scoped ds)
    have hEnvEval : EvalVar (liftVarPow 2 env)
          (liftVarPow_wellScoped henv 2) A E2 = EvalVar env henv A senv := by
      simpa only [liftVarPow, E2, E10] using
        (evalVar_liftVarPow2_any henv (liftVarPow_wellScoped henv 2) A iVal valV senv)
    have hlookE := (mkevalWith_toMK_iff trPred
      (envLookupAt (liftVar (liftVar env)) (dbVar 1) (dbVar 0))
      (envLookupAt_wellScoped (liftVarPow_wellScoped henv 2) h1' h0')
      (toMK_wellScoped (envLookupAt_wellScoped (liftVarPow_wellScoped henv 2) h1' h0'))
      A E2 cenv).mp hlook
    have hgraph := (eval_envLookupAt_iff_graph
      (liftVarPow_wellScoped henv 2) h1' h0' A E2 hidxEv).mp hlookE
    rw [hEnvEval, hvalEv] at hgraph
    rcases hgraph with ⟨F, hF⟩
    exact hnone ⟨valV, F, hF⟩
  · rintro ⟨d, hdvEq, hprefix⟩
    constructor
    · apply (mkevalWith_toMK_iff trPred (isFiniteOrdAt dv) (isFiniteOrdAt_wellScoped hdv)
        (toMK_wellScoped (isFiniteOrdAt_wellScoped hdv)) A senv cenv).mpr
      exact (eval_isFiniteOrdAt_any hdv A senv).mpr ⟨d, hdvEq⟩
    simp only [allMKN]
    rw [mkeval_allMK_iff trPred A senv cenv]
    intro iVal
    rw [mkeval_impMK_iff trPred A (pushEnv iVal senv) cenv]
    intro hfinM
    rw [mkeval_impMK_iff trPred A (pushEnv iVal senv) cenv]
    intro hordM
    rw [mkeval_notMK_iff trPred A (pushEnv iVal senv) cenv]
    intro hAll
    rw [mkeval_allMK_iff trPred A (pushEnv iVal senv) cenv] at hAll
    let E10 : Fin (ds + 1) → ZFSet.{u} := pushEnv iVal senv
    have h0 : WellScopedVar (ds + 1) (dbVar 0) = true :=
      bound_of_lt (d := ds + 1) (k := 0) (by omega)
    have hfinE := (mkevalWith_toMK_iff trPred (isFiniteOrdAt (dbVar 0))
      (isFiniteOrdAt_wellScoped h0) (toMK_wellScoped (isFiniteOrdAt_wellScoped h0))
      A E10 cenv).mp hfinM
    rcases (eval_isFiniteOrdAt_any h0 A E10).mp hfinE with ⟨i, hiEv⟩
    have hiValEv : EvalVar (dbVar 0) h0 A E10 = iVal := by
      simp only [E10]
      tower_evalVar
    have hiValEq : iVal = vnNat.{u} i := hiValEv.symm.trans hiEv
    have hdvLift : WellScopedVar (ds + 1) (liftVar dv) = true :=
      liftVar_wellScoped hdv
    have hordE := (mkevalWith_toMK_iff trPred (ordLtAt (dbVar 0) (liftVar dv))
      (ordLtAt_wellScoped h0 hdvLift) (toMK_wellScoped (ordLtAt_wellScoped h0 hdvLift))
      A E10 cenv).mp hordM
    have hdvEv : EvalVar (liftVar dv) hdvLift A E10 = vnNat.{u} d := by
      rw [evalVar_liftVar hdv A iVal senv, hdvEq]
    have hi : i < d := (eval_ordLtAt_iff h0 hdvLift A E10 hiEv hdvEv).mp hordE
    rcases hprefix i hi with ⟨V, F, hF⟩
    have h1' : WellScopedVar (ds + 2) (dbVar 1) = true :=
      bound_of_lt (d := ds + 2) (k := 1) (by omega)
    have hidx' : EvalVar (dbVar 1) h1' A (pushEnv V E10) = vnNat.{u} i := by
      have h1e : WellScopedVar (ds + 2) (.b (.s .z)) = true := by
        simpa only [dbVar, index_ofNat_one] using h1'
      have := evalVar_one_any_arith (M := ZFSet.{u}) (d := ds) A V iVal senv h1e
      simpa only [dbVar, index_ofNat_one, hiValEq, E10] using this
    have hVal := hAll V
    rw [mkeval_notMK_iff trPred A (pushEnv V E10) cenv] at hVal
    apply hVal
    apply (mkevalWith_toMK_iff trPred
      (envLookupAt (liftVar (liftVar env)) (dbVar 1) (dbVar 0))
      (envLookupAt_wellScoped (liftVarPow_wellScoped henv 2)
        (bound_of_lt (d := ds + 2) (k := 1) (by omega))
        (bound_of_lt (d := ds + 2) (k := 0) (by omega)))
      (toMK_wellScoped (envLookupAt_wellScoped (liftVarPow_wellScoped henv 2)
        (bound_of_lt (d := ds + 2) (k := 1) (by omega))
        (bound_of_lt (d := ds + 2) (k := 0) (by omega)))) A (pushEnv V E10) cenv).mpr
    apply (eval_envLookupAt_iff_graph (liftVarPow_wellScoped henv 2)
      (bound_of_lt (d := ds + 2) (k := 1) (by omega))
      (bound_of_lt (d := ds + 2) (k := 0) (by omega)) A (pushEnv V E10)
      hidx').mpr
    · exact ⟨F, by
        have hEnvEval : EvalVar (liftVarPow 2 env)
            (liftVarPow_wellScoped henv 2) A (pushEnv V E10) =
            EvalVar env henv A senv := by
          simpa only [liftVarPow, E10] using
            (evalVar_liftVarPow2_any henv (liftVarPow_wellScoped henv 2) A iVal V senv)
        rw [hEnvEval]
        have hValEv : EvalVar (dbVar 0)
            (bound_of_lt (d := ds + 2) (k := 0) (by omega)) A (pushEnv V E10) = V := by
          have h0b : WellScopedVar (ds + 2) (.b .z) = true :=
            bound_zero_pair (ds + 1)
          simpa only [dbVar, index_ofNat_zero] using
            (evalVar_zero_any_arith (M := ZFSet.{u}) (d := ds + 1) A V E10 h0b)
        convert hF using 1
        exact hValEv⟩



theorem towerGuardFullMK_wellScoped {ds dc : ℕ} {J a dv env : Var}
    (hJ : WellScopedVar ds J = true) (ha : WellScopedVar ds a = true)
    (hd : WellScopedVar ds dv = true) (henv : WellScopedVar ds env = true) :
    MKFormula.WellScoped ds dc
      (andMK (towerGuardMK J a dv) (envPrefixAt env dv)) = true := by
  apply andMK_wellScoped
  · exact towerGuardMK_wellScoped hJ ha hd
  · exact envPrefixAt_wellScoped henv hd

theorem mkeval_towerGuardFull_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {J a dv env : Var}
    (hJ : WellScopedVar ds J = true) (ha : WellScopedVar ds a = true)
    (hd : WellScopedVar ds dv = true) (henv : WellScopedVar ds env = true)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped ds dc
      (andMK (towerGuardMK J a dv) (envPrefixAt env dv)) = true} :
    MKEvalWith trPred (andMK (towerGuardMK J a dv) (envPrefixAt env dv)) h
        A senv cenv ↔
      (∃ m : ℕ, EvalVar J hJ A senv = vnNat.{u} m) ∧
        (((EvalVar J hJ A senv = ∅ ∧
            MemW0 (EvalVar a ha A senv) (EvalVar dv hd A senv)) ∨
          (EvalVar J hJ A senv ≠ ∅ ∧
            MemW1 (EvalVar a ha A senv) (EvalVar dv hd A senv))) ∧
          ∃ d : ℕ, EvalVar dv hd A senv = vnNat.{u} d ∧
            EnvPrefixVal (EvalVar env henv A senv) d) := by
  rw [mkeval_andMK_iff trPred A senv cenv]
  constructor
  · rintro ⟨hg, he⟩
    rcases (mkeval_towerGuardMK_iff trPred hJ ha hd A senv cenv).mp hg with ⟨hfin, hrest⟩
    exact ⟨hfin, hrest, (mkeval_envPrefixAt_iff trPred henv hd A senv cenv).mp he⟩
  · rintro ⟨hfin, hrest, he⟩
    exact ⟨(mkeval_towerGuardMK_iff trPred hJ ha hd A senv cenv).mpr ⟨hfin, hrest⟩,
      (mkeval_envPrefixAt_iff trPred henv hd A senv cenv).mpr he⟩

end SeventhDay
