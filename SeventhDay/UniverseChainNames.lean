/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.UniverseChainTop

/-! Naming theorems for the direct and truth-jump superset templates. -/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.style.longLine false
set_option linter.longDeclaration false

theorem chainCandAtDirect_noTr {γ : MKFormula} (hno : γ.noTr = true)
    (nVar cVar : Var) :
    (chainCandAtDirect γ nVar cVar).noTr = true := by
  simp [chainCandAtDirect, universalCandidateAt, allClassMK, uniCandidateAt,
    uniNamedAt, graphDirectAt, graphClosedMK, isSetSatClassAt,
    setClauseE, setClauseM, setClauseMC, setClauseN, setClauseC,
    setClauseQ, setClauseQC, setClauseEBody, setClauseMBody,
    setClauseMCBody, setClauseNBody, setClauseCBody, setClauseQBody,
    setClauseQCBody, setQExistsMK, setQCExistsMK, subsetAmbientMK, allMKN,
    setSatGuardMK, classLookupContainsMK, notMK, envPrefixAt,
    andMK, impMK, iffMK, allMK, MKFormula.noTr, toMK_noTr,
    substXMK_noTr, hno]

theorem eval_superDiagDirectTemplateAt_iff
    {γ : MKFormula} (hγ : MKFormula.WellScoped 1 0 γ = true)
    {U : ℕ → ZFSet.{u}}
    (hgraph : ∀ (k : ℕ) (z : ZFSet.{u}),
      MKEval 0 γ hγ z (fun _ : Fin 1 => vnNat.{u} k) Fin.elim0 ↔ z = U k)
    {d : ℕ} {y n : Var}
    (hy : WellScopedVar d y = true) (hn : WellScopedVar d n = true)
    (n0 : ℕ) (A : ZFSet.{u}) (senv : Fin d → ZFSet.{u})
    (hnv : EvalVar n hn A senv = vnNat.{u} n0) :
    MKEvalWith (fun _ _ : ZFSet.{u} => False)
        (superDiagTemplateAt (fun nVar cVar => chainCandAtDirect γ nVar cVar)
          y n)
        (superDiagTemplateAt_wellScoped (C := fun nVar cVar =>
            chainCandAtDirect γ nVar cVar) hy hn
          (fun hn' hc' => chainCandAtDirect_wellScoped hγ hn' hc'))
        A senv Fin.elim0 ↔
      EvalVar y hy A senv = vnNat.{u} (SuperChainMKDiag.{u} U n0) := by
  have h := eval_superDiagTemplateAt_iff
    (fun _ _ : ZFSet.{u} => False)
    (C := fun nVar cVar => chainCandAtDirect γ nVar cVar)
    (R := fun n => SuperChainCandidates.{u} U n)
    (fun hn' hc' => chainCandAtDirect_wellScoped hγ hn' hc')
    (by
      intro ds nVar cVar hn' hc' hC A' senv' n0' r hnv' hcv'
      exact mkevalWith_chainCandAtDirect_mem_iff hγ hgraph hn' hc'
        A' senv' hnv' hcv')
    hy hn n0 A senv hnv (finite_superChainCandidates U n0)
  simpa only [SuperChainMKDiag] using h

theorem eval_superDiagTrTemplateAt_iff
    (m : ℕ) {γ : MKFormula}
    (hγ : MKFormula.WellScoped 1 0 γ = true)
    (hno : m = 0 → γ.noTr = true)
    {U : ℕ → ZFSet.{u}}
    (hgraph : ∀ (k : ℕ) (z : ZFSet.{u}),
      MKEval m γ hγ z (fun _ : Fin 1 => vnNat.{u} k) Fin.elim0 ↔ z = U k)
    {d : ℕ} {y n : Var}
    (hy : WellScopedVar d y = true) (hn : WellScopedVar d n = true)
    (n0 : ℕ) (A : ZFSet.{u}) (senv : Fin d → ZFSet.{u})
    (hnv : EvalVar n hn A senv = vnNat.{u} n0) :
    MKEvalWith (mkTruthSucc m)
        (superDiagTemplateAt (fun nVar cVar => chainCandAtTr γ nVar cVar)
          y n)
        (superDiagTemplateAt_wellScoped (C := fun nVar cVar =>
            chainCandAtTr γ nVar cVar) hy hn
          (fun hn' hc' => chainCandAtTr_wellScoped hγ hn' hc'))
        A senv Fin.elim0 ↔
      EvalVar y hy A senv = vnNat.{u} (SuperChainMKDiag.{u} U n0) := by
  have h := eval_superDiagTemplateAt_iff
    (mkTruthSucc m)
    (C := fun nVar cVar => chainCandAtTr γ nVar cVar)
    (R := fun n => SuperChainCandidates.{u} U n)
    (fun hn' hc' => chainCandAtTr_wellScoped hγ hn' hc')
    (by
      intro ds nVar cVar hn' hc' hC A' senv' n0' r hnv' hcv'
      exact mkeval_succ_chainCandAtTr_mem_iff m hγ hno hgraph hn' hc'
        A' senv' hnv' hcv')
    hy hn n0 A senv hnv (finite_superChainCandidates U n0)
  simpa only [SuperChainMKDiag] using h

theorem eval_superDiagDirectFormula_zero_iff
    {γ : MKFormula} (hγ : MKFormula.WellScoped 1 0 γ = true)
    {U : ℕ → ZFSet.{u}}
    (hgraph : ∀ (k : ℕ) (z : ZFSet.{u}),
      MKEval 0 γ hγ z (fun _ : Fin 1 => vnNat.{u} k) Fin.elim0 ↔ z = U k)
    (n : ℕ) (z : ZFSet.{u}) :
    MKEval 0
        (superDiagFormula (fun nVar cVar => chainCandAtDirect γ nVar cVar) n)
        (superDiagFormula_wellScoped
          (C := fun nVar cVar => chainCandAtDirect γ nVar cVar)
          (fun hn' hc' => chainCandAtDirect_wellScoped hγ hn' hc') n)
        z Fin.elim0 Fin.elim0 ↔
      z = vnNat.{u} (SuperChainMKDiag.{u} U n) := by
  have hws : MKFormula.WellScoped 0 0
      (mkBindStep (binaryFormula n)
        (superDiagTemplate (fun nVar cVar => chainCandAtDirect γ nVar cVar))) = true :=
    superDiagFormula_wellScoped
      (C := fun nVar cVar => chainCandAtDirect γ nVar cVar)
      (fun hn' hc' => chainCandAtDirect_wellScoped hγ hn' hc') n
  change MKEvalWith (fun _ _ : ZFSet.{u} => False)
    (mkBindStep (binaryFormula n)
      (superDiagTemplate (fun nVar cVar => chainCandAtDirect γ nVar cVar))) hws z
      Fin.elim0 Fin.elim0 ↔
    z = vnNat.{u} (SuperChainMKDiag.{u} U n)
  rw [mkeval_mkBindStep_iff (fun _ _ : ZFSet.{u} => False)
    (binaryFormula_wellScoped n)
    (superDiagTemplate_wellScoped (C := fun nVar cVar =>
      chainCandAtDirect γ nVar cVar)
      (fun hn' hc' => chainCandAtDirect_wellScoped hγ hn' hc')) z Fin.elim0]
  constructor
  · rintro ⟨old, hold, htemp⟩
    have holdn : old = vnNat.{u} n := (binaryFormula_names n old).mp hold
    subst old
    have hnv : EvalVar (.b .z) (bound_zero_pair 0) z
        (pushEnv (vnNat.{u} n) Fin.elim0) = vnNat.{u} n :=
      evalVar_zero_any_arith z (vnNat.{u} n) Fin.elim0 _
    have hT := eval_superDiagDirectTemplateAt_iff hγ hgraph
      (d := 1) (y := .x) (n := .b .z) rfl (bound_zero_pair 0)
      n z (pushEnv (vnNat.{u} n) Fin.elim0) hnv
    exact hT.mp (by simpa only [superDiagTemplate, superDiagTemplateAt] using htemp)
  · intro hz
    refine ⟨vnNat.{u} n, (binaryFormula_names n (vnNat.{u} n)).mpr rfl, ?_⟩
    have hnv : EvalVar (.b .z) (bound_zero_pair 0) z
        (pushEnv (vnNat.{u} n) Fin.elim0) = vnNat.{u} n :=
      evalVar_zero_any_arith z (vnNat.{u} n) Fin.elim0 _
    have hT := (eval_superDiagDirectTemplateAt_iff hγ hgraph
      (d := 1) (y := .x) (n := .b .z) rfl (bound_zero_pair 0)
      n z (pushEnv (vnNat.{u} n) Fin.elim0) hnv).mpr hz
    simpa only [superDiagTemplate, superDiagTemplateAt] using hT

theorem eval_superDiagTrFormula_succ_iff
    (m : ℕ) {γ : MKFormula}
    (hγ : MKFormula.WellScoped 1 0 γ = true)
    (hno : m = 0 → γ.noTr = true)
    {U : ℕ → ZFSet.{u}}
    (hgraph : ∀ (k : ℕ) (z : ZFSet.{u}),
      MKEval m γ hγ z (fun _ : Fin 1 => vnNat.{u} k) Fin.elim0 ↔ z = U k)
    (n : ℕ) (z : ZFSet.{u}) :
    MKEval (m + 1)
        (superDiagFormula (fun nVar cVar => chainCandAtTr γ nVar cVar) n)
        (superDiagFormula_wellScoped
          (C := fun nVar cVar => chainCandAtTr γ nVar cVar)
          (fun hn' hc' => chainCandAtTr_wellScoped hγ hn' hc') n)
        z Fin.elim0 Fin.elim0 ↔
      z = vnNat.{u} (SuperChainMKDiag.{u} U n) := by
  have hws : MKFormula.WellScoped 0 0
      (mkBindStep (binaryFormula n)
        (superDiagTemplate (fun nVar cVar => chainCandAtTr γ nVar cVar))) = true :=
    superDiagFormula_wellScoped
      (C := fun nVar cVar => chainCandAtTr γ nVar cVar)
      (fun hn' hc' => chainCandAtTr_wellScoped hγ hn' hc') n
  change MKEvalWith (mkTruthSucc m)
    (mkBindStep (binaryFormula n)
      (superDiagTemplate (fun nVar cVar => chainCandAtTr γ nVar cVar))) hws z
      Fin.elim0 Fin.elim0 ↔
    z = vnNat.{u} (SuperChainMKDiag.{u} U n)
  rw [mkeval_mkBindStep_iff (mkTruthSucc m) (binaryFormula_wellScoped n)
    (superDiagTemplate_wellScoped (C := fun nVar cVar =>
      chainCandAtTr γ nVar cVar)
      (fun hn' hc' => chainCandAtTr_wellScoped hγ hn' hc')) z Fin.elim0]
  constructor
  · rintro ⟨old, hold, htemp⟩
    have holdn : old = vnNat.{u} n := (binaryFormula_names n old).mp hold
    subst old
    have hnv : EvalVar (.b .z) (bound_zero_pair 0) z
        (pushEnv (vnNat.{u} n) Fin.elim0) = vnNat.{u} n :=
      evalVar_zero_any_arith z (vnNat.{u} n) Fin.elim0 _
    have hT := eval_superDiagTrTemplateAt_iff m hγ hno hgraph
      (d := 1) (y := .x) (n := .b .z) rfl (bound_zero_pair 0)
      n z (pushEnv (vnNat.{u} n) Fin.elim0) hnv
    exact hT.mp (by simpa only [superDiagTemplate, superDiagTemplateAt] using htemp)
  · intro hz
    refine ⟨vnNat.{u} n, (binaryFormula_names n (vnNat.{u} n)).mpr rfl, ?_⟩
    have hnv : EvalVar (.b .z) (bound_zero_pair 0) z
        (pushEnv (vnNat.{u} n) Fin.elim0) = vnNat.{u} n :=
      evalVar_zero_any_arith z (vnNat.{u} n) Fin.elim0 _
    have hT := (eval_superDiagTrTemplateAt_iff m hγ hno hgraph
      (d := 1) (y := .x) (n := .b .z) rfl (bound_zero_pair 0)
      n z (pushEnv (vnNat.{u} n) Fin.elim0) hnv).mpr hz
    simpa only [superDiagTemplate, superDiagTemplateAt] using hT

theorem superDiagFormulaDirect_pureMKName
    {γ : MKFormula} (hγ : MKFormula.WellScoped 1 0 γ = true)
    (hno : γ.noTr = true) {U : ℕ → ZFSet.{u}}
    (hgraph : ∀ (k : ℕ) (z : ZFSet.{u}),
      MKEval 0 γ hγ z (fun _ : Fin 1 => vnNat.{u} k) Fin.elim0 ↔ z = U k)
    (n : ℕ) :
    PureMKName.{u}
      (superDiagFormula (fun nVar cVar => chainCandAtDirect γ nVar cVar) n)
      (SuperChainMKDiag.{u} U n) := by
  have hCws : ∀ {ds : ℕ} {nVar cVar : Var},
      WellScopedVar ds nVar = true → WellScopedVar ds cVar = true →
        MKFormula.WellScoped ds 0 (chainCandAtDirect γ nVar cVar) = true :=
    fun hn hc => chainCandAtDirect_wellScoped hγ hn hc
  refine ⟨superDiagFormula_wellScoped hCws n,
    superDiagFormula_noTr (fun nVar cVar =>
      chainCandAtDirect_noTr hno nVar cVar) n, ?_⟩
  intro z
  exact eval_superDiagDirectFormula_zero_iff hγ hgraph n z

theorem superDiagFormulaTr_mkName
    (m : ℕ) {γ : MKFormula}
    (hγ : MKFormula.WellScoped 1 0 γ = true)
    (hno : m = 0 → γ.noTr = true)
    {U : ℕ → ZFSet.{u}}
    (hgraph : ∀ (k : ℕ) (z : ZFSet.{u}),
      MKEval m γ hγ z (fun _ : Fin 1 => vnNat.{u} k) Fin.elim0 ↔ z = U k)
    (n : ℕ) :
    MKName.{u} (m + 1)
      (superDiagFormula (fun nVar cVar => chainCandAtTr γ nVar cVar) n)
      (SuperChainMKDiag.{u} U n) := by
  have hCws : ∀ {ds : ℕ} {nVar cVar : Var},
      WellScopedVar ds nVar = true → WellScopedVar ds cVar = true →
        MKFormula.WellScoped ds 0 (chainCandAtTr γ nVar cVar) = true :=
    fun hn hc => chainCandAtTr_wellScoped hγ hn hc
  have hws := superDiagFormula_wellScoped hCws n
  have hvalid : mkValidAtLevel (m + 1)
      (superDiagFormula (fun nVar cVar => chainCandAtTr γ nVar cVar) n) = true := by
    rw [mkValidAtLevel_succ_iff]
    exact hws
  refine ⟨hvalid, ?_⟩
  intro z
  have hp := mkeval_proof_irrel (m + 1) _
    (mkValidAtLevel_wellScoped hvalid) hws z Fin.elim0 Fin.elim0
  rw [hp]
  exact eval_superDiagTrFormula_succ_iff m hγ hno hgraph n z

end SeventhDay
