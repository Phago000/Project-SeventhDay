/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.UniverseChainCand

/-! Semantics of the three-variable superset candidate formulas. -/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.style.longLine false
set_option linter.longDeclaration false

theorem mkevalWith_chainCandAtDirect_mem_iff
    {γ : MKFormula} (hγ : MKFormula.WellScoped 1 0 γ = true)
    {U : ℕ → ZFSet.{u}}
    (hgraph : ∀ (k : ℕ) (z : ZFSet.{u}),
      MKEval 0 γ hγ z (fun _ : Fin 1 => vnNat.{u} k) Fin.elim0 ↔ z = U k)
    {ds : ℕ} {nVar cVar : Var}
    (hn : WellScopedVar ds nVar = true) (hc : WellScopedVar ds cVar = true)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u}) {n0 r : ℕ}
    (hnv : EvalVar nVar hn A senv = vnNat.{u} n0)
    (hcv : EvalVar cVar hc A senv = vnNat.{u} r)
    {h : MKFormula.WellScoped ds 0
      (chainCandAtDirect γ nVar cVar) = true} :
    MKEvalWith (fun _ _ : ZFSet.{u} => False)
        (chainCandAtDirect γ nVar cVar) h A senv Fin.elim0 ↔
      r ∈ SuperChainCandidates.{u} U n0 := by
  have hCanon : MKFormula.WellScoped ds 0
      (chainCandAtDirect γ nVar cVar) = true :=
    chainCandAtDirect_wellScoped hγ hn hc
  constructor
  · intro hE
    have hEcanon : MKEvalWith (fun _ _ : ZFSet.{u} => False)
        (chainCandAtDirect γ nVar cVar) hCanon A senv Fin.elim0 :=
      (mkevalWith_proof_irrel _
        (chainCandAtDirect γ nVar cVar) h hCanon A senv Fin.elim0).mpr hE
    let body := andMK (Formula.toMK (isFiniteOrdAt (dbVar 1)))
      (andMK (Formula.toMK (ordLeAt (dbVar 1) (liftVarPow 2 nVar)))
        (andMK (graphDirectAt γ (dbVar 1) (dbVar 0))
          (universalCandidateAt (liftVarPow 2 nVar) (liftVarPow 2 cVar)
            (dbVar 0))))
    have hbodyW : MKFormula.WellScoped (ds + 2) 0 body = true := by
      dsimp only [body]
      apply andMK_wellScoped
      · apply toMK_wellScoped
        exact isFiniteOrdAt_wellScoped
          (bound_of_lt (d := ds + 2) (k := 1) (by omega))
      apply andMK_wellScoped
      · apply toMK_wellScoped
        exact ordLeAt_wellScoped
          (bound_of_lt (d := ds + 2) (k := 1) (by omega))
          (liftVarPow_wellScoped hn 2)
      apply andMK_wellScoped
      · exact graphDirectAt_wellScoped hγ
          (bound_of_lt (d := ds + 2) (k := 1) (by omega))
          (bound_of_lt (d := ds + 2) (k := 0) (by omega))
      · exact universalCandidateAt_wellScoped
          (liftVarPow_wellScoped hn 2) (liftVarPow_wellScoped hc 2)
          (bound_of_lt (d := ds + 2) (k := 0) (by omega))
    have hCanonBody : MKFormula.WellScoped ds 0 (.q (.q body)) = true := hCanon
    have hEBody : MKEvalWith (fun _ _ : ZFSet.{u} => False)
        (.q (.q body)) hCanonBody A senv Fin.elim0 :=
      (mkevalWith_proof_irrel _ (.q (.q body)) hCanon hCanonBody
        A senv Fin.elim0).mpr hEcanon
    rw [mkeval_q_iff (fun _ _ : ZFSet.{u} => False) A senv Fin.elim0] at hEBody
    rcases hEBody with ⟨mVal, hE1⟩
    have hCanonInner : MKFormula.WellScoped (ds + 1) 0 (.q body) = true := by
      simpa only [MKFormula.WellScoped] using hCanonBody
    change MKEvalWith (fun _ _ : ZFSet.{u} => False) (.q body) hCanonInner
      A (pushEnv mVal senv) Fin.elim0 at hE1
    rw [mkeval_q_iff (fun _ _ : ZFSet.{u} => False) A
      (pushEnv mVal senv) Fin.elim0] at hE1
    rcases hE1 with ⟨uVal, hBody⟩
    let env2 : Fin (ds + 2) → ZFSet.{u} := pushEnv uVal (pushEnv mVal senv)
    change MKEvalWith (fun _ _ : ZFSet.{u} => False) body hbodyW
      A env2 Fin.elim0 at hBody
    have hBody' := hBody
    change MKEvalWith (fun _ _ : ZFSet.{u} => False)
        (andMK (Formula.toMK (isFiniteOrdAt (dbVar 1)))
          (andMK (Formula.toMK (ordLeAt (dbVar 1) (liftVarPow 2 nVar)))
            (andMK (graphDirectAt γ (dbVar 1) (dbVar 0))
              (universalCandidateAt (liftVarPow 2 nVar) (liftVarPow 2 cVar)
                (dbVar 0)))))
        hbodyW A env2 Fin.elim0 at hBody'
    rw [mkeval_andMK_iff (fun _ _ : ZFSet.{u} => False) A env2 Fin.elim0]
      at hBody'
    rcases hBody' with ⟨hFinM, hRest1⟩
    rw [mkeval_andMK_iff (fun _ _ : ZFSet.{u} => False) A env2 Fin.elim0]
      at hRest1
    rcases hRest1 with ⟨hOrdM, hRest2⟩
    rw [mkeval_andMK_iff (fun _ _ : ZFSet.{u} => False) A env2 Fin.elim0]
      at hRest2
    rcases hRest2 with ⟨hGraph, hCand⟩
    have hb0 : WellScopedVar (ds + 2) (dbVar 0) = true :=
      bound_of_lt (d := ds + 2) (k := 0) (by omega)
    have hb1 : WellScopedVar (ds + 2) (dbVar 1) = true :=
      bound_of_lt (d := ds + 2) (k := 1) (by omega)
    have hFinME := (mkevalWith_toMK_iff
      (fun _ _ : ZFSet.{u} => False) (isFiniteOrdAt (dbVar 1))
      (isFiniteOrdAt_wellScoped hb1)
      (toMK_wellScoped (isFiniteOrdAt_wellScoped hb1))
      A env2 Fin.elim0).mp hFinM
    rcases (eval_isFiniteOrdAt_any hb1 A env2).mp hFinME with ⟨m0, hm0⟩
    have hm0' : EvalVar (dbVar 1) hb1 A env2 = vnNat.{u} m0 := hm0
    have hmVal : mVal = vnNat.{u} m0 := by
      have h := evalVar_one_any_arith A uVal mVal senv hb1
      exact h.symm.trans hm0'
    subst mVal
    have hnv2 : EvalVar (liftVarPow 2 nVar) (liftVarPow_wellScoped hn 2)
        A env2 = vnNat.{u} n0 := by
      rw [evalVar_liftVarPow2_any hn _ A (vnNat.{u} m0) uVal senv, hnv]
    have hcv2 : EvalVar (liftVarPow 2 cVar) (liftVarPow_wellScoped hc 2)
        A env2 = vnNat.{u} r := by
      rw [evalVar_liftVarPow2_any hc _ A (vnNat.{u} m0) uVal senv, hcv]
    have hOrdME := (mkevalWith_toMK_iff
      (fun _ _ : ZFSet.{u} => False)
      (ordLeAt (dbVar 1) (liftVarPow 2 nVar))
      (ordLeAt_wellScoped hb1 (liftVarPow_wellScoped hn 2))
      (toMK_wellScoped (ordLeAt_wellScoped hb1 (liftVarPow_wellScoped hn 2)))
      A env2 Fin.elim0).mp hOrdM
    have hm0le : m0 ≤ n0 :=
      (eval_ordLeAt_nat_iff hb1 (liftVarPow_wellScoped hn 2)
        A env2 hm0' hnv2).mp hOrdME
    have huValEq : EvalVar (dbVar 0) hb0 A env2 = uVal :=
      evalVar_zero_any_arith A uVal (pushEnv (vnNat.{u} m0) senv) hb0
    change MKEvalWith (fun _ _ : ZFSet.{u} => False)
        (graphDirectAt γ (dbVar 1) (dbVar 0))
        (graphDirectAt_wellScoped hγ hb1 hb0) A env2 Fin.elim0 at hGraph
    have hGraphCan := hGraph
    have hGraphE := (mkevalWith_graphDirectAt_any
      (fun _ _ : ZFSet.{u} => False) hγ hb1 hb0 A env2).mp hGraphCan
    rw [hm0', huValEq] at hGraphE
    rcases (mkeval_graphClosed_iff 0 hγ
      (ZFSet.pair (vnNat.{u} m0) uVal)).mp hGraphE with
      ⟨k', u', hp, hge⟩
    have hk' : k' = vnNat.{u} m0 :=
      (ZFSet.pair_inj.mp hp).1.symm
    have hu' : u' = uVal := (ZFSet.pair_inj.mp hp).2.symm
    subst k'
    subst u'
    have huU : uVal = U m0 :=
      (hgraph m0 uVal).mp (by simpa only using hge)
    change MKEvalWith (fun _ _ : ZFSet.{u} => False)
        (universalCandidateAt (liftVarPow 2 nVar) (liftVarPow 2 cVar)
          (dbVar 0))
        (universalCandidateAt_wellScoped (liftVarPow_wellScoped hn 2)
          (liftVarPow_wellScoped hc 2) hb0) A env2 Fin.elim0 at hCand
    have hCandCan := hCand
    have hCandE := (mkevalWith_universalCandidateAt_iff
      (fun _ _ : ZFSet.{u} => False)
      (ds := ds + 2) (dc := 0)
      (liftVarPow_wellScoped hn 2) (liftVarPow_wellScoped hc 2) hb0
      A env2 Fin.elim0 (hnv := hnv2)).mp hCandCan
    rw [huValEq, hcv2] at hCandE
    rw [mem_superChainCandidates_iff]
    refine ⟨m0, hm0le, ?_⟩
    intro S hS
    have hS' : SetSatAxioms (EvalVar (dbVar 0) hb0 A env2) S := by
      simpa only [huValEq, huU] using hS
    exact hCandE S hS'
  · intro hr
    rw [mem_superChainCandidates_iff] at hr
    rcases hr with ⟨m0, hm0le, H⟩
    let body := andMK (Formula.toMK (isFiniteOrdAt (dbVar 1)))
      (andMK (Formula.toMK (ordLeAt (dbVar 1) (liftVarPow 2 nVar)))
        (andMK (graphDirectAt γ (dbVar 1) (dbVar 0))
          (universalCandidateAt (liftVarPow 2 nVar) (liftVarPow 2 cVar)
            (dbVar 0))))
    have hbodyW : MKFormula.WellScoped (ds + 2) 0 body = true := by
      dsimp only [body]
      apply andMK_wellScoped
      · apply toMK_wellScoped
        exact isFiniteOrdAt_wellScoped
          (bound_of_lt (d := ds + 2) (k := 1) (by omega))
      apply andMK_wellScoped
      · apply toMK_wellScoped
        exact ordLeAt_wellScoped
          (bound_of_lt (d := ds + 2) (k := 1) (by omega))
          (liftVarPow_wellScoped hn 2)
      apply andMK_wellScoped
      · exact graphDirectAt_wellScoped hγ
          (bound_of_lt (d := ds + 2) (k := 1) (by omega))
          (bound_of_lt (d := ds + 2) (k := 0) (by omega))
      · exact universalCandidateAt_wellScoped
          (liftVarPow_wellScoped hn 2) (liftVarPow_wellScoped hc 2)
          (bound_of_lt (d := ds + 2) (k := 0) (by omega))
    have hCanonBody : MKFormula.WellScoped ds 0 (.q (.q body)) = true := hCanon
    let env2 : Fin (ds + 2) → ZFSet.{u} :=
      pushEnv (U m0) (pushEnv (vnNat.{u} m0) senv)
    have hb0 : WellScopedVar (ds + 2) (dbVar 0) = true :=
      bound_of_lt (d := ds + 2) (k := 0) (by omega)
    have hb1 : WellScopedVar (ds + 2) (dbVar 1) = true :=
      bound_of_lt (d := ds + 2) (k := 1) (by omega)
    have hm0' : EvalVar (dbVar 1) hb1 A env2 = vnNat.{u} m0 := by
      exact evalVar_one_any_arith A (U m0) (vnNat.{u} m0) senv hb1
    have huValEq : EvalVar (dbVar 0) hb0 A env2 = U m0 :=
      evalVar_zero_any_arith A (U m0) (pushEnv (vnNat.{u} m0) senv) hb0
    have hnv2 : EvalVar (liftVarPow 2 nVar) (liftVarPow_wellScoped hn 2)
        A env2 = vnNat.{u} n0 := by
      rw [evalVar_liftVarPow2_any hn _ A (vnNat.{u} m0) (U m0) senv, hnv]
    have hcv2 : EvalVar (liftVarPow 2 cVar) (liftVarPow_wellScoped hc 2)
        A env2 = vnNat.{u} r := by
      rw [evalVar_liftVarPow2_any hc _ A (vnNat.{u} m0) (U m0) senv, hcv]
    have hBody : MKEvalWith (fun _ _ : ZFSet.{u} => False) body hbodyW
        A env2 Fin.elim0 := by
      change MKEvalWith (fun _ _ : ZFSet.{u} => False)
          (andMK (Formula.toMK (isFiniteOrdAt (dbVar 1)))
            (andMK (Formula.toMK (ordLeAt (dbVar 1) (liftVarPow 2 nVar)))
              (andMK (graphDirectAt γ (dbVar 1) (dbVar 0))
                (universalCandidateAt (liftVarPow 2 nVar) (liftVarPow 2 cVar)
                  (dbVar 0)))))
          hbodyW A env2 Fin.elim0
      rw [mkeval_andMK_iff (fun _ _ : ZFSet.{u} => False) A env2 Fin.elim0]
      constructor
      · apply (mkevalWith_toMK_iff (fun _ _ : ZFSet.{u} => False)
          (isFiniteOrdAt (dbVar 1)) (isFiniteOrdAt_wellScoped hb1)
          (toMK_wellScoped (isFiniteOrdAt_wellScoped hb1)) A env2 Fin.elim0).mpr
        exact (eval_isFiniteOrdAt_any hb1 A env2).mpr ⟨m0, hm0'⟩
      · rw [mkeval_andMK_iff (fun _ _ : ZFSet.{u} => False) A env2 Fin.elim0]
        constructor
        · apply (mkevalWith_toMK_iff (fun _ _ : ZFSet.{u} => False)
            (ordLeAt (dbVar 1) (liftVarPow 2 nVar))
            (ordLeAt_wellScoped hb1 (liftVarPow_wellScoped hn 2))
            (toMK_wellScoped (ordLeAt_wellScoped hb1
              (liftVarPow_wellScoped hn 2))) A env2 Fin.elim0).mpr
          exact (eval_ordLeAt_nat_iff hb1 (liftVarPow_wellScoped hn 2)
            A env2 hm0' hnv2).mpr hm0le
        · rw [mkeval_andMK_iff (fun _ _ : ZFSet.{u} => False) A env2 Fin.elim0]
          constructor
          · have hG : MKEvalWith (fun _ _ : ZFSet.{u} => False)
                (graphClosedMK γ) (graphClosedMK_wellScoped hγ)
                (ZFSet.pair (vnNat.{u} m0) (U m0)) Fin.elim0 Fin.elim0 := by
              apply (mkeval_graphClosed_iff 0 hγ _).mpr
              refine ⟨vnNat.{u} m0, U m0, rfl, ?_⟩
              exact (hgraph m0 (U m0)).mpr rfl
            apply (mkevalWith_graphDirectAt_any
              (fun _ _ : ZFSet.{u} => False) hγ hb1 hb0 A env2).mpr
            rw [hm0', huValEq]
            exact hG
          · have hC : MKEvalWith (fun _ _ : ZFSet.{u} => False)
                (universalCandidateAt (liftVarPow 2 nVar) (liftVarPow 2 cVar)
                  (dbVar 0))
                (universalCandidateAt_wellScoped (liftVarPow_wellScoped hn 2)
                  (liftVarPow_wellScoped hc 2) hb0) A env2 Fin.elim0 := by
              apply (mkevalWith_universalCandidateAt_iff
                (fun _ _ : ZFSet.{u} => False)
                (ds := ds + 2) (dc := 0)
                (liftVarPow_wellScoped hn 2) (liftVarPow_wellScoped hc 2)
                hb0 A env2 Fin.elim0 (hnv := hnv2)).mpr
              intro S hS
              have hSU : SetSatAxioms (U m0) S := by
                simpa only [huValEq] using hS
              rcases H S hSU with ⟨a, htable, hname⟩
              exact ⟨a, htable, by simpa only [hcv2] using hname⟩
            exact hC
    have hQ : MKEvalWith (fun _ _ : ZFSet.{u} => False) (.q body)
        (by simpa only [MKFormula.WellScoped] using hCanonBody) A
        (pushEnv (vnNat.{u} m0) senv) Fin.elim0 := by
      rw [mkeval_q_iff]
      exact ⟨U m0, by simpa only [env2] using hBody⟩
    have hQQ : MKEvalWith (fun _ _ : ZFSet.{u} => False) (.q (.q body))
        hCanonBody A senv Fin.elim0 := by
      rw [mkeval_q_iff]
      exact ⟨vnNat.{u} m0, hQ⟩
    exact (mkevalWith_proof_irrel _
      (chainCandAtDirect γ nVar cVar) hCanon h A senv Fin.elim0).mp
      (by simpa only [chainCandAtDirect] using hQQ)

end SeventhDay
