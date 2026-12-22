/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.UniverseSatClauseE
public import SeventhDay.UniverseSatClauseQ
public import SeventhDay.UniverseSatClauseQC

/-! Assembly of the seven reflected clauses into one satisfaction-class formula. -/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
set_option linter.style.longLine false
set_option linter.longDeclaration false

def isSetSatClassAt (T_idx : Index) : MKFormula :=
  andMK (setClauseE T_idx)
    (andMK (setClauseM T_idx)
      (andMK (setClauseMC T_idx)
        (andMK (setClauseN T_idx)
          (andMK (setClauseC T_idx)
            (andMK (setClauseQ T_idx) (setClauseQC T_idx))))))

theorem isSetSatClassAt_wellScoped {ds dc : ℕ} {T_idx : Index}
    (hC : T_idx.toNat < dc) :
    MKFormula.WellScoped ds dc (isSetSatClassAt T_idx) = true := by
  unfold isSetSatClassAt
  apply andMK_wellScoped
  · exact setClauseE_wellScoped hC
  apply andMK_wellScoped
  · exact setClauseM_wellScoped hC
  apply andMK_wellScoped
  · exact setClauseMC_wellScoped hC
  apply andMK_wellScoped
  · exact setClauseN_wellScoped hC
  apply andMK_wellScoped
  · exact setClauseC_wellScoped hC
  apply andMK_wellScoped
  · exact setClauseQ_wellScoped hC
  · exact setClauseQC_wellScoped hC

set_option maxHeartbeats 3000000 in
-- Assembling the seven reflected recursion clauses needs elaboration headroom.
theorem and7_left_to_right (p1 p2 p3 p4 p5 p6 p7 : Prop) :
    ((((((p1 ∧ p2) ∧ p3) ∧ p4) ∧ p5) ∧ p6) ∧ p7) ↔
      p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 := by
  tauto

set_option maxHeartbeats 3000000 in
-- Assembling the seven reflected recursion clauses needs elaboration headroom.
theorem mkeval_isSetSatClassAt_iff
    (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {T_idx : Index} (hC : T_idx.toNat < dc)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped ds dc (isSetSatClassAt T_idx) = true} :
    MKEvalWith trPred (isSetSatClassAt T_idx) h A senv cenv ↔
      SetSatAxioms A (cenv ⟨T_idx.toNat, hC⟩) := by
  unfold isSetSatClassAt at h ⊢
  unfold SetSatAxioms
  rw [mkeval_andMK_iff trPred A senv cenv]
  rw [mkeval_andMK_iff trPred A senv cenv]
  rw [mkeval_andMK_iff trPred A senv cenv]
  rw [mkeval_andMK_iff trPred A senv cenv]
  rw [mkeval_andMK_iff trPred A senv cenv]
  rw [mkeval_andMK_iff trPred A senv cenv]
  rw [mkeval_setClauseE_iff trPred hC A senv cenv]
  rw [mkeval_setClauseM_iff trPred hC A senv cenv]
  rw [mkeval_setClauseMC_iff trPred hC A senv cenv]
  rw [mkeval_setClauseN_iff trPred hC A senv cenv]
  rw [mkeval_setClauseC_iff trPred hC A senv cenv]
  rw [mkeval_setClauseQ_iff trPred hC A senv cenv]
  rw [mkeval_setClauseQC_iff trPred hC A senv cenv]
  unfold SatClauseE SatClauseM SatClauseMC SatClauseN SatClauseC
    SatClauseQ SatClauseQC
  constructor
  · intro h
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · intro h
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

end SeventhDay
