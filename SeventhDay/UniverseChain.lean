/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.UniverseChainHelpers
public import SeventhDay.MKValidator

/-!
# MK domination of the definable universe-chain diagonal

The diagonal template reads the length budget from its bound variable, asks
for a class satisfying the seven reflected satisfaction clauses for a graph
value, and collects all numbers which every such class is forced to name.
All such numbers are named by the original formula, hence the diagonal lies
strictly below the relevant Rayo/MK hierarchy value.
-/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
set_option linter.style.longLine false
set_option linter.longDeclaration false

/-- Closed first-order formula whose ambient value is a Kuratowski pair
`(k,u)` and which evaluates the graph formula at index `k` and output `u`. -/
def graphClosedMK (γ : MKFormula) : MKFormula :=
  .q (.q
    (andMK (Formula.toMK (isPairAt .x (dbVar 0) (dbVar 1)))
      (substXMK (dbVar 1) γ)))

theorem graphClosedMK_wellScoped {γ : MKFormula}
    (hγ : MKFormula.WellScoped 1 0 γ = true) :
    MKFormula.WellScoped 0 0 (graphClosedMK γ) = true := by
  unfold graphClosedMK
  change MKFormula.WellScoped 2 0
    (andMK (Formula.toMK (isPairAt .x (dbVar 0) (dbVar 1)))
      (substXMK (dbVar 1) γ)) = true
  apply andMK_wellScoped
  · apply toMK_wellScoped
    exact isPairAt_wellScoped rfl
      (bound_of_lt (d := 2) (k := 0) (by omega))
      (bound_of_lt (d := 2) (k := 1) (by omega))
  · apply substXMK_wellScoped hγ (by omega)
    exact bound_of_lt (d := 2) (k := 1) (by omega)

theorem graphClosedMK_noTr {γ : MKFormula} (hno : γ.noTr = true) :
    (graphClosedMK γ).noTr = true := by
  unfold graphClosedMK
  simp [andMK, MKFormula.noTr, toMK_noTr, substXMK_noTr, hno]

private theorem mkAstConstFormula_wellScoped_any (d : ℕ) (ψ : MKFormula) :
    WellScoped d (mkAstConstFormula ψ) = true := by
  unfold mkAstConstFormula
  exact mkAstConstAt_wellScoped (target := .x) (by simp [WellScopedVar])

theorem mkevalWith_substConstCode_iff
    (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds : ℕ} {ψ : MKFormula} {target : Var}
    (ht : WellScopedVar ds target = true)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    {h : MKFormula.WellScoped ds 0
      (substXMK target (Formula.toMK (mkAstConstFormula ψ))) = true} :
    MKEvalWith trPred
        (substXMK target (Formula.toMK (mkAstConstFormula ψ))) h A senv Fin.elim0 ↔
      EvalVar target ht A senv = mkAstZF.{u} ψ := by
  let hF : WellScoped ds (mkAstConstFormula ψ) = true :=
    mkAstConstFormula_wellScoped_any ds ψ
  let hTo : MKFormula.WellScoped ds 0
      (Formula.toMK (mkAstConstFormula ψ)) = true := toMK_wellScoped hF
  let hCanon : MKFormula.WellScoped ds 0
      (substXMK target (Formula.toMK (mkAstConstFormula ψ))) = true :=
    substXMK_wellScoped hTo (le_refl ds) ht
  have hpe : MKEvalWith trPred _ h A senv Fin.elim0 ↔
      MKEvalWith trPred _ hCanon A senv Fin.elim0 :=
    mkevalWith_proof_irrel trPred _ h hCanon A senv Fin.elim0
  constructor
  · intro hE
    have hs := (mkevalWith_substXMK_iff trPred (v := target)
      (k := ds) (n := ds) (dc := 0) ht (le_refl ds) hTo
      A senv senv Fin.elim0 (fun _ => rfl)).mp (hpe.mp hE)
    have htm := (mkevalWith_toMK_iff trPred (mkAstConstFormula ψ) hF hTo
      (EvalVar target ht A senv) senv Fin.elim0).mp hs
    have hx : WellScopedVar ds (.x) = true := by simp [WellScopedVar]
    have hcanonEval := (eval_mkAstConstAt_iff (d := ds) (φ := ψ) (target := .x) hx
      (EvalVar target ht A senv) senv).mp
      (by simpa only [mkAstConstFormula] using htm)
    simpa only [EvalVar] using hcanonEval
  · intro hE
    have hx : WellScopedVar ds (.x) = true := by simp [WellScopedVar]
    have hcanonEval : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (mkAstConstFormula ψ) (mkAstConstAt_wellScoped (target := .x) hx)
        (EvalVar target ht A senv) senv := by
      apply (eval_mkAstConstAt_iff (d := ds) (φ := ψ) (target := .x) hx
        (EvalVar target ht A senv) senv).mpr
      simpa only [EvalVar] using hE
    have htm : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (mkAstConstFormula ψ) hF (EvalVar target ht A senv) senv := by
      exact (eval_proof_irrel (fun x y : ZFSet.{u} => x ∈ y)
        (mkAstConstFormula ψ) _ hF _ _).mp hcanonEval
    have hs := (mkevalWith_toMK_iff trPred (mkAstConstFormula ψ) hF hTo
      (EvalVar target ht A senv) senv Fin.elim0).mpr htm
    have hsub := (mkevalWith_substXMK_iff trPred (v := target)
      (k := ds) (n := ds) (dc := 0) ht (le_refl ds) hTo
      A senv senv Fin.elim0 (fun _ => rfl)).mpr hs
    exact hpe.mpr hsub

/-- `S` is forced, for every satisfaction class of `U`, to hold of the
canonical tuple for code `a` at value `val` exactly when `val` is the code's
value.  The universe variable `uVar` denotes the actual set universe. -/
def uniNamedAt (T_idx : Index) (aVar valVar : Var) : MKFormula :=
  .q (.q (.q (.q
    (andMK
      (Formula.toMK (towerTupleAtF (dbVar 3) (dbVar 2)
        (liftVarPow 4 aVar) (dbVar 1) (liftVarPow 4 valVar) (dbVar 0)))
      (andMK (Formula.toMK (zeroAt (dbVar 2)))
        (andMK (Formula.toMK (zeroAt (dbVar 1)))
          (andMK (Formula.toMK (isPairAt (dbVar 0) (dbVar 1) (dbVar 2)))
            (.mc (dbVar 3) T_idx))))))))

theorem uniNamedAt_wellScoped {ds dc : ℕ} {T_idx : Index}
    {aVar valVar : Var}
    (ha : WellScopedVar ds aVar = true)
    (hv : WellScopedVar ds valVar = true) (hT : T_idx.toNat < dc) :
    MKFormula.WellScoped ds dc (uniNamedAt T_idx aVar valVar) = true := by
  simp only [uniNamedAt, MKFormula.WellScoped]
  apply andMK_wellScoped
  · apply toMK_wellScoped
    exact towerTupleAtF_wellScoped
      (bound_of_lt (d := ds + 4) (k := 3) (by omega))
      (bound_of_lt (d := ds + 4) (k := 2) (by omega))
      (liftVarPow_wellScoped ha 4)
      (bound_of_lt (d := ds + 4) (k := 1) (by omega))
      (liftVarPow_wellScoped hv 4)
      (bound_of_lt (d := ds + 4) (k := 0) (by omega))
  apply andMK_wellScoped
  · exact toMK_wellScoped (zeroAt_wellScoped
      (bound_of_lt (d := ds + 4) (k := 2) (by omega)))
  apply andMK_wellScoped
  · exact toMK_wellScoped (zeroAt_wellScoped
      (bound_of_lt (d := ds + 4) (k := 1) (by omega)))
  apply andMK_wellScoped
  · apply toMK_wellScoped
    exact isPairAt_wellScoped
      (bound_of_lt (d := ds + 4) (k := 0) (by omega))
      (bound_of_lt (d := ds + 4) (k := 1) (by omega))
      (bound_of_lt (d := ds + 4) (k := 2) (by omega))
  · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨bound_of_lt (d := ds + 4) (k := 3) (by omega), hT⟩

/-- Candidates for one fixed satisfaction class `T`. -/
def uniCandidateAt (T_idx : Index) (nVar cVar : Var) : MKFormula :=
  .q (andMK
    (Formula.toMK (mkAstLenLeAt (dbVar 0) (liftVar nVar)))
    (allMK (iffMK
      (uniNamedAt T_idx (liftVar (dbVar 0)) (dbVar 0))
      (.e (dbVar 0) (liftVarPow 2 cVar)))))

theorem uniCandidateAt_wellScoped {ds dc : ℕ} {T_idx : Index}
    {nVar cVar : Var} (hn : WellScopedVar ds nVar = true)
    (hc : WellScopedVar ds cVar = true) (hT : T_idx.toNat < dc) :
    MKFormula.WellScoped ds dc (uniCandidateAt T_idx nVar cVar) = true := by
  unfold uniCandidateAt
  change MKFormula.WellScoped (ds + 1) dc
    (andMK (Formula.toMK (mkAstLenLeAt (dbVar 0) (liftVar nVar)))
      (allMK (iffMK
        (uniNamedAt T_idx (liftVar (dbVar 0)) (dbVar 0))
        (.e (dbVar 0) (liftVarPow 2 cVar))))) = true
  apply andMK_wellScoped
  · apply toMK_wellScoped
    exact mkAstLenLeAt_wellScoped
      (bound_of_lt (d := ds + 1) (k := 0) (by omega))
      (liftVar_wellScoped hn)
  · apply allMK_wellScoped
    apply iffMK_wellScoped
    · exact uniNamedAt_wellScoped
        (liftVar_wellScoped (bound_of_lt (d := ds + 1) (k := 0) (by omega)))
        (bound_of_lt (d := ds + 2) (k := 0) (by omega)) hT
    · simp only [MKFormula.WellScoped, Bool.and_eq_true]
      exact ⟨bound_of_lt (d := ds + 2) (k := 0) (by omega),
        liftVarPow_wellScoped hc 2⟩

/-- A candidate is accepted only if every class satisfying the seven
satisfaction axioms for the universe value `uVar` forces it to be the named
value.  Valid formulas are therefore included by soundness; invalid codes
cannot contribute instability because all classes are quantified over. -/
def universalCandidateAt (nVar cVar uVar : Var) : MKFormula :=
  allClassMK
    (impMK (substXMK uVar (isSetSatClassAt .z))
      (uniCandidateAt .z nVar cVar))

theorem universalCandidateAt_wellScoped {ds dc : ℕ}
    {nVar cVar uVar : Var} (hn : WellScopedVar ds nVar = true)
    (hc : WellScopedVar ds cVar = true) (hu : WellScopedVar ds uVar = true) :
    MKFormula.WellScoped ds dc (universalCandidateAt nVar cVar uVar) = true := by
  unfold universalCandidateAt
  apply allClassMK_wellScoped
  apply impMK_wellScoped
  · apply substXMK_wellScoped (k := ds) (n := ds) (dc := dc + 1)
      (isSetSatClassAt_wellScoped (T_idx := .z) (by simp)) (le_refl ds) hu
  · exact uniCandidateAt_wellScoped hn hc (by simp)

/-- Direct (level-zero) graph atom: the universe value is obtained by
evaluating the graph formula without a truth-jump atom. -/
def graphDirectAt (γ : MKFormula) (kVar uVar : Var) : MKFormula :=
  .q (andMK
    (Formula.toMK (isPairAt (dbVar 0) (liftVar kVar) (liftVar uVar)))
    (substXMK (dbVar 0) (graphClosedMK γ)))

theorem graphDirectAt_wellScoped {ds : ℕ} {γ : MKFormula}
    {kVar uVar : Var} (hγ : MKFormula.WellScoped 1 0 γ = true)
    (hk : WellScopedVar ds kVar = true)
    (hu : WellScopedVar ds uVar = true) :
    MKFormula.WellScoped ds 0 (graphDirectAt γ kVar uVar) = true := by
  unfold graphDirectAt
  change MKFormula.WellScoped (ds + 1) 0
    (andMK (Formula.toMK (isPairAt (dbVar 0) (liftVar kVar) (liftVar uVar)))
      (substXMK (dbVar 0) (graphClosedMK γ))) = true
  apply andMK_wellScoped
  · apply toMK_wellScoped
    exact isPairAt_wellScoped
      (bound_of_lt (d := ds + 1) (k := 0) (by omega))
      (liftVar_wellScoped hk) (liftVar_wellScoped hu)
  · apply substXMK_wellScoped (graphClosedMK_wellScoped hγ) (by omega)
    exact bound_of_lt (d := ds + 1) (k := 0) (by omega)

/-- Jump graph atom at level `m+1`: the code of `graphClosedMK γ` is passed
to the truth predicate for level `m`. -/
def graphTrAt (γ : MKFormula) (kVar uVar : Var) : MKFormula :=
  .q (.q
    (andMK
      (substXMK (dbVar 1)
        (Formula.toMK (mkAstConstFormula (graphClosedMK γ))))
      (andMK
        (Formula.toMK (isPairAt (dbVar 0) (liftVarPow 2 kVar) (liftVarPow 2 uVar)))
        (.tr (dbVar 1) (dbVar 0)))))

theorem graphTrAt_wellScoped {ds : ℕ} {γ : MKFormula}
    {kVar uVar : Var} (_hγ : MKFormula.WellScoped 1 0 γ = true)
    (hk : WellScopedVar ds kVar = true)
    (hu : WellScopedVar ds uVar = true) :
    MKFormula.WellScoped ds 0 (graphTrAt γ kVar uVar) = true := by
  unfold graphTrAt
  change MKFormula.WellScoped (ds + 2) 0
    (andMK
      (substXMK (dbVar 1)
        (Formula.toMK (mkAstConstFormula (graphClosedMK γ))))
      (andMK
        (Formula.toMK (isPairAt (dbVar 0) (liftVarPow 2 kVar) (liftVarPow 2 uVar)))
        (.tr (dbVar 1) (dbVar 0)))) = true
  apply andMK_wellScoped
  · apply substXMK_wellScoped (k := 0) (n := ds + 2)
      (toMK_wellScoped (mkAstConstFormula_wellScoped (graphClosedMK γ)))
      (by omega) (bound_of_lt (d := ds + 2) (k := 1) (by omega))
  · apply andMK_wellScoped
    · apply toMK_wellScoped
      exact isPairAt_wellScoped
        (bound_of_lt (d := ds + 2) (k := 0) (by omega))
        (liftVarPow_wellScoped hk 2) (liftVarPow_wellScoped hu 2)
    · simp only [MKFormula.WellScoped, Bool.and_eq_true]
      exact ⟨bound_of_lt (d := ds + 2) (k := 1) (by omega),
        bound_of_lt (d := ds + 2) (k := 0) (by omega)⟩

/-- Membership diagram of the diagonal for the direct graph atom. -/
def uniDiagZDirect (γ : MKFormula) : MKFormula :=
  allMK (iffMK (.m (dbVar 0) .x)
    (orMK (Formula.toMK (zeroAt (dbVar 0)))
      (.q (.q
        (andMK (graphDirectAt γ (dbVar 1) (dbVar 0))
          (andMK (Formula.toMK (ordLeAt (dbVar 1) (dbVar 3)))
            (andMK (Formula.toMK (ordLeAt (dbVar 2) (dbVar 1)))
              (universalCandidateAt (dbVar 3) (dbVar 1) (dbVar 0)))))))))

theorem uniDiagZDirect_wellScoped {γ : MKFormula}
    (hγ : MKFormula.WellScoped 1 0 γ = true) :
    MKFormula.WellScoped 1 0 (uniDiagZDirect γ) = true := by
  unfold uniDiagZDirect
  apply allMK_wellScoped
  apply iffMK_wellScoped
  · simp only [MKFormula.WellScoped, Bool.and_eq_true]
    exact ⟨bound_of_lt (d := 2) (k := 0) (by omega), rfl⟩
  · apply orMK_wellScoped
    · apply toMK_wellScoped
      exact zeroAt_wellScoped (bound_of_lt (d := 2) (k := 0) (by omega))
    · change MKFormula.WellScoped 4 0
        (andMK (graphDirectAt γ (dbVar 1) (dbVar 0))
          (andMK (Formula.toMK (ordLeAt (dbVar 1) (dbVar 3)))
            (andMK (Formula.toMK (ordLeAt (dbVar 2) (dbVar 1)))
              (universalCandidateAt (dbVar 3) (dbVar 1) (dbVar 0))))) = true
      apply andMK_wellScoped
      · exact graphDirectAt_wellScoped hγ
          (bound_of_lt (d := 4) (k := 1) (by omega))
          (bound_of_lt (d := 4) (k := 0) (by omega))
      apply andMK_wellScoped
      · apply toMK_wellScoped
        exact ordLeAt_wellScoped
          (bound_of_lt (d := 4) (k := 1) (by omega))
          (bound_of_lt (d := 4) (k := 3) (by omega))
      apply andMK_wellScoped
      · apply toMK_wellScoped
        exact ordLeAt_wellScoped
          (bound_of_lt (d := 4) (k := 2) (by omega))
          (bound_of_lt (d := 4) (k := 1) (by omega))
      · exact universalCandidateAt_wellScoped
          (bound_of_lt (d := 4) (k := 3) (by omega))
          (bound_of_lt (d := 4) (k := 1) (by omega))
          (bound_of_lt (d := 4) (k := 0) (by omega))

/-- Membership diagram with the truth-jump graph atom. -/
def uniDiagZTr (γ : MKFormula) : MKFormula :=
  allMK (iffMK (.m (dbVar 0) .x)
    (orMK (Formula.toMK (zeroAt (dbVar 0)))
      (.q (.q
        (andMK (graphTrAt γ (dbVar 1) (dbVar 0))
          (andMK (Formula.toMK (ordLeAt (dbVar 1) (dbVar 3)))
            (andMK (Formula.toMK (ordLeAt (dbVar 2) (dbVar 1)))
              (universalCandidateAt (dbVar 3) (dbVar 1) (dbVar 0)))))))))

theorem uniDiagZTr_wellScoped {γ : MKFormula}
    (hγ : MKFormula.WellScoped 1 0 γ = true) :
    MKFormula.WellScoped 1 0 (uniDiagZTr γ) = true := by
  unfold uniDiagZTr
  apply allMK_wellScoped
  apply iffMK_wellScoped
  · simp only [MKFormula.WellScoped, Bool.and_eq_true]
    exact ⟨bound_of_lt (d := 2) (k := 0) (by omega), rfl⟩
  · apply orMK_wellScoped
    · apply toMK_wellScoped
      exact zeroAt_wellScoped (bound_of_lt (d := 2) (k := 0) (by omega))
    · change MKFormula.WellScoped 4 0
        (andMK (graphTrAt γ (dbVar 1) (dbVar 0))
          (andMK (Formula.toMK (ordLeAt (dbVar 1) (dbVar 3)))
            (andMK (Formula.toMK (ordLeAt (dbVar 2) (dbVar 1)))
              (universalCandidateAt (dbVar 3) (dbVar 1) (dbVar 0))))) = true
      apply andMK_wellScoped
      · exact graphTrAt_wellScoped hγ
          (bound_of_lt (d := 4) (k := 1) (by omega))
          (bound_of_lt (d := 4) (k := 0) (by omega))
      apply andMK_wellScoped
      · apply toMK_wellScoped
        exact ordLeAt_wellScoped
          (bound_of_lt (d := 4) (k := 1) (by omega))
          (bound_of_lt (d := 4) (k := 3) (by omega))
      apply andMK_wellScoped
      · apply toMK_wellScoped
        exact ordLeAt_wellScoped
          (bound_of_lt (d := 4) (k := 2) (by omega))
          (bound_of_lt (d := 4) (k := 1) (by omega))
      · exact universalCandidateAt_wellScoped
          (bound_of_lt (d := 4) (k := 3) (by omega))
          (bound_of_lt (d := 4) (k := 1) (by omega))
          (bound_of_lt (d := 4) (k := 0) (by omega))

def uniDiagTemplateDirect (γ : MKFormula) : MKFormula :=
  uniDiagZDirect γ

def uniDiagTemplateTr (γ : MKFormula) : MKFormula :=
  uniDiagZTr γ

noncomputable def uniDiagFormulaDirect (γ : MKFormula) (n : ℕ) : MKFormula :=
  mkBindStep (binaryFormula n) (uniDiagTemplateDirect γ)

noncomputable def uniDiagFormulaTr (γ : MKFormula) (n : ℕ) : MKFormula :=
  mkBindStep (binaryFormula n) (uniDiagTemplateTr γ)

theorem uniDiagFormulaDirect_wellScoped {γ : MKFormula}
    (hγ : MKFormula.WellScoped 1 0 γ = true) (n : ℕ) :
    MKFormula.WellScoped 0 0 (uniDiagFormulaDirect γ n) = true :=
  mkBindStep_wellScoped (binaryFormula_wellScoped n)
    (by
      unfold uniDiagTemplateDirect
      exact uniDiagZDirect_wellScoped hγ)

theorem uniDiagFormulaTr_wellScoped {γ : MKFormula}
    (hγ : MKFormula.WellScoped 1 0 γ = true) (n : ℕ) :
    MKFormula.WellScoped 0 0 (uniDiagFormulaTr γ n) = true :=
  mkBindStep_wellScoped (binaryFormula_wellScoped n)
    (by
      unfold uniDiagTemplateTr
      exact uniDiagZTr_wellScoped hγ)

private theorem evalVar_db2_0 {d : ℕ} (a y x : ZFSet.{u})
    (env : Fin d → ZFSet.{u})
    (hv : WellScopedVar (d + 2) (.b (Index.ofNat 0)) = true) :
    EvalVar (.b (Index.ofNat 0)) hv a (pushEnv y (pushEnv x env)) = y :=
  evalVar_zero_any_arith a y (pushEnv x env) hv

private theorem evalVar_db2_1 {d : ℕ} (a y x : ZFSet.{u})
    (env : Fin d → ZFSet.{u})
    (hv : WellScopedVar (d + 2) (.b (Index.ofNat 1)) = true) :
    EvalVar (.b (Index.ofNat 1)) hv a (pushEnv y (pushEnv x env)) = x := by
  change EvalVar (.b (.s .z)) hv a (pushEnv y (pushEnv x env)) = x
  exact evalVar_one_any_arith (d := d) a y x env
    (bound_of_lt (d := d + 2) (k := 1) (by omega))

theorem mkevalWith_graphClosed_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {γ : MKFormula} (hγ : MKFormula.WellScoped 1 0 γ = true)
    (P : ZFSet.{u}) :
    MKEvalWith trPred (graphClosedMK γ) (graphClosedMK_wellScoped hγ)
      P Fin.elim0 Fin.elim0 ↔
      ∃ k u : ZFSet.{u}, P = ZFSet.pair k u ∧
        MKEvalWith trPred γ hγ u (fun _ : Fin 1 => k) Fin.elim0 := by
  unfold graphClosedMK
  dsimp only [MKEvalWith]
  constructor
  · rintro ⟨u, k, hbody⟩
    have hbodyW : MKFormula.WellScoped 2 0
        (andMK (Formula.toMK (isPairAt .x (dbVar 0) (dbVar 1)))
          (substXMK (dbVar 1) γ)) = true := by
      simpa only [graphClosedMK, MKFormula.WellScoped] using graphClosedMK_wellScoped hγ
    have hbody' : MKEvalWith trPred
        (andMK (Formula.toMK (isPairAt .x (dbVar 0) (dbVar 1)))
          (substXMK (dbVar 1) γ)) hbodyW P
        (pushEnv k (pushEnv u Fin.elim0)) Fin.elim0 :=
      (mkevalWith_proof_irrel trPred _ _ hbodyW P _ _).mp hbody
    rw [mkeval_andMK_iff trPred P
      (pushEnv k (pushEnv u Fin.elim0)) Fin.elim0] at hbody'
    rcases hbody' with ⟨hpair, hgamma⟩
    have hb0 : WellScopedVar 2 (dbVar 0) = true :=
      bound_of_lt (d := 2) (k := 0) (by omega)
    have hb1 : WellScopedVar 2 (dbVar 1) = true :=
      bound_of_lt (d := 2) (k := 1) (by omega)
    have hx : WellScopedVar 2 (.x) = true := by simp [WellScopedVar]
    have hpair' := (mkevalWith_toMK_iff trPred
      (isPairAt .x (dbVar 0) (dbVar 1))
      (isPairAt_wellScoped hx hb0 hb1)
      (toMK_wellScoped (isPairAt_wellScoped hx hb0 hb1))
      P (pushEnv k (pushEnv u Fin.elim0)) Fin.elim0).mp hpair
    have hpairE := (eval_isPairAt_any hx hb0 hb1 P
      (pushEnv k (pushEnv u Fin.elim0))).mp hpair'
    change EvalVar Var.x _ P (pushEnv k (pushEnv u Fin.elim0)) =
      ZFSet.pair
        (EvalVar (.b (Index.ofNat 0)) (bound_of_lt (d := 2) (k := 0) (by omega))
          P (pushEnv k (pushEnv u Fin.elim0)))
        (EvalVar (.b (Index.ofNat 1)) (bound_of_lt (d := 2) (k := 1) (by omega))
          P (pushEnv k (pushEnv u Fin.elim0))) at hpairE
    rw [evalVar_db2_0, evalVar_db2_1] at hpairE
    have hgamma' := (mkevalWith_substXMK_iff trPred (v := dbVar 1)
      (k := 1) (n := 2) (dc := 0) hb1 (by omega) hγ
      P (pushEnv k (pushEnv u Fin.elim0)) (fun _ : Fin 1 => k)
      Fin.elim0 ?_).mp hgamma
    · change MKEvalWith trPred γ hγ
        (EvalVar (.b (Index.ofNat 1)) (bound_of_lt (d := 2) (k := 1) (by omega))
          P (pushEnv k (pushEnv u Fin.elim0))) (fun _ : Fin 1 => k) Fin.elim0 at hgamma'
      rw [evalVar_db2_1] at hgamma'
      exact ⟨k, u, hpairE, hgamma'⟩
    · intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact Fin.elim0 j
  · rintro ⟨k, u, rfl, hgamma⟩
    refine ⟨u, k, ?_⟩
    have hbodyW : MKFormula.WellScoped 2 0
        (andMK (Formula.toMK (isPairAt .x (dbVar 0) (dbVar 1)))
          (substXMK (dbVar 1) γ)) = true := by
      simpa only [graphClosedMK, MKFormula.WellScoped] using graphClosedMK_wellScoped hγ
    apply (mkevalWith_proof_irrel trPred _ _ hbodyW (ZFSet.pair k u) _ _).mpr
    rw [mkeval_andMK_iff trPred (ZFSet.pair k u)
      (pushEnv k (pushEnv u Fin.elim0)) Fin.elim0]
    constructor
    · have hx : WellScopedVar 2 (.x) = true := by simp [WellScopedVar]
      apply (mkevalWith_toMK_iff trPred
        (isPairAt .x (dbVar 0) (dbVar 1))
        (isPairAt_wellScoped hx
          (bound_of_lt (d := 2) (k := 0) (by omega))
          (bound_of_lt (d := 2) (k := 1) (by omega)))
        (toMK_wellScoped (isPairAt_wellScoped hx
          (bound_of_lt (d := 2) (k := 0) (by omega))
          (bound_of_lt (d := 2) (k := 1) (by omega))))
        (ZFSet.pair k u) (pushEnv k (pushEnv u Fin.elim0)) Fin.elim0).mpr
      apply (eval_isPairAt_any hx
        (bound_of_lt (d := 2) (k := 0) (by omega))
        (bound_of_lt (d := 2) (k := 1) (by omega))
        (ZFSet.pair k u) (pushEnv k (pushEnv u Fin.elim0))).mpr
      change ZFSet.pair k u = ZFSet.pair
        (EvalVar (.b (Index.ofNat 0)) _ (ZFSet.pair k u)
          (pushEnv k (pushEnv u Fin.elim0)))
        (EvalVar (.b (Index.ofNat 1)) _ (ZFSet.pair k u)
          (pushEnv k (pushEnv u Fin.elim0)))
      rw [evalVar_db2_0, evalVar_db2_1]
    · apply (mkevalWith_substXMK_iff trPred (v := dbVar 1)
        (k := 1) (n := 2) (dc := 0)
        (bound_of_lt (d := 2) (k := 1) (by omega)) (by omega) hγ
        (ZFSet.pair k u) (pushEnv k (pushEnv u Fin.elim0))
        (fun _ : Fin 1 => k) Fin.elim0 ?_).mpr
      · change MKEvalWith trPred γ hγ
          (EvalVar (.b (Index.ofNat 1)) _ (ZFSet.pair k u)
            (pushEnv k (pushEnv u Fin.elim0))) (fun _ : Fin 1 => k) Fin.elim0
        rw [evalVar_db2_1]
        exact hgamma
      · intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j

private theorem evalVar_db1_zero {d : ℕ} (a x : ZFSet.{u})
    (env : Fin d → ZFSet.{u})
    (hv : WellScopedVar (d + 1) (dbVar 0) = true) :
    EvalVar (dbVar 0) hv a (pushEnv x env) = x := by
  change EvalVar (.b .z) hv a (pushEnv x env) = x
  exact evalVar_zero_any_arith a x env hv

theorem mkevalWith_graphDirectAt_iff
    (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds : ℕ} {γ : MKFormula} (hγ : MKFormula.WellScoped 1 0 γ = true)
    {kVar uVar : Var} (hk : WellScopedVar ds kVar = true)
    (hu : WellScopedVar ds uVar = true)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u}) :
    MKEvalWith trPred (graphDirectAt γ kVar uVar)
        (graphDirectAt_wellScoped hγ hk hu) A senv Fin.elim0 ↔
      MKEvalWith trPred (graphClosedMK γ)
        (graphClosedMK_wellScoped hγ)
        (ZFSet.pair (EvalVar kVar hk A senv) (EvalVar uVar hu A senv))
        Fin.elim0 Fin.elim0 := by
  unfold graphDirectAt
  dsimp only [MKEvalWith]
  constructor
  · rintro ⟨p, hbody⟩
    have hbodyW : MKFormula.WellScoped (ds + 1) 0
        (andMK (Formula.toMK (isPairAt (dbVar 0) (liftVar kVar) (liftVar uVar)))
          (substXMK (dbVar 0) (graphClosedMK γ))) = true := by
      simpa only [graphDirectAt, MKFormula.WellScoped] using
        graphDirectAt_wellScoped hγ hk hu
    have hbody' : MKEvalWith trPred
        (andMK (Formula.toMK (isPairAt (dbVar 0) (liftVar kVar) (liftVar uVar)))
          (substXMK (dbVar 0) (graphClosedMK γ))) hbodyW A
        (pushEnv p senv) Fin.elim0 :=
      (mkevalWith_proof_irrel trPred _ _ hbodyW A _ _).mp hbody
    rw [mkeval_andMK_iff trPred A (pushEnv p senv) Fin.elim0] at hbody'
    rcases hbody' with ⟨hpair, hclosed⟩
    have hb0 : WellScopedVar (ds + 1) (dbVar 0) = true :=
      bound_of_lt (d := ds + 1) (k := 0) (by omega)
    have hpair' := (mkevalWith_toMK_iff trPred
      (isPairAt (dbVar 0) (liftVar kVar) (liftVar uVar))
      (isPairAt_wellScoped hb0 (liftVar_wellScoped hk) (liftVar_wellScoped hu))
      (toMK_wellScoped (isPairAt_wellScoped hb0 (liftVar_wellScoped hk)
        (liftVar_wellScoped hu)))
      A (pushEnv p senv) Fin.elim0).mp hpair
    have hpairE := (eval_isPairAt_any hb0 (liftVar_wellScoped hk)
      (liftVar_wellScoped hu) A (pushEnv p senv)).mp hpair'
    rw [evalVar_db1_zero, evalVar_liftVar hk A p senv,
      evalVar_liftVar hu A p senv] at hpairE
    have hclosed' := (mkevalWith_substXMK_iff trPred (v := dbVar 0)
      (k := 0) (n := ds + 1) (dc := 0)
      hb0 (Nat.zero_le (ds + 1)) (graphClosedMK_wellScoped hγ)
      A (pushEnv p senv) Fin.elim0 Fin.elim0 ?_).mp hclosed
    · rw [evalVar_db1_zero] at hclosed'
      rw [hpairE] at hclosed'
      exact hclosed'
    · intro i
      exact Fin.elim0 i
  · intro hclosed
    refine ⟨ZFSet.pair (EvalVar kVar hk A senv) (EvalVar uVar hu A senv), ?_⟩
    have hbodyW : MKFormula.WellScoped (ds + 1) 0
        (andMK (Formula.toMK (isPairAt (dbVar 0) (liftVar kVar) (liftVar uVar)))
          (substXMK (dbVar 0) (graphClosedMK γ))) = true := by
      simpa only [graphDirectAt, MKFormula.WellScoped] using
        graphDirectAt_wellScoped hγ hk hu
    apply (mkevalWith_proof_irrel trPred _ _ hbodyW A _ _).mpr
    rw [mkeval_andMK_iff trPred A
      (pushEnv (ZFSet.pair (EvalVar kVar hk A senv) (EvalVar uVar hu A senv)) senv)
      Fin.elim0]
    constructor
    · have hb0 : WellScopedVar (ds + 1) (dbVar 0) = true :=
        bound_of_lt (d := ds + 1) (k := 0) (by omega)
      apply (mkevalWith_toMK_iff trPred
        (isPairAt (dbVar 0) (liftVar kVar) (liftVar uVar))
        (isPairAt_wellScoped hb0 (liftVar_wellScoped hk) (liftVar_wellScoped hu))
        (toMK_wellScoped (isPairAt_wellScoped hb0 (liftVar_wellScoped hk)
          (liftVar_wellScoped hu))) A _ Fin.elim0).mpr
      apply (eval_isPairAt_any hb0 (liftVar_wellScoped hk)
        (liftVar_wellScoped hu) A _).mpr
      rw [evalVar_db1_zero, evalVar_liftVar hk A _ senv,
        evalVar_liftVar hu A _ senv]
    · have hb0 : WellScopedVar (ds + 1) (dbVar 0) = true :=
        bound_of_lt (d := ds + 1) (k := 0) (by omega)
      apply (mkevalWith_substXMK_iff trPred (v := dbVar 0)
        (k := 0) (n := ds + 1) (dc := 0)
        hb0 (Nat.zero_le (ds + 1)) (graphClosedMK_wellScoped hγ)
        A (pushEnv (ZFSet.pair (EvalVar kVar hk A senv) (EvalVar uVar hu A senv)) senv)
        Fin.elim0 Fin.elim0 ?_).mpr
      · rw [evalVar_db1_zero]
        exact hclosed
      · intro i
        exact Fin.elim0 i

/-- Raw universal candidates, used only in the metatheoretic diagonal proof. -/
noncomputable def universalChainCandidates (U : ℕ → ZFSet.{u}) (n : ℕ) : Set ℕ :=
  {r : ℕ | ∃ k : ℕ, k ≤ n ∧ ∀ S : ZFSet.{u} → Prop, SetSatAxioms (U k) S →
    ∃ φ : MKFormula, φ.len ≤ n ∧ ∀ v : ZFSet.{u},
      S (SetSatTuple.{u} (mkAstZF.{u} φ) 0 0 v (∅ : ZFSet.{u}) (∅ : ZFSet.{u})) ↔
        v = vnNat.{u} r}

private theorem universalChainCandidates_subsingleton (U : ℕ → ZFSet.{u})
    (k : ℕ) (φ : MKFormula) :
    Set.Subsingleton {r : ℕ | ∀ S : ZFSet.{u} → Prop, SetSatAxioms (U k) S →
      ∀ v : ZFSet.{u},
        S (SetSatTuple.{u} (mkAstZF.{u} φ) 0 0 v (∅ : ZFSet.{u}) (∅ : ZFSet.{u})) ↔
          v = vnNat.{u} r} := by
  intro r hr s hs
  have hS : SetSatAxioms (U k) (rawSetSatClass (U k)) := rawSetSatClass_axioms (U k)
  have hr' := (hr (rawSetSatClass (U k)) hS (vnNat.{u} r)).mpr rfl
  have hs' := (hs (rawSetSatClass (U k)) hS (vnNat.{u} r)).mp hr'
  exact vnNat_injective hs'

theorem finite_universalChainCandidates (U : ℕ → ZFSet.{u}) (n : ℕ) :
    (universalChainCandidates.{u} U n).Finite := by
  have hsub : universalChainCandidates.{u} U n ⊆
      ⋃ k ∈ {k : ℕ | k ≤ n}, ⋃ φ ∈ mkFormulasLe n,
        {r : ℕ | ∀ v : ZFSet.{u},
          rawSetSatClass (U k)
            (SetSatTuple.{u} (mkAstZF.{u} φ) 0 0 v
              (∅ : ZFSet.{u}) (∅ : ZFSet.{u})) ↔ v = vnNat.{u} r} := by
    intro r hr
    rcases hr with ⟨k, hk, H⟩
    rcases H (rawSetSatClass (U k)) (rawSetSatClass_axioms (U k)) with ⟨φ, hlen, hname⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, mkFormulasLe]
    exact ⟨k, hk, φ, hlen, hname⟩
  have hfin : (⋃ k ∈ {k : ℕ | k ≤ n}, ⋃ φ ∈ mkFormulasLe n,
      {r : ℕ | ∀ v : ZFSet.{u},
        rawSetSatClass (U k)
          (SetSatTuple.{u} (mkAstZF.{u} φ) 0 0 v
            (∅ : ZFSet.{u}) (∅ : ZFSet.{u})) ↔ v = vnNat.{u} r}).Finite := by
    refine (Set.finite_Iic n).biUnion ?_
    intro k _
    exact (finite_mkFormulasLe n).biUnion
      (fun φ _ => (by
        refine Set.Subsingleton.finite ?_
        intro r hr s hs
        have hr' := (hr (vnNat.{u} r)).mpr rfl
        have hs' := (hs (vnNat.{u} r)).mp hr'
        exact vnNat_injective hs'))
  exact hfin.subset hsub

theorem chainCandidates_subset_universalChainCandidates
    (U : ℕ → ZFSet.{u}) (n : ℕ) :
    ChainCandidates.{u} U n ⊆ universalChainCandidates.{u} U n := by
  rintro r ⟨k, hk, φ, hlen, hws, hno, hname⟩
  refine ⟨k, hk, ?_⟩
  intro S hS
  refine ⟨φ, hlen, ?_⟩
  intro v
  have hsound := setSatAxioms_sound.{u} hS (ds := 0) (dc := 0) φ hws hno v
    (∅ : ZFSet.{u}) (∅ : ZFSet.{u})
    (by intro i hi; omega) (by intro i hi; omega)
  have htuple : SetSatTuple.{u} (mkAstZF.{u} φ) 0 0 v
      (∅ : ZFSet.{u}) (∅ : ZFSet.{u}) =
      TowerTupleSet.{u} (vnNat.{u} 0) (mkAstZF.{u} φ) (vnNat.{u} 0) v
        (ZFSet.pair (∅ : ZFSet.{u}) (∅ : ZFSet.{u})) := by
    rfl
  rw [htuple, hsound]
  have hnamev := hname v
  have hemp : envOfPrefix (∅ : ZFSet.{u}) 0 = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  rw [hemp]
  exact hnamev

theorem universalChainCandidates_mono (U : ℕ → ZFSet.{u}) {n₁ n₂ : ℕ}
    (h : n₁ ≤ n₂) :
    universalChainCandidates.{u} U n₁ ⊆ universalChainCandidates.{u} U n₂ := by
  rintro r ⟨k, hk, H⟩
  refine ⟨k, hk.trans h, ?_⟩
  intro S hS
  rcases H S hS with ⟨φ, hlen, hname⟩
  exact ⟨φ, hlen.trans h, hname⟩

noncomputable def UniversalChainMKDiag (U : ℕ → ZFSet.{u}) (n : ℕ) : ℕ :=
  1 + sSup (insert 0 (universalChainCandidates.{u} U n))

theorem universeChainMKDiag_le_universalChainMKDiag (U : ℕ → ZFSet.{u}) (n : ℕ) :
    UniverseChainMKDiag.{u} U n ≤ UniversalChainMKDiag.{u} U n := by
  have hsub : insert 0 (ChainCandidates.{u} U n) ⊆
      insert 0 (universalChainCandidates.{u} U n) := by
    intro r hr
    rcases hr with rfl | hr
    · exact Set.mem_insert 0 _
    · exact Set.mem_insert_of_mem 0 (chainCandidates_subset_universalChainCandidates U n hr)
  have hsup := csSup_le (chainSet_nonempty U n)
    (fun a ha => le_csSup ((finite_universalChainCandidates U n).insert 0 |>.bddAbove)
      (hsub ha))
  unfold UniverseChainMKDiag UniversalChainMKDiag
  omega

end SeventhDay
