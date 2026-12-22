/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.UniverseChainSatisfaction

/-!
# Raw satisfaction tuples for set universes

This file defines the guarded, coded satisfaction predicate used to reflect
`SecondOrderSetEval` into one MK class variable.  Set and class environments
are ordinary finite `ZFSet` prefix environments, reusing the M2a machinery.
-/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
set_option linter.style.longLine false
set_option linter.longDeclaration false

/-- A raw tuple `q = (J, ((a, dv), (x, env)))` together with decoded depths
and the two encoded environment prefixes. -/
def SetSatGuard (q J a dv x env senv cenv : ZFSet.{u}) (ds dc : ℕ) : Prop :=
  q = TowerTupleSet.{u} J a dv x env ∧
    J = vnNat.{u} ds ∧ dv = vnNat.{u} dc ∧
      env = ZFSet.pair senv cenv ∧
        EnvPrefixVal senv ds ∧ EnvPrefixVal cenv dc

/-- A set coding a variable which is in scope at set depth `d`. -/
def IsVarCodeAt (d : ℕ) (u : ZFSet.{u}) : Prop :=
  ∃ v : Var, u = varZF.{u} v ∧ WellScopedVar d v = true

def SatClauseE (S : ZFSet.{u} → Prop) : Prop :=
  ∀ (q J a dv x env senv cenv u v val1 val2 : ZFSet.{u}) (ds dc : ℕ),
    SetSatGuard q J a dv x env senv cenv ds dc →
    a = ZFSet.pair (vnNat.{u} 0) (ZFSet.pair u v) →
    IsVarCodeAt ds u → IsVarCodeAt ds v →
    TermCodeVal.{u} u x senv val1 → TermCodeVal.{u} v x senv val2 →
    (S q ↔ val1 = val2)

def SatClauseM (S : ZFSet.{u} → Prop) : Prop :=
  ∀ (q J a dv x env senv cenv u v val1 val2 : ZFSet.{u}) (ds dc : ℕ),
    SetSatGuard q J a dv x env senv cenv ds dc →
    a = ZFSet.pair (vnNat.{u} 1) (ZFSet.pair u v) →
    IsVarCodeAt ds u → IsVarCodeAt ds v →
    TermCodeVal.{u} u x senv val1 → TermCodeVal.{u} v x senv val2 →
    (S q ↔ val1 ∈ val2)

def SatClauseMC (S : ZFSet.{u} → Prop) : Prop :=
  ∀ (q J a dv x env senv cenv u idx valU : ZFSet.{u}) (ds dc idxN : ℕ),
    SetSatGuard q J a dv x env senv cenv ds dc →
    a = ZFSet.pair (vnNat.{u} 2) (ZFSet.pair u idx) →
    IsVarCodeAt ds u → idx = vnNat.{u} idxN → idxN < dc →
    TermCodeVal.{u} u x senv valU →
    (S q ↔ ∃ (F classVal : ZFSet.{u}),
      GraphLookupValue.{u} F cenv classVal idxN ∧ valU ∈ classVal)

def SatClauseN (S : ZFSet.{u} → Prop) : Prop :=
  ∀ (q J a dv x env senv cenv b qb : ZFSet.{u}) (ds dc : ℕ),
    SetSatGuard q J a dv x env senv cenv ds dc →
    a = ZFSet.pair (vnNat.{u} 3) b →
    qb = TowerTupleSet.{u} J b dv x env →
    (S q ↔ ¬ S qb)

def SatClauseC (S : ZFSet.{u} → Prop) : Prop :=
  ∀ (q J a dv x env senv cenv b c qb qc : ZFSet.{u}) (ds dc : ℕ),
    SetSatGuard q J a dv x env senv cenv ds dc →
    a = ZFSet.pair (vnNat.{u} 4) (ZFSet.pair b c) →
    qb = TowerTupleSet.{u} J b dv x env →
    qc = TowerTupleSet.{u} J c dv x env →
    (S q ↔ (S qb ∧ S qc))

def SatClauseQ (U : ZFSet.{u}) (S : ZFSet.{u} → Prop) : Prop :=
  ∀ (q J a dv x env senv cenv b : ZFSet.{u}) (ds dc : ℕ),
    SetSatGuard q J a dv x env senv cenv ds dc →
    a = ZFSet.pair (vnNat.{u} 5) b →
    (S q ↔ ∃ (y qc Jc envP envPY : ZFSet.{u}),
      y ∈ U ∧ Jc = J ∪ {J} ∧ envP = ZFSet.pair envPY cenv ∧
        envPY = ZFSet.pair y senv ∧
          qc = TowerTupleSet.{u} Jc b dv x envP ∧ S qc)

def SatClauseQC (U : ZFSet.{u}) (S : ZFSet.{u} → Prop) : Prop :=
  ∀ (q J a dv x env senv cenv b : ZFSet.{u}) (ds dc : ℕ),
    SetSatGuard q J a dv x env senv cenv ds dc →
    a = ZFSet.pair (vnNat.{u} 6) b →
    (S q ↔ ∃ (X qc dvc envP envCX : ZFSet.{u}),
      X ⊆ U ∧ dvc = dv ∪ {dv} ∧ envP = ZFSet.pair senv envCX ∧
        envCX = ZFSet.pair X cenv ∧
          qc = TowerTupleSet.{u} J b dvc x envP ∧ S qc)

/-- The seven guarded recursion axioms for an MK satisfaction class over
`(U, powerset U)`.  Truth-jump codes are excluded later by `noTr`. -/
def SetSatAxioms (U : ZFSet.{u}) (S : ZFSet.{u} → Prop) : Prop :=
  SatClauseE S ∧ SatClauseM S ∧ SatClauseMC S ∧ SatClauseN S ∧
    SatClauseC S ∧ SatClauseQ U S ∧ SatClauseQC U S

/-- The canonical extension class: raw codes of well-scoped, jump-free MK
formulas evaluated by `SecondOrderSetEval` in `(U, powerset U)`. -/
def SetSatClassExt (U : ZFSet.{u}) (t : ZFSet.{u}) : Prop :=
  ∃ (J a dv x env senv cenv : ZFSet.{u}) (ds dc : ℕ)
    (φ : MKFormula) (hws : MKFormula.WellScoped ds dc φ = true)
    (hno : φ.noTr = true),
    SetSatGuard t J a dv x env senv cenv ds dc ∧
      a = mkAstZF.{u} φ ∧
      SecondOrderSetEval (U := U) φ hws hno x (envOfPrefix senv ds)
        (envOfPrefix cenv dc)

end SeventhDay
