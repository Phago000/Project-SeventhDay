/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.MKValidatorClause

/-!
# Reverse length validation for MK syntax trees

This file assembles the eight tag clauses into a finite reverse table and proves
its first-order semantics.  Structural soundness and completeness are in
`MKValidatorSound`, and the public facade is `MKValidator`.
-/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
set_option linter.style.longLine false
set_option linter.longDeclaration false

/-- One table-entry clause for the eight MK tags. -/
def mkAstEntryClauseAt (F u ell : Var) : Formula :=
  orF (binopClauseAt 0 u ell)
    (orF (binopClauseAt 1 u ell)
      (orF (mkMcClauseAt u ell)
        (orF (unopClauseAt 3 F u ell)
          (orF (mkConjClauseAt F u ell)
            (orF (unopClauseAt 5 F u ell)
              (orF (unopClauseAt 6 F u ell) (binopClauseAt 7 u ell)))))))

theorem mkAstEntryClauseAt_wellScoped {d : ℕ} {F u ell : Var}
    (hF : WellScopedVar d F = true) (hu : WellScopedVar d u = true)
    (hl : WellScopedVar d ell = true) :
    WellScoped d (mkAstEntryClauseAt F u ell) = true := by
  unfold mkAstEntryClauseAt
  apply orF_wellScoped
  · exact binopClauseAt_wellScoped 0 hu hl
  apply orF_wellScoped
  · exact binopClauseAt_wellScoped 1 hu hl
  apply orF_wellScoped
  · exact mkMcClauseAt_wellScoped hu hl
  apply orF_wellScoped
  · exact unopClauseAt_wellScoped 3 hF hu hl
  apply orF_wellScoped
  · exact mkConjClauseAt_wellScoped hF hu hl
  apply orF_wellScoped
  · exact unopClauseAt_wellScoped 5 hF hu hl
  apply orF_wellScoped
  · exact unopClauseAt_wellScoped 6 hF hu hl
  · exact binopClauseAt_wellScoped 7 hu hl

/-- Semantic disjunction of all eight reverse clauses. -/
def MKEntryClauseProp (F u ell : ZFSet.{u}) : Prop :=
  BinopClause 0 u ell ∨ BinopClause 1 u ell ∨ MKMcClause u ell ∨
    UnopClause F 3 u ell ∨ MKConjClause F u ell ∨ UnopClause F 5 u ell ∨
      UnopClause F 6 u ell ∨ BinopClause 7 u ell

theorem eval_mkAstEntryClauseAt_iff {d : ℕ} {F u ell : Var}
    (hF : WellScopedVar d F = true) (hu : WellScopedVar d u = true)
    (hl : WellScopedVar d ell = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (mkAstEntryClauseAt F u ell)
        (mkAstEntryClauseAt_wellScoped hF hu hl) A env ↔
      MKEntryClauseProp (EvalVar F hF A env) (EvalVar u hu A env)
        (EvalVar ell hl A env) := by
  unfold mkAstEntryClauseAt MKEntryClauseProp
  let h0 : WellScoped d (binopClauseAt 0 u ell) = true :=
    binopClauseAt_wellScoped 0 hu hl
  let h1 : WellScoped d (binopClauseAt 1 u ell) = true :=
    binopClauseAt_wellScoped 1 hu hl
  let h2 : WellScoped d (mkMcClauseAt u ell) = true :=
    mkMcClauseAt_wellScoped hu hl
  let h3 : WellScoped d (unopClauseAt 3 F u ell) = true :=
    unopClauseAt_wellScoped 3 hF hu hl
  let h4 : WellScoped d (mkConjClauseAt F u ell) = true :=
    mkConjClauseAt_wellScoped hF hu hl
  let h5 : WellScoped d (unopClauseAt 5 F u ell) = true :=
    unopClauseAt_wellScoped 5 hF hu hl
  let h6 : WellScoped d (unopClauseAt 6 F u ell) = true :=
    unopClauseAt_wellScoped 6 hF hu hl
  let h7 : WellScoped d (binopClauseAt 7 u ell) = true :=
    binopClauseAt_wellScoped 7 hu hl
  let hr7 := orF_wellScoped h6 h7
  let hr6 := orF_wellScoped h5 hr7
  let hr5 := orF_wellScoped h4 hr6
  let hr4 := orF_wellScoped h3 hr5
  let hr3 := orF_wellScoped h2 hr4
  let hr2 := orF_wellScoped h1 hr3
  let hr1 := orF_wellScoped h0 hr2
  change Eval (fun x y : ZFSet.{u} => x ∈ y)
    (orF (binopClauseAt 0 u ell)
      (orF (binopClauseAt 1 u ell)
        (orF (mkMcClauseAt u ell)
          (orF (unopClauseAt 3 F u ell)
            (orF (mkConjClauseAt F u ell)
              (orF (unopClauseAt 5 F u ell)
                (orF (unopClauseAt 6 F u ell) (binopClauseAt 7 u ell))))))))
    hr1 A env ↔ MKEntryClauseProp (EvalVar F hF A env)
      (EvalVar u hu A env) (EvalVar ell hl A env)
  rw [eval_orF_any (fun x y : ZFSet.{u} => x ∈ y)]
  rw [eval_binopClauseAt_any 0 hu hl A env]
  rw [eval_orF_any (fun x y : ZFSet.{u} => x ∈ y)]
  rw [eval_binopClauseAt_any 1 hu hl A env]
  rw [eval_orF_any (fun x y : ZFSet.{u} => x ∈ y)]
  rw [eval_mkMcClauseAt_any hu hl A env]
  rw [eval_orF_any (fun x y : ZFSet.{u} => x ∈ y)]
  rw [eval_unopClauseAt_any 3 hF hu hl A env]
  rw [eval_orF_any (fun x y : ZFSet.{u} => x ∈ y)]
  rw [eval_mkConjClauseAt_any hF hu hl A env]
  rw [eval_orF_any (fun x y : ZFSet.{u} => x ∈ y)]
  rw [eval_unopClauseAt_any 5 hF hu hl A env]
  rw [eval_orF_any (fun x y : ZFSet.{u} => x ∈ y)]
  rw [eval_unopClauseAt_any 6 hF hu hl A env]
  rw [eval_binopClauseAt_any 7 hu hl A env]
  rfl

/-- Entries accepted by the reverse validator at budget `n`. -/
def MKEntryValid (n : ℕ) (F e : ZFSet.{u}) : Prop :=
  ∃ u : ZFSet.{u}, ∃ ell : ℕ, ell ≤ n ∧
    e = ZFSet.pair u (vnNat.{u} ell) ∧
      MKEntryClauseProp F u (vnNat.{u} ell)

/-- The root has a certified MK syntax length at most `n`. -/
def MKRootValid (a : ZFSet.{u}) (n : ℕ) (F : ZFSet.{u}) : Prop :=
  ∃ ell : ℕ, ell ≤ n ∧ ZFSet.pair a (vnNat.{u} ell) ∈ F

/-- Semantic reverse-validated length table for an MK syntax tree. -/
def MKAstLenLeTable (a : ZFSet.{u}) (n : ℕ) : Prop :=
  ∃ F : ZFSet.{u}, (∀ e : ZFSet.{u}, e ∈ F → MKEntryValid n F e) ∧
    MKRootValid a n F

def mkAstEntriesAt (F n : Var) : Formula :=
  allF (impF (.m (.b .z) (liftVar F))
    (.q (.q
      (andF (ordLeAt (.b .z) (liftVarPow 3 n))
        (andF (isPairAt (liftVarPow 2 (.b .z)) (.b (.s .z)) (.b .z))
          (mkAstEntryClauseAt (liftVarPow 3 F) (.b (.s .z)) (.b .z)))))))

theorem mkAstEntriesAt_wellScoped {d : ℕ} {F n : Var}
    (hF : WellScopedVar d F = true) (hn : WellScopedVar d n = true) :
    WellScoped d (mkAstEntriesAt F n) = true := by
  unfold mkAstEntriesAt
  apply allF_wellScoped
  apply impF_wellScoped
  · exact m_ws_arith (bound_zero_pair d) (liftVar_wellScoped hF)
  apply q_ws_arith
  apply q_ws_arith
  apply andF_wellScoped
  · exact ordLeAt_wellScoped (bound_zero_pair (d + 2))
      (liftVarPow_wellScoped hn 3)
  apply andF_wellScoped
  · exact isPairAt_wellScoped
      (by
        change WellScopedVar (d + 3) (liftVar (liftVar (.b .z))) = true
        exact liftVar_wellScoped (liftVar_wellScoped (bound_zero_pair d)))
      (bound_of_lt (d := d + 3) (k := 1) (by omega))
      (bound_zero_pair (d + 2))
  · exact mkAstEntryClauseAt_wellScoped (liftVarPow_wellScoped hF 3)
      (bound_of_lt (d := d + 3) (k := 1) (by omega))
      (bound_zero_pair (d + 2))

def mkAstRootAt (a F n : Var) : Formula :=
  .q (andF (ordLeAt (.b .z) (liftVar n))
    (pairMemAt (liftVar F) (liftVar a) (.b .z)))

theorem mkAstRootAt_wellScoped {d : ℕ} {a F n : Var}
    (ha : WellScopedVar d a = true) (hF : WellScopedVar d F = true)
    (hn : WellScopedVar d n = true) :
    WellScoped d (mkAstRootAt a F n) = true := by
  unfold mkAstRootAt
  apply q_ws_arith
  apply andF_wellScoped
  · exact ordLeAt_wellScoped (bound_zero_pair d) (liftVar_wellScoped hn)
  · exact pairMemAt_wellScoped (liftVar_wellScoped hF) (liftVar_wellScoped ha)
      (bound_zero_pair d)

/-- Reverse-checked table formula saying that `a` has MK length at most `n`. -/
def mkAstLenLeAt (aVar nVar : Var) : Formula :=
  andF (isFiniteOrdAt nVar)
    (.q (andF (mkAstEntriesAt (.b .z) (liftVar nVar))
      (mkAstRootAt (liftVar aVar) (.b .z) (liftVar nVar))))

theorem mkAstLenLeAt_wellScoped {d : ℕ} {aVar nVar : Var}
    (ha : WellScopedVar d aVar = true) (hn : WellScopedVar d nVar = true) :
    WellScoped d (mkAstLenLeAt aVar nVar) = true := by
  unfold mkAstLenLeAt
  apply andF_wellScoped
  · exact isFiniteOrdAt_wellScoped hn
  · apply q_ws_arith
    apply andF_wellScoped
    · exact mkAstEntriesAt_wellScoped (bound_zero_pair d)
        (liftVar_wellScoped hn)
    · exact mkAstRootAt_wellScoped (liftVar_wellScoped ha) (bound_zero_pair d)
        (liftVar_wellScoped hn)

theorem eval_mkAstRootAt_iff {d : ℕ} {a F n : Var}
    (ha : WellScopedVar d a = true) (hF : WellScopedVar d F = true)
    (hn : WellScopedVar d n = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) {n0 : ℕ}
    (hnv : EvalVar n hn A env = vnNat.{u} n0) :
    ClassEval (mkAstRootAt a F n) (mkAstRootAt_wellScoped ha hF hn) A env ↔
      MKRootValid (EvalVar a ha A env) n0 (EvalVar F hF A env) := by
  unfold mkAstRootAt
  dsimp only [ClassEval, Eval, andF]
  constructor
  · rintro ⟨ellVal, hle, hmem⟩
    let E1 : Fin (d + 1) → ZFSet.{u} := pushEnv ellVal env
    have hnv1 : EvalVar (liftVar n) (liftVar_wellScoped hn) A E1 =
        vnNat.{u} n0 := by
      rw [evalVar_liftVar hn A ellVal env, hnv]
    have hle' := (eval_ordLeAt_exists (bound_zero_pair d)
      (liftVar_wellScoped hn) A E1 hnv1).mp hle
    rcases hle' with ⟨m, hm, hmn⟩
    rw [evalVar_zero_any_arith] at hm
    subst ellVal
    have hmem' := (eval_pairMemAt_any (liftVar_wellScoped hF)
      (liftVar_wellScoped ha) (bound_zero_pair d) A E1).mp hmem
    rw [evalVar_liftVar hF A (vnNat.{u} m) env,
      evalVar_liftVar ha A (vnNat.{u} m) env,
      evalVar_zero_any_arith] at hmem'
    exact ⟨m, hmn, hmem'⟩
  · rintro ⟨m, hmle, hmem⟩
    refine ⟨vnNat.{u} m, ?_, ?_⟩
    · apply (eval_ordLeAt_nat_iff (bound_zero_pair d)
        (liftVar_wellScoped hn) A (pushEnv (vnNat.{u} m) env)
        (a := m) (b := n0) ?_ ?_).mpr hmle
      · rw [evalVar_zero_any_arith]
      · rw [evalVar_liftVar hn A (vnNat.{u} m) env, hnv]
    · apply (eval_pairMemAt_any (liftVar_wellScoped hF)
        (liftVar_wellScoped ha) (bound_zero_pair d) A
        (pushEnv (vnNat.{u} m) env)).mpr
      rw [evalVar_liftVar hF A (vnNat.{u} m) env,
        evalVar_liftVar ha A (vnNat.{u} m) env, evalVar_zero_any_arith]
      exact hmem

theorem eval_mkAstEntriesAt_forward {d : ℕ} {F n : Var}
    (hF : WellScopedVar d F = true) (hn : WellScopedVar d n = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) {n0 : ℕ}
    (hnv : EvalVar n hn A env = vnNat.{u} n0) :
    ClassEval (mkAstEntriesAt F n) (mkAstEntriesAt_wellScoped hF hn) A env →
      ∀ e : ZFSet.{u}, e ∈ EvalVar F hF A env →
        MKEntryValid n0 (EvalVar F hF A env) e := by
  unfold mkAstEntriesAt
  intro h e he
  have hAll := (eval_allF_any (fun p q : ZFSet.{u} => p ∈ q) A env).mp h
  let E1 : Fin (d + 1) → ZFSet.{u} := pushEnv e env
  let hb0 : WellScopedVar (d + 3) (.b .z) = true :=
    bound_zero_pair (d + 2)
  let hb1 : WellScopedVar (d + 3) (.b (.s .z)) = true :=
    bound_one_scoped (d + 1)
  let hbE : WellScopedVar (d + 3) (liftVarPow 2 (.b .z)) = true :=
    liftVar_wellScoped (liftVar_wellScoped (bound_zero_pair d))
  let ψ : Formula :=
    .q (.q (andF (ordLeAt (.b .z) (liftVarPow 3 n))
      (andF (isPairAt (liftVarPow 2 (.b .z)) (.b (.s .z)) (.b .z))
        (mkAstEntryClauseAt (liftVarPow 3 F) (.b (.s .z)) (.b .z)))))
  have hψ : WellScoped (d + 1) ψ = true := by
    dsimp only [ψ]
    apply q_ws_arith
    apply q_ws_arith
    apply andF_wellScoped
    · exact ordLeAt_wellScoped (bound_zero_pair (d + 2))
        (liftVarPow_wellScoped hn 3)
    apply andF_wellScoped
    · exact isPairAt_wellScoped hbE hb1 hb0
    · exact mkAstEntryClauseAt_wellScoped (liftVarPow_wellScoped hF 3) hb1 hb0
  have hbody : Eval (fun x y : ZFSet.{u} => x ∈ y) ψ hψ A E1 := by
    apply (eval_impF_any (fun p q : ZFSet.{u} => p ∈ q) A E1).mp (hAll e)
    change EvalVar (.b .z) _ A E1 ∈ EvalVar (liftVar F) _ A E1
    rw [evalVar_zero_any_arith, evalVar_liftVar hF A e env]
    exact he
  dsimp only [ψ, ClassEval, Eval, andF] at hbody
  rcases hbody with ⟨uVal, ellVal, hle, hpair, hcl⟩
  let E2 : Fin (d + 2) → ZFSet.{u} := pushEnv uVal E1
  let E3 : Fin (d + 3) → ZFSet.{u} := pushEnv ellVal E2
  have hEllRaw : EvalVar (.b .z) hb0 A E3 = ellVal :=
    evalVar_zero_any_arith A ellVal E2 _
  have hn3Raw : EvalVar (liftVarPow 3 n) (liftVarPow_wellScoped hn 3) A E3 =
      vnNat.{u} n0 := by
    dsimp only [E3, E2, E1]
    rw [evalVar_liftVarPow3_any hn _ A e uVal ellVal env]
    exact hnv
  have hle' := (eval_ordLeAt_exists hb0 (liftVarPow_wellScoped hn 3)
    A E3 hn3Raw).mp hle
  rcases hle' with ⟨m, hm, hmn⟩
  rw [hEllRaw] at hm
  have hU : EvalVar (.b (.s .z)) hb1 A E3 = uVal :=
    evalVar_one_any_arith A ellVal uVal E1 _
  have hEll : EvalVar (.b .z) hb0 A E3 = vnNat.{u} m := by
    rw [evalVar_zero_any_arith]
    exact hm
  have hEv : EvalVar (liftVarPow 2 (.b .z)) hbE A E3 = e := by
    dsimp only [E3, E2]
    rw [evalVar_liftVarPow2_any (d := d + 1) (v := .b .z)
      (bound_zero_pair d) hbE A uVal ellVal E1]
    exact evalVar_zero_any_arith A e env _
  have hn3 : EvalVar (liftVarPow 3 n) (liftVarPow_wellScoped hn 3) A E3 =
      vnNat.{u} n0 := hn3Raw
  have hF3 : EvalVar (liftVarPow 3 F) (liftVarPow_wellScoped hF 3) A E3 =
      EvalVar F hF A env := by
    dsimp only [E3, E2]
    exact evalVar_liftVarPow3_any hF _ A e uVal ellVal env
  have hpair' := (eval_isPairAt_any hbE hb1 hb0 A E3).mp hpair
  rw [hEv, hU, hEll] at hpair'
  have hcl' := (eval_mkAstEntryClauseAt_iff (liftVarPow_wellScoped hF 3)
    hb1 hb0 A E3).mp hcl
  rw [hF3, hU, hEll] at hcl'
  exact ⟨uVal, m, hmn, hpair', hcl'⟩

theorem eval_mkAstEntriesAt_complete {d : ℕ} {F n : Var}
    (hF : WellScopedVar d F = true) (hn : WellScopedVar d n = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) {n0 : ℕ}
    (hnv : EvalVar n hn A env = vnNat.{u} n0)
    (h : ∀ e : ZFSet.{u}, e ∈ EvalVar F hF A env →
      MKEntryValid n0 (EvalVar F hF A env) e) :
    ClassEval (mkAstEntriesAt F n) (mkAstEntriesAt_wellScoped hF hn) A env := by
  unfold mkAstEntriesAt
  apply (eval_allF_any (fun p q : ZFSet.{u} => p ∈ q) (a := A) (env := env)).mpr
  intro e
  apply (eval_impF_any (fun p q : ZFSet.{u} => p ∈ q)
    (a := A) (env := pushEnv e env)).mpr
  intro he
  change EvalVar (.b .z) _ A (pushEnv e env) ∈ EvalVar (liftVar F) _ A (pushEnv e env) at he
  rw [evalVar_zero_any_arith, evalVar_liftVar hF A e env] at he
  rcases h e he with ⟨uVal, m, hmle, hpairEq, hcl⟩
  let E1 : Fin (d + 1) → ZFSet.{u} := pushEnv e env
  let E2 : Fin (d + 2) → ZFSet.{u} := pushEnv uVal E1
  let E3 : Fin (d + 3) → ZFSet.{u} := pushEnv (vnNat.{u} m) E2
  have hb0 : WellScopedVar (d + 3) (.b .z) = true :=
    bound_zero_pair (d + 2)
  have hb1 : WellScopedVar (d + 3) (.b (.s .z)) = true :=
    bound_one_scoped (d + 1)
  have hbE : WellScopedVar (d + 3) (liftVarPow 2 (.b .z)) = true :=
    liftVar_wellScoped (liftVar_wellScoped (bound_zero_pair d))
  let ψ : Formula :=
    .q (.q (andF (ordLeAt (.b .z) (liftVarPow 3 n))
      (andF (isPairAt (liftVarPow 2 (.b .z)) (.b (.s .z)) (.b .z))
        (mkAstEntryClauseAt (liftVarPow 3 F) (.b (.s .z)) (.b .z)))))
  have hψ : WellScoped (d + 1) ψ = true := by
    dsimp only [ψ]
    apply q_ws_arith
    apply q_ws_arith
    apply andF_wellScoped
    · exact ordLeAt_wellScoped (bound_zero_pair (d + 2))
        (liftVarPow_wellScoped hn 3)
    apply andF_wellScoped
    · exact isPairAt_wellScoped hbE hb1 hb0
    · exact mkAstEntryClauseAt_wellScoped (liftVarPow_wellScoped hF 3) hb1 hb0
  have hU : EvalVar (.b (.s .z)) hb1 A E3 = uVal :=
    evalVar_one_any_arith A (vnNat.{u} m) uVal E1 _
  have hEll : EvalVar (.b .z) hb0 A E3 = vnNat.{u} m :=
    evalVar_zero_any_arith A (vnNat.{u} m) E2 _
  have hEv : EvalVar (liftVarPow 2 (.b .z)) hbE A E3 = e := by
    rw [evalVar_liftVarPow2_any (d := d + 1) (v := .b .z)
      (bound_zero_pair d) hbE A uVal (vnNat.{u} m) E1]
    exact evalVar_zero_any_arith A e env _
  have hn3 : EvalVar (liftVarPow 3 n) (liftVarPow_wellScoped hn 3) A E3 =
      vnNat.{u} n0 := by
    rw [evalVar_liftVarPow3_any hn _ A e uVal (vnNat.{u} m) env]
    exact hnv
  have hF3 : EvalVar (liftVarPow 3 F) (liftVarPow_wellScoped hF 3) A E3 =
      EvalVar F hF A env :=
    evalVar_liftVarPow3_any hF _ A e uVal (vnNat.{u} m) env
  change Eval (fun x y : ZFSet.{u} => x ∈ y) ψ hψ A E1
  dsimp only [ψ, ClassEval, Eval, andF]
  refine ⟨uVal, vnNat.{u} m, ?_, ?_, ?_⟩
  · apply (eval_ordLeAt_nat_iff hb0 (liftVarPow_wellScoped hn 3) A E3
      hEll hn3).mpr hmle
  · apply (eval_isPairAt_any hbE hb1 hb0 A E3).mpr
    rw [hEv, hU, hEll]
    exact hpairEq
  · apply (eval_mkAstEntryClauseAt_iff (liftVarPow_wellScoped hF 3) hb1 hb0 A E3).mpr
    rw [hF3, hU, hEll]
    exact hcl

theorem eval_mkAstEntriesAt_iff {d : ℕ} {F n : Var}
    (hF : WellScopedVar d F = true) (hn : WellScopedVar d n = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) {n0 : ℕ}
    (hnv : EvalVar n hn A env = vnNat.{u} n0) :
    ClassEval (mkAstEntriesAt F n) (mkAstEntriesAt_wellScoped hF hn) A env ↔
      ∀ e : ZFSet.{u}, e ∈ EvalVar F hF A env →
        MKEntryValid n0 (EvalVar F hF A env) e :=
  ⟨eval_mkAstEntriesAt_forward hF hn A env hnv,
    eval_mkAstEntriesAt_complete hF hn A env hnv⟩

theorem eval_mkAstLenLeAt_nat_iff {d : ℕ} {aVar nVar : Var}
    (ha : WellScopedVar d aVar = true) (hn : WellScopedVar d nVar = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) {n0 : ℕ}
    (hnv : EvalVar nVar hn A env = vnNat.{u} n0) :
    ClassEval (mkAstLenLeAt aVar nVar) (mkAstLenLeAt_wellScoped ha hn) A env ↔
      MKAstLenLeTable (EvalVar aVar ha A env) n0 := by
  unfold mkAstLenLeAt
  let hFin0 : WellScoped d (isFiniteOrdAt nVar) = true :=
    isFiniteOrdAt_wellScoped hn
  let hEnt0 : WellScoped (d + 1)
      (mkAstEntriesAt (.b .z) (liftVar nVar)) = true :=
    mkAstEntriesAt_wellScoped (bound_zero_pair d) (liftVar_wellScoped hn)
  let hRoot0 : WellScoped (d + 1)
      (mkAstRootAt (liftVar aVar) (.b .z) (liftVar nVar)) = true :=
    mkAstRootAt_wellScoped (liftVar_wellScoped ha) (bound_zero_pair d)
      (liftVar_wellScoped hn)
  let hInner0 : WellScoped (d + 1)
      (andF (mkAstEntriesAt (.b .z) (liftVar nVar))
        (mkAstRootAt (liftVar aVar) (.b .z) (liftVar nVar))) = true :=
    andF_wellScoped hEnt0 hRoot0
  let hQ0 : WellScoped d
      (.q (andF (mkAstEntriesAt (.b .z) (liftVar nVar))
        (mkAstRootAt (liftVar aVar) (.b .z) (liftVar nVar)))) = true :=
    q_ws_arith hInner0
  change Eval (fun p q : ZFSet.{u} => p ∈ q)
    (andF (isFiniteOrdAt nVar)
      (.q (andF (mkAstEntriesAt (.b .z) (liftVar nVar))
        (mkAstRootAt (liftVar aVar) (.b .z) (liftVar nVar)))))
    (andF_wellScoped hFin0 hQ0) A env ↔
      MKAstLenLeTable (EvalVar aVar ha A env) n0
  rw [eval_andF_any (fun p q : ZFSet.{u} => p ∈ q)]
  constructor
  · rintro ⟨_, hQ⟩
    rcases (eval_q_any (fun p q : ZFSet.{u} => p ∈ q)
      (φ := andF (mkAstEntriesAt (.b .z) (liftVar nVar))
        (mkAstRootAt (liftVar aVar) (.b .z) (liftVar nVar))) A env).mp hQ with
      ⟨FVal, hBody⟩
    rcases (eval_andF_any (fun p q : ZFSet.{u} => p ∈ q)
      A (pushEnv FVal env)).mp hBody with ⟨hEnt, hRootEval⟩
    have hnv1 : EvalVar (liftVar nVar) (liftVar_wellScoped hn) A
        (pushEnv FVal env) = vnNat.{u} n0 := by
      rw [evalVar_liftVar hn A FVal env, hnv]
    have hFVal : EvalVar (.b .z) (bound_zero_pair d) A
        (pushEnv FVal env) = FVal :=
      evalVar_zero_any_arith A FVal env _
    have hent := (eval_mkAstEntriesAt_iff (bound_zero_pair d)
      (liftVar_wellScoped hn) A (pushEnv FVal env) hnv1).mp hEnt
    rw [hFVal] at hent
    have hroot := (eval_mkAstRootAt_iff (liftVar_wellScoped ha)
      (bound_zero_pair d) (liftVar_wellScoped hn) A
      (pushEnv FVal env) hnv1).mp hRootEval
    rw [hFVal, evalVar_liftVar ha A FVal env] at hroot
    exact ⟨FVal, hent, hroot⟩
  · rintro ⟨FVal, hent, hroot⟩
    constructor
    · exact (eval_isFiniteOrdAt_any hn A env).mpr ⟨n0, hnv⟩
    · apply (eval_q_any (fun p q : ZFSet.{u} => p ∈ q)
        (φ := andF (mkAstEntriesAt (.b .z) (liftVar nVar))
          (mkAstRootAt (liftVar aVar) (.b .z) (liftVar nVar))) A env).mpr
      refine ⟨FVal, ?_⟩
      apply (eval_andF_any (fun p q : ZFSet.{u} => p ∈ q)
        A (pushEnv FVal env)).mpr
      constructor
      · apply (eval_mkAstEntriesAt_iff (bound_zero_pair d)
          (liftVar_wellScoped hn) A (pushEnv FVal env) ?_).mpr
        · rw [evalVar_zero_any_arith]
          exact hent
        · rw [evalVar_liftVar hn A FVal env, hnv]
      · apply (eval_mkAstRootAt_iff (liftVar_wellScoped ha)
          (bound_zero_pair d) (liftVar_wellScoped hn) A
          (pushEnv FVal env) ?_).mpr
        · rw [evalVar_zero_any_arith, evalVar_liftVar ha A FVal env]
          exact hroot
        · rw [evalVar_liftVar hn A FVal env, hnv]

end SeventhDay
