/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.ClassPairing

/-!
# Uniform relation builders

Composition, pairing closure, and the elementary zero/successor builders for
direct `ZFSet` representability.
-/

@[expose] public section

namespace SeventhDay

universe u

/-- Constant-zero unary relation. -/
def zeroRel : RelBuilder := fun _ o => zeroAt o

theorem zeroRel_relWellScoped : RelWellScoped zeroRel := by
  intro d i o _ ho
  exact zeroAt_wellScoped ho

theorem zeroRel_represents :
    RelRepresents.{u} zeroRel zeroRel_relWellScoped (fun _ => 0) := by
  intro d i o hi ho A env n _hn
  unfold zeroRel
  change ClassEval (zeroAt o) (zeroAt_wellScoped ho) A env ↔
    EvalVar o ho A env = vnNat.{u} 0
  rw [eval_zeroAt_iff ho]
  simp only [vnNat_zero]

/-- Successor relation with input first and output second. -/
def succRel : RelBuilder := fun i o => succAt o i

theorem succRel_relWellScoped : RelWellScoped succRel := by
  intro d i o hi ho
  unfold succRel
  exact succAt_wellScoped ho hi

theorem succRel_represents :
    RelRepresents.{u} succRel succRel_relWellScoped (fun n => n + 1) := by
  intro d i o hi ho A env n hin
  unfold succRel
  rw [eval_succAt_iff ho hi]
  rw [hin]
  change EvalVar o ho A env = vnNat.{u} n ∪ {vnNat.{u} n} ↔
    EvalVar o ho A env = vnNat.{u} (n + 1)
  rw [← vnNat_succ]

/-- Relational composition: first `R₁`, then `R₂`. -/
def compRel (R₁ R₂ : RelBuilder) (i o : Var) : Formula :=
  .q
    (.c
      (R₁ (liftVar i) (.b .z))
      (R₂ (.b .z) (liftVar o)))

theorem compRel_relWellScoped
    {R₁ R₂ : RelBuilder}
    (h₁ : RelWellScoped R₁) (h₂ : RelWellScoped R₂) :
    RelWellScoped (compRel R₁ R₂) := by
  intro d i o hi ho
  have hb : WellScopedVar (d + 1) (.b .z) = true := bound_zero_pair d
  unfold compRel
  change WellScoped (d + 1)
    (.c (R₁ (liftVar i) (.b .z)) (R₂ (.b .z) (liftVar o))) = true
  exact andF_wellScoped (h₁ (liftVar_wellScoped hi) hb)
    (h₂ hb (liftVar_wellScoped ho))

theorem compRel_represents
    {R₁ R₂ : RelBuilder}
    {h₁ : RelWellScoped R₁} {h₂ : RelWellScoped R₂}
    {f g : ℕ → ℕ}
    (hr₁ : RelRepresents.{u} R₁ h₁ f)
    (hr₂ : RelRepresents.{u} R₂ h₂ g) :
    RelRepresents.{u} (compRel R₁ R₂) (compRel_relWellScoped h₁ h₂) (fun n => g (f n)) := by
  intro d i o hi ho A env n hin
  have hb : WellScopedVar (d + 1) (.b .z) = true := bound_zero_pair d
  have hR1 (z : ZFSet.{u}) :
      Eval (fun x y : ZFSet.{u} => x ∈ y) (R₁ (liftVar i) (.b .z))
        (h₁ (liftVar_wellScoped hi) hb) A (pushEnv z env) ↔
        z = vnNat.{u} (f n) := by
    have hbz : EvalVar (.b .z) hb A (pushEnv z env) = z :=
      evalVar_zero_any_arith A z env hb
    have h := hr₁ (d := d + 1) (i := liftVar i) (o := .b .z)
      (liftVar_wellScoped hi) hb A (pushEnv z env) n (by
        rw [evalVar_liftVar hi]
        exact hin)
    rw [hbz] at h
    exact h
  have hR2 (z : ZFSet.{u}) (hz : z = vnNat.{u} (f n)) :
      Eval (fun x y : ZFSet.{u} => x ∈ y) (R₂ (.b .z) (liftVar o))
        (h₂ hb (liftVar_wellScoped ho)) A (pushEnv z env) ↔
        EvalVar o ho A env = vnNat.{u} (g (f n)) := by
    have hbz : EvalVar (.b .z) hb A (pushEnv z env) = z :=
      evalVar_zero_any_arith A z env hb
    have h := hr₂ (d := d + 1) (i := .b .z) (o := liftVar o)
      hb (liftVar_wellScoped ho) A (pushEnv z env) (f n) (by simpa only [hbz] using hz)
    simpa only [evalVar_liftVar ho] using h
  unfold ClassEval compRel
  dsimp only [Eval]
  constructor
  · rintro ⟨z, hz1, hz2⟩
    have hz : z = vnNat.{u} (f n) := (hR1 z).mp hz1
    exact (hR2 z hz).mp hz2
  · intro hout
    let z0 : ZFSet.{u} := vnNat.{u} (f n)
    exact ⟨z0, (hR1 z0).mpr rfl, (hR2 z0 rfl).mpr hout⟩

theorem pairRel_represents
    {R₁ R₂ : RelBuilder}
    {h₁ : RelWellScoped R₁} {h₂ : RelWellScoped R₂}
    {f g : ℕ → ℕ}
    (hr₁ : RelRepresents.{u} R₁ h₁ f)
    (hr₂ : RelRepresents.{u} R₂ h₂ g) :
    RelRepresents.{u} (pairRel R₁ R₂) (pairRel_relWellScoped h₁ h₂)
      (fun n => Nat.pair (f n) (g n)) := by
  intro d inp out hi ho A env n hin
  have hin2 : WellScopedVar (d + 2) (liftVar (liftVar inp)) = true :=
    liftVar_wellScoped (liftVar_wellScoped hi)
  have ho2 : WellScopedVar (d + 2) (liftVar (liftVar out)) = true :=
    liftVar_wellScoped (liftVar_wellScoped ho)
  have hxws : WellScopedVar (d + 2) (.b (.s .z)) = true := by
    simp [WellScopedVar, Index.toNat]
  have hyws : WellScopedVar (d + 2) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hR1 (x0 y0 : ZFSet.{u}) :
      Eval (fun x y : ZFSet.{u} => x ∈ y) (R₁ (liftVar (liftVar inp)) (.b (.s .z)))
        (h₁ hin2 hxws) A (pushEnv y0 (pushEnv x0 env)) ↔
        x0 = vnNat.{u} (f n) := by
    have h := hr₁ (d := d + 2) (i := liftVar (liftVar inp)) (o := .b (.s .z))
      hin2 hxws A (pushEnv y0 (pushEnv x0 env)) n ?_
    · have hx : EvalVar (.b (.s .z)) hxws A
          (pushEnv y0 (pushEnv x0 env)) = x0 :=
        evalVar_one_any_arith A y0 x0 env hxws
      rw [hx] at h
      exact h
    · rw [evalVar_liftVar (liftVar_wellScoped hi), evalVar_liftVar hi]
      exact hin
  have hR2 (x0 y0 : ZFSet.{u}) :
      Eval (fun x y : ZFSet.{u} => x ∈ y) (R₂ (liftVar (liftVar inp)) (.b .z))
        (h₂ hin2 hyws) A (pushEnv y0 (pushEnv x0 env)) ↔
        y0 = vnNat.{u} (g n) := by
    have h := hr₂ (d := d + 2) (i := liftVar (liftVar inp)) (o := .b .z)
      hin2 hyws A (pushEnv y0 (pushEnv x0 env)) n ?_
    · have hy : EvalVar (.b .z) hyws A
          (pushEnv y0 (pushEnv x0 env)) = y0 :=
        evalVar_zero_any_arith A y0 (pushEnv x0 env) hyws
      rw [hy] at h
      exact h
    · rw [evalVar_liftVar (liftVar_wellScoped hi), evalVar_liftVar hi]
      exact hin
  unfold ClassEval pairRel
  dsimp only [Eval]
  constructor
  · rintro ⟨x0, y0, h1, h2, hp⟩
    have hx0 := (hR1 x0 y0).mp h1
    have hy0 := (hR2 x0 y0).mp h2
    have hx0' : EvalVar (.b (.s .z)) hxws A (pushEnv y0 (pushEnv x0 env)) =
        vnNat.{u} (f n) := by
      rw [evalVar_one_any_arith A y0 x0 env hxws]
      exact hx0
    have hy0' : EvalVar (.b .z) hyws A (pushEnv y0 (pushEnv x0 env)) =
        vnNat.{u} (g n) := by
      rw [evalVar_zero_any_arith A y0 (pushEnv x0 env) hyws]
      exact hy0
    have hp' := (eval_natPairAt_any hxws hyws ho2 A (pushEnv y0 (pushEnv x0 env))
      (f n) (g n) hx0' hy0').mp hp
    rw [evalVar_liftVar (liftVar_wellScoped ho), evalVar_liftVar ho] at hp'
    exact hp'
  · intro hout
    let x0 : ZFSet.{u} := vnNat.{u} (f n)
    let y0 : ZFSet.{u} := vnNat.{u} (g n)
    have hx0' : EvalVar (.b (.s .z)) hxws A (pushEnv y0 (pushEnv x0 env)) =
        vnNat.{u} (f n) := by
      rw [evalVar_one_any_arith A y0 x0 env hxws]
    have hy0' : EvalVar (.b .z) hyws A (pushEnv y0 (pushEnv x0 env)) =
        vnNat.{u} (g n) := by
      rw [evalVar_zero_any_arith A y0 (pushEnv x0 env) hyws]
    have hout2 : EvalVar (liftVar (liftVar out)) ho2 A (pushEnv y0 (pushEnv x0 env)) =
        vnNat.{u} (Nat.pair (f n) (g n)) := by
      rw [evalVar_liftVar (liftVar_wellScoped ho), evalVar_liftVar ho]
      exact hout
    refine ⟨x0, y0, (hR1 x0 y0).mpr rfl, (hR2 x0 y0).mpr rfl, ?_⟩
    exact (eval_natPairAt_any hxws hyws ho2 A (pushEnv y0 (pushEnv x0 env))
      (f n) (g n) hx0' hy0').mpr hout2

/-- The depth-one adapter used by binding. -/
def toDepth1 (R : RelBuilder) : Formula := R (.b .z) .x

theorem toDepth1_valid {R : RelBuilder} (hws : RelWellScoped R) :
    WellScoped 1 (toDepth1 R) = true := by
  simpa only [toDepth1] using hws (d := 1) (i := .b .z) (o := .x) (by decide) (by decide)

theorem eval_toDepth1_iff
    {R : RelBuilder} {hws : RelWellScoped R} {f : ℕ → ℕ}
    (hrep : RelRepresents.{u} R hws f) (n : ℕ) (A : ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (toDepth1 R) (toDepth1_valid hws)
        A (pushEnv (vnNat.{u} n) Fin.elim0) ↔
      A = vnNat.{u} (f n) := by
  have hz : EvalVar (.b .z) (d := 1) (by decide) A
      (pushEnv (vnNat.{u} n) Fin.elim0) = vnNat.{u} n := by
    exact evalVar_zero_any_arith A (vnNat n) Fin.elim0 (by decide)
  have h := hrep (d := 1) (i := .b .z) (o := .x) (by decide) (by decide)
    A (pushEnv (vnNat.{u} n) Fin.elim0) n hz
  simpa only [toDepth1, hz, EvalVar] using h

end SeventhDay
