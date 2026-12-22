/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.ClassArithmetic
public import Mathlib.Data.Nat.Pairing

/-!
# Representability interfaces and object-language pairing

The material here is the direct-`ZFSet` version of the pairing layer used by
the primitive-recursion and computable-function representation developments.
-/

@[expose] public section

namespace SeventhDay

universe u

/-- A uniform builder for unary natural relations. -/
abbrev RelBuilder := Var → Var → Formula

/-- Uniform well-scopedness of a unary relation builder. -/
def RelWellScoped (R : RelBuilder) : Prop :=
  ∀ {d : ℕ} {i o : Var}, WellScopedVar d i = true →
    WellScopedVar d o = true → WellScoped d (R i o) = true

/-- Direct semantic representation of a unary natural function. -/
def RelRepresents (R : RelBuilder) (hws : RelWellScoped R) (f : ℕ → ℕ) : Prop :=
  ∀ {d : ℕ} {i o : Var}
    (hi : WellScopedVar d i = true) (ho : WellScopedVar d o = true)
    (a : ZFSet.{u}) (env : Fin d → ZFSet.{u}) (n : ℕ),
    EvalVar i hi a env = vnNat.{u} n →
      (ClassEval (R i o) (hws hi ho) a env ↔
        EvalVar o ho a env = vnNat.{u} (f n))

/-- A uniform builder for binary natural relations. -/
abbrev RelBuilder2 := Var → Var → Var → Formula

/-- Uniform well-scopedness of a binary relation builder. -/
def RelWellScoped2 (R : RelBuilder2) : Prop :=
  ∀ {d : ℕ} {i₁ i₂ o : Var},
    WellScopedVar d i₁ = true → WellScopedVar d i₂ = true →
    WellScopedVar d o = true → WellScoped d (R i₁ i₂ o) = true

/-- Direct semantic representation of a binary natural function. -/
def RelRepresents2 (R : RelBuilder2) (hws : RelWellScoped2 R)
    (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ {d : ℕ} {i₁ i₂ o : Var}
    (hi₁ : WellScopedVar d i₁ = true) (hi₂ : WellScopedVar d i₂ = true)
    (ho : WellScopedVar d o = true)
    (a : ZFSet.{u}) (env : Fin d → ZFSet.{u}) (m n : ℕ),
    EvalVar i₁ hi₁ a env = vnNat.{u} m →
    EvalVar i₂ hi₂ a env = vnNat.{u} n →
      (ClassEval (R i₁ i₂ o) (hws hi₁ hi₂ ho) a env ↔
        EvalVar o ho a env = vnNat.{u} (f m n))

/-- Object-language addition, with an explicit relation-builder name. -/
abbrev addAt (a b out : Var) : Formula := addRel a b out

theorem addAt_relWellScoped2 : RelWellScoped2 addAt := by
  intro d a b out ha hb ho
  exact addRel_wellScoped ha hb ho

theorem eval_addAt_iff {d : ℕ} {a b o : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d o = true)
    (q : ZFSet.{u}) (env : Fin d → ZFSet.{u}) {m n : ℕ}
    (hm : EvalVar a ha q env = vnNat m)
    (hn : EvalVar b hb q env = vnNat n) :
    ClassEval (addAt a b o) (addAt_relWellScoped2 ha hb ho) q env ↔
      EvalVar o ho q env = vnNat (m + n) :=
  eval_addRel_iff ha hb ho q env hm hn

theorem mulAt_relWellScoped2 : RelWellScoped2 mulAt := by
  intro d a b out ha hb ho
  exact mulAt_wellScoped ha hb ho

theorem eval_mulAt_iff {d : ℕ} {a b o : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d o = true)
    (q : ZFSet.{u}) (env : Fin d → ZFSet.{u}) {m n : ℕ}
    (hm : EvalVar a ha q env = vnNat m)
    (hn : EvalVar b hb q env = vnNat n) :
    ClassEval (mulAt a b o) (mulAt_relWellScoped2 ha hb ho) q env ↔
      EvalVar o ho q env = vnNat (m * n) := by
  unfold ClassEval
  rw [eval_mulAt_aux ha hb ho (mulAt_wellScoped ha hb ho) q env hm hn]
  constructor
  · rintro ⟨F, D, hG⟩
    exact (exists_mulGraph_iff m n _).mp ⟨F, hG⟩
  · intro hout
    rcases (exists_mulGraph_iff m n _).mpr hout with ⟨F, hF⟩
    exact ⟨F, ∅, hF⟩

/-- Object-language `Nat.pair`, using the two triangular branches. -/
def natPairAt (a b out : Var) : Formula :=
  let branch1 : Formula :=
    .c (.m a b)
      (.q (.c (mulAt (liftVar b) (liftVar b) (.b .z))
        (addAt (.b .z) (liftVar a) (liftVar out))))
  let branch2 : Formula :=
    .c (.n (.m a b))
      (.q (.q
        (.c (mulAt (liftVar (liftVar a)) (liftVar (liftVar a)) (.b (.s .z)))
          (.c (addAt (.b (.s .z)) (liftVar (liftVar a)) (.b .z))
            (addAt (.b .z) (liftVar (liftVar b)) (liftVar (liftVar out)))))))
  orF branch1 branch2

/-- Bounded left projection. -/
def leftAt (inp out : Var) : Formula :=
  .q
    (.c
      (succAt (.b .z) (liftVar inp))
      (.c
        (.m (liftVar out) (.b .z))
        (.q
          (.c
            (.m (.b .z) (.b (.s .z)))
            (natPairAt
              (liftVar (liftVar out))
              (.b .z)
              (liftVar (liftVar inp)))))))

/-- Bounded right projection. -/
def rightAt (inp out : Var) : Formula :=
  .q
    (.c
      (succAt (.b .z) (liftVar inp))
      (.c
        (.m (liftVar out) (.b .z))
        (.q
          (.c
            (.m (.b .z) (.b (.s .z)))
            (natPairAt
              (.b .z)
              (liftVar (liftVar out))
              (liftVar (liftVar inp)))))))

/-- Pairing closure of two unary builders. -/
def pairRel (R₁ R₂ : RelBuilder) (inp out : Var) : Formula :=
  .q (.q
    (.c
      (R₁ (liftVar (liftVar inp)) (.b (.s .z)))
      (.c
        (R₂ (liftVar (liftVar inp)) (.b .z))
        (natPairAt
          (.b (.s .z))
          (.b .z)
          (liftVar (liftVar out))))))

private theorem m_ws_pair {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true) :
    WellScoped d (.m u v) = true := by
  simp [WellScoped, hu, hv]

private theorem n_ws_pair {d : ℕ} {φ : Formula}
    (hφ : WellScoped d φ = true) : WellScoped d (.n φ) = true := by
  simpa only [WellScoped] using hφ

private theorem c_ws_pair {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true) :
    WellScoped d (.c φ ψ) = true := by
  simp [WellScoped, hφ, hψ]

private theorem q_ws_pair {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 1) φ = true) : WellScoped d (.q φ) = true := hφ

private theorem natPair_branch1_wellScoped {d : ℕ} {a b out : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d out = true) :
    WellScoped d
      (.c (.m a b)
        (.q (.c (mulAt (liftVar b) (liftVar b) (.b .z))
          (addAt (.b .z) (liftVar a) (liftVar out))))) = true := by
  have hb1 : WellScopedVar (d + 1) (liftVar b) = true := liftVar_wellScoped hb
  have ha1 : WellScopedVar (d + 1) (liftVar a) = true := liftVar_wellScoped ha
  have ho1 : WellScopedVar (d + 1) (liftVar out) = true := liftVar_wellScoped ho
  have hD : WellScopedVar (d + 1) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  apply c_ws_pair (m_ws_pair ha hb)
  apply q_ws_pair
  apply c_ws_pair
  · exact mulAt_relWellScoped2 hb1 hb1 hD
  · exact addAt_relWellScoped2 hD ha1 ho1

private theorem natPair_branch2_wellScoped {d : ℕ} {a b out : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d out = true) :
    WellScoped d
      (.c (.n (.m a b))
        (.q (.q
          (.c (mulAt (liftVar (liftVar a)) (liftVar (liftVar a)) (.b (.s .z)))
            (.c (addAt (.b (.s .z)) (liftVar (liftVar a)) (.b .z))
              (addAt (.b .z) (liftVar (liftVar b)) (liftVar (liftVar out)))))))) = true := by
  have ha2 : WellScopedVar (d + 2) (liftVar (liftVar a)) = true :=
    liftVar_wellScoped (liftVar_wellScoped ha)
  have hb2 : WellScopedVar (d + 2) (liftVar (liftVar b)) = true :=
    liftVar_wellScoped (liftVar_wellScoped hb)
  have ho2 : WellScopedVar (d + 2) (liftVar (liftVar out)) = true :=
    liftVar_wellScoped (liftVar_wellScoped ho)
  have hD1 : WellScopedVar (d + 2) (.b (.s .z)) = true := by
    simp [WellScopedVar, Index.toNat]
  have hD0 : WellScopedVar (d + 2) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  apply c_ws_pair
  · exact n_ws_pair (m_ws_pair ha hb)
  · apply q_ws_pair
    apply q_ws_pair
    apply c_ws_pair
    · exact mulAt_relWellScoped2 ha2 ha2 hD1
    · apply c_ws_pair
      · exact addAt_relWellScoped2 hD1 ha2 hD0
      · exact addAt_relWellScoped2 hD0 hb2 ho2

theorem natPairAt_relWellScoped2 : RelWellScoped2 natPairAt := by
  intro d a b out ha hb ho
  unfold natPairAt
  exact orF_wellScoped
    (natPair_branch1_wellScoped ha hb ho)
    (natPair_branch2_wellScoped ha hb ho)

theorem leftAt_relWellScoped : RelWellScoped leftAt := by
  intro d inp out hi ho
  have hin1 : WellScopedVar (d + 1) (liftVar inp) = true := liftVar_wellScoped hi
  have ho1 : WellScopedVar (d + 1) (liftVar out) = true := liftVar_wellScoped ho
  have hD1 : WellScopedVar (d + 1) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hin2 : WellScopedVar (d + 2) (liftVar (liftVar inp)) = true :=
    liftVar_wellScoped (liftVar_wellScoped hi)
  have ho2 : WellScopedVar (d + 2) (liftVar (liftVar out)) = true :=
    liftVar_wellScoped (liftVar_wellScoped ho)
  have hb2 : WellScopedVar (d + 2) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hD2 : WellScopedVar (d + 2) (.b (.s .z)) = true := by
    simp [WellScopedVar, Index.toNat]
  unfold leftAt
  apply q_ws_pair
  apply c_ws_pair
  · exact succAt_wellScoped hD1 hin1
  · apply c_ws_pair
    · exact m_ws_pair ho1 hD1
    · apply q_ws_pair
      apply c_ws_pair
      · exact m_ws_pair hb2 hD2
      · exact natPairAt_relWellScoped2 ho2 hb2 hin2

theorem rightAt_relWellScoped : RelWellScoped rightAt := by
  intro d inp out hi ho
  have hin1 : WellScopedVar (d + 1) (liftVar inp) = true := liftVar_wellScoped hi
  have ho1 : WellScopedVar (d + 1) (liftVar out) = true := liftVar_wellScoped ho
  have hD1 : WellScopedVar (d + 1) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hin2 : WellScopedVar (d + 2) (liftVar (liftVar inp)) = true :=
    liftVar_wellScoped (liftVar_wellScoped hi)
  have ho2 : WellScopedVar (d + 2) (liftVar (liftVar out)) = true :=
    liftVar_wellScoped (liftVar_wellScoped ho)
  have hb2 : WellScopedVar (d + 2) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hD2 : WellScopedVar (d + 2) (.b (.s .z)) = true := by
    simp [WellScopedVar, Index.toNat]
  unfold rightAt
  apply q_ws_pair
  apply c_ws_pair
  · exact succAt_wellScoped hD1 hin1
  · apply c_ws_pair
    · exact m_ws_pair ho1 hD1
    · apply q_ws_pair
      apply c_ws_pair
      · exact m_ws_pair hb2 hD2
      · exact natPairAt_relWellScoped2 hb2 ho2 hin2

theorem pairRel_relWellScoped
    {R₁ R₂ : RelBuilder} (h₁ : RelWellScoped R₁) (h₂ : RelWellScoped R₂) :
    RelWellScoped (pairRel R₁ R₂) := by
  intro d inp out hi ho
  have hin2 : WellScopedVar (d + 2) (liftVar (liftVar inp)) = true :=
    liftVar_wellScoped (liftVar_wellScoped hi)
  have ho2 : WellScopedVar (d + 2) (liftVar (liftVar out)) = true :=
    liftVar_wellScoped (liftVar_wellScoped ho)
  have hx : WellScopedVar (d + 2) (.b (.s .z)) = true := by
    simp [WellScopedVar, Index.toNat]
  have hy : WellScopedVar (d + 2) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  unfold pairRel
  apply q_ws_pair
  apply q_ws_pair
  apply c_ws_pair
  · exact h₁ hin2 hx
  · apply c_ws_pair
    · exact h₂ hin2 hy
    · exact natPairAt_relWellScoped2 hx hy ho2

private theorem pairBranch1_eval_iff
    {d : ℕ} {a b out : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d out = true)
    {h : WellScoped d
      (.c (.m a b)
        (.q (.c (mulAt (liftVar b) (liftVar b) (.b .z))
          (addAt (.b .z) (liftVar a) (liftVar out))))) = true}
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) (m n : ℕ)
    (hm : EvalVar a ha A env = vnNat.{u} m)
    (hn : EvalVar b hb A env = vnNat.{u} n) :
    Eval (fun x y : ZFSet.{u} => x ∈ y)
      (.c (.m a b)
        (.q (.c (mulAt (liftVar b) (liftVar b) (.b .z))
          (addAt (.b .z) (liftVar a) (liftVar out)))))
      h A env ↔
      (m < n ∧ EvalVar out ho A env = vnNat.{u} (n * n + m)) := by
  have hb1 : WellScopedVar (d + 1) (liftVar b) = true := liftVar_wellScoped hb
  have ha1 : WellScopedVar (d + 1) (liftVar a) = true := liftVar_wellScoped ha
  have ho1 : WellScopedVar (d + 1) (liftVar out) = true := liftVar_wellScoped ho
  have hD : WellScopedVar (d + 1) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  constructor
  · intro h'
    dsimp only [Eval] at h'
    rcases h' with ⟨hlt, p, hmul, hadd⟩
    have hlt' : m < n := by
      rw [hm, hn, vnNat_mem_iff] at hlt
      exact hlt
    have hbv : EvalVar (liftVar b) hb1 A (pushEnv p env) = vnNat.{u} n := by
      rw [evalVar_liftVar hb]
      exact hn
    have hpval : EvalVar (.b .z) hD A (pushEnv p env) = vnNat.{u} (n * n) := by
      have h' := (eval_mulAt_iff hb1 hb1 hD A (pushEnv p env) hbv hbv).mp hmul
      simpa only [evalVar_zero_any_arith A p env hD] using h'
    have ham : EvalVar (liftVar a) ha1 A (pushEnv p env) = vnNat.{u} m := by
      rw [evalVar_liftVar ha]
      exact hm
    have hout' := (eval_addAt_iff hD ha1 ho1 A (pushEnv p env) hpval ham).mp hadd
    rw [evalVar_liftVar ho] at hout'
    exact ⟨hlt', hout'⟩
  · rintro ⟨hlt, hout⟩
    let p : ZFSet.{u} := vnNat.{u} (n * n)
    have hbv : EvalVar (liftVar b) hb1 A (pushEnv p env) = vnNat.{u} n := by
      rw [evalVar_liftVar hb]
      exact hn
    have hpvalp : EvalVar (.b .z) hD A (pushEnv p env) = vnNat.{u} (n * n) := by
      exact evalVar_zero_any_arith A p env hD
    have ham : EvalVar (liftVar a) ha1 A (pushEnv p env) = vnNat.{u} m := by
      rw [evalVar_liftVar ha]
      exact hm
    have hout' : EvalVar (liftVar out) ho1 A (pushEnv p env) =
        vnNat.{u} (n * n + m) := by
      rw [evalVar_liftVar ho]
      exact hout
    dsimp only [Eval]
    refine ⟨?_, p, ?_, ?_⟩
    · rw [hm, hn, vnNat_mem_iff]
      exact hlt
    · exact (eval_mulAt_iff hb1 hb1 hD A (pushEnv p env) hbv hbv).mpr hpvalp
    · exact (eval_addAt_iff hD ha1 ho1 A (pushEnv p env) hpvalp ham).mpr hout'

private theorem pairBranch2_eval_iff
    {d : ℕ} {a b out : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d out = true)
    {h : WellScoped d
      (.c (.n (.m a b))
        (.q (.q
          (.c (mulAt (liftVar (liftVar a)) (liftVar (liftVar a)) (.b (.s .z)))
            (.c (addAt (.b (.s .z)) (liftVar (liftVar a)) (.b .z))
              (addAt (.b .z) (liftVar (liftVar b)) (liftVar (liftVar out)))))))) = true}
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) (m n : ℕ)
    (hm : EvalVar a ha A env = vnNat.{u} m)
    (hn : EvalVar b hb A env = vnNat.{u} n) :
    Eval (fun x y : ZFSet.{u} => x ∈ y)
      (.c (.n (.m a b))
        (.q (.q
          (.c (mulAt (liftVar (liftVar a)) (liftVar (liftVar a)) (.b (.s .z)))
            (.c (addAt (.b (.s .z)) (liftVar (liftVar a)) (.b .z))
              (addAt (.b .z) (liftVar (liftVar b)) (liftVar (liftVar out))))))))
      h A env ↔
      (¬ m < n ∧ EvalVar out ho A env = vnNat.{u} (m * m + m + n)) := by
  have ha2 : WellScopedVar (d + 2) (liftVar (liftVar a)) = true :=
    liftVar_wellScoped (liftVar_wellScoped ha)
  have hb2 : WellScopedVar (d + 2) (liftVar (liftVar b)) = true :=
    liftVar_wellScoped (liftVar_wellScoped hb)
  have ho2 : WellScopedVar (d + 2) (liftVar (liftVar out)) = true :=
    liftVar_wellScoped (liftVar_wellScoped ho)
  have hD1 : WellScopedVar (d + 2) (.b (.s .z)) = true := by
    simp [WellScopedVar, Index.toNat]
  have hD0 : WellScopedVar (d + 2) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  constructor
  · intro h'
    dsimp only [Eval] at h'
    rcases h' with ⟨hnot, p, q, hmul, hadd1, hadd2⟩
    have hnot' : ¬ m < n := by
      intro hlt
      apply hnot
      rw [hm, hn, vnNat_mem_iff]
      exact hlt
    have ha2m : EvalVar (liftVar (liftVar a)) ha2 A (pushEnv q (pushEnv p env)) =
        vnNat.{u} m := by
      rw [evalVar_liftVar (liftVar_wellScoped ha)]
      rw [evalVar_liftVar ha]
      exact hm
    have hb2n : EvalVar (liftVar (liftVar b)) hb2 A (pushEnv q (pushEnv p env)) =
        vnNat.{u} n := by
      rw [evalVar_liftVar (liftVar_wellScoped hb)]
      rw [evalVar_liftVar hb]
      exact hn
    have ho2val : EvalVar (liftVar (liftVar out)) ho2 A (pushEnv q (pushEnv p env)) =
        EvalVar out ho A env := by
      rw [evalVar_liftVar (liftVar_wellScoped ho)]
      rw [evalVar_liftVar ho]
    have hpv : EvalVar (.b (.s .z)) hD1 A (pushEnv q (pushEnv p env)) = p := by
      have hz1 : WellScopedVar (d + 1) (.b .z) = true := by
        simp [WellScopedVar, Index.toNat]
      change EvalVar (liftVar (.b .z)) hD1 A (pushEnv q (pushEnv p env)) = p
      rw [evalVar_liftVar hz1 A q (pushEnv p env)]
      exact evalVar_zero_any_arith A p env hz1
    have hqv : EvalVar (.b .z) hD0 A (pushEnv q (pushEnv p env)) = q :=
      evalVar_zero_any_arith A q (pushEnv p env) hD0
    have hpval : p = vnNat.{u} (m * m) := by
      have h' := (eval_mulAt_iff ha2 ha2 hD1 A (pushEnv q (pushEnv p env))
        ha2m ha2m).mp hmul
      rw [hpv] at h'
      exact h'
    have hqval : q = vnNat.{u} (m * m + m) := by
      have hpq : EvalVar (.b (.s .z)) hD1 A (pushEnv q (pushEnv p env)) =
          vnNat.{u} (m * m) := by
        rw [hpv, hpval]
      have h' := (eval_addAt_iff hD1 ha2 hD0 A (pushEnv q (pushEnv p env))
        hpq ha2m).mp hadd1
      rw [hqv] at h'
      exact h'
    have hqval' : EvalVar (.b .z) hD0 A (pushEnv q (pushEnv p env)) =
        vnNat.{u} (m * m + m) := by
      rw [hqv, hqval]
    have hout' := (eval_addAt_iff hD0 hb2 ho2 A (pushEnv q (pushEnv p env))
      hqval' hb2n).mp hadd2
    rw [ho2val] at hout'
    exact ⟨hnot', hout'⟩
  · rintro ⟨hnot, hout⟩
    let p : ZFSet.{u} := vnNat.{u} (m * m)
    let q : ZFSet.{u} := vnNat.{u} (m * m + m)
    have ha2m : EvalVar (liftVar (liftVar a)) ha2 A (pushEnv q (pushEnv p env)) =
        vnNat.{u} m := by
      rw [evalVar_liftVar (liftVar_wellScoped ha)]
      rw [evalVar_liftVar ha]
      exact hm
    have hb2n : EvalVar (liftVar (liftVar b)) hb2 A (pushEnv q (pushEnv p env)) =
        vnNat.{u} n := by
      rw [evalVar_liftVar (liftVar_wellScoped hb)]
      rw [evalVar_liftVar hb]
      exact hn
    have ho2val : EvalVar (liftVar (liftVar out)) ho2 A (pushEnv q (pushEnv p env)) =
        vnNat.{u} (m * m + m + n) := by
      rw [evalVar_liftVar (liftVar_wellScoped ho)]
      rw [evalVar_liftVar ho]
      exact hout
    have hpv : EvalVar (.b (.s .z)) hD1 A (pushEnv q (pushEnv p env)) = p := by
      have hz1 : WellScopedVar (d + 1) (.b .z) = true := by
        simp [WellScopedVar, Index.toNat]
      change EvalVar (liftVar (.b .z)) hD1 A (pushEnv q (pushEnv p env)) = p
      rw [evalVar_liftVar hz1 A q (pushEnv p env)]
      exact evalVar_zero_any_arith A p env hz1
    have hqv : EvalVar (.b .z) hD0 A (pushEnv q (pushEnv p env)) = q :=
      evalVar_zero_any_arith A q (pushEnv p env) hD0
    have hpval : EvalVar (.b (.s .z)) hD1 A (pushEnv q (pushEnv p env)) =
        vnNat.{u} (m * m) := by
      rw [hpv]
    have hqval : EvalVar (.b .z) hD0 A (pushEnv q (pushEnv p env)) =
        vnNat.{u} (m * m + m) := by
      rw [hqv]
    dsimp only [Eval]
    refine ⟨?_, p, q, ?_, ?_, ?_⟩
    · rw [hm, hn, vnNat_mem_iff]
      exact hnot
    · exact (eval_mulAt_iff ha2 ha2 hD1 A (pushEnv q (pushEnv p env))
        ha2m ha2m).mpr hpval
    · exact (eval_addAt_iff hD1 ha2 hD0 A (pushEnv q (pushEnv p env))
        hpval ha2m).mpr hqval
    · exact (eval_addAt_iff hD0 hb2 ho2 A (pushEnv q (pushEnv p env))
        hqval hb2n).mpr ho2val

/-- `natPairAt` represents Mathlib's pairing function uniformly. -/
theorem natPairAt_represents2 :
    RelRepresents2.{u} natPairAt natPairAt_relWellScoped2 Nat.pair := by
  intro d a b o ha hb ho A env m n hm hn
  let branch1 : Formula :=
    .c (.m a b)
      (.q (.c (mulAt (liftVar b) (liftVar b) (.b .z))
        (addAt (.b .z) (liftVar a) (liftVar o))))
  let branch2 : Formula :=
    .c (.n (.m a b))
      (.q (.q
        (.c (mulAt (liftVar (liftVar a)) (liftVar (liftVar a)) (.b (.s .z)))
          (.c (addAt (.b (.s .z)) (liftVar (liftVar a)) (.b .z))
            (addAt (.b .z) (liftVar (liftVar b)) (liftVar (liftVar o)))))))
  let hb1 : WellScoped d branch1 = true := natPair_branch1_wellScoped ha hb ho
  let hb2 : WellScoped d branch2 = true := natPair_branch2_wellScoped ha hb ho
  unfold ClassEval natPairAt
  rw [eval_orF_iff (fun x y : ZFSet.{u} => x ∈ y) hb1 hb2]
  rw [pairBranch1_eval_iff ha hb ho A env m n hm hn]
  rw [pairBranch2_eval_iff ha hb ho A env m n hm hn]
  by_cases h : m < n
  · simp [Nat.pair, h]
  · simp [Nat.pair, h]

theorem eval_succAt_any {d : ℕ} {w v : Var}
    (hw : WellScopedVar d w = true) (hv : WellScopedVar d v = true)
    {h : WellScoped d (succAt w v) = true}
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (succAt w v) h A env ↔
      EvalVar w hw A env = EvalVar v hv A env ∪ {EvalVar v hv A env} := by
  have hp : h = succAt_wellScoped hw hv := Subsingleton.elim _ _
  rw [hp]
  exact eval_succAt_iff hw hv A env

theorem eval_natPairAt_any
    {d : ℕ} {a b o : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d o = true)
    {h : WellScoped d (natPairAt a b o) = true}
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) (m n : ℕ)
    (hm : EvalVar a ha A env = vnNat.{u} m)
    (hn : EvalVar b hb A env = vnNat.{u} n) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (natPairAt a b o) h A env ↔
      EvalVar o ho A env = vnNat.{u} (Nat.pair m n) := by
  have hp : h = natPairAt_relWellScoped2 ha hb ho := Subsingleton.elim _ _
  rw [hp]
  exact natPairAt_represents2 ha hb ho A env m n hm hn

theorem bound_zero_pair (d : ℕ) :
    WellScopedVar (d + 1) (.b .z) = true := by
  simp [WellScopedVar, Index.toNat]

theorem eval_of_proof_pair {d : ℕ} {φ : Formula}
    {h₁ h₂ : WellScoped d φ = true} {A : ZFSet.{u}} {env : Fin d → ZFSet.{u}}
    (h : Eval (fun x y : ZFSet.{u} => x ∈ y) φ h₁ A env) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) φ h₂ A env :=
  (eval_proof_irrel _ φ h₁ h₂ A env).mp h

/-- `leftAt` represents the first projection of `Nat.pair`. -/
theorem leftAt_represents :
    RelRepresents.{u} leftAt leftAt_relWellScoped (fun n => (Nat.unpair n).1) := by
  intro d inp out hi ho A env n hin
  constructor
  · intro h
    simp only [leftAt, Eval] at h
    rcases h with ⟨D, hsucc, hmout, b, hbmem, hpair⟩
    have hD1 : WellScopedVar (d + 1) (.b .z) = true := by
      simp [WellScopedVar, Index.toNat]
    have hin1 : EvalVar (liftVar inp) (liftVar_wellScoped hi) A (pushEnv D env) =
        vnNat.{u} n := by
      rw [evalVar_liftVar hi]
      exact hin
    have hDval : D = vnNat.{u} (n + 1) := by
      have h' := (eval_succAt_any hD1 (liftVar_wellScoped hi) A (pushEnv D env)).mp hsucc
      rw [hin1, evalVar_zero_any_arith A D env hD1, ← vnNat_succ] at h'
      exact h'
    have houtmem : EvalVar out ho A env ∈ vnNat.{u} (n + 1) := by
      rw [← hDval]
      simpa only [evalVar_liftVar ho, evalVar_zero_any_arith A D env hD1] using hmout
    rcases mem_vnNat_iff.mp houtmem with ⟨k, hklt, hkval⟩
    have hbval2 : EvalVar (.b .z)
        (bound_zero_pair (d + 1)) A (pushEnv b (pushEnv D env)) = b :=
      evalVar_zero_any_arith A b (pushEnv D env) (bound_zero_pair (d + 1))
    have hDval2 : EvalVar (.b (.s .z))
        (by simp [WellScopedVar, Index.toNat] : WellScopedVar (d + 2) (.b (.s .z)) = true)
        A (pushEnv b (pushEnv D env)) = D :=
      evalVar_one_any_arith A b D env (by simp [WellScopedVar, Index.toNat])
    have hbmem' : b ∈ vnNat.{u} (n + 1) := by
      rw [← hDval]
      simpa only [hbval2, hDval2] using hbmem
    rcases mem_vnNat_iff.mp hbmem' with ⟨j, hjlt, hjval⟩
    have ho2 : WellScopedVar (d + 2) (liftVar (liftVar out)) = true :=
      liftVar_wellScoped (liftVar_wellScoped ho)
    have hin2 : WellScopedVar (d + 2) (liftVar (liftVar inp)) = true :=
      liftVar_wellScoped (liftVar_wellScoped hi)
    have hb2 : WellScopedVar (d + 2) (.b .z) = true := by
      simp [WellScopedVar, Index.toNat]
    have hout2 : EvalVar (liftVar (liftVar out)) ho2 A (pushEnv b (pushEnv D env)) =
        vnNat.{u} k := by
      rw [evalVar_liftVar (liftVar_wellScoped ho)]
      rw [evalVar_liftVar ho]
      exact hkval
    have hbval : EvalVar (.b .z) hb2 A (pushEnv b (pushEnv D env)) = vnNat.{u} j := by
      exact (evalVar_zero_any_arith A b (pushEnv D env) hb2).trans hjval
    have hin2val : EvalVar (liftVar (liftVar inp)) hin2 A
        (pushEnv b (pushEnv D env)) = vnNat.{u} n := by
      rw [evalVar_liftVar (liftVar_wellScoped hi)]
      rw [evalVar_liftVar hi]
      exact hin
    have hpairVal := (eval_natPairAt_any ho2 hb2 hin2 A (pushEnv b (pushEnv D env))
      k j hout2 hbval).mp hpair
    have hpn : Nat.pair k j = n := by
      exact (vnNat_injective (hin2val.symm.trans hpairVal)).symm
    have hun : k = (Nat.unpair n).1 := by
      have h := congrArg (fun x => (Nat.unpair x).1) hpn
      simpa only [Nat.unpair_pair] using h
    rw [hkval, hun]
  · intro hout
    let k : ℕ := (Nat.unpair n).1
    let j : ℕ := (Nat.unpair n).2
    let D : ZFSet.{u} := vnNat.{u} (n + 1)
    let b : ZFSet.{u} := vnNat.{u} j
    have hD1 : WellScopedVar (d + 1) (.b .z) = true := by
      simp [WellScopedVar, Index.toNat]
    have houtval : EvalVar out ho A env = vnNat.{u} k := by
      simpa only [k] using hout
    have hsucc : ClassEval
        (succAt (.b .z) (liftVar inp)) (succAt_wellScoped hD1 (liftVar_wellScoped hi))
        A (pushEnv D env) := by
      rw [eval_succAt_iff hD1 (liftVar_wellScoped hi)]
      rw [evalVar_liftVar hi, evalVar_zero_any_arith A D env hD1, hin]
      exact vnNat_succ n
    have hmout : EvalVar (liftVar out) (liftVar_wellScoped ho) A (pushEnv D env) ∈ D := by
      rw [evalVar_liftVar ho]
      rw [houtval]
      exact (vnNat_mem_iff k (n + 1)).mpr (by
        dsimp only [k]
        exact Nat.lt_succ_of_le (Nat.unpair_left_le n))
    have hbmem : EvalVar (.b .z)
        (by simp [WellScopedVar, Index.toNat] : WellScopedVar (d + 2) (.b .z) = true)
        A (pushEnv b (pushEnv D env)) ∈
        EvalVar (.b (.s .z))
        (by simp [WellScopedVar, Index.toNat] : WellScopedVar (d + 2) (.b (.s .z)) = true)
        A (pushEnv b (pushEnv D env)) := by
      rw [evalVar_zero_any_arith A b (pushEnv D env),
        evalVar_one_any_arith A b D env]
      rw [show b = vnNat.{u} j from rfl]
      exact (vnNat_mem_iff j (n + 1)).mpr (by
        dsimp only [j]
        exact Nat.lt_succ_of_le (Nat.unpair_right_le n))
    have ho2 : WellScopedVar (d + 2) (liftVar (liftVar out)) = true :=
      liftVar_wellScoped (liftVar_wellScoped ho)
    have hin2 : WellScopedVar (d + 2) (liftVar (liftVar inp)) = true :=
      liftVar_wellScoped (liftVar_wellScoped hi)
    have hb2 : WellScopedVar (d + 2) (.b .z) = true := by
      simp [WellScopedVar, Index.toNat]
    have hout2 : EvalVar (liftVar (liftVar out)) ho2 A (pushEnv b (pushEnv D env)) =
        vnNat.{u} k := by
      rw [evalVar_liftVar (liftVar_wellScoped ho)]
      rw [evalVar_liftVar ho]
      exact houtval
    have hbval : EvalVar (.b .z) hb2 A (pushEnv b (pushEnv D env)) = vnNat.{u} j :=
      evalVar_zero_any_arith A b (pushEnv D env) hb2
    have hin2val : EvalVar (liftVar (liftVar inp)) hin2 A (pushEnv b (pushEnv D env)) =
        vnNat.{u} n := by
      rw [evalVar_liftVar (liftVar_wellScoped hi)]
      rw [evalVar_liftVar hi]
      exact hin
    have hpair : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (natPairAt (liftVar (liftVar out)) (.b .z) (liftVar (liftVar inp)))
        (natPairAt_relWellScoped2 ho2 hb2 hin2) A (pushEnv b (pushEnv D env)) := by
      rw [eval_natPairAt_any ho2 hb2 hin2 A (pushEnv b (pushEnv D env)) k j hout2 hbval]
      rw [hin2val]
      congr 1
      simpa only [k, j] using (Nat.pair_unpair n).symm
    simp only [leftAt, Eval]
    refine ⟨D, ?_, ?_, b, ?_, ?_⟩
    · exact eval_of_proof_pair hsucc
    · exact hmout
    · exact hbmem
    · exact eval_of_proof_pair hpair

/-- `rightAt` represents the second projection of `Nat.pair`. -/
theorem rightAt_represents :
    RelRepresents.{u} rightAt rightAt_relWellScoped (fun n => (Nat.unpair n).2) := by
  intro d inp out hi ho A env n hin
  constructor
  · intro h
    simp only [rightAt, Eval] at h
    rcases h with ⟨D, hsucc, hmout, a, hamem, hpair⟩
    have hD1 : WellScopedVar (d + 1) (.b .z) = true := bound_zero_pair d
    have hin1 : EvalVar (liftVar inp) (liftVar_wellScoped hi) A (pushEnv D env) =
        vnNat.{u} n := by
      rw [evalVar_liftVar hi]
      exact hin
    have hDval : D = vnNat.{u} (n + 1) := by
      have h' := (eval_succAt_any hD1 (liftVar_wellScoped hi) A (pushEnv D env)).mp hsucc
      rw [hin1, evalVar_zero_any_arith A D env hD1, ← vnNat_succ] at h'
      exact h'
    have houtmem : EvalVar out ho A env ∈ vnNat.{u} (n + 1) := by
      rw [← hDval]
      simpa only [evalVar_liftVar ho, evalVar_zero_any_arith A D env hD1] using hmout
    rcases mem_vnNat_iff.mp houtmem with ⟨k, hklt, hkval⟩
    have hamem' : a ∈ vnNat.{u} (n + 1) := by
      rw [← hDval]
      simpa only [evalVar_zero_any_arith A a (pushEnv D env),
        evalVar_one_any_arith A a D env] using hamem
    rcases mem_vnNat_iff.mp hamem' with ⟨j, hjlt, hjval⟩
    have ho2 : WellScopedVar (d + 2) (liftVar (liftVar out)) = true :=
      liftVar_wellScoped (liftVar_wellScoped ho)
    have hin2 : WellScopedVar (d + 2) (liftVar (liftVar inp)) = true :=
      liftVar_wellScoped (liftVar_wellScoped hi)
    have ha2 : WellScopedVar (d + 2) (.b .z) = true := by
      simp [WellScopedVar, Index.toNat]
    have hout2 : EvalVar (liftVar (liftVar out)) ho2 A (pushEnv a (pushEnv D env)) =
        vnNat.{u} k := by
      rw [evalVar_liftVar (liftVar_wellScoped ho)]
      rw [evalVar_liftVar ho]
      exact hkval
    have haval : EvalVar (.b .z) ha2 A (pushEnv a (pushEnv D env)) = vnNat.{u} j :=
      (evalVar_zero_any_arith A a (pushEnv D env) ha2).trans hjval
    have hin2val : EvalVar (liftVar (liftVar inp)) hin2 A (pushEnv a (pushEnv D env)) =
        vnNat.{u} n := by
      rw [evalVar_liftVar (liftVar_wellScoped hi)]
      rw [evalVar_liftVar hi]
      exact hin
    have hpairVal := (eval_natPairAt_any ha2 ho2 hin2 A (pushEnv a (pushEnv D env))
      j k haval hout2).mp hpair
    have hpn : Nat.pair j k = n :=
      (vnNat_injective (hin2val.symm.trans hpairVal)).symm
    have hun : k = (Nat.unpair n).2 := by
      have h := congrArg (fun x => (Nat.unpair x).2) hpn
      simpa only [Nat.unpair_pair] using h
    rw [hkval, hun]
  · intro hout
    let k : ℕ := (Nat.unpair n).2
    let j : ℕ := (Nat.unpair n).1
    let D : ZFSet.{u} := vnNat.{u} (n + 1)
    let a : ZFSet.{u} := vnNat.{u} j
    have hD1 : WellScopedVar (d + 1) (.b .z) = true := bound_zero_pair d
    have houtval : EvalVar out ho A env = vnNat.{u} k := by
      simpa only [k] using hout
    have hsucc : ClassEval
        (succAt (.b .z) (liftVar inp)) (succAt_wellScoped hD1 (liftVar_wellScoped hi))
        A (pushEnv D env) := by
      rw [eval_succAt_iff hD1 (liftVar_wellScoped hi)]
      rw [evalVar_liftVar hi, evalVar_zero_any_arith A D env hD1, hin]
      exact vnNat_succ n
    have hmout : EvalVar (liftVar out) (liftVar_wellScoped ho) A (pushEnv D env) ∈ D := by
      rw [evalVar_liftVar ho]
      rw [houtval]
      exact (vnNat_mem_iff k (n + 1)).mpr (by
        dsimp only [k]
        exact Nat.lt_succ_of_le (Nat.unpair_right_le n))
    have hamem : EvalVar (.b .z)
        (by simp [WellScopedVar, Index.toNat] : WellScopedVar (d + 2) (.b .z) = true)
        A (pushEnv a (pushEnv D env)) ∈
        EvalVar (.b (.s .z))
        (by simp [WellScopedVar, Index.toNat] : WellScopedVar (d + 2) (.b (.s .z)) = true)
        A (pushEnv a (pushEnv D env)) := by
      rw [evalVar_zero_any_arith A a (pushEnv D env),
        evalVar_one_any_arith A a D env]
      rw [show a = vnNat.{u} j from rfl]
      exact (vnNat_mem_iff j (n + 1)).mpr (by
        dsimp only [j]
        exact Nat.lt_succ_of_le (Nat.unpair_left_le n))
    have ho2 : WellScopedVar (d + 2) (liftVar (liftVar out)) = true :=
      liftVar_wellScoped (liftVar_wellScoped ho)
    have hin2 : WellScopedVar (d + 2) (liftVar (liftVar inp)) = true :=
      liftVar_wellScoped (liftVar_wellScoped hi)
    have ha2 : WellScopedVar (d + 2) (.b .z) = true := by
      simp [WellScopedVar, Index.toNat]
    have hout2 : EvalVar (liftVar (liftVar out)) ho2 A (pushEnv a (pushEnv D env)) =
        vnNat.{u} k := by
      rw [evalVar_liftVar (liftVar_wellScoped ho)]
      rw [evalVar_liftVar ho]
      exact houtval
    have haval : EvalVar (.b .z) ha2 A (pushEnv a (pushEnv D env)) = vnNat.{u} j :=
      evalVar_zero_any_arith A a (pushEnv D env) ha2
    have hin2val : EvalVar (liftVar (liftVar inp)) hin2 A (pushEnv a (pushEnv D env)) =
        vnNat.{u} n := by
      rw [evalVar_liftVar (liftVar_wellScoped hi)]
      rw [evalVar_liftVar hi]
      exact hin
    have hpair : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (natPairAt (.b .z) (liftVar (liftVar out)) (liftVar (liftVar inp)))
        (natPairAt_relWellScoped2 ha2 ho2 hin2) A (pushEnv a (pushEnv D env)) := by
      rw [eval_natPairAt_any ha2 ho2 hin2 A (pushEnv a (pushEnv D env)) j k haval hout2]
      rw [hin2val]
      congr 1
      simpa only [j, k] using (Nat.pair_unpair n).symm
    simp only [rightAt, Eval]
    refine ⟨D, ?_, ?_, a, ?_, ?_⟩
    · exact eval_of_proof_pair hsucc
    · exact hmout
    · exact hamem
    · exact eval_of_proof_pair hpair

end SeventhDay
