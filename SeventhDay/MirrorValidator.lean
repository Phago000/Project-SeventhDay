/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.MirrorBase

/-!
# Reverse-checked mirror-hall length validation

The reverse-checking object-language validator, its finite witnesses, and its
soundness and completeness theorems.
-/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
/-! ## Object-language reverse length validator -/

/-- A cheap object-language name for the finite ordinal `k`. -/
def natEqAt : Var → ℕ → Formula
  | v, 0 => zeroAt v
  | v, k + 1 => .q (.c (natEqAt (.b .z) k) (succAt (liftVar v) (.b .z)))

theorem natEqAt_wellScoped {d : ℕ} {v : Var} (hv : WellScopedVar d v = true) :
    ∀ k : ℕ, WellScoped d (natEqAt v k) = true := by
  intro k
  induction k generalizing d v with
  | zero => simpa only [natEqAt] using zeroAt_wellScoped hv
  | succ k ih =>
      dsimp only [natEqAt]
      apply q_ws_arith
      apply c_ws_arith
      · exact ih (bound_zero_pair d)
      · exact succAt_wellScoped (liftVar_wellScoped hv) (bound_zero_pair d)

theorem eval_natEqAt_aux {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScoped d (natEqAt v 0) = true} (A : ZFSet.{u})
    (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (natEqAt v 0) h A env ↔
      EvalVar v hv A env = vnNat.{u} 0 := by
  have hp : h = zeroAt_wellScoped hv := Subsingleton.elim _ _
  rw [hp]
  rw [vnNat_zero]
  exact eval_zeroAt_iff hv A env

theorem eval_natEqAt_iff {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) (k : ℕ) :
    ClassEval (natEqAt v k) (natEqAt_wellScoped hv k) A env ↔
      EvalVar v hv A env = vnNat.{u} k := by
  induction k generalizing d v with
  | zero => exact eval_natEqAt_aux hv A env
  | succ k ih =>
      dsimp only [natEqAt]
      constructor
      · rintro ⟨y, hy⟩
        have hyk : y = vnNat.{u} k :=
          (@ih (d + 1) (.b .z) (bound_zero_pair d) (pushEnv y env)).mp hy.1
        subst y
        have hsucc : EvalVar (liftVar v) (liftVar_wellScoped hv) A
            (pushEnv (vnNat.{u} k) env) =
            vnNat.{u} k ∪ {vnNat.{u} k} :=
          (eval_succAt_iff (liftVar_wellScoped hv) (bound_zero_pair d) A
            (pushEnv (vnNat.{u} k) env)).mp hy.2
        rw [evalVar_liftVar hv A (vnNat.{u} k) env] at hsucc
        rw [hsucc, ← vnNat_succ]
      · intro hvk
        refine ⟨vnNat.{u} k, ?_, ?_⟩
        · exact (@ih (d + 1) (.b .z) (bound_zero_pair d)
            (pushEnv (vnNat.{u} k) env)).mpr rfl
        · apply (eval_succAt_iff (liftVar_wellScoped hv) (bound_zero_pair d) A
            (pushEnv (vnNat.{u} k) env)).mpr
          rw [evalVar_liftVar hv A (vnNat.{u} k) env, evalVar_zero_any_arith]
          rw [hvk, vnNat_succ]

theorem eval_q_any {M : Type u} (E : M → M → Prop) {d : ℕ} {φ : Formula}
    {h : WellScoped d (.q φ) = true} (A : M) (env : Fin d → M) :
    Eval E (.q φ) h A env ↔
      ∃ y : M, Eval E φ (by simpa only [WellScoped] using h) A (pushEnv y env) :=
  Iff.rfl

theorem eval_orF_any {M : Type u} (E : M → M → Prop) {d : ℕ}
    {φ ψ : Formula} {h : WellScoped d (orF φ ψ) = true} (a : M) (env : Fin d → M) :
    Eval E (orF φ ψ) h a env ↔
      Eval E φ (by
        have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
          simpa only [orF, WellScoped, Bool.and_eq_true] using h
        exact hb.1) a env ∨
      Eval E ψ (by
        have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
          simpa only [orF, WellScoped, Bool.and_eq_true] using h
        exact hb.2) a env := by
  have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
    simpa only [orF, WellScoped, Bool.and_eq_true] using h
  have hp : h = orF_wellScoped hb.1 hb.2 := Subsingleton.elim _ _
  rw [hp]
  exact eval_orF_iff E hb.1 hb.2 a env

theorem eval_isFiniteOrdAt_any {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) {h : WellScoped d (isFiniteOrdAt v) = true}
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (isFiniteOrdAt v) h A env ↔
      ∃ m : ℕ, EvalVar v hv A env = vnNat.{u} m := by
  have hp : h = isFiniteOrdAt_wellScoped hv := Subsingleton.elim _ _
  rw [hp]
  exact eval_isFiniteOrdAt_iff hv A env

theorem eval_zeroAt_any {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) {h : WellScoped d (zeroAt v) = true}
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (zeroAt v) h A env ↔
      EvalVar v hv A env = ∅ := by
  have hp : h = zeroAt_wellScoped hv := Subsingleton.elim _ _
  rw [hp]
  exact eval_zeroAt_iff hv A env

theorem eval_isPairAt_any {d : ℕ} {p a b : Var}
    (hp : WellScopedVar d p = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true)
    {h : WellScoped d (isPairAt p a b) = true}
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (isPairAt p a b) h A env ↔
      EvalVar p hp A env = ZFSet.pair (EvalVar a ha A env) (EvalVar b hb A env) := by
  have hp' : h = isPairAt_wellScoped hp ha hb := Subsingleton.elim _ _
  rw [hp']
  exact eval_isPairAt_iff hp ha hb A env

theorem eval_natEqAt_any {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScoped d (natEqAt v 0) = true} :
    ∀ (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}),
      Eval (fun x y : ZFSet.{u} => x ∈ y) (natEqAt v 0) h A env ↔
        EvalVar v hv A env = vnNat.{u} 0 :=
  fun A env => eval_natEqAt_aux hv A env

theorem eval_natEqAt_succ_any {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    (k : ℕ) {h : WellScoped d (natEqAt v (k + 1)) = true}
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (natEqAt v (k + 1)) h A env ↔
      EvalVar v hv A env = vnNat.{u} (k + 1) := by
  have hp : h = natEqAt_wellScoped hv (k + 1) := Subsingleton.elim _ _
  rw [hp]
  exact eval_natEqAt_iff hv A env (k + 1)

theorem eval_natEqAt_one_any {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) {h : WellScoped d (natEqAt v 1) = true}
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (natEqAt v 1) h A env ↔
      EvalVar v hv A env = vnNat.{u} 1 := by
  have hp : h = natEqAt_wellScoped hv 1 := Subsingleton.elim _ _
  rw [hp]
  exact eval_natEqAt_iff hv A env 1

theorem eval_addAt_nat_any {d : ℕ} {a b o : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d o = true) {h : WellScoped d (addAt a b o) = true}
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) {m n : ℕ}
    (hm : EvalVar a ha A env = vnNat.{u} m)
    (hn : EvalVar b hb A env = vnNat.{u} n) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (addAt a b o) h A env ↔
      EvalVar o ho A env = vnNat.{u} (m + n) := by
  have hp : h = addAt_relWellScoped2 ha hb ho := Subsingleton.elim _ _
  rw [hp]
  exact eval_addAt_iff ha hb ho A env hm hn

theorem eval_succAt_nat_any {d : ℕ} {w v : Var}
    (hw : WellScopedVar d w = true) (hv : WellScopedVar d v = true)
    {h : WellScoped d (succAt w v) = true} (A : ZFSet.{u})
    (env : Fin d → ZFSet.{u}) {m n : ℕ}
    (hm : EvalVar v hv A env = vnNat.{u} m)
    (hn : EvalVar w hw A env = vnNat.{u} n) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (succAt w v) h A env ↔ n = m + 1 := by
  rw [eval_succAt_any hw hv A env, hm, hn, ← vnNat_succ]
  exact ⟨fun h => vnNat_injective h, fun h => congrArg vnNat.{u} h⟩

/-- Object-language order on finite ordinals: `x ≤ y`. -/
def ordLeAt (x y : Var) : Formula :=
  andF (isFiniteOrdAt x)
    (.q (andF (isFiniteOrdAt (.b .z))
      (addAt (liftVar x) (.b .z) (liftVar y))))

theorem ordLeAt_wellScoped {d : ℕ} {x y : Var}
    (hx : WellScopedVar d x = true) (hy : WellScopedVar d y = true) :
    WellScoped d (ordLeAt x y) = true := by
  unfold ordLeAt
  apply andF_wellScoped
  · exact isFiniteOrdAt_wellScoped hx
  · apply q_ws_arith
    apply andF_wellScoped
    · exact isFiniteOrdAt_wellScoped (bound_zero_pair d)
    · exact addRel_wellScoped (liftVar_wellScoped hx) (bound_zero_pair d)
        (liftVar_wellScoped hy)

theorem eval_ordLeAt_nat_iff {d : ℕ} {x y : Var}
    (hx : WellScopedVar d x = true) (hy : WellScopedVar d y = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) {a b : ℕ}
    (hxa : EvalVar x hx A env = vnNat.{u} a)
    (hyb : EvalVar y hy A env = vnNat.{u} b) :
    ClassEval (ordLeAt x y) (ordLeAt_wellScoped hx hy) A env ↔ a ≤ b := by
  unfold ordLeAt
  let hFin0 : WellScoped d (isFiniteOrdAt x) = true := isFiniteOrdAt_wellScoped hx
  let hQ0 : WellScoped d
      (.q (andF (isFiniteOrdAt (.b .z))
        (addAt (liftVar x) (.b .z) (liftVar y)))) = true :=
    q_ws_arith (andF_wellScoped (isFiniteOrdAt_wellScoped (bound_zero_pair d))
      (addAt_relWellScoped2 (liftVar_wellScoped hx) (bound_zero_pair d)
        (liftVar_wellScoped hy)))
  change Eval (fun p q : ZFSet.{u} => p ∈ q)
    (andF (isFiniteOrdAt x)
      (.q (andF (isFiniteOrdAt (.b .z))
        (addAt (liftVar x) (.b .z) (liftVar y)))))
    (andF_wellScoped hFin0 hQ0) A env ↔ a ≤ b
  rw [eval_andF_any (fun p q : ZFSet.{u} => p ∈ q)]
  constructor
  · rintro ⟨hFin, hQ⟩
    rcases (eval_isFiniteOrdAt_any hx A env).mp hFin with ⟨a₀, ha₀⟩
    have haeq : a₀ = a := vnNat_injective (ha₀.symm.trans hxa)
    subst a₀
    rcases (eval_q_any (fun p q : ZFSet.{u} => p ∈ q)
      (φ := andF (isFiniteOrdAt (.b .z))
        (addAt (liftVar x) (.b .z) (liftVar y))) A env).mp hQ with ⟨k, hk⟩
    rcases (eval_andF_any (fun p q : ZFSet.{u} => p ∈ q)
      A (pushEnv k env)).mp hk with ⟨hkFin, hkAdd⟩
    have hkOrd : ∃ c : ℕ, EvalVar (.b .z) (bound_zero_pair d) k
        (pushEnv k env) = vnNat.{u} c :=
      (eval_isFiniteOrdAt_any (h := isFiniteOrdAt_wellScoped
        (bound_zero_pair d)) (bound_zero_pair d) k (pushEnv k env)).mp hkFin
    rcases hkOrd with ⟨c, hc⟩
    rw [evalVar_zero_any_arith] at hc
    have hx' : EvalVar (liftVar x) (liftVar_wellScoped hx) A
        (pushEnv k env) = vnNat.{u} a := by
      rw [evalVar_liftVar hx A k env, hxa]
    have hy' : EvalVar (liftVar y) (liftVar_wellScoped hy) A
        (pushEnv k env) = vnNat.{u} b := by
      rw [evalVar_liftVar hy A k env, hyb]
    have hkv : EvalVar (.b .z) (bound_zero_pair d) A
        (pushEnv k env) = vnNat.{u} c := by
      rw [evalVar_zero_any_arith]
      exact hc
    have hsum := (eval_addAt_nat_any (liftVar_wellScoped hx) (bound_zero_pair d)
      (liftVar_wellScoped hy) (h := addAt_relWellScoped2
        (liftVar_wellScoped hx) (bound_zero_pair d) (liftVar_wellScoped hy))
      A (pushEnv k env) hx' hkv).mp hkAdd
    rw [hy'] at hsum
    have hb : b = a + c := vnNat_injective hsum
    omega
  · intro hab
    constructor
    · exact (eval_isFiniteOrdAt_any hx A env).mpr ⟨a, hxa⟩
    · apply (eval_q_any (fun p q : ZFSet.{u} => p ∈ q)
        (φ := andF (isFiniteOrdAt (.b .z))
          (addAt (liftVar x) (.b .z) (liftVar y))) A env).mpr
      refine ⟨vnNat.{u} (b - a), ?_⟩
      apply (eval_andF_any (fun p q : ZFSet.{u} => p ∈ q)
        A (pushEnv (vnNat.{u} (b - a)) env)).mpr
      constructor
      · apply (eval_isFiniteOrdAt_any (bound_zero_pair d) A
          (pushEnv (vnNat.{u} (b - a)) env)).mpr
        exact ⟨b - a, by rw [evalVar_zero_any_arith]⟩
      · apply (eval_addAt_nat_any (liftVar_wellScoped hx)
          (bound_zero_pair d) (liftVar_wellScoped hy)
          (h := addAt_relWellScoped2 (liftVar_wellScoped hx)
            (bound_zero_pair d) (liftVar_wellScoped hy))
          A (pushEnv (vnNat.{u} (b - a)) env) ?_ ?_).mpr
        · rw [evalVar_liftVar hy A (vnNat.{u} (b - a)) env, hyb,
            Nat.add_sub_of_le hab]
        · rw [evalVar_liftVar hx A (vnNat.{u} (b - a)) env, hxa]
        · rw [evalVar_zero_any_arith]
theorem eval_ordLeAt_exists {d : ℕ} {x y : Var}
    (hx : WellScopedVar d x = true) (hy : WellScopedVar d y = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) {b : ℕ}
    (hyb : EvalVar y hy A env = vnNat.{u} b) :
    ClassEval (ordLeAt x y) (ordLeAt_wellScoped hx hy) A env ↔
      ∃ a : ℕ, EvalVar x hx A env = vnNat.{u} a ∧ a ≤ b := by
  constructor
  · intro h
    have hcopy := h
    unfold ordLeAt at hcopy
    dsimp only [ClassEval, Eval, andF] at hcopy
    rcases (eval_isFiniteOrdAt_any (h := isFiniteOrdAt_wellScoped hx)
      hx A env).mp hcopy.1 with ⟨a, ha⟩
    exact ⟨a, ha, (eval_ordLeAt_nat_iff hx hy A env ha hyb).mp h⟩
  · rintro ⟨a, ha, hle⟩
    exact (eval_ordLeAt_nat_iff hx hy A env ha hyb).mpr hle

theorem bound_one_scoped (d : ℕ) :
    WellScopedVar (d + 2) (.b (.s .z)) = true := by
  exact liftVar_wellScoped (bound_zero_pair d)

theorem bound_two_scoped (d : ℕ) :
    WellScopedVar (d + 3) (.b (.s (.s .z))) = true := by
  exact liftVar_wellScoped (bound_one_scoped d)

/-- Semantic variable length used by the reverse validator. -/
def TermLen (v : ZFSet.{u}) (l : ℕ) : Prop :=
  (v = varZF.{u} .x ∧ l = 1) ∨
    ∃ i : Index, v = varZF.{u} (.b i) ∧ l = i.toNat + 2

theorem encodeVar_length (v : Var) :
    (encodeVar v).length =
      match v with
      | .x => 1
      | .b i => i.toNat + 2 := by
  cases v with
  | x => rfl
  | b i =>
      simp only [encodeVar, List.length_cons, encodeIdx_length]

theorem termLen_varZF_iff (v : Var) (l : ℕ) :
    TermLen (varZF.{u} v) l ↔ l = (encodeVar v).length := by
  cases v with
  | x =>
      change TermLen (varZF.{u} .x) l ↔ l = 1
      constructor
      · rintro (⟨_, rfl⟩ | ⟨i, hi, _⟩)
        · rfl
        · have htag := vnNat_injective (ZFSet.pair_inj.mp hi).1
          omega
      · intro hl
        exact Or.inl ⟨rfl, hl⟩
  | b i =>
      rw [encodeVar_length]
      change TermLen (varZF.{u} (.b i)) l ↔ l = i.toNat + 2
      constructor
      · rintro (⟨hx, _⟩ | ⟨j, hj, rfl⟩)
        · have hp := ZFSet.pair_inj.mp hx
          have htag := vnNat_injective hp.1
          omega
        · have hp := ZFSet.pair_inj.mp hj
          have hidx : i = j := Index.toNat_injective (vnNat_injective hp.2)
          subst j
          rfl
      · intro hl
        exact Or.inr ⟨i, rfl, hl⟩

def termLenZeroAt (v l : Var) : Formula :=
  .q (.q
    (andF (isPairAt (liftVar (liftVar v)) (.b (.s .z)) (.b .z))
      (andF (zeroAt (.b (.s .z)))
        (andF (zeroAt (.b .z))
          (natEqAt (liftVar (liftVar l)) 1)))))

def termLenBoundAt (v l : Var) : Formula :=
  .q
    (andF (isFiniteOrdAt (.b .z))
      (.q
        (andF (natEqAt (.b .z) 1)
          (andF
            (isPairAt (liftVar (liftVar v)) (.b .z) (.b (.s .z)))
            (.q
              (andF
                (succAt (.b .z) (.b (.s (.s .z))))
                (succAt (liftVar (liftVar (liftVar l))) (.b .z))))))))

/-- Reverse-checked exact character length of a variable term. -/
def termLenAt (v l : Var) : Formula :=
  orF (termLenZeroAt v l) (termLenBoundAt v l)

theorem termLenZeroAt_wellScoped {d : ℕ} {v l : Var}
    (hv : WellScopedVar d v = true) (hl : WellScopedVar d l = true) :
    WellScoped d (termLenZeroAt v l) = true := by
  unfold termLenZeroAt
  apply q_ws_arith
  apply q_ws_arith
  apply andF_wellScoped
  · exact isPairAt_wellScoped (liftVar_wellScoped (liftVar_wellScoped hv))
      (bound_one_scoped d) (bound_zero_pair (d + 1))
  apply andF_wellScoped
  · exact zeroAt_wellScoped (bound_one_scoped d)
  apply andF_wellScoped
  · exact zeroAt_wellScoped (bound_zero_pair (d + 1))
  · exact natEqAt_wellScoped (liftVar_wellScoped (liftVar_wellScoped hl)) 1

theorem termLenBoundAt_wellScoped {d : ℕ} {v l : Var}
    (hv : WellScopedVar d v = true) (hl : WellScopedVar d l = true) :
    WellScoped d (termLenBoundAt v l) = true := by
  unfold termLenBoundAt
  apply q_ws_arith
  apply andF_wellScoped
  · exact isFiniteOrdAt_wellScoped (bound_zero_pair d)
  apply q_ws_arith
  apply andF_wellScoped
  · exact natEqAt_wellScoped (bound_zero_pair (d + 1)) 1
  apply andF_wellScoped
  · exact isPairAt_wellScoped (liftVar_wellScoped (liftVar_wellScoped hv))
      (bound_zero_pair (d + 1)) (bound_one_scoped d)
  · apply q_ws_arith
    apply andF_wellScoped
    · exact succAt_wellScoped (bound_zero_pair (d + 2)) (bound_two_scoped d)
    · exact succAt_wellScoped
        (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hl)))
        (bound_zero_pair (d + 2))

theorem termLenAt_wellScoped {d : ℕ} {v l : Var}
    (hv : WellScopedVar d v = true) (hl : WellScopedVar d l = true) :
    WellScoped d (termLenAt v l) = true := by
  unfold termLenAt
  exact orF_wellScoped (termLenZeroAt_wellScoped hv hl)
    (termLenBoundAt_wellScoped hv hl)

theorem eval_termLenZeroAt_iff {d : ℕ} {v l : Var}
    (hv : WellScopedVar d v = true) (hl : WellScopedVar d l = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (termLenZeroAt v l) (termLenZeroAt_wellScoped hv hl) A env ↔
      EvalVar v hv A env = varZF.{u} .x ∧ EvalVar l hl A env = vnNat.{u} 1 := by
  unfold termLenZeroAt
  dsimp only [ClassEval, Eval, andF]
  constructor
  · rintro ⟨a, b, hpair, hza, hzb, hl1⟩
    let E2 : Fin (d + 2) → ZFSet.{u} := pushEnv b (pushEnv a env)
    have hpair' := (eval_isPairAt_any
      (liftVar_wellScoped (liftVar_wellScoped hv)) (bound_one_scoped d)
      (bound_zero_pair (d + 1)) A E2).mp hpair
    rw [evalVar_lift2_any_arith hv _ A a b env,
      evalVar_one_any_arith A b a env _, evalVar_zero_any_arith A b (pushEnv a env) _]
      at hpair'
    have ha0 : a = ∅ := by
      have h := (eval_zeroAt_any (bound_one_scoped d) A E2).mp hza
      rw [evalVar_one_any_arith A b a env _] at h
      exact h
    have hb0 : b = ∅ := by
      have h := (eval_zeroAt_any (bound_zero_pair (d + 1)) A E2).mp hzb
      rw [evalVar_zero_any_arith A b (pushEnv a env) _] at h
      exact h
    have hl' : EvalVar l hl A env = vnNat.{u} 1 := by
      have h := (eval_natEqAt_one_any
        (liftVar_wellScoped (liftVar_wellScoped hl)) A E2).mp hl1
      rw [evalVar_lift2_any_arith hl _ A a b env] at h
      exact h
    refine ⟨?_, hl'⟩
    rw [hpair', ha0, hb0, ← vnNat_zero]
    dsimp only [varZF]
  · rintro ⟨hvx, hl1⟩
    refine ⟨vnNat.{u} 0, vnNat.{u} 0, ?_, ?_, ?_, ?_⟩
    · rw [eval_isPairAt_any (liftVar_wellScoped (liftVar_wellScoped hv))
        (bound_one_scoped d) (bound_zero_pair (d + 1)) A
        (pushEnv (vnNat.{u} 0) (pushEnv (vnNat.{u} 0) env))]
      rw [evalVar_lift2_any_arith hv _ A (vnNat.{u} 0) (vnNat.{u} 0) env, hvx]
      rw [evalVar_one_any_arith A (vnNat.{u} 0) (vnNat.{u} 0) env _,
        evalVar_zero_any_arith A (vnNat.{u} 0) (pushEnv (vnNat.{u} 0) env) _]
      dsimp only [varZF]
    · rw [eval_zeroAt_any (bound_one_scoped d) A
        (pushEnv (vnNat.{u} 0) (pushEnv (vnNat.{u} 0) env))]
      rw [evalVar_one_any_arith A (vnNat.{u} 0) (vnNat.{u} 0) env _]
      exact vnNat_zero
    · rw [eval_zeroAt_any (bound_zero_pair (d + 1)) A
        (pushEnv (vnNat.{u} 0) (pushEnv (vnNat.{u} 0) env))]
      rw [evalVar_zero_any_arith A (vnNat.{u} 0) (pushEnv (vnNat.{u} 0) env) _]
      exact vnNat_zero
    · rw [eval_natEqAt_one_any (liftVar_wellScoped (liftVar_wellScoped hl)) A
        (pushEnv (vnNat.{u} 0) (pushEnv (vnNat.{u} 0) env))]
      rw [evalVar_lift2_any_arith hl _ A (vnNat.{u} 0) (vnNat.{u} 0) env]
      exact hl1

theorem eval_termLenBoundAt_forward {d : ℕ} {v l : Var}
    (hv : WellScopedVar d v = true) (hl : WellScopedVar d l = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (termLenBoundAt v l) (termLenBoundAt_wellScoped hv hl) A env →
      ∃ i : Index, EvalVar v hv A env = varZF.{u} (.b i) ∧
        EvalVar l hl A env = vnNat.{u} (i.toNat + 2) := by
  unfold termLenBoundAt
  dsimp only [ClassEval, Eval, andF]
  rintro ⟨k, hkord, o, ho1, hpair, s, hsk, hsl⟩
  have hkord' := (eval_isFiniteOrdAt_any (d := d + 1) (v := .b .z)
    (bound_zero_pair d) A (pushEnv k env)).mp hkord
  rcases hkord' with ⟨n, hn⟩
  rw [evalVar_zero_any_arith] at hn
  have hkvn : k = vnNat.{u} n := hn
  subst k
  let E1 : Fin (d + 1) → ZFSet.{u} := pushEnv (vnNat.{u} n) env
  let E2 : Fin (d + 2) → ZFSet.{u} := pushEnv o E1
  let E3 : Fin (d + 3) → ZFSet.{u} := pushEnv s E2
  have hoV : o = vnNat.{u} 1 := by
    have h := (eval_natEqAt_one_any (d := d + 2) (v := .b .z)
      (bound_zero_pair (d + 1)) A E2).mp ho1
    rw [evalVar_zero_any_arith] at h
    exact h
  subst o
  have hpair' := (eval_isPairAt_any (d := d + 2)
    (p := liftVar (liftVar v)) (a := .b .z) (b := .b (.s .z))
    (liftVar_wellScoped (liftVar_wellScoped hv))
    (bound_zero_pair (d + 1)) (bound_one_scoped d) A E2).mp hpair
  rw [evalVar_lift2_any_arith hv _ A (vnNat.{u} n) (vnNat.{u} 1) env,
    evalVar_zero_any_arith A (vnNat.{u} 1) E1 _,
    evalVar_one_any_arith A (vnNat.{u} 1) (vnNat.{u} n) env _] at hpair'
  have hsV : s = vnNat.{u} (n + 1) := by
    have h := (eval_succAt_any (d := d + 3) (w := .b .z)
      (v := .b (.s (.s .z))) (bound_zero_pair (d + 2))
      (bound_two_scoped d) A E3).mp hsk
    rw [evalVar_zero_any_arith A s E2 _] at h
    dsimp only [E3, E2] at h
    have hk : EvalVar (.b (.s (.s .z))) (bound_two_scoped d) A
        (pushEnv s (pushEnv (vnNat.{u} 1) E1)) = vnNat.{u} n := by
      have hk' := evalVar_lift2_any_arith (d := d + 1) (v := .b .z)
        (bound_zero_pair d) (bound_two_scoped d) A (vnNat.{u} 1) s E1
      rw [evalVar_zero_any_arith A (vnNat.{u} n) env _] at hk'
      exact hk'
    rw [hk] at h
    rw [h, ← vnNat_succ]
  subst s
  have hlV : EvalVar l hl A env = vnNat.{u} (n + 2) := by
    have h := (eval_succAt_any (d := d + 3)
      (w := liftVar (liftVar (liftVar l))) (v := .b .z)
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hl)))
      (bound_zero_pair (d + 2)) A E3).mp hsl
    dsimp only [E3, E2, E1] at h
    rw [evalVar_lift3_any_arith hl _ A (vnNat.{u} n) (vnNat.{u} 1)
      (vnNat.{u} (n + 1)) env,
      evalVar_zero_any_arith A (vnNat.{u} (n + 1)) E2 _] at h
    rw [h, ← vnNat_succ]
  refine ⟨Index.ofNat n, ?_, ?_⟩
  · rw [hpair']
    dsimp only [varZF]
    rw [Index.toNat_ofNat]
  · rw [hlV, Index.toNat_ofNat]

theorem eval_termLenBoundAt_complete {d : ℕ} {v l : Var}
    (hv : WellScopedVar d v = true) (hl : WellScopedVar d l = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) (i : Index)
    (hvB : EvalVar v hv A env = varZF.{u} (.b i))
    (hlB : EvalVar l hl A env = vnNat.{u} (i.toNat + 2)) :
    ClassEval (termLenBoundAt v l) (termLenBoundAt_wellScoped hv hl) A env := by
  unfold termLenBoundAt
  dsimp only [ClassEval, Eval, andF]
  let n := i.toNat
  let E1 : Fin (d + 1) → ZFSet.{u} := pushEnv (vnNat.{u} n) env
  let E2 : Fin (d + 2) → ZFSet.{u} := pushEnv (vnNat.{u} 1) E1
  let E3 : Fin (d + 3) → ZFSet.{u} := pushEnv (vnNat.{u} (n + 1)) E2
  refine ⟨vnNat.{u} n, ?_, vnNat.{u} 1, ?_, ?_,
    vnNat.{u} (n + 1), ?_, ?_⟩
  · rw [eval_isFiniteOrdAt_any (bound_zero_pair d) A E1]
    exact ⟨n, by rw [evalVar_zero_any_arith]⟩
  · rw [eval_natEqAt_one_any (bound_zero_pair (d + 1)) A E2,
      evalVar_zero_any_arith]
  · rw [eval_isPairAt_any (liftVar_wellScoped (liftVar_wellScoped hv))
      (bound_zero_pair (d + 1)) (bound_one_scoped d) A E2]
    rw [evalVar_lift2_any_arith hv _ A (vnNat.{u} n) (vnNat.{u} 1) env,
      evalVar_zero_any_arith A (vnNat.{u} 1) E1 _,
      evalVar_one_any_arith A (vnNat.{u} 1) (vnNat.{u} n) env _, hvB]
    dsimp only [varZF, n]
  · rw [eval_succAt_any (bound_zero_pair (d + 2)) (bound_two_scoped d) A E3]
    dsimp only [E3, E2]
    have h0 : EvalVar (.b .z) (bound_zero_pair (d + 2)) A
        (pushEnv (vnNat.{u} (n + 1)) (pushEnv (vnNat.{u} 1) E1)) =
        vnNat.{u} (n + 1) :=
      evalVar_zero_any_arith A (vnNat.{u} (n + 1)) (pushEnv (vnNat.{u} 1) E1) _
    have h2 : EvalVar (.b (.s (.s .z))) (bound_two_scoped d) A
        (pushEnv (vnNat.{u} (n + 1)) (pushEnv (vnNat.{u} 1) E1)) = vnNat.{u} n := by
      have hk := evalVar_lift2_any_arith (d := d + 1) (v := .b .z)
        (bound_zero_pair d) (bound_two_scoped d) A (vnNat.{u} 1)
        (vnNat.{u} (n + 1)) E1
      rw [evalVar_zero_any_arith A (vnNat.{u} n) env _] at hk
      exact hk
    rw [h0, h2, ← vnNat_succ]
  · rw [eval_succAt_any
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hl)))
      (bound_zero_pair (d + 2)) A E3]
    dsimp only [E3, E2]
    have h0 : EvalVar (.b .z) (bound_zero_pair (d + 2)) A
        (pushEnv (vnNat.{u} (n + 1)) (pushEnv (vnNat.{u} 1) E1)) =
        vnNat.{u} (n + 1) :=
      evalVar_zero_any_arith A (vnNat.{u} (n + 1)) (pushEnv (vnNat.{u} 1) E1) _
    have hl3 : EvalVar (liftVar (liftVar (liftVar l)))
        (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hl))) A
        (pushEnv (vnNat.{u} (n + 1)) (pushEnv (vnNat.{u} 1) E1)) =
        vnNat.{u} (n + 2) := by
      rw [evalVar_lift3_any_arith hl _ A (vnNat.{u} n) (vnNat.{u} 1)
        (vnNat.{u} (n + 1)) env]
      exact hlB
    rw [hl3, h0, ← vnNat_succ]

theorem eval_termLenBoundAt_iff {d : ℕ} {v l : Var}
    (hv : WellScopedVar d v = true) (hl : WellScopedVar d l = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (termLenBoundAt v l) (termLenBoundAt_wellScoped hv hl) A env ↔
      ∃ i : Index, EvalVar v hv A env = varZF.{u} (.b i) ∧
        EvalVar l hl A env = vnNat.{u} (i.toNat + 2) :=
  ⟨eval_termLenBoundAt_forward hv hl A env,
    fun h => let ⟨i, hvB, hlB⟩ := h
      eval_termLenBoundAt_complete hv hl A env i hvB hlB⟩

theorem eval_termLenAt_iff {d : ℕ} {v l : Var}
    (hv : WellScopedVar d v = true) (hl : WellScopedVar d l = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (termLenAt v l) (termLenAt_wellScoped hv hl) A env ↔
      ∃ m : ℕ, TermLen (EvalVar v hv A env) m ∧
        EvalVar l hl A env = vnNat.{u} m := by
  unfold termLenAt
  let h0 : WellScoped d (termLenZeroAt v l) = true := termLenZeroAt_wellScoped hv hl
  let h1 : WellScoped d (termLenBoundAt v l) = true := termLenBoundAt_wellScoped hv hl
  change Eval (fun x y : ZFSet.{u} => x ∈ y)
    (orF (termLenZeroAt v l) (termLenBoundAt v l))
    (orF_wellScoped h0 h1) A env ↔
      ∃ m : ℕ, TermLen (EvalVar v hv A env) m ∧
        EvalVar l hl A env = vnNat.{u} m
  rw [eval_orF_any (fun x y : ZFSet.{u} => x ∈ y)]
  have hz : Eval (fun x y : ZFSet.{u} => x ∈ y) (termLenZeroAt v l) h0 A env ↔
      EvalVar v hv A env = varZF.{u} .x ∧ EvalVar l hl A env = vnNat.{u} 1 :=
    eval_termLenZeroAt_iff hv hl A env
  have hb : Eval (fun x y : ZFSet.{u} => x ∈ y) (termLenBoundAt v l) h1 A env ↔
      ∃ i : Index, EvalVar v hv A env = varZF.{u} (.b i) ∧
        EvalVar l hl A env = vnNat.{u} (i.toNat + 2) :=
    eval_termLenBoundAt_iff hv hl A env
  rw [hz, hb]
  constructor
  · rintro (⟨hvx, hl1⟩ | ⟨i, hvb, hlb⟩)
    · exact ⟨1, Or.inl ⟨hvx, rfl⟩, hl1⟩
    · exact ⟨i.toNat + 2, Or.inr ⟨i, hvb, rfl⟩, hlb⟩
  · rintro ⟨m, hm, hlm⟩
    rcases hm with ⟨hvx, rfl⟩ | ⟨i, hvb, hm⟩
    · exact Or.inl ⟨hvx, hlm⟩
    · subst m
      exact Or.inr ⟨i, hvb, hlm⟩

theorem bound_of_lt {d k : ℕ} (hk : k < d) :
    WellScopedVar d (.b (Index.ofNat k)) = true := by
  simp only [WellScopedVar, decide_eq_true_eq, Index.toNat_ofNat]
  exact hk

theorem evalVar_liftVarPow3_any {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    (hv' : WellScopedVar (d + 3) (liftVarPow 3 v) = true)
    (a x y z : M) (env : Fin d → M) :
    EvalVar (liftVarPow 3 v) hv' a (pushEnv z (pushEnv y (pushEnv x env))) =
      EvalVar v hv a env :=
  evalVar_lift3_any_arith hv hv' a x y z env

theorem evalVar_liftVarPow2_any {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    (hv' : WellScopedVar (d + 2) (liftVarPow 2 v) = true)
    (a x y : M) (env : Fin d → M) :
    EvalVar (liftVarPow 2 v) hv' a (pushEnv y (pushEnv x env)) =
      EvalVar v hv a env :=
  evalVar_lift2_any_arith hv hv' a x y env

theorem evalVar_liftVarPow4_any {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    (hv' : WellScopedVar (d + 4) (liftVarPow 4 v) = true)
    (a x y z w : M) (env : Fin d → M) :
    EvalVar (liftVarPow 4 v) hv' a
        (pushEnv w (pushEnv z (pushEnv y (pushEnv x env)))) =
      EvalVar v hv a env :=
  evalVar_lift4_any_arith hv hv' a x y z w env

def addSuccAt (a b out : Var) : Formula :=
  .q (andF (addAt (liftVar a) (liftVar b) (.b .z))
    (succAt (liftVar out) (.b .z)))

theorem addSuccAt_wellScoped {d : ℕ} {a b out : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d out = true) :
    WellScoped d (addSuccAt a b out) = true := by
  unfold addSuccAt
  apply q_ws_arith
  apply andF_wellScoped
  · exact addRel_wellScoped (liftVar_wellScoped ha) (liftVar_wellScoped hb)
      (bound_zero_pair d)
  · exact succAt_wellScoped (liftVar_wellScoped ho) (bound_zero_pair d)

def tagPairAt (u : Var) (tag : ℕ) (rest : Var) : Formula :=
  .q (andF (natEqAt (.b .z) tag) (isPairAt (liftVar u) (.b .z) (liftVar rest)))

theorem tagPairAt_wellScoped {d : ℕ} {u rest : Var} (tag : ℕ)
    (hu : WellScopedVar d u = true) (hr : WellScopedVar d rest = true) :
    WellScoped d (tagPairAt u tag rest) = true := by
  unfold tagPairAt
  apply q_ws_arith
  apply andF_wellScoped
  · exact natEqAt_wellScoped (bound_zero_pair d) tag
  · exact isPairAt_wellScoped (liftVar_wellScoped hu) (bound_zero_pair d)
      (liftVar_wellScoped hr)

def tripleTagAt (u : Var) (tag : ℕ) (a b : Var) : Formula :=
  .q (andF (isPairAt (.b .z) (liftVar a) (liftVar b))
    (tagPairAt (liftVar u) tag (.b .z)))

theorem tripleTagAt_wellScoped {d : ℕ} {u a b : Var} (tag : ℕ)
    (hu : WellScopedVar d u = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true) :
    WellScoped d (tripleTagAt u tag a b) = true := by
  unfold tripleTagAt
  apply q_ws_arith
  apply andF_wellScoped
  · exact isPairAt_wellScoped (bound_zero_pair d)
      (liftVar_wellScoped ha) (liftVar_wellScoped hb)
  · exact tagPairAt_wellScoped tag (liftVar_wellScoped hu) (bound_zero_pair d)

/-- Reverse clause for a binary tag (`e`, `m`, or `tr`). -/
def binopClauseAt (tag : ℕ) (u ell : Var) : Formula :=
  .q (.q (.q (.q
    (andF (termLenAt (.b (.s (.s (.s .z)))) (.b (.s .z)))
      (andF (termLenAt (.b (.s (.s .z))) (.b .z))
        (andF
          (tripleTagAt (liftVarPow 4 u) tag
            (.b (.s (.s (.s .z)))) (.b (.s (.s .z))))
          (addSuccAt (.b (.s .z)) (.b .z) (liftVarPow 4 ell))))))))

theorem binopClauseAt_wellScoped {d : ℕ} {u ell : Var} (tag : ℕ)
    (hu : WellScopedVar d u = true) (hl : WellScopedVar d ell = true) :
    WellScoped d (binopClauseAt tag u ell) = true := by
  unfold binopClauseAt
  apply q_ws_arith
  apply q_ws_arith
  apply q_ws_arith
  apply q_ws_arith
  apply andF_wellScoped
  · exact termLenAt_wellScoped (bound_of_lt (d := d + 4) (k := 3) (by omega))
      (bound_of_lt (d := d + 4) (k := 1) (by omega))
  apply andF_wellScoped
  · exact termLenAt_wellScoped (bound_of_lt (d := d + 4) (k := 2) (by omega))
      (bound_of_lt (d := d + 4) (k := 0) (by omega))
  apply andF_wellScoped
  · exact tripleTagAt_wellScoped tag (liftVarPow_wellScoped hu 4)
      (bound_of_lt (d := d + 4) (k := 3) (by omega))
      (bound_of_lt (d := d + 4) (k := 2) (by omega))
  · exact addSuccAt_wellScoped (bound_of_lt (d := d + 4) (k := 1) (by omega))
      (bound_of_lt (d := d + 4) (k := 0) (by omega))
      (liftVarPow_wellScoped hl 4)

/-- Reverse clause for a unary tag (`n` or `q`). -/
def unopClauseAt (tag : ℕ) (F u ell : Var) : Formula :=
  .q (.q
    (andF (isFiniteOrdAt (.b .z))
      (andF (pairMemAt (liftVar (liftVar F)) (.b (.s .z)) (.b .z))
        (andF (succAt (liftVar (liftVar ell)) (.b .z))
          (tagPairAt (liftVar (liftVar u)) tag (.b (.s .z)))))))

theorem unopClauseAt_wellScoped {d : ℕ} {F u ell : Var} (tag : ℕ)
    (hF : WellScopedVar d F = true) (hu : WellScopedVar d u = true)
    (hl : WellScopedVar d ell = true) :
    WellScoped d (unopClauseAt tag F u ell) = true := by
  unfold unopClauseAt
  apply q_ws_arith
  apply q_ws_arith
  apply andF_wellScoped
  · exact isFiniteOrdAt_wellScoped
      (bound_of_lt (d := d + 2) (k := 0) (by omega))
  apply andF_wellScoped
  · exact pairMemAt_wellScoped (liftVar_wellScoped (liftVar_wellScoped hF))
      (bound_of_lt (d := d + 2) (k := 1) (by omega))
      (bound_of_lt (d := d + 2) (k := 0) (by omega))
  apply andF_wellScoped
  · exact succAt_wellScoped (liftVar_wellScoped (liftVar_wellScoped hl))
      (bound_of_lt (d := d + 2) (k := 0) (by omega))
  · exact tagPairAt_wellScoped tag (liftVar_wellScoped (liftVar_wellScoped hu))
      (bound_of_lt (d := d + 2) (k := 1) (by omega))

/-- Reverse clause for conjunction tag `3`. -/
def conjClauseAt (F u ell : Var) : Formula :=
  .q (.q (.q (.q
    (andF (isFiniteOrdAt (.b (.s .z)))
      (andF (isFiniteOrdAt (.b .z))
        (andF (pairMemAt (liftVarPow 4 F)
            (.b (.s (.s (.s .z)))) (.b (.s .z)))
          (andF (pairMemAt (liftVarPow 4 F)
              (.b (.s (.s .z))) (.b .z))
            (andF (tripleTagAt (liftVarPow 4 u) 3
                (.b (.s (.s (.s .z)))) (.b (.s (.s .z))))
              (addSuccAt (.b (.s .z)) (.b .z) (liftVarPow 4 ell))))))))))

theorem conjClauseAt_wellScoped {d : ℕ} {F u ell : Var}
    (hF : WellScopedVar d F = true) (hu : WellScopedVar d u = true)
    (hl : WellScopedVar d ell = true) :
    WellScoped d (conjClauseAt F u ell) = true := by
  unfold conjClauseAt
  apply q_ws_arith
  apply q_ws_arith
  apply q_ws_arith
  apply q_ws_arith
  apply andF_wellScoped
  · exact isFiniteOrdAt_wellScoped
      (bound_of_lt (d := d + 4) (k := 1) (by omega))
  apply andF_wellScoped
  · exact isFiniteOrdAt_wellScoped
      (bound_of_lt (d := d + 4) (k := 0) (by omega))
  apply andF_wellScoped
  · exact pairMemAt_wellScoped (liftVarPow_wellScoped hF 4)
      (bound_of_lt (d := d + 4) (k := 3) (by omega))
      (bound_of_lt (d := d + 4) (k := 1) (by omega))
  apply andF_wellScoped
  · exact pairMemAt_wellScoped (liftVarPow_wellScoped hF 4)
      (bound_of_lt (d := d + 4) (k := 2) (by omega))
      (bound_of_lt (d := d + 4) (k := 0) (by omega))
  apply andF_wellScoped
  · exact tripleTagAt_wellScoped 3 (liftVarPow_wellScoped hu 4)
      (bound_of_lt (d := d + 4) (k := 3) (by omega))
      (bound_of_lt (d := d + 4) (k := 2) (by omega))
  · exact addSuccAt_wellScoped (bound_of_lt (d := d + 4) (k := 1) (by omega))
      (bound_of_lt (d := d + 4) (k := 0) (by omega))
      (liftVarPow_wellScoped hl 4)

theorem eval_addSuccAt_nat_iff {d : ℕ} {a b out : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d out = true) (A : ZFSet.{u}) (env : Fin d → ZFSet.{u})
    {m n : ℕ} (hma : EvalVar a ha A env = vnNat.{u} m)
    (hnb : EvalVar b hb A env = vnNat.{u} n) :
    ClassEval (addSuccAt a b out) (addSuccAt_wellScoped ha hb ho) A env ↔
      EvalVar out ho A env = vnNat.{u} (m + n + 1) := by
  unfold addSuccAt
  dsimp only [ClassEval, Eval, andF]
  constructor
  · rintro ⟨s, hadd, hsucc⟩
    let env1 : Fin (d + 1) → ZFSet.{u} := pushEnv s env
    have hm' : EvalVar (liftVar a) (liftVar_wellScoped ha) A env1 = vnNat.{u} m := by
      rw [evalVar_liftVar ha A s env, hma]
    have hn' : EvalVar (liftVar b) (liftVar_wellScoped hb) A env1 = vnNat.{u} n := by
      rw [evalVar_liftVar hb A s env, hnb]
    have hsum := (eval_addAt_nat_any (liftVar_wellScoped ha)
      (liftVar_wellScoped hb) (bound_zero_pair d) A env1 hm' hn').mp hadd
    rw [evalVar_zero_any_arith] at hsum
    have hs : s = vnNat.{u} (m + n) := hsum
    subst s
    have hsucc' := (eval_succAt_any (liftVar_wellScoped ho)
      (bound_zero_pair d) A env1).mp hsucc
    rw [evalVar_liftVar ho A (vnNat.{u} (m + n)) env,
      evalVar_zero_any_arith] at hsucc'
    rw [hsucc', ← vnNat_succ]
  · intro hout
    refine ⟨vnNat.{u} (m + n), ?_, ?_⟩
    · apply (eval_addAt_nat_any (liftVar_wellScoped ha) (liftVar_wellScoped hb)
        (bound_zero_pair d) A (pushEnv (vnNat.{u} (m + n)) env) ?_ ?_).mpr
      · rw [evalVar_zero_any_arith]
      · rw [evalVar_liftVar ha A (vnNat.{u} (m + n)) env, hma]
      · rw [evalVar_liftVar hb A (vnNat.{u} (m + n)) env, hnb]
    · apply (eval_succAt_any (liftVar_wellScoped ho) (bound_zero_pair d) A
        (pushEnv (vnNat.{u} (m + n)) env)).mpr
      rw [evalVar_liftVar ho A (vnNat.{u} (m + n)) env,
        evalVar_zero_any_arith, hout, ← vnNat_succ]

theorem eval_tagPairAt_iff {d : ℕ} {u rest : Var} (tag : ℕ)
    (hu : WellScopedVar d u = true) (hr : WellScopedVar d rest = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (tagPairAt u tag rest) (tagPairAt_wellScoped tag hu hr) A env ↔
      EvalVar u hu A env = ZFSet.pair (vnNat.{u} tag) (EvalVar rest hr A env) := by
  unfold tagPairAt
  dsimp only [ClassEval, Eval, andF]
  constructor
  · rintro ⟨t, htag, hpair⟩
    have ht : t = vnNat.{u} tag :=
      (eval_natEqAt_iff (bound_zero_pair d) A (pushEnv t env) tag).mp htag
    subst t
    have hpair' := (eval_isPairAt_any (liftVar_wellScoped hu) (bound_zero_pair d)
      (liftVar_wellScoped hr) A (pushEnv (vnNat.{u} tag) env)).mp hpair
    rw [evalVar_liftVar hu A (vnNat.{u} tag) env,
      evalVar_zero_any_arith, evalVar_liftVar hr A (vnNat.{u} tag) env] at hpair'
    exact hpair'
  · intro hpair
    refine ⟨vnNat.{u} tag, ?_, ?_⟩
    · apply (eval_natEqAt_iff (bound_zero_pair d) A
        (pushEnv (vnNat.{u} tag) env) tag).mpr
      rw [evalVar_zero_any_arith]
    · apply (eval_isPairAt_any (liftVar_wellScoped hu) (bound_zero_pair d)
        (liftVar_wellScoped hr) A (pushEnv (vnNat.{u} tag) env)).mpr
      rw [evalVar_liftVar hu A (vnNat.{u} tag) env,
        evalVar_zero_any_arith, evalVar_liftVar hr A (vnNat.{u} tag) env]
      exact hpair

theorem eval_tripleTagAt_iff {d : ℕ} {u a b : Var} (tag : ℕ)
    (hu : WellScopedVar d u = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (tripleTagAt u tag a b) (tripleTagAt_wellScoped tag hu ha hb) A env ↔
      EvalVar u hu A env = ZFSet.pair (vnNat.{u} tag)
        (ZFSet.pair (EvalVar a ha A env) (EvalVar b hb A env)) := by
  unfold tripleTagAt
  dsimp only [ClassEval, Eval, andF]
  constructor
  · rintro ⟨p, hpair, htag⟩
    have hp := (eval_isPairAt_any (bound_zero_pair d)
      (liftVar_wellScoped ha) (liftVar_wellScoped hb) A (pushEnv p env)).mp hpair
    rw [evalVar_zero_any_arith, evalVar_liftVar ha A p env,
      evalVar_liftVar hb A p env] at hp
    subst p
    have ht := (eval_tagPairAt_iff tag (liftVar_wellScoped hu) (bound_zero_pair d)
      A (pushEnv (ZFSet.pair (EvalVar a ha A env) (EvalVar b hb A env)) env)).mp htag
    rw [evalVar_liftVar hu A _ env, evalVar_zero_any_arith] at ht
    exact ht
  · intro h
    refine ⟨ZFSet.pair (EvalVar a ha A env) (EvalVar b hb A env), ?_, ?_⟩
    · apply (eval_isPairAt_any (bound_zero_pair d) (liftVar_wellScoped ha)
        (liftVar_wellScoped hb) A _).mpr
      rw [evalVar_zero_any_arith, evalVar_liftVar ha A _ env,
        evalVar_liftVar hb A _ env]
    · apply (eval_tagPairAt_iff tag (liftVar_wellScoped hu) (bound_zero_pair d)
        A _).mpr
      rw [evalVar_liftVar hu A _ env, evalVar_zero_any_arith]
      exact h

theorem eval_addSuccAt_nat_any {d : ℕ} {a b out : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d out = true) {h : WellScoped d (addSuccAt a b out) = true}
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) {m n : ℕ}
    (hma : EvalVar a ha A env = vnNat.{u} m)
    (hnb : EvalVar b hb A env = vnNat.{u} n) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (addSuccAt a b out) h A env ↔
      EvalVar out ho A env = vnNat.{u} (m + n + 1) := by
  have hp : h = addSuccAt_wellScoped ha hb ho := Subsingleton.elim _ _
  rw [hp]
  exact eval_addSuccAt_nat_iff ha hb ho A env hma hnb

theorem eval_tagPairAt_any {d : ℕ} {u rest : Var} (tag : ℕ)
    (hu : WellScopedVar d u = true) (hr : WellScopedVar d rest = true)
    {h : WellScoped d (tagPairAt u tag rest) = true}
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (tagPairAt u tag rest) h A env ↔
      EvalVar u hu A env = ZFSet.pair (vnNat.{u} tag) (EvalVar rest hr A env) := by
  have hp : h = tagPairAt_wellScoped tag hu hr := Subsingleton.elim _ _
  rw [hp]
  exact eval_tagPairAt_iff tag hu hr A env

theorem eval_tripleTagAt_any {d : ℕ} {u a b : Var} (tag : ℕ)
    (hu : WellScopedVar d u = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true) {h : WellScoped d (tripleTagAt u tag a b) = true}
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (tripleTagAt u tag a b) h A env ↔
      EvalVar u hu A env = ZFSet.pair (vnNat.{u} tag)
        (ZFSet.pair (EvalVar a ha A env) (EvalVar b hb A env)) := by
  have hp : h = tripleTagAt_wellScoped tag hu ha hb := Subsingleton.elim _ _
  rw [hp]
  exact eval_tripleTagAt_iff tag hu ha hb A env

theorem eval_termLenAt_any {d : ℕ} {v l : Var}
    (hv : WellScopedVar d v = true) (hl : WellScopedVar d l = true)
    {h : WellScoped d (termLenAt v l) = true} (A : ZFSet.{u})
    (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (termLenAt v l) h A env ↔
      ∃ m : ℕ, TermLen (EvalVar v hv A env) m ∧
        EvalVar l hl A env = vnNat.{u} m := by
  have hp : h = termLenAt_wellScoped hv hl := Subsingleton.elim _ _
  rw [hp]
  exact eval_termLenAt_iff hv hl A env

theorem eval_pairMemAt_any {d : ℕ} {F a b : Var}
    (hF : WellScopedVar d F = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true) {h : WellScoped d (pairMemAt F a b) = true}
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (pairMemAt F a b) h A env ↔
      ZFSet.pair (EvalVar a ha A env) (EvalVar b hb A env) ∈ EvalVar F hF A env := by
  have hp : h = pairMemAt_wellScoped hF ha hb := Subsingleton.elim _ _
  rw [hp]
  exact eval_pairMemAt_iff hF ha hb A env

/-- Semantic binary-tag clause accepted by the reverse validator. -/
def BinopClause (tag : ℕ) (u ell : ZFSet.{u}) : Prop :=
  ∃ v1 v2 : ZFSet.{u}, ∃ l1 l2 : ℕ,
    TermLen v1 l1 ∧ TermLen v2 l2 ∧
      u = ZFSet.pair (vnNat.{u} tag) (ZFSet.pair v1 v2) ∧
      ell = vnNat.{u} (l1 + l2 + 1)

/-- Semantic unary-tag clause accepted by the reverse validator. -/
def UnopClause (F : ZFSet.{u}) (tag : ℕ) (u ell : ZFSet.{u}) : Prop :=
  ∃ u1 : ZFSet.{u}, ∃ l1 : ℕ,
    ZFSet.pair u1 (vnNat.{u} l1) ∈ F ∧
      u = ZFSet.pair (vnNat.{u} tag) u1 ∧ ell = vnNat.{u} (l1 + 1)

/-- Semantic conjunction-tag clause accepted by the reverse validator. -/
def ConjClause (F : ZFSet.{u}) (u ell : ZFSet.{u}) : Prop :=
  ∃ u1 u2 : ZFSet.{u}, ∃ l1 l2 : ℕ,
    ZFSet.pair u1 (vnNat.{u} l1) ∈ F ∧ ZFSet.pair u2 (vnNat.{u} l2) ∈ F ∧
      u = ZFSet.pair (vnNat.{u} 3) (ZFSet.pair u1 u2) ∧
      ell = vnNat.{u} (l1 + l2 + 1)

theorem evalVar_push4_three {M : Type u} {d : ℕ}
    (y1 y2 y3 y4 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 4) (.b (.s (.s (.s .z)))) = true) :
    EvalVar (.b (.s (.s (.s .z)))) hv y1
      (pushEnv y4 (pushEnv y3 (pushEnv y2 (pushEnv y1 env)))) = y1 := by
  change EvalVar (liftVar (liftVar (liftVar (.b .z)))) hv y1
    (pushEnv y4 (pushEnv y3 (pushEnv y2 (pushEnv y1 env)))) = y1
  rw [evalVar_liftVar_any (liftVar_wellScoped (liftVar_wellScoped (bound_zero_pair d)))
    hv y1 y4 (pushEnv y3 (pushEnv y2 (pushEnv y1 env)))]
  rw [evalVar_liftVar_any (liftVar_wellScoped (bound_zero_pair d)) _ y1 y3
    (pushEnv y2 (pushEnv y1 env))]
  rw [evalVar_liftVar_any (bound_zero_pair d) _ y1 y2 (pushEnv y1 env)]
  exact evalVar_zero_any_arith y1 y1 env _

theorem evalVar_push4_two {M : Type u} {d : ℕ}
    (y1 y2 y3 y4 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 4) (.b (.s (.s .z))) = true) :
    EvalVar (.b (.s (.s .z))) hv y1
      (pushEnv y4 (pushEnv y3 (pushEnv y2 (pushEnv y1 env)))) = y2 := by
  change EvalVar (liftVar (liftVar (.b .z))) hv y1
    (pushEnv y4 (pushEnv y3 (pushEnv y2 (pushEnv y1 env)))) = y2
  rw [evalVar_liftVar_any (liftVar_wellScoped (bound_zero_pair (d + 1))) hv y1 y4
    (pushEnv y3 (pushEnv y2 (pushEnv y1 env)))]
  rw [evalVar_liftVar_any (bound_zero_pair (d + 1)) _ y1 y3
    (pushEnv y2 (pushEnv y1 env))]
  exact evalVar_zero_any_arith y1 y2 (pushEnv y1 env) _

theorem evalVar_push4_one {M : Type u} {d : ℕ}
    (y1 y2 y3 y4 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 4) (.b (.s .z)) = true) :
    EvalVar (.b (.s .z)) hv y1
      (pushEnv y4 (pushEnv y3 (pushEnv y2 (pushEnv y1 env)))) = y3 :=
  evalVar_one_any_arith y1 y4 y3 (pushEnv y2 (pushEnv y1 env)) hv

theorem evalVar_push4_zero {M : Type u} {d : ℕ}
    (y1 y2 y3 y4 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 4) (.b .z) = true) :
    EvalVar (.b .z) hv y1
      (pushEnv y4 (pushEnv y3 (pushEnv y2 (pushEnv y1 env)))) = y4 :=
  evalVar_zero_any_arith y1 y4 (pushEnv y3 (pushEnv y2 (pushEnv y1 env))) hv

theorem eval_binopClauseAt_forward {d : ℕ} {u ell : Var} (tag : ℕ)
    (hu : WellScopedVar d u = true) (hl : WellScopedVar d ell = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (binopClauseAt tag u ell) (binopClauseAt_wellScoped tag hu hl) A env →
      BinopClause tag (EvalVar u hu A env) (EvalVar ell hl A env) := by
  unfold binopClauseAt
  dsimp only [ClassEval, Eval, andF]
  rintro ⟨v1, v2, l1, l2, hT1, hT2, hshape, hadd⟩
  let E4 : Fin (d + 4) → ZFSet.{u} :=
    pushEnv l2 (pushEnv l1 (pushEnv v2 (pushEnv v1 env)))
  let hb0 : WellScopedVar (d + 4) (.b .z) = true :=
    bound_of_lt (d := d + 4) (k := 0) (by omega)
  let hb1 : WellScopedVar (d + 4) (.b (.s .z)) = true :=
    bound_of_lt (d := d + 4) (k := 1) (by omega)
  let hb2 : WellScopedVar (d + 4) (.b (.s (.s .z))) = true :=
    bound_of_lt (d := d + 4) (k := 2) (by omega)
  let hb3 : WellScopedVar (d + 4) (.b (.s (.s (.s .z)))) = true :=
    bound_of_lt (d := d + 4) (k := 3) (by omega)
  have hv1 : EvalVar (.b (.s (.s (.s .z)))) hb3 A E4 = v1 :=
    evalVar_push4_three v1 v2 l1 l2 env hb3
  have hv2 : EvalVar (.b (.s (.s .z))) hb2 A E4 = v2 :=
    evalVar_push4_two v1 v2 l1 l2 env hb2
  have hl1v : EvalVar (.b (.s .z)) hb1 A E4 = l1 :=
    evalVar_push4_one v1 v2 l1 l2 env hb1
  have hl2v : EvalVar (.b .z) hb0 A E4 = l2 :=
    evalVar_push4_zero v1 v2 l1 l2 env hb0
  have ht1 := (eval_termLenAt_any hb3 hb1 A E4).mp hT1
  rw [hv1, hl1v] at ht1
  rcases ht1 with ⟨m1, hm1, hml1⟩
  have ht2 := (eval_termLenAt_any hb2 hb0 A E4).mp hT2
  rw [hv2, hl2v] at ht2
  rcases ht2 with ⟨m2, hm2, hml2⟩
  have hs := (eval_tripleTagAt_any tag (liftVarPow_wellScoped hu 4) hb3 hb2 A E4).mp hshape
  rw [evalVar_liftVarPow4_any hu _ A v1 v2 l1 l2 env, hv1, hv2] at hs
  have ha := (eval_addSuccAt_nat_any hb1 hb0 (liftVarPow_wellScoped hl 4) A E4
    hml1 hml2).mp hadd
  rw [evalVar_liftVarPow4_any hl _ A v1 v2 l1 l2 env] at ha
  exact ⟨v1, v2, m1, m2, hm1, hm2, hs, ha⟩

theorem eval_binopClauseAt_complete {d : ℕ} {u ell : Var} (tag : ℕ)
    (hu : WellScopedVar d u = true) (hl : WellScopedVar d ell = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u})
    (hC : BinopClause tag (EvalVar u hu A env) (EvalVar ell hl A env)) :
    ClassEval (binopClauseAt tag u ell) (binopClauseAt_wellScoped tag hu hl) A env := by
  unfold binopClauseAt
  dsimp only [ClassEval, Eval, andF]
  rcases hC with ⟨v1, v2, m1, m2, hm1, hm2, hs, hell⟩
  let E4 : Fin (d + 4) → ZFSet.{u} :=
    pushEnv (vnNat.{u} m2) (pushEnv (vnNat.{u} m1)
      (pushEnv v2 (pushEnv v1 env)))
  let hb0 : WellScopedVar (d + 4) (.b .z) = true :=
    bound_of_lt (d := d + 4) (k := 0) (by omega)
  let hb1 : WellScopedVar (d + 4) (.b (.s .z)) = true :=
    bound_of_lt (d := d + 4) (k := 1) (by omega)
  let hb2 : WellScopedVar (d + 4) (.b (.s (.s .z))) = true :=
    bound_of_lt (d := d + 4) (k := 2) (by omega)
  let hb3 : WellScopedVar (d + 4) (.b (.s (.s (.s .z)))) = true :=
    bound_of_lt (d := d + 4) (k := 3) (by omega)
  have hv1 : EvalVar (.b (.s (.s (.s .z)))) hb3 A E4 = v1 :=
    evalVar_push4_three v1 v2 (vnNat.{u} m1) (vnNat.{u} m2) env hb3
  have hv2 : EvalVar (.b (.s (.s .z))) hb2 A E4 = v2 :=
    evalVar_push4_two v1 v2 (vnNat.{u} m1) (vnNat.{u} m2) env hb2
  have hl1v : EvalVar (.b (.s .z)) hb1 A E4 = vnNat.{u} m1 :=
    evalVar_push4_one v1 v2 (vnNat.{u} m1) (vnNat.{u} m2) env hb1
  have hl2v : EvalVar (.b .z) hb0 A E4 = vnNat.{u} m2 :=
    evalVar_push4_zero v1 v2 (vnNat.{u} m1) (vnNat.{u} m2) env hb0
  refine ⟨v1, v2, vnNat.{u} m1, vnNat.{u} m2, ?_, ?_, ?_, ?_⟩
  · rw [eval_termLenAt_any hb3 hb1 A E4, hv1, hl1v]
    exact ⟨m1, hm1, rfl⟩
  · rw [eval_termLenAt_any hb2 hb0 A E4, hv2, hl2v]
    exact ⟨m2, hm2, rfl⟩
  · rw [eval_tripleTagAt_any tag (liftVarPow_wellScoped hu 4) hb3 hb2 A E4]
    rw [evalVar_liftVarPow4_any hu _ A v1 v2 (vnNat.{u} m1) (vnNat.{u} m2) env,
      hv1, hv2]
    exact hs
  · rw [eval_addSuccAt_nat_any hb1 hb0 (liftVarPow_wellScoped hl 4) A E4 hl1v hl2v]
    rw [evalVar_liftVarPow4_any hl _ A v1 v2 (vnNat.{u} m1) (vnNat.{u} m2) env]
    exact hell

theorem eval_binopClauseAt_iff {d : ℕ} {u ell : Var} (tag : ℕ)
    (hu : WellScopedVar d u = true) (hl : WellScopedVar d ell = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (binopClauseAt tag u ell) (binopClauseAt_wellScoped tag hu hl) A env ↔
      BinopClause tag (EvalVar u hu A env) (EvalVar ell hl A env) :=
  ⟨eval_binopClauseAt_forward tag hu hl A env,
    eval_binopClauseAt_complete tag hu hl A env⟩

theorem eval_unopClauseAt_iff {d : ℕ} {F u ell : Var} (tag : ℕ)
    (hF : WellScopedVar d F = true) (hu : WellScopedVar d u = true)
    (hl : WellScopedVar d ell = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (unopClauseAt tag F u ell) (unopClauseAt_wellScoped tag hF hu hl) A env ↔
      UnopClause (EvalVar F hF A env) tag (EvalVar u hu A env)
        (EvalVar ell hl A env) := by
  unfold unopClauseAt
  dsimp only [ClassEval, Eval, andF]
  constructor
  · rintro ⟨u1, l1, hlFin, hMem, hSucc, hTag⟩
    have hb0 : WellScopedVar (d + 2) (.b .z) = true := bound_zero_pair (d + 1)
    have hfm := (eval_isFiniteOrdAt_any (h := isFiniteOrdAt_wellScoped hb0)
      hb0 A (pushEnv l1 (pushEnv u1 env))).mp hlFin
    rw [evalVar_zero_any_arith A l1 (pushEnv u1 env) _] at hfm
    rcases hfm with ⟨m, hm⟩
    subst l1
    let E2 : Fin (d + 2) → ZFSet.{u} := pushEnv (vnNat.{u} m) (pushEnv u1 env)
    have hu1 : EvalVar (.b (.s .z)) (bound_one_scoped d) A E2 = u1 :=
      evalVar_one_any_arith A (vnNat.{u} m) u1 env _
    have hl1 : EvalVar (.b .z) (bound_zero_pair (d + 1)) A E2 = vnNat.{u} m :=
      evalVar_zero_any_arith A (vnNat.{u} m) (pushEnv u1 env) _
    have hm' := (eval_pairMemAt_any (liftVar_wellScoped (liftVar_wellScoped hF))
      (bound_one_scoped d) (bound_zero_pair (d + 1)) A E2).mp hMem
    rw [hu1, hl1, evalVar_lift2_any_arith hF _ A u1 (vnNat.{u} m) env] at hm'
    have hs := (eval_succAt_any (liftVar_wellScoped (liftVar_wellScoped hl))
      (bound_zero_pair (d + 1)) A E2).mp hSucc
    rw [evalVar_lift2_any_arith hl _ A u1 (vnNat.{u} m) env, hl1] at hs
    have hel : EvalVar ell hl A env = vnNat.{u} (m + 1) := by
      rw [hs, ← vnNat_succ]
    have ht := (eval_tagPairAt_any tag (liftVar_wellScoped (liftVar_wellScoped hu))
      (bound_one_scoped d) A E2).mp hTag
    rw [hu1, evalVar_lift2_any_arith hu _ A u1 (vnNat.{u} m) env] at ht
    exact ⟨u1, m, hm', ht, hel⟩
  · rintro ⟨u1, l1, hMem, hshape, hell⟩
    let E2 : Fin (d + 2) → ZFSet.{u} := pushEnv (vnNat.{u} l1) (pushEnv u1 env)
    have hu1 : EvalVar (.b (.s .z)) (bound_one_scoped d) A E2 = u1 :=
      evalVar_one_any_arith A (vnNat.{u} l1) u1 env _
    have hl1 : EvalVar (.b .z) (bound_zero_pair (d + 1)) A E2 = vnNat.{u} l1 :=
      evalVar_zero_any_arith A (vnNat.{u} l1) (pushEnv u1 env) _
    refine ⟨u1, vnNat.{u} l1, ?_, ?_, ?_, ?_⟩
    · rw [eval_isFiniteOrdAt_any (bound_zero_pair (d + 1)) A E2]
      exact ⟨l1, hl1⟩
    · rw [eval_pairMemAt_any (liftVar_wellScoped (liftVar_wellScoped hF))
        (bound_one_scoped d) (bound_zero_pair (d + 1)) A E2]
      rw [hu1, hl1, evalVar_lift2_any_arith hF _ A u1 (vnNat.{u} l1) env]
      exact hMem
    · rw [eval_succAt_any (liftVar_wellScoped (liftVar_wellScoped hl))
        (bound_zero_pair (d + 1)) A E2]
      rw [evalVar_lift2_any_arith hl _ A u1 (vnNat.{u} l1) env, hl1, hell, ← vnNat_succ]
    · rw [eval_tagPairAt_any tag (liftVar_wellScoped (liftVar_wellScoped hu))
        (bound_one_scoped d) A E2]
      rw [hu1, evalVar_lift2_any_arith hu _ A u1 (vnNat.{u} l1) env]
      exact hshape
theorem eval_conjClauseAt_forward {d : ℕ} {F u ell : Var}
    (hF : WellScopedVar d F = true) (hu : WellScopedVar d u = true)
    (hl : WellScopedVar d ell = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (conjClauseAt F u ell) (conjClauseAt_wellScoped hF hu hl) A env →
      ConjClause (EvalVar F hF A env) (EvalVar u hu A env)
        (EvalVar ell hl A env) := by
  unfold conjClauseAt
  dsimp only [ClassEval, Eval, andF]
  rintro ⟨u1, u2, l1, l2, hfin1, hfin2, hmem1, hmem2, hshape, hadd⟩
  let hb0 : WellScopedVar (d + 4) (.b .z) = true :=
    bound_of_lt (d := d + 4) (k := 0) (by omega)
  let hb1 : WellScopedVar (d + 4) (.b (.s .z)) = true :=
    bound_of_lt (d := d + 4) (k := 1) (by omega)
  let hb2 : WellScopedVar (d + 4) (.b (.s (.s .z))) = true :=
    bound_of_lt (d := d + 4) (k := 2) (by omega)
  let hb3 : WellScopedVar (d + 4) (.b (.s (.s (.s .z)))) = true :=
    bound_of_lt (d := d + 4) (k := 3) (by omega)
  have hl1raw : EvalVar (.b (.s .z)) hb1 A
      (pushEnv l2 (pushEnv l1 (pushEnv u2 (pushEnv u1 env)))) = l1 :=
    evalVar_push4_one u1 u2 l1 l2 env hb1
  have hf1 := (eval_isFiniteOrdAt_any (h := isFiniteOrdAt_wellScoped hb1)
    hb1 A (pushEnv l2 (pushEnv l1 (pushEnv u2 (pushEnv u1 env))))).mp hfin1
  rw [hl1raw] at hf1
  rcases hf1 with ⟨m1, hm1⟩
  have hl2raw : EvalVar (.b .z) hb0 A
      (pushEnv l2 (pushEnv l1 (pushEnv u2 (pushEnv u1 env)))) = l2 :=
    evalVar_push4_zero u1 u2 l1 l2 env hb0
  have hf2 := (eval_isFiniteOrdAt_any (h := isFiniteOrdAt_wellScoped hb0)
    hb0 A (pushEnv l2 (pushEnv l1 (pushEnv u2 (pushEnv u1 env))))).mp hfin2
  rw [hl2raw] at hf2
  rcases hf2 with ⟨m2, hm2⟩
  subst l1
  subst l2
  let E4 : Fin (d + 4) → ZFSet.{u} :=
    pushEnv (vnNat.{u} m2) (pushEnv (vnNat.{u} m1) (pushEnv u2 (pushEnv u1 env)))
  have hv1 : EvalVar (.b (.s (.s (.s .z)))) hb3 A E4 = u1 :=
    evalVar_push4_three u1 u2 (vnNat.{u} m1) (vnNat.{u} m2) env hb3
  have hv2 : EvalVar (.b (.s (.s .z))) hb2 A E4 = u2 :=
    evalVar_push4_two u1 u2 (vnNat.{u} m1) (vnNat.{u} m2) env hb2
  have hl1v : EvalVar (.b (.s .z)) hb1 A E4 = vnNat.{u} m1 :=
    evalVar_push4_one u1 u2 (vnNat.{u} m1) (vnNat.{u} m2) env hb1
  have hl2v : EvalVar (.b .z) hb0 A E4 = vnNat.{u} m2 :=
    evalVar_push4_zero u1 u2 (vnNat.{u} m1) (vnNat.{u} m2) env hb0
  have hm1' := (eval_pairMemAt_any (liftVarPow_wellScoped hF 4)
    hb3 hb1 A E4).mp hmem1
  rw [evalVar_liftVarPow4_any hF _ A u1 u2 (vnNat.{u} m1) (vnNat.{u} m2) env,
    hv1, hl1v] at hm1'
  have hm2' := (eval_pairMemAt_any (liftVarPow_wellScoped hF 4)
    hb2 hb0 A E4).mp hmem2
  rw [evalVar_liftVarPow4_any hF _ A u1 u2 (vnNat.{u} m1) (vnNat.{u} m2) env,
    hv2, hl2v] at hm2'
  have hs := (eval_tripleTagAt_any 3 (liftVarPow_wellScoped hu 4)
    hb3 hb2 A E4).mp hshape
  rw [evalVar_liftVarPow4_any hu _ A u1 u2 (vnNat.{u} m1) (vnNat.{u} m2) env,
    hv1, hv2] at hs
  have ha := (eval_addSuccAt_nat_any hb1 hb0 (liftVarPow_wellScoped hl 4)
    A E4 hl1v hl2v).mp hadd
  rw [evalVar_liftVarPow4_any hl _ A u1 u2 (vnNat.{u} m1) (vnNat.{u} m2) env] at ha
  exact ⟨u1, u2, m1, m2, hm1', hm2', hs, ha⟩
theorem eval_conjClauseAt_complete {d : ℕ} {F u ell : Var}
    (hF : WellScopedVar d F = true) (hu : WellScopedVar d u = true)
    (hl : WellScopedVar d ell = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u})
    (hC : ConjClause (EvalVar F hF A env) (EvalVar u hu A env)
      (EvalVar ell hl A env)) :
    ClassEval (conjClauseAt F u ell) (conjClauseAt_wellScoped hF hu hl) A env := by
  unfold conjClauseAt
  dsimp only [ClassEval, Eval, andF]
  rcases hC with ⟨u1, u2, m1, m2, hMem1, hMem2, hs, hell⟩
  let E4 : Fin (d + 4) → ZFSet.{u} :=
    pushEnv (vnNat.{u} m2) (pushEnv (vnNat.{u} m1)
      (pushEnv u2 (pushEnv u1 env)))
  let hb0 : WellScopedVar (d + 4) (.b .z) = true :=
    bound_of_lt (d := d + 4) (k := 0) (by omega)
  let hb1 : WellScopedVar (d + 4) (.b (.s .z)) = true :=
    bound_of_lt (d := d + 4) (k := 1) (by omega)
  let hb2 : WellScopedVar (d + 4) (.b (.s (.s .z))) = true :=
    bound_of_lt (d := d + 4) (k := 2) (by omega)
  let hb3 : WellScopedVar (d + 4) (.b (.s (.s (.s .z)))) = true :=
    bound_of_lt (d := d + 4) (k := 3) (by omega)
  have hv1 : EvalVar (.b (.s (.s (.s .z)))) hb3 A E4 = u1 :=
    evalVar_push4_three u1 u2 (vnNat.{u} m1) (vnNat.{u} m2) env hb3
  have hv2 : EvalVar (.b (.s (.s .z))) hb2 A E4 = u2 :=
    evalVar_push4_two u1 u2 (vnNat.{u} m1) (vnNat.{u} m2) env hb2
  have hl1v : EvalVar (.b (.s .z)) hb1 A E4 = vnNat.{u} m1 :=
    evalVar_push4_one u1 u2 (vnNat.{u} m1) (vnNat.{u} m2) env hb1
  have hl2v : EvalVar (.b .z) hb0 A E4 = vnNat.{u} m2 :=
    evalVar_push4_zero u1 u2 (vnNat.{u} m1) (vnNat.{u} m2) env hb0
  refine ⟨u1, u2, vnNat.{u} m1, vnNat.{u} m2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eval_isFiniteOrdAt_any hb1 A E4]
    exact ⟨m1, hl1v⟩
  · rw [eval_isFiniteOrdAt_any hb0 A E4]
    exact ⟨m2, hl2v⟩
  · rw [eval_pairMemAt_any (liftVarPow_wellScoped hF 4) hb3 hb1 A E4]
    rw [evalVar_liftVarPow4_any hF _ A u1 u2 (vnNat.{u} m1) (vnNat.{u} m2) env,
      hv1, hl1v]
    exact hMem1
  · rw [eval_pairMemAt_any (liftVarPow_wellScoped hF 4) hb2 hb0 A E4]
    rw [evalVar_liftVarPow4_any hF _ A u1 u2 (vnNat.{u} m1) (vnNat.{u} m2) env,
      hv2, hl2v]
    exact hMem2
  · rw [eval_tripleTagAt_any 3 (liftVarPow_wellScoped hu 4) hb3 hb2 A E4]
    rw [evalVar_liftVarPow4_any hu _ A u1 u2 (vnNat.{u} m1) (vnNat.{u} m2) env,
      hv1, hv2]
    exact hs
  · rw [eval_addSuccAt_nat_any hb1 hb0 (liftVarPow_wellScoped hl 4) A E4 hl1v hl2v]
    rw [evalVar_liftVarPow4_any hl _ A u1 u2 (vnNat.{u} m1) (vnNat.{u} m2) env]
    exact hell

theorem eval_conjClauseAt_iff {d : ℕ} {F u ell : Var}
    (hF : WellScopedVar d F = true) (hu : WellScopedVar d u = true)
    (hl : WellScopedVar d ell = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (conjClauseAt F u ell) (conjClauseAt_wellScoped hF hu hl) A env ↔
      ConjClause (EvalVar F hF A env) (EvalVar u hu A env)
        (EvalVar ell hl A env) :=
  ⟨eval_conjClauseAt_forward hF hu hl A env,
    eval_conjClauseAt_complete hF hu hl A env⟩

theorem eval_binopClauseAt_any {d : ℕ} {u ell : Var} (tag : ℕ)
    (hu : WellScopedVar d u = true) (hl : WellScopedVar d ell = true)
    {h : WellScoped d (binopClauseAt tag u ell) = true}
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (binopClauseAt tag u ell) h A env ↔
      BinopClause tag (EvalVar u hu A env) (EvalVar ell hl A env) := by
  have hp : h = binopClauseAt_wellScoped tag hu hl := Subsingleton.elim _ _
  rw [hp]
  exact eval_binopClauseAt_iff tag hu hl A env

theorem eval_unopClauseAt_any {d : ℕ} {F u ell : Var} (tag : ℕ)
    (hF : WellScopedVar d F = true) (hu : WellScopedVar d u = true)
    (hl : WellScopedVar d ell = true)
    {h : WellScoped d (unopClauseAt tag F u ell) = true}
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (unopClauseAt tag F u ell) h A env ↔
      UnopClause (EvalVar F hF A env) tag (EvalVar u hu A env)
        (EvalVar ell hl A env) := by
  have hp : h = unopClauseAt_wellScoped tag hF hu hl := Subsingleton.elim _ _
  rw [hp]
  exact eval_unopClauseAt_iff tag hF hu hl A env

theorem eval_conjClauseAt_any {d : ℕ} {F u ell : Var}
    (hF : WellScopedVar d F = true) (hu : WellScopedVar d u = true)
    (hl : WellScopedVar d ell = true)
    {h : WellScoped d (conjClauseAt F u ell) = true}
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (conjClauseAt F u ell) h A env ↔
      ConjClause (EvalVar F hF A env) (EvalVar u hu A env)
        (EvalVar ell hl A env) := by
  have hp : h = conjClauseAt_wellScoped hF hu hl := Subsingleton.elim _ _
  rw [hp]
  exact eval_conjClauseAt_iff hF hu hl A env

def astEntryClauseAt (F u ell : Var) : Formula :=
  orF (binopClauseAt 0 u ell)
    (orF (binopClauseAt 1 u ell)
      (orF (binopClauseAt 5 u ell)
        (orF (unopClauseAt 2 F u ell)
          (orF (unopClauseAt 4 F u ell) (conjClauseAt F u ell)))))

theorem astEntryClauseAt_wellScoped {d : ℕ} {F u ell : Var}
    (hF : WellScopedVar d F = true) (hu : WellScopedVar d u = true)
    (hl : WellScopedVar d ell = true) :
    WellScoped d (astEntryClauseAt F u ell) = true := by
  unfold astEntryClauseAt
  apply orF_wellScoped
  · exact binopClauseAt_wellScoped 0 hu hl
  apply orF_wellScoped
  · exact binopClauseAt_wellScoped 1 hu hl
  apply orF_wellScoped
  · exact binopClauseAt_wellScoped 5 hu hl
  apply orF_wellScoped
  · exact unopClauseAt_wellScoped 2 hF hu hl
  apply orF_wellScoped
  · exact unopClauseAt_wellScoped 4 hF hu hl
  · exact conjClauseAt_wellScoped hF hu hl

def astEntriesAt (F n : Var) : Formula :=
  allF (impF (.m (.b .z) (liftVar F))
    (.q (.q
      (andF (ordLeAt (.b .z) (liftVarPow 3 n))
        (andF (isPairAt (liftVarPow 2 (.b .z)) (.b (.s .z)) (.b .z))
          (astEntryClauseAt (liftVarPow 3 F) (.b (.s .z)) (.b .z)))))))

theorem astEntriesAt_wellScoped {d : ℕ} {F n : Var}
    (hF : WellScopedVar d F = true) (hn : WellScopedVar d n = true) :
    WellScoped d (astEntriesAt F n) = true := by
  unfold astEntriesAt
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
  · exact astEntryClauseAt_wellScoped (liftVarPow_wellScoped hF 3)
      (bound_of_lt (d := d + 3) (k := 1) (by omega))
      (bound_zero_pair (d + 2))

def astRootAt (a F n : Var) : Formula :=
  .q (andF (ordLeAt (.b .z) (liftVar n))
    (pairMemAt (liftVar F) (liftVar a) (.b .z)))

theorem astRootAt_wellScoped {d : ℕ} {a F n : Var}
    (ha : WellScopedVar d a = true) (hF : WellScopedVar d F = true)
    (hn : WellScopedVar d n = true) :
    WellScoped d (astRootAt a F n) = true := by
  unfold astRootAt
  apply q_ws_arith
  apply andF_wellScoped
  · exact ordLeAt_wellScoped (bound_zero_pair d) (liftVar_wellScoped hn)
  · exact pairMemAt_wellScoped (liftVar_wellScoped hF) (liftVar_wellScoped ha)
      (bound_zero_pair d)

/-- Reverse-checked table formula saying that `a` has syntax length at most `n`. -/
def astLenLeAt (aVar nVar : Var) : Formula :=
  andF (isFiniteOrdAt nVar)
    (.q (andF (astEntriesAt (.b .z) (liftVar nVar))
      (astRootAt (liftVar aVar) (.b .z) (liftVar nVar))))

theorem astLenLeAt_wellScoped {d : ℕ} {aVar nVar : Var}
    (ha : WellScopedVar d aVar = true) (hn : WellScopedVar d nVar = true) :
    WellScoped d (astLenLeAt aVar nVar) = true := by
  unfold astLenLeAt
  apply andF_wellScoped
  · exact isFiniteOrdAt_wellScoped hn
  · apply q_ws_arith
    apply andF_wellScoped
    · exact astEntriesAt_wellScoped (bound_zero_pair d)
        (liftVar_wellScoped hn)
    · exact astRootAt_wellScoped (liftVar_wellScoped ha) (bound_zero_pair d)
        (liftVar_wellScoped hn)

def EntryClauseProp (F u ell : ZFSet.{u}) : Prop :=
  BinopClause 0 u ell ∨ BinopClause 1 u ell ∨ BinopClause 5 u ell ∨
    UnopClause F 2 u ell ∨ UnopClause F 4 u ell ∨ ConjClause F u ell

theorem eval_astEntryClauseAt_iff {d : ℕ} {F u ell : Var}
    (hF : WellScopedVar d F = true) (hu : WellScopedVar d u = true)
    (hl : WellScopedVar d ell = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (astEntryClauseAt F u ell)
        (astEntryClauseAt_wellScoped hF hu hl) A env ↔
      EntryClauseProp (EvalVar F hF A env) (EvalVar u hu A env)
        (EvalVar ell hl A env) := by
  unfold astEntryClauseAt
  let hb0 : WellScoped d (binopClauseAt 0 u ell) = true :=
    binopClauseAt_wellScoped 0 hu hl
  let hb1 : WellScoped d (binopClauseAt 1 u ell) = true :=
    binopClauseAt_wellScoped 1 hu hl
  let hb5 : WellScoped d (binopClauseAt 5 u ell) = true :=
    binopClauseAt_wellScoped 5 hu hl
  let hu2 : WellScoped d (unopClauseAt 2 F u ell) = true :=
    unopClauseAt_wellScoped 2 hF hu hl
  let hu4 : WellScoped d (unopClauseAt 4 F u ell) = true :=
    unopClauseAt_wellScoped 4 hF hu hl
  let hc : WellScoped d (conjClauseAt F u ell) = true :=
    conjClauseAt_wellScoped hF hu hl
  let hr5 := orF_wellScoped hu4 hc
  let hr4 := orF_wellScoped hu2 hr5
  let hr3 := orF_wellScoped hb5 hr4
  let hr2 := orF_wellScoped hb1 hr3
  let hr1 := orF_wellScoped hb0 hr2
  change Eval (fun x y : ZFSet.{u} => x ∈ y)
    (orF (binopClauseAt 0 u ell)
      (orF (binopClauseAt 1 u ell)
        (orF (binopClauseAt 5 u ell)
          (orF (unopClauseAt 2 F u ell)
            (orF (unopClauseAt 4 F u ell) (conjClauseAt F u ell))))))
    hr1 A env ↔ EntryClauseProp (EvalVar F hF A env) (EvalVar u hu A env)
      (EvalVar ell hl A env)
  rw [eval_orF_any (fun x y : ZFSet.{u} => x ∈ y)]
  rw [eval_binopClauseAt_any 0 hu hl A env]
  rw [eval_orF_any (fun x y : ZFSet.{u} => x ∈ y)]
  rw [eval_binopClauseAt_any 1 hu hl A env]
  rw [eval_orF_any (fun x y : ZFSet.{u} => x ∈ y)]
  rw [eval_binopClauseAt_any 5 hu hl A env]
  rw [eval_orF_any (fun x y : ZFSet.{u} => x ∈ y)]
  rw [eval_unopClauseAt_any 2 hF hu hl A env]
  rw [eval_orF_any (fun x y : ZFSet.{u} => x ∈ y)]
  rw [eval_unopClauseAt_any 4 hF hu hl A env]
  rw [eval_conjClauseAt_any hF hu hl A env]
  rfl

/-- A numeral table entry passes every reverse synthetic-length check. -/
def EntryValid (n : ℕ) (F e : ZFSet.{u}) : Prop :=
  ∃ u : ZFSet.{u}, ∃ ell : ℕ, ell ≤ n ∧
    e = ZFSet.pair u (vnNat.{u} ell) ∧
      EntryClauseProp F u (vnNat.{u} ell)

/-- The root syntax tree has a certified length at most `n`. -/
def RootValid (a : ZFSet.{u}) (n : ℕ) (F : ZFSet.{u}) : Prop :=
  ∃ ell : ℕ, ell ≤ n ∧ ZFSet.pair a (vnNat.{u} ell) ∈ F

/-- Semantic reverse-validated length table for an arbitrary root set. -/
def AstLenLeTable (a : ZFSet.{u}) (n : ℕ) : Prop :=
  ∃ F : ZFSet.{u}, (∀ e : ZFSet.{u}, e ∈ F → EntryValid.{u} n F e) ∧
    RootValid.{u} a n F

theorem eval_astRootAt_iff {d : ℕ} {a F n : Var}
    (ha : WellScopedVar d a = true) (hF : WellScopedVar d F = true)
    (hn : WellScopedVar d n = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) {n0 : ℕ}
    (hnv : EvalVar n hn A env = vnNat.{u} n0) :
    ClassEval (astRootAt a F n) (astRootAt_wellScoped ha hF hn) A env ↔
      RootValid (EvalVar a ha A env) n0 (EvalVar F hF A env) := by
  unfold astRootAt
  dsimp only [ClassEval, Eval, andF]
  constructor
  · rintro ⟨ellVal, hle, hmem⟩
    let E1 : Fin (d + 1) → ZFSet.{u} := pushEnv ellVal env
    have hnv1 : EvalVar (liftVar n) (liftVar_wellScoped hn) A E1 = vnNat.{u} n0 := by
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
      · rw [evalVar_liftVar hn A (vnNat.{u} m) env,
          hnv]
    · apply (eval_pairMemAt_any (liftVar_wellScoped hF)
        (liftVar_wellScoped ha) (bound_zero_pair d) A
        (pushEnv (vnNat.{u} m) env)).mpr
      rw [evalVar_liftVar hF A (vnNat.{u} m) env,
        evalVar_liftVar ha A (vnNat.{u} m) env,
        evalVar_zero_any_arith]
      exact hmem

theorem eval_astEntriesAt_forward {d : ℕ} {F n : Var}
    (hF : WellScopedVar d F = true) (hn : WellScopedVar d n = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) {n0 : ℕ}
    (hnv : EvalVar n hn A env = vnNat.{u} n0) :
    ClassEval (astEntriesAt F n) (astEntriesAt_wellScoped hF hn) A env →
      ∀ e : ZFSet.{u}, e ∈ EvalVar F hF A env → EntryValid.{u} n0
        (EvalVar F hF A env) e := by
  unfold astEntriesAt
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
        (astEntryClauseAt (liftVarPow 3 F) (.b (.s .z)) (.b .z)))))
  have hψ : WellScoped (d + 1) ψ = true := by
    dsimp only [ψ]
    apply q_ws_arith
    apply q_ws_arith
    apply andF_wellScoped
    · exact ordLeAt_wellScoped (bound_zero_pair (d + 2))
        (liftVarPow_wellScoped hn 3)
    apply andF_wellScoped
    · exact isPairAt_wellScoped hbE hb1 hb0
    · exact astEntryClauseAt_wellScoped (liftVarPow_wellScoped hF 3) hb1 hb0
  have hbody : Eval (fun x y : ZFSet.{u} => x ∈ y) ψ hψ A E1 := by
    apply (eval_impF_any (fun p q : ZFSet.{u} => p ∈ q) A E1).mp (hAll e)
    change EvalVar (.b .z) _ A E1 ∈ EvalVar (liftVar F) _ A E1
    rw [evalVar_zero_any_arith, evalVar_liftVar hF A e env]
    exact he
  dsimp only [ψ, ClassEval, Eval, andF] at hbody
  rcases hbody with ⟨uVal, ellVal, hle, hpair, hcl⟩
  have hEllRaw : EvalVar (.b .z) hb0 A (pushEnv ellVal (pushEnv uVal E1)) = ellVal :=
    evalVar_zero_any_arith A ellVal (pushEnv uVal E1) hb0
  have hn3Raw : EvalVar (liftVarPow 3 n) (liftVarPow_wellScoped hn 3) A
      (pushEnv ellVal (pushEnv uVal E1)) = vnNat.{u} n0 := by
    rw [evalVar_liftVarPow3_any hn _ A e uVal ellVal env]
    exact hnv
  have hle' := (eval_ordLeAt_exists hb0 (liftVarPow_wellScoped hn 3)
    A (pushEnv ellVal (pushEnv uVal E1)) hn3Raw).mp hle
  rcases hle' with ⟨m, hm, hmn⟩
  rw [hEllRaw] at hm
  subst ellVal
  let E2 : Fin (d + 2) → ZFSet.{u} := pushEnv uVal E1
  let E3 : Fin (d + 3) → ZFSet.{u} := pushEnv (vnNat.{u} m) E2
  have hU : EvalVar (.b (.s .z)) hb1 A E3 = uVal :=
    evalVar_one_any_arith A (vnNat.{u} m) uVal E1 _
  have hEll : EvalVar (.b .z) hb0 A E3 = vnNat.{u} m :=
    evalVar_zero_any_arith A (vnNat.{u} m) E2 _
  have hEv : EvalVar (liftVarPow 2 (.b .z)) hbE A E3 = e := by
    dsimp only [E3, E2]
    rw [evalVar_liftVarPow2_any (d := d + 1) (v := .b .z)
      (bound_zero_pair d) hbE A uVal (vnNat.{u} m) E1]
    exact evalVar_zero_any_arith A e env _
  have hn3 : EvalVar (liftVarPow 3 n) (liftVarPow_wellScoped hn 3) A E3 =
      vnNat.{u} n0 := by
    dsimp only [E3, E2]
    rw [evalVar_liftVarPow3_any hn _ A e uVal (vnNat.{u} m) env]
    exact hnv
  have hF3 : EvalVar (liftVarPow 3 F) (liftVarPow_wellScoped hF 3) A E3 =
      EvalVar F hF A env := by
    dsimp only [E3, E2]
    exact evalVar_liftVarPow3_any hF _ A e uVal (vnNat.{u} m) env
  have hpair' := (eval_isPairAt_any hbE hb1 hb0 A E3).mp hpair
  rw [hEv, hU, hEll] at hpair'
  have hcl' := (eval_astEntryClauseAt_iff (liftVarPow_wellScoped hF 3)
    hb1 hb0 A E3).mp hcl
  rw [hF3, hU, hEll] at hcl'
  exact ⟨uVal, m, hmn, hpair', hcl'⟩
theorem eval_astEntriesAt_complete {d : ℕ} {F n : Var}
    (hF : WellScopedVar d F = true) (hn : WellScopedVar d n = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) {n0 : ℕ}
    (hnv : EvalVar n hn A env = vnNat.{u} n0)
    (h : ∀ e : ZFSet.{u}, e ∈ EvalVar F hF A env → EntryValid.{u} n0
      (EvalVar F hF A env) e) :
    ClassEval (astEntriesAt F n) (astEntriesAt_wellScoped hF hn) A env := by
  unfold astEntriesAt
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
        (astEntryClauseAt (liftVarPow 3 F) (.b (.s .z)) (.b .z)))))
  have hψ : WellScoped (d + 1) ψ = true := by
    dsimp only [ψ]
    apply q_ws_arith
    apply q_ws_arith
    apply andF_wellScoped
    · exact ordLeAt_wellScoped (bound_zero_pair (d + 2))
        (liftVarPow_wellScoped hn 3)
    apply andF_wellScoped
    · exact isPairAt_wellScoped hbE hb1 hb0
    · exact astEntryClauseAt_wellScoped (liftVarPow_wellScoped hF 3) hb1 hb0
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
  · apply (eval_astEntryClauseAt_iff (liftVarPow_wellScoped hF 3) hb1 hb0 A E3).mpr
    rw [hF3, hU, hEll]
    exact hcl

theorem eval_astEntriesAt_iff {d : ℕ} {F n : Var}
    (hF : WellScopedVar d F = true) (hn : WellScopedVar d n = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) {n0 : ℕ}
    (hnv : EvalVar n hn A env = vnNat.{u} n0) :
    ClassEval (astEntriesAt F n) (astEntriesAt_wellScoped hF hn) A env ↔
      ∀ e : ZFSet.{u}, e ∈ EvalVar F hF A env → EntryValid.{u} n0
        (EvalVar F hF A env) e :=
  ⟨eval_astEntriesAt_forward hF hn A env hnv,
    eval_astEntriesAt_complete hF hn A env hnv⟩

theorem eval_astLenLeAt_nat_iff {d : ℕ} {aVar nVar : Var}
    (ha : WellScopedVar d aVar = true) (hn : WellScopedVar d nVar = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) {n0 : ℕ}
    (hnv : EvalVar nVar hn A env = vnNat.{u} n0) :
    ClassEval (astLenLeAt aVar nVar) (astLenLeAt_wellScoped ha hn) A env ↔
      AstLenLeTable.{u} (EvalVar aVar ha A env) n0 := by
  unfold astLenLeAt
  let hFin0 : WellScoped d (isFiniteOrdAt nVar) = true := isFiniteOrdAt_wellScoped hn
  let hEnt0 : WellScoped (d + 1) (astEntriesAt (.b .z) (liftVar nVar)) = true :=
    astEntriesAt_wellScoped (bound_zero_pair d) (liftVar_wellScoped hn)
  let hRoot0 : WellScoped (d + 1)
      (astRootAt (liftVar aVar) (.b .z) (liftVar nVar)) = true :=
    astRootAt_wellScoped (liftVar_wellScoped ha) (bound_zero_pair d)
      (liftVar_wellScoped hn)
  let hInner0 : WellScoped (d + 1)
      (andF (astEntriesAt (.b .z) (liftVar nVar))
        (astRootAt (liftVar aVar) (.b .z) (liftVar nVar))) = true :=
    andF_wellScoped hEnt0 hRoot0
  let hQ0 : WellScoped d
      (.q (andF (astEntriesAt (.b .z) (liftVar nVar))
        (astRootAt (liftVar aVar) (.b .z) (liftVar nVar)))) = true :=
    q_ws_arith hInner0
  change Eval (fun p q : ZFSet.{u} => p ∈ q)
    (andF (isFiniteOrdAt nVar)
      (.q (andF (astEntriesAt (.b .z) (liftVar nVar))
        (astRootAt (liftVar aVar) (.b .z) (liftVar nVar)))))
    (andF_wellScoped hFin0 hQ0) A env ↔
      AstLenLeTable.{u} (EvalVar aVar ha A env) n0
  rw [eval_andF_any (fun p q : ZFSet.{u} => p ∈ q)]
  constructor
  · rintro ⟨_, hQ⟩
    rcases (eval_q_any (fun p q : ZFSet.{u} => p ∈ q)
      (φ := andF (astEntriesAt (.b .z) (liftVar nVar))
        (astRootAt (liftVar aVar) (.b .z) (liftVar nVar)))
      A env).mp hQ with ⟨FVal, hBody⟩
    rcases (eval_andF_any (fun p q : ZFSet.{u} => p ∈ q)
      A (pushEnv FVal env)).mp hBody with ⟨hEnt, hRootEval⟩
    have hnv1 : EvalVar (liftVar nVar) (liftVar_wellScoped hn) A
        (pushEnv FVal env) = vnNat.{u} n0 := by
      rw [evalVar_liftVar hn A FVal env, hnv]
    have hFVal : EvalVar (.b .z) (bound_zero_pair d) A
        (pushEnv FVal env) = FVal :=
      evalVar_zero_any_arith A FVal env _
    have hent := (eval_astEntriesAt_iff (bound_zero_pair d)
      (liftVar_wellScoped hn) A (pushEnv FVal env) hnv1).mp hEnt
    rw [hFVal] at hent
    have hroot := (eval_astRootAt_iff (liftVar_wellScoped ha)
      (bound_zero_pair d) (liftVar_wellScoped hn) A
      (pushEnv FVal env) hnv1).mp hRootEval
    rw [hFVal, evalVar_liftVar ha A FVal env] at hroot
    exact ⟨FVal, hent, hroot⟩
  · rintro ⟨FVal, hent, hroot⟩
    constructor
    · exact (eval_isFiniteOrdAt_any hn A env).mpr ⟨n0, hnv⟩
    · have hnv1 : EvalVar (liftVar nVar) (liftVar_wellScoped hn) A
          (pushEnv FVal env) = vnNat.{u} n0 := by
        rw [evalVar_liftVar hn A FVal env, hnv]
      have hEnt : WellScoped (d + 1) (astEntriesAt (.b .z) (liftVar nVar)) = true :=
        astEntriesAt_wellScoped (bound_zero_pair d) (liftVar_wellScoped hn)
      have hRoot : WellScoped (d + 1)
          (astRootAt (liftVar aVar) (.b .z) (liftVar nVar)) = true :=
        astRootAt_wellScoped (liftVar_wellScoped ha) (bound_zero_pair d)
          (liftVar_wellScoped hn)
      have hInner : WellScoped (d + 1)
          (andF (astEntriesAt (.b .z) (liftVar nVar))
            (astRootAt (liftVar aVar) (.b .z) (liftVar nVar))) = true :=
        andF_wellScoped hEnt hRoot
      have hQ : WellScoped d
          (.q (andF (astEntriesAt (.b .z) (liftVar nVar))
            (astRootAt (liftVar aVar) (.b .z) (liftVar nVar)))) = true :=
        q_ws_arith hInner
      apply (eval_q_any (fun p q : ZFSet.{u} => p ∈ q)
        (φ := andF (astEntriesAt (.b .z) (liftVar nVar))
          (astRootAt (liftVar aVar) (.b .z) (liftVar nVar)))
        (h := hQ) A env).mpr
      refine ⟨FVal, ?_⟩
      apply (eval_andF_any (fun p q : ZFSet.{u} => p ∈ q)
        A (pushEnv FVal env)).mpr
      constructor
      · apply (eval_astEntriesAt_iff (bound_zero_pair d)
          (liftVar_wellScoped hn) A (pushEnv FVal env) hnv1).mpr
        rw [evalVar_zero_any_arith]
        exact hent
      · apply (eval_astRootAt_iff (liftVar_wellScoped ha)
          (bound_zero_pair d) (liftVar_wellScoped hn) A
          (pushEnv FVal env) hnv1).mpr
        rw [evalVar_zero_any_arith, evalVar_liftVar ha A FVal env]
        exact hroot
end SeventhDay
