/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.RayoMK
public import SeventhDay.MirrorValidator
public import SeventhDay.MirrorSoundness
public import SeventhDay.MirrorHall

/-!
# The finite-environment lookup and truth-tower layer

This file builds the finite-environment representation, the reverse-validated
variable lookup formula, the two closed classes `W₀` and `W₁`, and the single
truth-tower class `T` used by the pure second-order MK diagonal formula.
-/

@[expose] public section

namespace SeventhDay

universe u

-- `Classical` supplies the decidability instances used by the noncomputable ZFSet development.
set_option linter.style.openClassical false

open Classical

set_option linter.constructorNameAsVariable false
-- Formula-heavy definitions and the master semantic lemmas are kept in generated layout.
set_option linter.style.longLine false
set_option linter.longDeclaration false

/-! ## Finite environments and pair projections -/

/-- Encode a finite environment as a nested Kuratowski pair ending in `∅`. -/
def envZF : {d : ℕ} → (Fin d → ZFSet.{u}) → ZFSet.{u}
  | 0, _ => ∅
  | _ + 1, env => ZFSet.pair (env 0) (envZF (fun i => env i.succ))

theorem envZF_pushEnv {d : ℕ} (y : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    envZF (pushEnv y env) = ZFSet.pair y (envZF env) := by
  dsimp only [envZF, pushEnv]
  congr 1

/-- First projection of a Kuratowski pair. -/
noncomputable def zfFst (p : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sUnion (ZFSet.sInter p)

/-- Second projection of a Kuratowski pair. -/
noncomputable def zfSnd (p : ZFSet.{u}) : ZFSet.{u} :=
  if (ZFSet.sUnion p \ {zfFst p}) = (∅ : ZFSet.{u}) then
    zfFst p
  else
    ZFSet.sUnion (ZFSet.sUnion p \ {zfFst p})

theorem zfFst_pair (a b : ZFSet.{u}) : zfFst (ZFSet.pair a b) = a := by
  unfold zfFst
  have hne : (ZFSet.pair a b).Nonempty := by
    refine ⟨{a}, ?_⟩
    simp [ZFSet.pair]
  have hI : ZFSet.sInter (ZFSet.pair a b) = ({a} : ZFSet.{u}) := by
    apply ZFSet.ext
    intro y
    rw [ZFSet.mem_sInter hne]
    constructor
    · intro h
      have h1 := h {a} (by simp [ZFSet.pair])
      simpa using h1
    · intro hy z hz
      rw [ZFSet.pair, ZFSet.mem_pair] at hz
      rcases hz with rfl | rfl
      · exact hy
      · simp only [ZFSet.mem_pair, ZFSet.mem_singleton] at hy ⊢
        exact Or.inl hy
  rw [hI, ZFSet.sUnion_singleton]

theorem zfSnd_pair (a b : ZFSet.{u}) : zfSnd (ZFSet.pair a b) = b := by
  have hU : ZFSet.sUnion (ZFSet.pair a b) = ({a, b} : ZFSet.{u}) := by
    apply ZFSet.ext
    intro y
    simp only [ZFSet.mem_sUnion, ZFSet.mem_pair]
    constructor
    · rintro ⟨z, hz, hyz⟩
      rw [ZFSet.pair, ZFSet.mem_pair] at hz
      rcases hz with rfl | rfl
      · simp only [ZFSet.mem_singleton] at hyz
        subst y
        exact Or.inl rfl
      · simp only [ZFSet.mem_pair] at hyz
        exact hyz
    · intro hy
      rcases hy with hy | hy
      · subst y
        exact ⟨{a}, by simp [ZFSet.pair], by simp⟩
      · subst y
        exact ⟨{a, b}, by simp [ZFSet.pair], by simp⟩
  unfold zfSnd
  rw [zfFst_pair, hU]
  by_cases hab : a = b
  · subst b
    have h : ({a} : ZFSet.{u}) \ {a} = ∅ := by
      rw [ZFSet.eq_empty]
      intro x hx
      simp at hx
    simp [h]
  · have hne : ({a, b} : ZFSet.{u}) \ {a} ≠ ∅ := by
      intro h
      have hb : b ∈ ({a, b} : ZFSet.{u}) \ {a} := by
        simp [show b ≠ a from fun h => hab h.symm]
      rw [h] at hb
      exact ZFSet.notMem_empty b hb
    simp only [hne, ↓reduceIte]
    have hset : ({a, b} : ZFSet.{u}) \ {a} = {b} := by
      apply ZFSet.ext
      intro x
      simp only [ZFSet.mem_sdiff, ZFSet.mem_pair, ZFSet.mem_singleton]
      constructor
      · rintro ⟨hx, hxa⟩
        rcases hx with rfl | rfl
        · exact (hxa rfl).elim
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, fun h => hab h.symm⟩
    rw [hset, ZFSet.sUnion_singleton]

/-- The `k`-th component of a finite cons-list environment encoded by `envZF`. -/
noncomputable def envNth (E : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => zfFst E
  | k + 1 => envNth (zfSnd E) k

theorem envNth_envZF {d : ℕ} (env : Fin d → ZFSet.{u}) :
    ∀ (k : ℕ) (hk : k < d), envNth (envZF env) k = env ⟨k, hk⟩ := by
  intro k
  induction k generalizing d env with
  | zero =>
      intro hk
      cases d with
      | zero => omega
      | succ d =>
          change zfFst (ZFSet.pair (env 0) (envZF (fun i => env i.succ))) = env ⟨0, hk⟩
          rw [zfFst_pair]
          rfl
  | succ k ih =>
      intro hk
      cases d with
      | zero => omega
      | succ d =>
          change envNth (zfSnd (ZFSet.pair (env 0) (envZF (fun i => env i.succ)))) k =
            env ⟨k + 1, hk⟩
          rw [zfSnd_pair]
          have hk' : k < d := by omega
          have hih := ih (d := d) (fun i => env i.succ) hk'
          convert hih using 2
          ext
          rfl

theorem envNth_envZF_pushEnv (y : ZFSet.{u}) {d : ℕ}
    (env : Fin d → ZFSet.{u}) (k : ℕ) :
    envNth (envZF (pushEnv y env)) (k + 1) = envNth (envZF env) k := by
  rw [envZF_pushEnv, envNth, zfSnd_pair]

/-- Iterated tail of an encoded environment. -/
noncomputable def envTail (E : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => E
  | k + 1 => zfSnd (envTail E k)

theorem envTail_succ_eq (E : ZFSet.{u}) (k : ℕ) :
    envTail E (k + 1) = envTail (zfSnd E) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change zfSnd (envTail E (k + 1)) = zfSnd (envTail (zfSnd E) k)
      rw [ih]

theorem envNth_eq_fst_tail (E : ZFSet.{u}) (k : ℕ) :
    envNth E k = zfFst (envTail E k) := by
  induction k generalizing E with
  | zero => rfl
  | succ k ih =>
      change envNth (zfSnd E) k = zfFst (envTail E (k + 1))
      rw [envTail_succ_eq]
      exact ih (zfSnd E)

theorem zfSnd_envZF {d : ℕ} (env : Fin (d + 1) → ZFSet.{u}) :
    zfSnd (envZF env) = envZF (fun i : Fin d => env i.succ) := by
  change zfSnd (ZFSet.pair (env 0) (envZF (fun i : Fin d => env i.succ))) = _
  rw [zfSnd_pair]

theorem envTail_envZF_pair {d : ℕ} (env : Fin d → ZFSet.{u}) :
    ∀ (i : ℕ) (hi : i < d), ∃ rest : ZFSet.{u},
      envTail (envZF env) i = ZFSet.pair (env ⟨i, hi⟩) rest := by
  intro i
  induction i generalizing d env with
  | zero =>
      intro hi
      cases d with
      | zero => omega
      | succ d =>
          refine ⟨envZF (fun j : Fin d => env j.succ), ?_⟩
          change ZFSet.pair (env 0) (envZF (fun j : Fin d => env j.succ)) =
            ZFSet.pair (env ⟨0, hi⟩) (envZF (fun j : Fin d => env j.succ))
          congr 1
  | succ i ih =>
      intro hi
      cases d with
      | zero => omega
      | succ d =>
          have hprev : envTail (envZF env) (i + 1) =
              envTail (envZF (fun j : Fin d => env j.succ)) i := by
            rw [envTail_succ_eq, zfSnd_envZF]
          rcases ih (d := d) (env := fun j : Fin d => env j.succ) (by omega) with
            ⟨rest, hrest⟩
          refine ⟨rest, ?_⟩
          rw [hprev, hrest]
          simp only [ZFSet.pair_inj, and_true]
          congr 1

/-- The semantic relation between a function graph and an environment lookup. -/
def GraphLookupValue (F E V : ZFSet.{u}) (k : ℕ) : Prop :=
  IsFuncGraph F (vnNat.{u} (k + 1)) ∧
    ZFSet.pair (∅ : ZFSet.{u}) E ∈ F ∧
    (∀ (i : ℕ) (p s : ZFSet.{u}), i < k →
      ZFSet.pair (vnNat.{u} i) p ∈ F →
      (∃ a : ZFSet.{u}, p = ZFSet.pair a s) →
      ZFSet.pair (vnNat.{u} (i + 1)) s ∈ F) ∧
    (∃ rest : ZFSet.{u},
      ZFSet.pair (vnNat.{u} k) (ZFSet.pair V rest) ∈ F)

/-- Canonical finite graph of the successive tails of an environment. -/
noncomputable def envGraph (E : ZFSet.{u}) (k : ℕ) : ZFSet.{u} :=
  ZFSet.range (fun i : Fin (k + 1) =>
    ZFSet.pair (vnNat.{u} i.val) (envTail E i.val))

theorem mem_envGraph_iff {E : ZFSet.{u}} {k : ℕ} {x : ZFSet.{u}} :
    x ∈ envGraph E k ↔ ∃ i : Fin (k + 1),
      x = ZFSet.pair (vnNat.{u} i.val) (envTail E i.val) := by
  rw [envGraph, ZFSet.mem_range]
  exact exists_congr (fun _ => eq_comm)

theorem graphLookupValue_envGraph {d : ℕ} (env : Fin d → ZFSet.{u}) {k : ℕ}
    (hk : k < d) :
    GraphLookupValue (envGraph (envZF env) k) (envZF env)
      (env ⟨k, hk⟩) k := by
  refine ⟨?func, ?base, ?step, ?root⟩
  · constructor
    · intro i hi
      rcases mem_vnNat_iff.mp hi with ⟨j, hj, rfl⟩
      refine ⟨envTail (envZF env) j, ?_⟩
      rw [mem_envGraph_iff]
      exact ⟨⟨j, hj⟩, rfl⟩
    · intro i z w hz hw
      rw [mem_envGraph_iff] at hz hw
      rcases hz with ⟨a, hzEq⟩
      rcases hw with ⟨b, hwEq⟩
      have hIz := ZFSet.pair_inj.mp hzEq
      have hIw := ZFSet.pair_inj.mp hwEq
      have hab : a = b := Fin.ext (vnNat_injective (hIz.1.symm.trans hIw.1))
      subst b
      exact hIz.2.trans hIw.2.symm
  · rw [mem_envGraph_iff]
    refine ⟨⟨0, by omega⟩, ?_⟩
    rw [vnNat_zero]
    rfl
  · intro i p s hik hp hps
    rw [mem_envGraph_iff] at hp
    rcases hp with ⟨j, hjEq⟩
    rw [ZFSet.pair_inj] at hjEq
    rcases hjEq with ⟨hvn, htailp⟩
    have hji : j.val = i := (vnNat_injective hvn).symm
    have htaili : p = envTail (envZF env) i := by
      rw [htailp, hji]
    rcases hps with ⟨a, ha⟩
    have htailPair : envTail (envZF env) i = ZFSet.pair a s := by
      rw [← htaili]
      exact ha
    have hnext : envTail (envZF env) (i + 1) = s := by
      change zfSnd (envTail (envZF env) i) = s
      rw [htailPair, zfSnd_pair]
    rw [mem_envGraph_iff]
    refine ⟨⟨i + 1, by omega⟩, ?_⟩
    rw [hnext]
  · rcases envTail_envZF_pair env k hk with ⟨rest, hrest⟩
    refine ⟨rest, ?_⟩
    rw [mem_envGraph_iff]
    refine ⟨⟨k, by omega⟩, ?_⟩
    rw [hrest]

theorem graphLookupValue_eq {d : ℕ} (env : Fin d → ZFSet.{u})
    {F V : ZFSet.{u}} {k : ℕ} (hk : k < d)
    (h : GraphLookupValue F (envZF env) V k) :
    V = env ⟨k, hk⟩ := by
  rcases h with ⟨hfunc, hbase, hstep, rest, hroot⟩
  have hval : ∀ (i : ℕ), i ≤ k → ∀ p : ZFSet.{u},
      ZFSet.pair (vnNat.{u} i) p ∈ F → p = envTail (envZF env) i := by
    intro i
    induction i with
    | zero =>
        intro _ p hp
        have hbase' : ZFSet.pair (vnNat.{u} 0) (envZF env) ∈ F := by
          simpa only [vnNat_zero] using hbase
        have huniq := hfunc.2 (vnNat.{u} 0) p (envZF env) hp hbase'
        simpa only [envTail] using huniq
    | succ i ih =>
        intro hik p hp
        have hik' : i < k := by omega
        have hdom : vnNat.{u} i ∈ vnNat.{u} (k + 1) :=
          (vnNat_mem_iff i (k + 1)).mpr (by omega)
        rcases hfunc.1 (vnNat.{u} i) hdom with ⟨q, hq⟩
        have hqeq := ih (by omega) q hq
        have hiD : i < d := by omega
        rcases envTail_envZF_pair env i hiD with ⟨r, hr⟩
        have hqp : q = ZFSet.pair (env ⟨i, hiD⟩) r := hqeq.trans hr
        have hstepRes := hstep i q r hik' hq ⟨env ⟨i, hiD⟩, hqp⟩
        have huniq := hfunc.2 (vnNat.{u} (i + 1)) p r hp hstepRes
        change p = zfSnd (envTail (envZF env) i)
        rw [hr, zfSnd_pair]
        exact huniq
  have hroot' : ZFSet.pair (vnNat.{u} k) (ZFSet.pair V rest) ∈ F := hroot
  have htailEq := hval k (le_refl k) (ZFSet.pair V rest) hroot'
  rcases envTail_envZF_pair env k hk with ⟨rest2, htailPair⟩
  rw [htailPair, ZFSet.pair_inj] at htailEq
  exact htailEq.1

/-! ## Object-language finite-graph lookup -/

/-- Strict finite-ordinal order. -/
def ordLtAt (x y : Var) : Formula :=
  andF (isFiniteOrdAt x)
    (andF (isFiniteOrdAt y)
      (andF (ordLeAt x y) (notF (.e x y))))

theorem ordLtAt_wellScoped {d : ℕ} {x y : Var}
    (hx : WellScopedVar d x = true) (hy : WellScopedVar d y = true) :
    WellScoped d (ordLtAt x y) = true := by
  unfold ordLtAt
  apply andF_wellScoped
  · exact isFiniteOrdAt_wellScoped hx
  apply andF_wellScoped
  · exact isFiniteOrdAt_wellScoped hy
  apply andF_wellScoped
  · exact ordLeAt_wellScoped hx hy
  · apply notF_wellScoped
    simp only [WellScoped, Bool.and_eq_true]
    exact ⟨hx, hy⟩

/-- The first component of a pair. -/
def fstAt (p a : Var) : Formula :=
  .q (isPairAt (liftVar p) (liftVar a) (.b .z))

/-- The second component of a pair. -/
def sndAt (p b : Var) : Formula :=
  .q (isPairAt (liftVar p) (.b .z) (liftVar b))

theorem fstAt_wellScoped {d : ℕ} {p a : Var}
    (hp : WellScopedVar d p = true) (ha : WellScopedVar d a = true) :
    WellScoped d (fstAt p a) = true := by
  unfold fstAt
  apply q_ws_arith
  exact isPairAt_wellScoped (liftVar_wellScoped hp) (liftVar_wellScoped ha)
    (bound_zero_pair d)

theorem sndAt_wellScoped {d : ℕ} {p b : Var}
    (hp : WellScopedVar d p = true) (hb : WellScopedVar d b = true) :
    WellScoped d (sndAt p b) = true := by
  unfold sndAt
  apply q_ws_arith
  exact isPairAt_wellScoped (liftVar_wellScoped hp) (bound_zero_pair d)
    (liftVar_wellScoped hb)

/-- A function graph stores `E` at zero. -/
def graphFirstAt (F E : Var) : Formula :=
  .q (andF (zeroAt (.b .z)) (graphMapsAt (liftVar F) (.b .z) (liftVar E)))

theorem graphFirstAt_wellScoped {d : ℕ} {F E : Var}
    (hF : WellScopedVar d F = true) (hE : WellScopedVar d E = true) :
    WellScoped d (graphFirstAt F E) = true := by
  unfold graphFirstAt
  apply q_ws_arith
  apply andF_wellScoped
  · exact zeroAt_wellScoped (bound_zero_pair d)
  · exact graphMapsAt_wellScoped (liftVar_wellScoped hF) (bound_zero_pair d)
      (liftVar_wellScoped hE)

/-- Every graph step takes the second component of the previous value. -/
def graphStepAll (F k : Var) : Formula :=
  allF
    (impF (ordLtAt (.b .z) (liftVar k))
      (allF (allF (allF
        (impF
          (graphMapsAt (liftVarPow 4 F)
            (.b (.s (.s (.s .z)))) (.b (.s (.s .z))))
          (impF
            (sndAt (.b (.s (.s .z))) (.b (.s .z)))
            (impF
              (succAt (.b .z) (.b (.s (.s (.s .z)))))
              (graphMapsAt (liftVarPow 4 F) (.b .z) (.b (.s .z))))))))))

theorem graphStepAll_wellScoped {d : ℕ} {F k : Var}
    (hF : WellScopedVar d F = true) (hk : WellScopedVar d k = true) :
    WellScoped d (graphStepAll F k) = true := by
  unfold graphStepAll
  apply allF_wellScoped
  apply impF_wellScoped
  · exact ordLtAt_wellScoped (bound_zero_pair d) (liftVar_wellScoped hk)
  apply allF_wellScoped
  apply allF_wellScoped
  apply allF_wellScoped
  apply impF_wellScoped
  · exact graphMapsAt_wellScoped (liftVarPow_wellScoped hF 4)
      (bound_of_lt (d := d + 4) (k := 3) (by omega))
      (bound_of_lt (d := d + 4) (k := 2) (by omega))
  apply impF_wellScoped
  · exact sndAt_wellScoped
      (bound_of_lt (d := d + 4) (k := 2) (by omega))
      (bound_of_lt (d := d + 4) (k := 1) (by omega))
  apply impF_wellScoped
  · exact succAt_wellScoped
      (bound_of_lt (d := d + 4) (k := 0) (by omega))
      (bound_of_lt (d := d + 4) (k := 3) (by omega))
  · exact graphMapsAt_wellScoped (liftVarPow_wellScoped hF 4)
      (bound_of_lt (d := d + 4) (k := 0) (by omega))
      (bound_of_lt (d := d + 4) (k := 1) (by omega))

/-- Object-language lookup in the finite graph of an encoded environment. -/
def envLookupAt (envVar kVar valVar : Var) : Formula :=
  .q (.q
    (andF (succAt (.b .z) (liftVarPow 2 kVar))
      (andF (funcGraphAt (.b (.s .z)) (.b .z))
        (andF (graphFirstAt (.b (.s .z)) (liftVarPow 2 envVar))
          (andF (graphStepAll (.b (.s .z)) (liftVarPow 2 kVar))
            (.q (andF (graphMapsAt (.b (.s (.s .z))) (liftVarPow 3 kVar) (.b .z))
              (fstAt (.b .z) (liftVarPow 3 valVar)))))))))

theorem envLookupAt_wellScoped {d : ℕ} {envVar kVar valVar : Var}
    (henv : WellScopedVar d envVar = true)
    (hk : WellScopedVar d kVar = true)
    (hval : WellScopedVar d valVar = true) :
    WellScoped d (envLookupAt envVar kVar valVar) = true := by
  unfold envLookupAt
  apply q_ws_arith
  apply q_ws_arith
  apply andF_wellScoped
  · exact succAt_wellScoped (bound_zero_pair (d + 1))
      (liftVarPow_wellScoped hk 2)
  apply andF_wellScoped
  · exact funcGraphAt_wellScoped (bound_one_scoped d) (bound_zero_pair (d + 1))
  apply andF_wellScoped
  · exact graphFirstAt_wellScoped (bound_one_scoped d) (liftVarPow_wellScoped henv 2)
  apply andF_wellScoped
  · exact graphStepAll_wellScoped (bound_one_scoped d) (liftVarPow_wellScoped hk 2)
  · apply q_ws_arith
    apply andF_wellScoped
    · exact graphMapsAt_wellScoped (bound_of_lt (d := d + 3) (k := 2) (by omega))
        (liftVarPow_wellScoped hk 3)
        (bound_of_lt (d := d + 3) (k := 0) (by omega))
    · exact fstAt_wellScoped (bound_of_lt (d := d + 3) (k := 0) (by omega))
        (liftVarPow_wellScoped hval 3)

theorem eval_fstAt_iff {d : ℕ} {p a : Var}
    (hp : WellScopedVar d p = true) (ha : WellScopedVar d a = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (fstAt p a) (fstAt_wellScoped hp ha) A env ↔
      ∃ b : ZFSet.{u}, EvalVar p hp A env =
        ZFSet.pair (EvalVar a ha A env) b := by
  let hbody : WellScoped (d + 1)
      (isPairAt (liftVar p) (liftVar a) (.b .z)) = true :=
    isPairAt_wellScoped (liftVar_wellScoped hp) (liftVar_wellScoped ha)
      (bound_zero_pair d)
  unfold fstAt
  change Eval (fun x y : ZFSet.{u} => x ∈ y)
    (.q (isPairAt (liftVar p) (liftVar a) (.b .z))) (q_ws_arith hbody) A env ↔ _
  rw [eval_q_any]
  constructor
  · rintro ⟨b, hb⟩
    have hb' := (eval_isPairAt_any (liftVar_wellScoped hp)
      (liftVar_wellScoped ha) (bound_zero_pair d) A (pushEnv b env)).mp hb
    rw [evalVar_liftVar hp A b env, evalVar_liftVar ha A b env,
      evalVar_zero_any_arith] at hb'
    exact ⟨b, hb'⟩
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    apply (eval_isPairAt_any (liftVar_wellScoped hp)
      (liftVar_wellScoped ha) (bound_zero_pair d) A (pushEnv b env)).mpr
    rw [evalVar_liftVar hp A b env, evalVar_liftVar ha A b env,
      evalVar_zero_any_arith]
    exact hb

theorem eval_sndAt_iff {d : ℕ} {p b : Var}
    (hp : WellScopedVar d p = true) (hb : WellScopedVar d b = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (sndAt p b) (sndAt_wellScoped hp hb) A env ↔
      ∃ a : ZFSet.{u}, EvalVar p hp A env =
        ZFSet.pair a (EvalVar b hb A env) := by
  let hbody : WellScoped (d + 1)
      (isPairAt (liftVar p) (.b .z) (liftVar b)) = true :=
    isPairAt_wellScoped (liftVar_wellScoped hp) (bound_zero_pair d)
      (liftVar_wellScoped hb)
  unfold sndAt
  change Eval (fun x y : ZFSet.{u} => x ∈ y)
    (.q (isPairAt (liftVar p) (.b .z) (liftVar b))) (q_ws_arith hbody) A env ↔ _
  rw [eval_q_any]
  constructor
  · rintro ⟨a, ha⟩
    have ha' := (eval_isPairAt_any (liftVar_wellScoped hp)
      (bound_zero_pair d) (liftVar_wellScoped hb) A (pushEnv a env)).mp ha
    rw [evalVar_liftVar hp A a env, evalVar_zero_any_arith,
      evalVar_liftVar hb A a env] at ha'
    exact ⟨a, ha'⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    apply (eval_isPairAt_any (liftVar_wellScoped hp)
      (bound_zero_pair d) (liftVar_wellScoped hb) A (pushEnv a env)).mpr
    rw [evalVar_liftVar hp A a env, evalVar_zero_any_arith,
      evalVar_liftVar hb A a env]
    exact ha

theorem eval_graphFirstAt_iff {d : ℕ} {F E : Var}
    (hF : WellScopedVar d F = true) (hE : WellScopedVar d E = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    ClassEval (graphFirstAt F E) (graphFirstAt_wellScoped hF hE) A env ↔
      ZFSet.pair (∅ : ZFSet.{u}) (EvalVar E hE A env) ∈ EvalVar F hF A env := by
  let hbody : WellScoped (d + 1)
      (.c (zeroAt (.b .z))
        (graphMapsAt (liftVar F) (.b .z) (liftVar E))) = true := by
    apply c_ws_arith
    · exact zeroAt_wellScoped (bound_zero_pair d)
    · exact graphMapsAt_wellScoped (liftVar_wellScoped hF) (bound_zero_pair d)
        (liftVar_wellScoped hE)
  unfold graphFirstAt
  change Eval (fun x y : ZFSet.{u} => x ∈ y)
    (.q (.c (zeroAt (.b .z))
      (graphMapsAt (liftVar F) (.b .z) (liftVar E))))
    (q_ws_arith hbody) A env ↔ _
  rw [eval_q_any]
  constructor
  · rintro ⟨z, hz⟩
    rcases (eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A
      (pushEnv z env)).mp hz with ⟨hz0, hmap⟩
    have hzval : z = (∅ : ZFSet.{u}) :=
      (eval_zeroAt_any (bound_zero_pair d) A (pushEnv z env)).mp hz0
    have hmap' := (eval_graphMapsAt_any (liftVar_wellScoped hF)
      (bound_zero_pair d) (liftVar_wellScoped hE) A (pushEnv z env)).mp hmap
    rw [evalVar_zero_any_arith, evalVar_liftVar hF A z env,
      evalVar_liftVar hE A z env, hzval] at hmap'
    exact hmap'
  · intro hmem
    refine ⟨(∅ : ZFSet.{u}), ?_⟩
    constructor
    · apply (eval_zeroAt_any (bound_zero_pair d) A
        (pushEnv (∅ : ZFSet.{u}) env)).mpr
      rw [evalVar_zero_any_arith]
    · apply (eval_graphMapsAt_any (liftVar_wellScoped hF)
        (bound_zero_pair d) (liftVar_wellScoped hE) A
        (pushEnv (∅ : ZFSet.{u}) env)).mpr
      rw [evalVar_zero_any_arith, evalVar_liftVar hF A (∅ : ZFSet.{u}) env,
        evalVar_liftVar hE A (∅ : ZFSet.{u}) env]
      exact hmem

theorem eval_e_any {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true)
    {h : WellScoped d (.e u v) = true} (A : ZFSet.{u})
    (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (.e u v) h A env ↔
      EvalVar u hu A env = EvalVar v hv A env := by
  dsimp only [Eval]
  rw [evalVar_irrel_arith _ hu, evalVar_irrel_arith _ hv]

theorem eval_ordLtAt_iff {d : ℕ} {x y : Var}
    (hx : WellScopedVar d x = true) (hy : WellScopedVar d y = true)
    {h : WellScoped d (ordLtAt x y) = true}
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) {a b : ℕ}
    (hxa : EvalVar x hx A env = vnNat.{u} a)
    (hyb : EvalVar y hy A env = vnNat.{u} b) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (ordLtAt x y) h A env ↔ a < b := by
  unfold ordLtAt at h ⊢
  constructor
  · intro h
    rcases (eval_andF_any (fun p q : ZFSet.{u} => p ∈ q) A env).mp h with
      ⟨_, hrest⟩
    rcases (eval_andF_any (fun p q : ZFSet.{u} => p ∈ q) A env).mp hrest with
      ⟨_, hrest2⟩
    rcases (eval_andF_any (fun p q : ZFSet.{u} => p ∈ q) A env).mp hrest2 with
      ⟨hle, hne⟩
    have hle' := (eval_ordLeAt_nat_iff hx hy A env hxa hyb).mp hle
    have hne' : a ≠ b := by
      intro hab
      have hne2 := hne
      dsimp only [notF, Eval] at hne2
      rw [evalVar_irrel_arith _ hx, evalVar_irrel_arith _ hy,
        hxa, hyb] at hne2
      exact hne2 (congrArg vnNat.{u} hab)
    omega
  · intro hab
    rw [eval_andF_any (fun p q : ZFSet.{u} => p ∈ q) A env]
    constructor
    · exact (eval_isFiniteOrdAt_any hx A env).mpr ⟨a, hxa⟩
    rw [eval_andF_any (fun p q : ZFSet.{u} => p ∈ q) A env]
    constructor
    · exact (eval_isFiniteOrdAt_any hy A env).mpr ⟨b, hyb⟩
    rw [eval_andF_any (fun p q : ZFSet.{u} => p ∈ q) A env]
    constructor
    · exact (eval_ordLeAt_nat_iff hx hy A env hxa hyb).mpr (le_of_lt hab)
    · change ¬ Eval (fun p q : ZFSet.{u} => p ∈ q) (.e x y) _ A env
      intro he
      have heq := (eval_e_any hx hy A env).mp he
      rw [hxa, hyb] at heq
      exact (ne_of_lt hab) (vnNat_injective heq)

theorem eval_fstAt_any {d : ℕ} {p a : Var}
    (hp : WellScopedVar d p = true) (ha : WellScopedVar d a = true)
    {h : WellScoped d (fstAt p a) = true} (A : ZFSet.{u})
    (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (fstAt p a) h A env ↔
      ∃ b : ZFSet.{u}, EvalVar p hp A env =
        ZFSet.pair (EvalVar a ha A env) b := by
  have hp' : h = fstAt_wellScoped hp ha := Subsingleton.elim _ _
  rw [hp']
  exact eval_fstAt_iff hp ha A env

theorem eval_sndAt_any {d : ℕ} {p b : Var}
    (hp : WellScopedVar d p = true) (hb : WellScopedVar d b = true)
    {h : WellScoped d (sndAt p b) = true} (A : ZFSet.{u})
    (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (sndAt p b) h A env ↔
      ∃ a : ZFSet.{u}, EvalVar p hp A env =
        ZFSet.pair a (EvalVar b hb A env) := by
  have hp' : h = sndAt_wellScoped hp hb := Subsingleton.elim _ _
  rw [hp']
  exact eval_sndAt_iff hp hb A env

theorem eval_graphFirstAt_any {d : ℕ} {F E : Var}
    (hF : WellScopedVar d F = true) (hE : WellScopedVar d E = true)
    {h : WellScoped d (graphFirstAt F E) = true} (A : ZFSet.{u})
    (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (graphFirstAt F E) h A env ↔
      ZFSet.pair (∅ : ZFSet.{u}) (EvalVar E hE A env) ∈ EvalVar F hF A env := by
  have hp' : h = graphFirstAt_wellScoped hF hE := Subsingleton.elim _ _
  rw [hp']
  exact eval_graphFirstAt_iff hF hE A env

theorem eval_ordLtAt_any {d : ℕ} {x y : Var}
    (hx : WellScopedVar d x = true) (hy : WellScopedVar d y = true)
    {h : WellScoped d (ordLtAt x y) = true} (A : ZFSet.{u})
    (env : Fin d → ZFSet.{u}) {a b : ℕ}
    (hxa : EvalVar x hx A env = vnNat.{u} a)
    (hyb : EvalVar y hy A env = vnNat.{u} b) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (ordLtAt x y) h A env ↔ a < b := by
  have hp' : h = ordLtAt_wellScoped hx hy := Subsingleton.elim _ _
  rw [hp']
  exact eval_ordLtAt_iff hx hy A env hxa hyb

theorem eval_ordLtAt_mpr {d : ℕ} {x y : Var}
    (hx : WellScopedVar d x = true) (hy : WellScopedVar d y = true)
    {h : WellScoped d (ordLtAt x y) = true} (A : ZFSet.{u})
    (env : Fin d → ZFSet.{u}) {a b : ℕ}
    (hxa : EvalVar x hx A env = vnNat.{u} a)
    (hyb : EvalVar y hy A env = vnNat.{u} b) (hab : a < b) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (ordLtAt x y) h A env :=
  (eval_ordLtAt_any hx hy A env hxa hyb).mpr hab

theorem lt_of_eval_ordLtAt {d : ℕ} {x y : Var}
    (hx : WellScopedVar d x = true) (hy : WellScopedVar d y = true)
    {h : WellScoped d (ordLtAt x y) = true} (A : ZFSet.{u})
    (env : Fin d → ZFSet.{u}) {a b : ℕ}
    (hxa : EvalVar x hx A env = vnNat.{u} a)
    (hyb : EvalVar y hy A env = vnNat.{u} b)
    (he : Eval (fun x y : ZFSet.{u} => x ∈ y) (ordLtAt x y) h A env) :
    a < b :=
  (eval_ordLtAt_any hx hy A env hxa hyb).mp he

theorem evalVar_b4_0 {M : Type u} {d : ℕ}
    (a y0 y1 y2 y3 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 4) (.b .z) = true) :
    EvalVar (.b .z) hv a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 env)))) = y0 := by
  simp only [EvalVar, Index.toNat]
  change pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 env)))
    (0 : Fin (d + 4)) = y0
  rw [pushEnv_zero]

theorem evalVar_b4_1 {M : Type u} {d : ℕ}
    (a y0 y1 y2 y3 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 4) (.b (.s .z)) = true) :
    EvalVar (.b (.s .z)) hv a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 env)))) = y1 := by
  simp only [EvalVar, Index.toNat]
  change pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 env)))
    ((0 : Fin (d + 3)).succ) = y1
  rw [pushEnv_succ, pushEnv_zero]

theorem evalVar_b4_2 {M : Type u} {d : ℕ}
    (a y0 y1 y2 y3 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 4) (.b (.s (.s .z))) = true) :
    EvalVar (.b (.s (.s .z))) hv a
      (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 env)))) = y2 := by
  simp only [EvalVar, Index.toNat]
  change pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 env)))
    ((0 : Fin (d + 2)).succ.succ) = y2
  rw [pushEnv_succ, pushEnv_succ, pushEnv_zero]

theorem evalVar_b4_3 {M : Type u} {d : ℕ}
    (a y0 y1 y2 y3 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 4) (.b (.s (.s (.s .z)))) = true) :
    EvalVar (.b (.s (.s (.s .z)))) hv a
      (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 env)))) = y3 := by
  simp only [EvalVar, Index.toNat]
  change pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 env)))
    ((0 : Fin (d + 1)).succ.succ.succ) = y3
  rw [pushEnv_succ, pushEnv_succ, pushEnv_succ, pushEnv_zero]

theorem eval_graphStepAll_iff {d : ℕ} {F k : Var}
    (hF : WellScopedVar d F = true) (hk : WellScopedVar d k = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) {k0 : ℕ}
    (hkv : EvalVar k hk A env = vnNat.{u} k0)
    {h : WellScoped d (graphStepAll F k) = true} :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (graphStepAll F k) h A env ↔
      ∀ (i : ℕ) (p s : ZFSet.{u}), i < k0 →
        ZFSet.pair (vnNat.{u} i) p ∈ EvalVar F hF A env →
        (∃ a : ZFSet.{u}, p = ZFSet.pair a s) →
        ZFSet.pair (vnNat.{u} (i + 1)) s ∈ EvalVar F hF A env := by
  unfold graphStepAll at h ⊢
  rw [eval_allF_any (fun p q : ZFSet.{u} => p ∈ q) A env]
  constructor
  · intro h i p s hik hp hs
    let iVal : ZFSet.{u} := vnNat.{u} i
    let E1 : Fin (d + 1) → ZFSet.{u} := pushEnv iVal env
    have hikVal : EvalVar (.b .z) (bound_zero_pair d) A E1 = vnNat.{u} i :=
      evalVar_zero_any_arith A iVal env _
    have hkVal : EvalVar (liftVar k) (liftVar_wellScoped hk) A E1 = vnNat.{u} k0 := by
      rw [evalVar_liftVar hk A iVal env, hkv]
    have hbodyAll := (eval_impF_any (fun x y : ZFSet.{u} => x ∈ y) A E1).mp
      (h iVal)
      (eval_ordLtAt_mpr (bound_zero_pair d) (liftVar_wellScoped hk)
        A E1 hikVal hkVal hik)
    have hbodyP := (eval_allF_any (fun x y : ZFSet.{u} => x ∈ y) A E1).mp
      hbodyAll p
    let E2 : Fin (d + 2) → ZFSet.{u} := pushEnv p E1
    have hbodyS := (eval_allF_any (fun x y : ZFSet.{u} => x ∈ y) A E2).mp
      hbodyP s
    let E3 : Fin (d + 3) → ZFSet.{u} := pushEnv s E2
    let iSucc : ZFSet.{u} := vnNat.{u} (i + 1)
    have hbody4 := (eval_allF_any (fun x y : ZFSet.{u} => x ∈ y) A E3).mp
      hbodyS iSucc
    let E4 : Fin (d + 4) → ZFSet.{u} := pushEnv iSucc E3
    have hgm3 : WellScopedVar (d + 4) (.b (.s (.s (.s .z)))) = true :=
      bound_of_lt (d := d + 4) (k := 3) (by omega)
    have hgm2 : WellScopedVar (d + 4) (.b (.s (.s .z))) = true :=
      bound_of_lt (d := d + 4) (k := 2) (by omega)
    have hgm1 : WellScopedVar (d + 4) (.b (.s .z)) = true :=
      bound_of_lt (d := d + 4) (k := 1) (by omega)
    have hgm0 : WellScopedVar (d + 4) (.b .z) = true :=
      bound_of_lt (d := d + 4) (k := 0) (by omega)
    have hgmImp := (eval_impF_any (fun x y : ZFSet.{u} => x ∈ y) A E4).mp
      hbody4 (by
      apply (eval_graphMapsAt_any (liftVarPow_wellScoped hF 4)
        hgm3 hgm2 A E4).mpr
      rw [evalVar_b4_3 A iSucc s p iVal env hgm3,
        evalVar_b4_2 A iSucc s p iVal env hgm2,
        evalVar_liftVarPow4_any hF _ A iVal p s iSucc env]
      exact hp
      )
    have hsndImp := (eval_impF_any (fun x y : ZFSet.{u} => x ∈ y) A E4).mp
      hgmImp (by
      apply (eval_sndAt_any hgm2 hgm1 A E4).mpr
      rcases hs with ⟨a0, ha0⟩
      refine ⟨a0, ?_⟩
      rw [evalVar_b4_2 A iSucc s p iVal env hgm2,
        evalVar_b4_1 A iSucc s p iVal env hgm1]
      exact ha0
      )
    have hfinal := (eval_impF_any (fun x y : ZFSet.{u} => x ∈ y) A E4).mp
      hsndImp (by
      apply (eval_succAt_nat_any (m := i) (n := i + 1)
        hgm0 hgm3 A E4 ?_ ?_).mpr
      · rfl
      · rw [evalVar_b4_3 A iSucc s p iVal env hgm3]
      · rw [evalVar_b4_0 A iSucc s p iVal env hgm0]
      )
    have hmem := (eval_graphMapsAt_any (liftVarPow_wellScoped hF 4)
      hgm0 hgm1 A E4).mp hfinal
    rw [evalVar_b4_0 A iSucc s p iVal env hgm0,
      evalVar_b4_1 A iSucc s p iVal env hgm1,
      evalVar_liftVarPow4_any hF _ A iVal p s iSucc env] at hmem
    exact hmem
  · intro h iVal
    let E1 : Fin (d + 1) → ZFSet.{u} := pushEnv iVal env
    rw [eval_impF_any (fun x y : ZFSet.{u} => x ∈ y) A E1]
    intro hord
    rcases (eval_isFiniteOrdAt_any (bound_zero_pair d) A E1).mp
      ((eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E1).mp hord).1 with
      ⟨i, hi⟩
    rw [evalVar_zero_any_arith A iVal env _] at hi
    have hkVal : EvalVar (liftVar k) (liftVar_wellScoped hk) A E1 = vnNat.{u} k0 := by
      rw [evalVar_liftVar hk A iVal env, hkv]
    have hiVal : EvalVar (.b .z) (bound_zero_pair d) A E1 = vnNat.{u} i := hi
    have hiOrd : i < k0 :=
      lt_of_eval_ordLtAt (bound_zero_pair d) (liftVar_wellScoped hk)
        A E1 hiVal hkVal hord
    rw [eval_allF_any (fun x y : ZFSet.{u} => x ∈ y) A E1]
    intro pVal
    let E2 : Fin (d + 2) → ZFSet.{u} := pushEnv pVal E1
    rw [eval_allF_any (fun x y : ZFSet.{u} => x ∈ y) A E2]
    intro sVal
    let E3 : Fin (d + 3) → ZFSet.{u} := pushEnv sVal E2
    rw [eval_allF_any (fun x y : ZFSet.{u} => x ∈ y) A E3]
    intro iNextVal
    let E4 : Fin (d + 4) → ZFSet.{u} := pushEnv iNextVal E3
    rw [eval_impF_any (fun x y : ZFSet.{u} => x ∈ y) A E4]
    intro hgm
    rw [eval_impF_any (fun x y : ZFSet.{u} => x ∈ y) A E4]
    intro hsnd
    rw [eval_impF_any (fun x y : ZFSet.{u} => x ∈ y) A E4]
    intro hsucc
    have hgm3 : WellScopedVar (d + 4) (.b (.s (.s (.s .z)))) = true :=
      bound_of_lt (d := d + 4) (k := 3) (by omega)
    have hgm2 : WellScopedVar (d + 4) (.b (.s (.s .z))) = true :=
      bound_of_lt (d := d + 4) (k := 2) (by omega)
    have hgm1 : WellScopedVar (d + 4) (.b (.s .z)) = true :=
      bound_of_lt (d := d + 4) (k := 1) (by omega)
    have hgm0 : WellScopedVar (d + 4) (.b .z) = true :=
      bound_of_lt (d := d + 4) (k := 0) (by omega)
    have hmem := (eval_graphMapsAt_any (liftVarPow_wellScoped hF 4)
      hgm3 hgm2 A E4).mp hgm
    rw [evalVar_b4_3 A iNextVal sVal pVal iVal env hgm3,
      evalVar_b4_2 A iNextVal sVal pVal iVal env hgm2,
      evalVar_liftVarPow4_any hF _ A iVal pVal sVal iNextVal env] at hmem
    have hsnd' := (eval_sndAt_any hgm2 hgm1 A E4).mp hsnd
    rw [evalVar_b4_2 A iNextVal sVal pVal iVal env hgm2,
      evalVar_b4_1 A iNextVal sVal pVal iVal env hgm1] at hsnd'
    have hsuccVal := (eval_succAt_any hgm0 hgm3 A E4).mp hsucc
    rw [evalVar_b4_0 A iNextVal sVal pVal iVal env hgm0,
      evalVar_b4_3 A iNextVal sVal pVal iVal env hgm3, hi, ← vnNat_succ] at hsuccVal
    rw [hi] at hmem
    have hmemNext := h i pVal sVal hiOrd hmem hsnd'
    apply (eval_graphMapsAt_any (liftVarPow_wellScoped hF 4)
      hgm0 hgm1 A E4).mpr
    rw [evalVar_b4_0 A iNextVal sVal pVal iVal env hgm0,
      evalVar_b4_1 A iNextVal sVal pVal iVal env hgm1,
      evalVar_liftVarPow4_any hF _ A iVal pVal sVal iNextVal env, hsuccVal]
    exact hmemNext

theorem evalVar_b3_2 {M : Type u} {d : ℕ}
    (a y0 y1 y2 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 3) (.b (.s (.s .z))) = true) :
    EvalVar (.b (.s (.s .z))) hv a
      (pushEnv y0 (pushEnv y1 (pushEnv y2 env))) = y2 := by
  simp only [EvalVar, Index.toNat]
  change pushEnv y0 (pushEnv y1 (pushEnv y2 env))
    ((0 : Fin (d + 1)).succ.succ) = y2
  rw [pushEnv_succ, pushEnv_succ, pushEnv_zero]

theorem eval_envLookupAt_iff_graph {d : ℕ} {envVar kVar valVar : Var}
    (henv : WellScopedVar d envVar = true)
    (hk : WellScopedVar d kVar = true)
    (hval : WellScopedVar d valVar = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) {k0 : ℕ}
    (hkv : EvalVar kVar hk A env = vnNat.{u} k0)
    {h : WellScoped d (envLookupAt envVar kVar valVar) = true} :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (envLookupAt envVar kVar valVar)
        h A env ↔
      ∃ F : ZFSet.{u}, GraphLookupValue F (EvalVar envVar henv A env)
        (EvalVar valVar hval A env) k0 := by
  unfold envLookupAt at h ⊢
  constructor
  · intro hF
    rcases (eval_q_any (fun x y : ZFSet.{u} => x ∈ y) A env).mp hF with
      ⟨F, h1⟩
    let E1 : Fin (d + 1) → ZFSet.{u} := pushEnv F env
    rcases (eval_q_any (fun x y : ZFSet.{u} => x ∈ y) A E1).mp h1 with
      ⟨D, hbody⟩
    let E2 : Fin (d + 2) → ZFSet.{u} := pushEnv D E1
    rcases (eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E2).mp hbody with
      ⟨hSucc, hrest1⟩
    rcases (eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E2).mp hrest1 with
      ⟨hFunc, hrest2⟩
    rcases (eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E2).mp hrest2 with
      ⟨hFirst, hrest3⟩
    rcases (eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E2).mp hrest3 with
      ⟨hStep, hLast⟩
    have hSuccVal := (eval_succAt_any (bound_zero_pair (d + 1))
      (liftVarPow_wellScoped hk 2) A E2).mp hSucc
    rw [evalVar_zero_any_arith A D E1 _,
      evalVar_liftVarPow2_any hk _ A F D env, hkv] at hSuccVal
    have hD : D = vnNat.{u} (k0 + 1) := by
      rw [hSuccVal, ← vnNat_succ]
    have hFuncVal := (eval_funcGraphAt_any (bound_one_scoped d)
      (bound_zero_pair (d + 1)) A E2).mp hFunc
    dsimp only [E2] at hFuncVal
    rw [evalVar_one_any_arith A D F env (bound_one_scoped d),
      evalVar_zero_any_arith A D E1 _, hD] at hFuncVal
    have hFirstVal := (eval_graphFirstAt_any (bound_one_scoped d)
      (liftVarPow_wellScoped henv 2) A E2).mp hFirst
    dsimp only [E2] at hFirstVal
    rw [evalVar_one_any_arith A D F env (bound_one_scoped d),
      evalVar_liftVarPow2_any henv _ A F D env] at hFirstVal
    have hkVal2 : EvalVar (liftVarPow 2 kVar) (liftVarPow_wellScoped hk 2)
        A E2 = vnNat.{u} k0 := by
      rw [evalVar_liftVarPow2_any hk _ A F D env, hkv]
    have hStepVal := (eval_graphStepAll_iff (bound_one_scoped d)
      (liftVarPow_wellScoped hk 2) A E2 hkVal2).mp hStep
    dsimp only [E2] at hStepVal
    rw [evalVar_one_any_arith A D F env (bound_one_scoped d)] at hStepVal
    rcases (eval_q_any (fun x y : ZFSet.{u} => x ∈ y) A E2).mp hLast with
      ⟨P, hLastBody⟩
    let E3 : Fin (d + 3) → ZFSet.{u} := pushEnv P E2
    rcases (eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E3).mp
      hLastBody with ⟨hGP, hFst⟩
    have hGPVal := (eval_graphMapsAt_any
      (F := .b (.s (.s .z))) (a := liftVarPow 3 kVar) (b := .b .z)
      (bound_two_scoped d)
      (liftVarPow_wellScoped hk 3)
      (bound_zero_pair (d + 2)) A E3).mp hGP
    dsimp only [E2, E3] at hGPVal
    rw [evalVar_b3_2 A P D F env (bound_two_scoped d)] at hGPVal
    dsimp only [E1] at hGPVal
    rw [evalVar_liftVarPow3_any hk _ A F D P env, hkv,
      evalVar_zero_any_arith A P (pushEnv D (pushEnv F env))] at hGPVal
    have hFstVal := (eval_fstAt_any
      (p := .b .z) (a := liftVarPow 3 valVar)
      (bound_zero_pair (d + 2))
      (liftVarPow_wellScoped hval 3) A E3).mp hFst
    dsimp only [E1, E2, E3] at hFstVal
    rw [evalVar_zero_any_arith A P (pushEnv D (pushEnv F env)),
      evalVar_liftVarPow3_any hval _ A F D P env] at hFstVal
    refine ⟨F, hFuncVal, hFirstVal, ?_, ?_⟩
    · intro i p s hik hp hs
      exact hStepVal i p s hik hp hs
    · rcases hFstVal with ⟨rest, hrest⟩
      refine ⟨rest, ?_⟩
      rw [hrest] at hGPVal
      exact hGPVal
  · rintro ⟨F, hfunc, hbase, hstep, rest, hlast⟩
    apply (eval_q_any (fun x y : ZFSet.{u} => x ∈ y) A env).mpr
    refine ⟨F, ?_⟩
    let E1 : Fin (d + 1) → ZFSet.{u} := pushEnv F env
    apply (eval_q_any (fun x y : ZFSet.{u} => x ∈ y) A E1).mpr
    refine ⟨vnNat.{u} (k0 + 1), ?_⟩
    let E2 : Fin (d + 2) → ZFSet.{u} := pushEnv (vnNat.{u} (k0 + 1)) E1
    constructor
    · apply (eval_succAt_nat_any (m := k0) (n := k0 + 1)
        (bound_zero_pair (d + 1)) (liftVarPow_wellScoped hk 2) A E2
        ?_ ?_).mpr
      · rfl
      · dsimp only [E1, E2]
        rw [evalVar_liftVarPow2_any hk _ A F (vnNat.{u} (k0 + 1)) env, hkv]
      · dsimp only [E1, E2]
        rw [evalVar_zero_any_arith A (vnNat.{u} (k0 + 1)) (pushEnv F env)]
    constructor
    · apply (eval_funcGraphAt_any (bound_one_scoped d)
        (bound_zero_pair (d + 1)) A E2).mpr
      dsimp only [E1, E2]
      rw [evalVar_one_any_arith A (vnNat.{u} (k0 + 1)) F env (bound_one_scoped d),
        evalVar_zero_any_arith A (vnNat.{u} (k0 + 1)) (pushEnv F env)]
      exact hfunc
    constructor
    · apply (eval_graphFirstAt_any (bound_one_scoped d)
        (liftVarPow_wellScoped henv 2) A E2).mpr
      dsimp only [E1, E2]
      rw [evalVar_one_any_arith A (vnNat.{u} (k0 + 1)) F env (bound_one_scoped d),
        evalVar_liftVarPow2_any henv _ A F (vnNat.{u} (k0 + 1)) env]
      exact hbase
    constructor
    · have hkVal2 : EvalVar (liftVarPow 2 kVar) (liftVarPow_wellScoped hk 2)
          A E2 = vnNat.{u} k0 := by
        dsimp only [E1, E2]
        rw [evalVar_liftVarPow2_any hk _ A F (vnNat.{u} (k0 + 1)) env, hkv]
      apply (eval_graphStepAll_iff (bound_one_scoped d)
        (liftVarPow_wellScoped hk 2) A E2 hkVal2).mpr
      intro i p s hik hp hs
      dsimp only [E1, E2] at hp ⊢
      rw [evalVar_one_any_arith A (vnNat.{u} (k0 + 1)) F env (bound_one_scoped d)] at hp ⊢
      exact hstep i p s hik hp hs
    · let P : ZFSet.{u} := ZFSet.pair (EvalVar valVar hval A env) rest
      apply (eval_q_any (fun x y : ZFSet.{u} => x ∈ y) A E2).mpr
      refine ⟨P, ?_⟩
      let E3 : Fin (d + 3) → ZFSet.{u} := pushEnv P E2
      constructor
      · apply (eval_graphMapsAt_any
          (F := .b (.s (.s .z))) (a := liftVarPow 3 kVar) (b := .b .z)
          (bound_two_scoped d)
          (liftVarPow_wellScoped hk 3)
          (bound_zero_pair (d + 2)) A E3).mpr
        dsimp only [E1, E2, E3]
        rw [evalVar_b3_2 A P (vnNat.{u} (k0 + 1)) F env (bound_two_scoped d),
          evalVar_liftVarPow3_any hk _ A F (vnNat.{u} (k0 + 1)) P env, hkv,
          evalVar_zero_any_arith A P (pushEnv (vnNat.{u} (k0 + 1)) (pushEnv F env))]
        exact hlast
      · apply (eval_fstAt_any
          (p := .b .z) (a := liftVarPow 3 valVar)
          (bound_zero_pair (d + 2))
          (liftVarPow_wellScoped hval 3) A E3).mpr
        dsimp only [E1, E2, E3]
        refine ⟨rest, ?_⟩
        rw [evalVar_zero_any_arith A P (pushEnv (vnNat.{u} (k0 + 1)) (pushEnv F env)),
          evalVar_liftVarPow3_any hval _ A F (vnNat.{u} (k0 + 1)) P env]

theorem eval_envLookupAt_iff {d : ℕ} {envVar kVar valVar : Var}
    (henv : WellScopedVar d envVar = true)
    (hk : WellScopedVar d kVar = true)
    (hval : WellScopedVar d valVar = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) {k : ℕ}
    (hE : EvalVar envVar henv A env = envZF env)
    (hK : EvalVar kVar hk A env = vnNat.{u} k)
    (hkd : k < d) :
    ClassEval (envLookupAt envVar kVar valVar)
        (envLookupAt_wellScoped henv hk hval) A env ↔
      EvalVar valVar hval A env = env ⟨k, hkd⟩ := by
  change Eval (fun x y : ZFSet.{u} => x ∈ y) (envLookupAt envVar kVar valVar)
      (envLookupAt_wellScoped henv hk hval) A env ↔
    EvalVar valVar hval A env = env ⟨k, hkd⟩
  rw [eval_envLookupAt_iff_graph (h := envLookupAt_wellScoped henv hk hval)
    henv hk hval A env hK]
  constructor
  · rintro ⟨F, hF⟩
    rw [hE] at hF
    exact graphLookupValue_eq env hkd hF
  · intro hV
    refine ⟨envGraph (envZF env) k, ?_⟩
    rw [hE, hV]
    exact graphLookupValue_envGraph env hkd

/-! ## The two extension-closed classes `W₀` and `W₁` -/

/-- Object-language validity of a variable code at a finite depth. -/
def isVarZFAt (u dVar : Var) : Formula :=
  orF
    (.q (andF (zeroAt (.b .z)) (tagPairAt (liftVar u) 0 (.b .z))))
    (andF (isFiniteOrdAt dVar)
      (.q (andF (isFiniteOrdAt (.b .z))
        (andF (ordLtAt (.b .z) (liftVar dVar))
          (tagPairAt (liftVar u) 1 (.b .z))))))

theorem isVarZFAt_wellScoped {d : ℕ} {u dVar : Var}
    (hu : WellScopedVar d u = true) (hd : WellScopedVar d dVar = true) :
    WellScoped d (isVarZFAt u dVar) = true := by
  unfold isVarZFAt
  apply orF_wellScoped
  · apply q_ws_arith
    apply andF_wellScoped
    · exact zeroAt_wellScoped (bound_zero_pair d)
    · exact tagPairAt_wellScoped 0 (liftVar_wellScoped hu) (bound_zero_pair d)
  · apply andF_wellScoped
    · exact isFiniteOrdAt_wellScoped hd
    · apply q_ws_arith
      apply andF_wellScoped
      · exact isFiniteOrdAt_wellScoped (bound_zero_pair d)
      apply andF_wellScoped
      · exact ordLtAt_wellScoped (bound_zero_pair d) (liftVar_wellScoped hd)
      · exact tagPairAt_wellScoped 1 (liftVar_wellScoped hu) (bound_zero_pair d)

theorem eval_isVarZFAt_iff {d : ℕ} {u dVar : Var}
    (hu : WellScopedVar d u = true) (hd : WellScopedVar d dVar = true)
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) {k : ℕ}
    (hkv : EvalVar dVar hd A env = vnNat.{u} k)
    {h : WellScoped d (isVarZFAt u dVar) = true} :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (isVarZFAt u dVar) h A env ↔
      ∃ v : Var, EvalVar u hu A env = varZF.{u} v ∧
        WellScopedVar k v = true := by
  unfold isVarZFAt at h ⊢
  rw [eval_orF_any (fun x y : ZFSet.{u} => x ∈ y) A env]
  constructor
  · rintro (hX | hB)
    · rcases (eval_q_any (fun x y : ZFSet.{u} => x ∈ y) A env).mp hX with
        ⟨z, hz⟩
      rcases (eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A
        (pushEnv z env)).mp hz with ⟨hz0, htag⟩
      have hzv : z = (∅ : ZFSet.{u}) :=
        (eval_zeroAt_any (bound_zero_pair d) A (pushEnv z env)).mp hz0
      have htag' := (eval_tagPairAt_any 0 (liftVar_wellScoped hu)
        (bound_zero_pair d) A (pushEnv z env)).mp htag
      rw [evalVar_liftVar hu A z env, evalVar_zero_any_arith,
        hzv, ← vnNat_zero] at htag'
      refine ⟨.x, ?_, rfl⟩
      simpa only [varZF] using htag'
    · rcases (eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A env).mp hB with
        ⟨_, hB2⟩
      rcases (eval_q_any (fun x y : ZFSet.{u} => x ∈ y) A env).mp hB2 with
        ⟨iSet, hiBody⟩
      rcases (eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A
        (pushEnv iSet env)).mp hiBody with ⟨hiFin, hiRest⟩
      rcases (eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A
        (pushEnv iSet env)).mp hiRest with ⟨hiLt, hiTag⟩
      rcases (eval_isFiniteOrdAt_any (bound_zero_pair d) A
        (pushEnv iSet env)).mp hiFin with ⟨i, hi⟩
      rw [evalVar_zero_any_arith A iSet env _] at hi
      have hLtVal : EvalVar (liftVar dVar) (liftVar_wellScoped hd) A
          (pushEnv iSet env) = vnNat.{u} k := by
        rw [evalVar_liftVar hd A iSet env, hkv]
      have hilt := (eval_ordLtAt_any (bound_zero_pair d)
        (liftVar_wellScoped hd) A (pushEnv iSet env) hi hLtVal).mp hiLt
      have htag' := (eval_tagPairAt_any 1 (liftVar_wellScoped hu)
        (bound_zero_pair d) A (pushEnv iSet env)).mp hiTag
      rw [evalVar_liftVar hu A iSet env, evalVar_zero_any_arith, hi] at htag'
      refine ⟨.b (Index.ofNat i), ?_, ?_⟩
      · rw [htag']
        simp only [varZF, Index.toNat_ofNat]
      · simp only [WellScopedVar, decide_eq_true_eq, Index.toNat_ofNat]
        exact hilt
  · rintro ⟨v, huv, hvws⟩
    cases v with
    | x =>
        left
        apply (eval_q_any (fun x y : ZFSet.{u} => x ∈ y) A env).mpr
        refine ⟨(∅ : ZFSet.{u}), ?_⟩
        constructor
        · apply (eval_zeroAt_any (bound_zero_pair d) A
            (pushEnv (∅ : ZFSet.{u}) env)).mpr
          rw [evalVar_zero_any_arith]
        · apply (eval_tagPairAt_any 0 (liftVar_wellScoped hu)
            (bound_zero_pair d) A (pushEnv (∅ : ZFSet.{u}) env)).mpr
          rw [evalVar_liftVar hu A (∅ : ZFSet.{u}) env,
            evalVar_zero_any_arith, ← vnNat_zero]
          simpa only [varZF] using huv
    | b i =>
        right
        rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A env]
        constructor
        · apply (eval_isFiniteOrdAt_any hd A env).mpr
          exact ⟨k, hkv⟩
        · apply (eval_q_any (fun x y : ZFSet.{u} => x ∈ y) A env).mpr
          refine ⟨vnNat.{u} i.toNat, ?_⟩
          constructor
          · apply (eval_isFiniteOrdAt_any (bound_zero_pair d) A
              (pushEnv (vnNat.{u} i.toNat) env)).mpr
            exact ⟨i.toNat, by rw [evalVar_zero_any_arith]⟩
          constructor
          · apply (eval_ordLtAt_mpr (a := i.toNat) (b := k)
              (bound_zero_pair d)
              (liftVar_wellScoped hd) A (pushEnv (vnNat.{u} i.toNat) env)
              ?_ ?_ ?_)
            · rw [evalVar_zero_any_arith]
            · rw [evalVar_liftVar hd A (vnNat.{u} i.toNat) env, hkv]
            · simpa only [WellScopedVar, decide_eq_true_eq] using hvws
          · apply (eval_tagPairAt_any 1 (liftVar_wellScoped hu)
              (bound_zero_pair d) A (pushEnv (vnNat.{u} i.toNat) env)).mpr
            rw [evalVar_liftVar hu A (vnNat.{u} i.toNat) env,
              evalVar_zero_any_arith]
            simpa only [varZF] using huv

/-- Iterated raw universal set quantification. -/
def allMKN : ℕ → MKFormula → MKFormula
  | 0, φ => φ
  | n + 1, φ => allMK (allMKN n φ)

theorem allMKN_wellScoped : ∀ (n : ℕ) {ds dc : ℕ} {φ : MKFormula},
    MKFormula.WellScoped (ds + n) dc φ = true →
    MKFormula.WellScoped ds dc (allMKN n φ) = true := by
  intro n
  induction n with
  | zero =>
      intro ds dc φ h
      simpa only [allMKN, Nat.add_zero] using h
  | succ n ih =>
      intro ds dc φ h
      simp only [allMKN]
      apply allMK_wellScoped
      apply ih (ds := ds + 1) (dc := dc)
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem mkeval_allMK_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {φ : MKFormula}
    {h : MKFormula.WellScoped ds dc (allMK φ) = true}
    (a : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) :
    MKEvalWith trPred (allMK φ) h a senv cenv ↔
      ∀ y : ZFSet.{u}, MKEvalWith trPred φ
        (by simpa only [allMK, MKFormula.WellScoped] using h)
        a (pushEnv y senv) cenv := by
  unfold allMK
  simp only [MKEvalWith, not_exists, not_not]

theorem mkeval_impMK_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {φ ψ : MKFormula}
    {h : MKFormula.WellScoped ds dc (impMK φ ψ) = true}
    (a : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) :
    MKEvalWith trPred (impMK φ ψ) h a senv cenv ↔
      (MKEvalWith trPred φ
          (by
            have hh : MKFormula.WellScoped ds dc φ = true ∧
                MKFormula.WellScoped ds dc ψ = true := by
              simpa only [impMK, MKFormula.WellScoped, Bool.and_eq_true] using h
            exact hh.1) a senv cenv →
        MKEvalWith trPred ψ
          (by
            have hh : MKFormula.WellScoped ds dc φ = true ∧
                MKFormula.WellScoped ds dc ψ = true := by
              simpa only [impMK, MKFormula.WellScoped, Bool.and_eq_true] using h
            exact hh.2) a senv cenv) := by
  unfold impMK
  simp only [MKEvalWith, not_and, not_not]

theorem mkeval_andMK_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {φ ψ : MKFormula}
    {h : MKFormula.WellScoped ds dc (andMK φ ψ) = true}
    (a : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) :
    MKEvalWith trPred (andMK φ ψ) h a senv cenv ↔
      MKEvalWith trPred φ
          (by
            have hh : MKFormula.WellScoped ds dc φ = true ∧
                MKFormula.WellScoped ds dc ψ = true := by
              simpa only [andMK, MKFormula.WellScoped, Bool.and_eq_true] using h
            exact hh.1) a senv cenv ∧
        MKEvalWith trPred ψ
          (by
            have hh : MKFormula.WellScoped ds dc φ = true ∧
                MKFormula.WellScoped ds dc ψ = true := by
              simpa only [andMK, MKFormula.WellScoped, Bool.and_eq_true] using h
            exact hh.2) a senv cenv := by
  unfold andMK
  rfl

def atomAntecedent (tag : ℕ) : Formula :=
  andF (isFiniteOrdAt (.b (.s (.s (.s (.s .z))))))
    (andF (isVarZFAt (.b (.s (.s (.s .z))))
            (.b (.s (.s (.s (.s .z))))))
      (andF (isVarZFAt (.b (.s (.s .z)))
              (.b (.s (.s (.s (.s .z))))))
        (andF (tripleTagAt (.b (.s .z)) tag
                (.b (.s (.s (.s .z)))) (.b (.s (.s .z))))
          (isPairAt (.b .z) (.b (.s .z))
            (.b (.s (.s (.s (.s .z)))))))))

def nAntecedent : Formula :=
  andF (isFiniteOrdAt (.b (.s (.s (.s (.s .z))))))
    (andF (isPairAt (.b (.s .z)) (.b (.s (.s (.s .z))))
            (.b (.s (.s (.s (.s .z))))))
      (andF (tagPairAt (.b (.s (.s .z))) 2 (.b (.s (.s (.s .z)))))
        (isPairAt (.b .z) (.b (.s (.s .z)))
          (.b (.s (.s (.s (.s .z))))))))

def qAntecedent : Formula :=
  andF (isFiniteOrdAt (.b (.s (.s (.s (.s (.s .z)))))))
    (andF (succAt (.b (.s (.s (.s (.s .z)))))
            (.b (.s (.s (.s (.s (.s .z)))))))
      (andF (isPairAt (.b (.s .z)) (.b (.s (.s (.s .z))))
              (.b (.s (.s (.s (.s .z))))))
        (andF (tagPairAt (.b (.s (.s .z))) 4 (.b (.s (.s (.s .z)))))
          (isPairAt (.b .z) (.b (.s (.s .z)))
            (.b (.s (.s (.s (.s (.s .z))))))))))

def cAntecedent : Formula :=
  andF (isFiniteOrdAt (.b (.s (.s (.s (.s (.s (.s .z))))))))
    (andF (isPairAt (.b (.s (.s .z))) (.b (.s (.s (.s (.s (.s .z))))))
            (.b (.s (.s (.s (.s (.s (.s .z))))))))
      (andF (isPairAt (.b (.s .z)) (.b (.s (.s (.s (.s .z)))))
              (.b (.s (.s (.s (.s (.s (.s .z))))))))
        (andF (tripleTagAt (.b (.s (.s (.s .z)))) 3
                (.b (.s (.s (.s (.s (.s .z))))))
                (.b (.s (.s (.s (.s .z))))))
          (isPairAt (.b .z) (.b (.s (.s (.s .z))))
            (.b (.s (.s (.s (.s (.s (.s .z)))))))))))

/-- Closure of a class under the `e` or `m` atom constructor. -/
def atomClauseW0 (tag : ℕ) (C_idx : Index) : MKFormula :=
  allMKN 5
    (impMK
      (Formula.toMK (atomAntecedent tag))
      (.mc (.b .z) C_idx))

theorem atomClauseW0_wellScoped {ds dc : ℕ} {C_idx : Index}
    (tag : ℕ) (hC : C_idx.toNat < dc) :
    MKFormula.WellScoped ds dc (atomClauseW0 tag C_idx) = true := by
  unfold atomClauseW0
  apply allMKN_wellScoped
  apply impMK_wellScoped
  · apply toMK_wellScoped
    unfold atomAntecedent
    unfold WellScoped
    apply andF_wellScoped
    · exact isFiniteOrdAt_wellScoped
        (bound_of_lt (d := ds + 5) (k := 4) (by omega))
    apply andF_wellScoped
    · exact isVarZFAt_wellScoped
        (bound_of_lt (d := ds + 5) (k := 3) (by omega))
        (bound_of_lt (d := ds + 5) (k := 4) (by omega))
    apply andF_wellScoped
    · exact isVarZFAt_wellScoped
        (bound_of_lt (d := ds + 5) (k := 2) (by omega))
        (bound_of_lt (d := ds + 5) (k := 4) (by omega))
    apply andF_wellScoped
    · exact tripleTagAt_wellScoped tag
        (bound_of_lt (d := ds + 5) (k := 1) (by omega))
        (bound_of_lt (d := ds + 5) (k := 3) (by omega))
        (bound_of_lt (d := ds + 5) (k := 2) (by omega))
    · exact isPairAt_wellScoped
        (bound_of_lt (d := ds + 5) (k := 0) (by omega))
        (bound_of_lt (d := ds + 5) (k := 1) (by omega))
        (bound_of_lt (d := ds + 5) (k := 4) (by omega))
  · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨bound_of_lt (d := ds + 5) (k := 0) (by omega), hC⟩

/-- Closure under the unary negation constructor. -/
def nClauseW0 (C_idx : Index) : MKFormula :=
  allMKN 5
    (impMK
      (andMK (Formula.toMK nAntecedent) (.mc (.b (.s .z)) C_idx))
      (.mc (.b .z) C_idx))

theorem nClauseW0_wellScoped {ds dc : ℕ} {C_idx : Index}
    (hC : C_idx.toNat < dc) :
    MKFormula.WellScoped ds dc (nClauseW0 C_idx) = true := by
  unfold nClauseW0
  apply allMKN_wellScoped
  apply impMK_wellScoped
  · apply andMK_wellScoped
    · apply toMK_wellScoped
      unfold nAntecedent
      unfold WellScoped
      apply andF_wellScoped
      · exact isFiniteOrdAt_wellScoped
          (bound_of_lt (d := ds + 5) (k := 4) (by omega))
      apply andF_wellScoped
      · exact isPairAt_wellScoped
          (bound_of_lt (d := ds + 5) (k := 1) (by omega))
          (bound_of_lt (d := ds + 5) (k := 3) (by omega))
          (bound_of_lt (d := ds + 5) (k := 4) (by omega))
      apply andF_wellScoped
      · exact tagPairAt_wellScoped 2
          (bound_of_lt (d := ds + 5) (k := 2) (by omega))
          (bound_of_lt (d := ds + 5) (k := 3) (by omega))
      · exact isPairAt_wellScoped
          (bound_of_lt (d := ds + 5) (k := 0) (by omega))
          (bound_of_lt (d := ds + 5) (k := 2) (by omega))
          (bound_of_lt (d := ds + 5) (k := 4) (by omega))
    · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨bound_of_lt (d := ds + 5) (k := 1) (by omega), hC⟩
  · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨bound_of_lt (d := ds + 5) (k := 0) (by omega), hC⟩

/-- Closure under the unary set quantifier constructor. -/
def qClauseW0 (C_idx : Index) : MKFormula :=
  allMKN 6
    (impMK
      (andMK (Formula.toMK qAntecedent) (.mc (.b (.s .z)) C_idx))
      (.mc (.b .z) C_idx))

theorem qClauseW0_wellScoped {ds dc : ℕ} {C_idx : Index}
    (hC : C_idx.toNat < dc) :
    MKFormula.WellScoped ds dc (qClauseW0 C_idx) = true := by
  unfold qClauseW0
  apply allMKN_wellScoped
  apply impMK_wellScoped
  · apply andMK_wellScoped
    · apply toMK_wellScoped
      unfold qAntecedent
      unfold WellScoped
      apply andF_wellScoped
      · exact isFiniteOrdAt_wellScoped
          (bound_of_lt (d := ds + 6) (k := 5) (by omega))
      apply andF_wellScoped
      · exact succAt_wellScoped
          (bound_of_lt (d := ds + 6) (k := 4) (by omega))
          (bound_of_lt (d := ds + 6) (k := 5) (by omega))
      apply andF_wellScoped
      · exact isPairAt_wellScoped
          (bound_of_lt (d := ds + 6) (k := 1) (by omega))
          (bound_of_lt (d := ds + 6) (k := 3) (by omega))
          (bound_of_lt (d := ds + 6) (k := 4) (by omega))
      apply andF_wellScoped
      · exact tagPairAt_wellScoped 4
          (bound_of_lt (d := ds + 6) (k := 2) (by omega))
          (bound_of_lt (d := ds + 6) (k := 3) (by omega))
      · exact isPairAt_wellScoped
          (bound_of_lt (d := ds + 6) (k := 0) (by omega))
          (bound_of_lt (d := ds + 6) (k := 2) (by omega))
          (bound_of_lt (d := ds + 6) (k := 5) (by omega))
    · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨bound_of_lt (d := ds + 6) (k := 1) (by omega), hC⟩
  · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨bound_of_lt (d := ds + 6) (k := 0) (by omega), hC⟩

/-- Closure under the binary conjunction constructor. -/
def cClauseW0 (C_idx : Index) : MKFormula :=
  allMKN 7
    (impMK
      (andMK (andMK (Formula.toMK cAntecedent) (.mc (.b (.s (.s .z))) C_idx))
        (.mc (.b (.s .z)) C_idx))
      (.mc (.b .z) C_idx))

theorem cClauseW0_wellScoped {ds dc : ℕ} {C_idx : Index}
    (hC : C_idx.toNat < dc) :
    MKFormula.WellScoped ds dc (cClauseW0 C_idx) = true := by
  unfold cClauseW0
  apply allMKN_wellScoped
  apply impMK_wellScoped
  · apply andMK_wellScoped
    · apply andMK_wellScoped
      · apply toMK_wellScoped
        unfold cAntecedent
        unfold WellScoped
        apply andF_wellScoped
        · exact isFiniteOrdAt_wellScoped
            (bound_of_lt (d := ds + 7) (k := 6) (by omega))
        apply andF_wellScoped
        · exact isPairAt_wellScoped
            (bound_of_lt (d := ds + 7) (k := 2) (by omega))
            (bound_of_lt (d := ds + 7) (k := 5) (by omega))
            (bound_of_lt (d := ds + 7) (k := 6) (by omega))
        apply andF_wellScoped
        · exact isPairAt_wellScoped
            (bound_of_lt (d := ds + 7) (k := 1) (by omega))
            (bound_of_lt (d := ds + 7) (k := 4) (by omega))
            (bound_of_lt (d := ds + 7) (k := 6) (by omega))
        apply andF_wellScoped
        · exact tripleTagAt_wellScoped 3
            (bound_of_lt (d := ds + 7) (k := 3) (by omega))
            (bound_of_lt (d := ds + 7) (k := 5) (by omega))
            (bound_of_lt (d := ds + 7) (k := 4) (by omega))
        · exact isPairAt_wellScoped
            (bound_of_lt (d := ds + 7) (k := 0) (by omega))
            (bound_of_lt (d := ds + 7) (k := 3) (by omega))
            (bound_of_lt (d := ds + 7) (k := 6) (by omega))
      · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨bound_of_lt (d := ds + 7) (k := 2) (by omega), hC⟩
    · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨bound_of_lt (d := ds + 7) (k := 1) (by omega), hC⟩
  · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨bound_of_lt (d := ds + 7) (k := 0) (by omega), hC⟩

def isClosedW0 (C_idx : Index) : MKFormula :=
  andMK (atomClauseW0 0 C_idx)
    (andMK (atomClauseW0 1 C_idx)
      (andMK (nClauseW0 C_idx)
        (andMK (cClauseW0 C_idx) (qClauseW0 C_idx))))

def isClosedW1 (C_idx : Index) : MKFormula :=
  andMK (isClosedW0 C_idx) (atomClauseW0 5 C_idx)

theorem isClosedW0_wellScoped {ds dc : ℕ} {C_idx : Index}
    (hC : C_idx.toNat < dc) :
    MKFormula.WellScoped ds dc (isClosedW0 C_idx) = true := by
  unfold isClosedW0
  apply andMK_wellScoped
  · exact atomClauseW0_wellScoped 0 hC
  apply andMK_wellScoped
  · exact atomClauseW0_wellScoped 1 hC
  apply andMK_wellScoped
  · exact nClauseW0_wellScoped hC
  apply andMK_wellScoped
  · exact cClauseW0_wellScoped hC
  · exact qClauseW0_wellScoped hC

theorem isClosedW1_wellScoped {ds dc : ℕ} {C_idx : Index}
    (hC : C_idx.toNat < dc) :
    MKFormula.WellScoped ds dc (isClosedW1 C_idx) = true :=
  andMK_wellScoped (isClosedW0_wellScoped hC) (atomClauseW0_wellScoped 5 hC)

def memW0At (aVar dVar : Var) : MKFormula :=
  allClassMK
    (impMK (isClosedW0 .z)
      (allMK
        (impMK
          (Formula.toMK (isPairAt (.b .z) (liftVar aVar) (liftVar dVar)))
          (.mc (.b .z) .z))))

def memW1At (aVar dVar : Var) : MKFormula :=
  allClassMK
    (impMK (isClosedW1 .z)
      (allMK
        (impMK
          (Formula.toMK (isPairAt (.b .z) (liftVar aVar) (liftVar dVar)))
          (.mc (.b .z) .z))))

theorem memW0At_wellScoped {ds dc : ℕ} {aVar dVar : Var}
    (ha : WellScopedVar ds aVar = true) (hd : WellScopedVar ds dVar = true) :
    MKFormula.WellScoped ds dc (memW0At aVar dVar) = true := by
  unfold memW0At
  apply allClassMK_wellScoped
  apply impMK_wellScoped
  · exact isClosedW0_wellScoped (by simp)
  apply allMK_wellScoped
  apply impMK_wellScoped
  · apply toMK_wellScoped
    apply isPairAt_wellScoped
    · exact bound_zero_pair ds
    · exact liftVar_wellScoped ha
    · exact liftVar_wellScoped hd
  · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨bound_zero_pair ds, by simp⟩

theorem memW1At_wellScoped {ds dc : ℕ} {aVar dVar : Var}
    (ha : WellScopedVar ds aVar = true) (hd : WellScopedVar ds dVar = true) :
    MKFormula.WellScoped ds dc (memW1At aVar dVar) = true := by
  unfold memW1At
  apply allClassMK_wellScoped
  apply impMK_wellScoped
  · exact isClosedW1_wellScoped (by simp)
  apply allMK_wellScoped
  apply impMK_wellScoped
  · apply toMK_wellScoped
    apply isPairAt_wellScoped
    · exact bound_zero_pair ds
    · exact liftVar_wellScoped ha
    · exact liftVar_wellScoped hd
  · simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨bound_zero_pair ds, by simp⟩

theorem evalVar_b5_0 {M : Type u} {d : ℕ}
    (a y0 y1 y2 y3 y4 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 5) (.b .z) = true) :
    EvalVar (.b .z) hv a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 env))))) = y0 := by
  simp only [EvalVar, Index.toNat]
  change (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 env))))) ((0 : Fin (d + 5))) = y0
  rw [pushEnv_zero]

theorem evalVar_b5_1 {M : Type u} {d : ℕ}
    (a y0 y1 y2 y3 y4 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 5) (.b (.s .z)) = true) :
    EvalVar (.b (.s .z)) hv a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 env))))) = y1 := by
  simp only [EvalVar, Index.toNat]
  change (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 env))))) ((0 : Fin (d + 4)).succ) = y1
  rw [pushEnv_succ]
  rw [pushEnv_zero]

theorem evalVar_b5_2 {M : Type u} {d : ℕ}
    (a y0 y1 y2 y3 y4 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 5) (.b (.s (.s .z))) = true) :
    EvalVar (.b (.s (.s .z))) hv a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 env))))) = y2 := by
  simp only [EvalVar, Index.toNat]
  change (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 env))))) ((0 : Fin (d + 3)).succ.succ) = y2
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_zero]

theorem evalVar_b5_3 {M : Type u} {d : ℕ}
    (a y0 y1 y2 y3 y4 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 5) (.b (.s (.s (.s .z)))) = true) :
    EvalVar (.b (.s (.s (.s .z)))) hv a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 env))))) = y3 := by
  simp only [EvalVar, Index.toNat]
  change (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 env))))) ((0 : Fin (d + 2)).succ.succ.succ) = y3
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_zero]

theorem evalVar_b5_4 {M : Type u} {d : ℕ}
    (a y0 y1 y2 y3 y4 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 5) (.b (.s (.s (.s (.s .z))))) = true) :
    EvalVar (.b (.s (.s (.s (.s .z))))) hv a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 env))))) = y4 := by
  simp only [EvalVar, Index.toNat]
  change (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 env))))) ((0 : Fin (d + 1)).succ.succ.succ.succ) = y4
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_zero]

theorem evalVar_b6_0 {M : Type u} {d : ℕ}
    (a y0 y1 y2 y3 y4 y5 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 6) (.b .z) = true) :
    EvalVar (.b .z) hv a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 env)))))) = y0 := by
  simp only [EvalVar, Index.toNat]
  change (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 env)))))) ((0 : Fin (d + 6))) = y0
  rw [pushEnv_zero]

theorem evalVar_b6_1 {M : Type u} {d : ℕ}
    (a y0 y1 y2 y3 y4 y5 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 6) (.b (.s .z)) = true) :
    EvalVar (.b (.s .z)) hv a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 env)))))) = y1 := by
  simp only [EvalVar, Index.toNat]
  change (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 env)))))) ((0 : Fin (d + 5)).succ) = y1
  rw [pushEnv_succ]
  rw [pushEnv_zero]

theorem evalVar_b6_2 {M : Type u} {d : ℕ}
    (a y0 y1 y2 y3 y4 y5 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 6) (.b (.s (.s .z))) = true) :
    EvalVar (.b (.s (.s .z))) hv a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 env)))))) = y2 := by
  simp only [EvalVar, Index.toNat]
  change (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 env)))))) ((0 : Fin (d + 4)).succ.succ) = y2
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_zero]

theorem evalVar_b6_3 {M : Type u} {d : ℕ}
    (a y0 y1 y2 y3 y4 y5 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 6) (.b (.s (.s (.s .z)))) = true) :
    EvalVar (.b (.s (.s (.s .z)))) hv a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 env)))))) = y3 := by
  simp only [EvalVar, Index.toNat]
  change (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 env)))))) ((0 : Fin (d + 3)).succ.succ.succ) = y3
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_zero]

theorem evalVar_b6_4 {M : Type u} {d : ℕ}
    (a y0 y1 y2 y3 y4 y5 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 6) (.b (.s (.s (.s (.s .z))))) = true) :
    EvalVar (.b (.s (.s (.s (.s .z))))) hv a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 env)))))) = y4 := by
  simp only [EvalVar, Index.toNat]
  change (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 env)))))) ((0 : Fin (d + 2)).succ.succ.succ.succ) = y4
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_zero]

theorem evalVar_b6_5 {M : Type u} {d : ℕ}
    (a y0 y1 y2 y3 y4 y5 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 6) (.b (.s (.s (.s (.s (.s .z)))))) = true) :
    EvalVar (.b (.s (.s (.s (.s (.s .z)))))) hv a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 env)))))) = y5 := by
  simp only [EvalVar, Index.toNat]
  change (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 env)))))) ((0 : Fin (d + 1)).succ.succ.succ.succ.succ) = y5
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_zero]

theorem evalVar_b7_0 {M : Type u} {d : ℕ}
    (a y0 y1 y2 y3 y4 y5 y6 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 7) (.b .z) = true) :
    EvalVar (.b .z) hv a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 env))))))) = y0 := by
  simp only [EvalVar, Index.toNat]
  change (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 env))))))) ((0 : Fin (d + 7))) = y0
  rw [pushEnv_zero]

theorem evalVar_b7_1 {M : Type u} {d : ℕ}
    (a y0 y1 y2 y3 y4 y5 y6 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 7) (.b (.s .z)) = true) :
    EvalVar (.b (.s .z)) hv a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 env))))))) = y1 := by
  simp only [EvalVar, Index.toNat]
  change (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 env))))))) ((0 : Fin (d + 6)).succ) = y1
  rw [pushEnv_succ]
  rw [pushEnv_zero]

theorem evalVar_b7_2 {M : Type u} {d : ℕ}
    (a y0 y1 y2 y3 y4 y5 y6 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 7) (.b (.s (.s .z))) = true) :
    EvalVar (.b (.s (.s .z))) hv a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 env))))))) = y2 := by
  simp only [EvalVar, Index.toNat]
  change (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 env))))))) ((0 : Fin (d + 5)).succ.succ) = y2
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_zero]

theorem evalVar_b7_3 {M : Type u} {d : ℕ}
    (a y0 y1 y2 y3 y4 y5 y6 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 7) (.b (.s (.s (.s .z)))) = true) :
    EvalVar (.b (.s (.s (.s .z)))) hv a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 env))))))) = y3 := by
  simp only [EvalVar, Index.toNat]
  change (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 env))))))) ((0 : Fin (d + 4)).succ.succ.succ) = y3
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_zero]

theorem evalVar_b7_4 {M : Type u} {d : ℕ}
    (a y0 y1 y2 y3 y4 y5 y6 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 7) (.b (.s (.s (.s (.s .z))))) = true) :
    EvalVar (.b (.s (.s (.s (.s .z))))) hv a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 env))))))) = y4 := by
  simp only [EvalVar, Index.toNat]
  change (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 env))))))) ((0 : Fin (d + 3)).succ.succ.succ.succ) = y4
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_zero]

theorem evalVar_b7_5 {M : Type u} {d : ℕ}
    (a y0 y1 y2 y3 y4 y5 y6 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 7) (.b (.s (.s (.s (.s (.s .z)))))) = true) :
    EvalVar (.b (.s (.s (.s (.s (.s .z)))))) hv a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 env))))))) = y5 := by
  simp only [EvalVar, Index.toNat]
  change (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 env))))))) ((0 : Fin (d + 2)).succ.succ.succ.succ.succ) = y5
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_zero]

theorem evalVar_b7_6 {M : Type u} {d : ℕ}
    (a y0 y1 y2 y3 y4 y5 y6 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 7) (.b (.s (.s (.s (.s (.s (.s .z))))))) = true) :
    EvalVar (.b (.s (.s (.s (.s (.s (.s .z))))))) hv a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 env))))))) = y6 := by
  simp only [EvalVar, Index.toNat]
  change (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 env))))))) ((0 : Fin (d + 1)).succ.succ.succ.succ.succ.succ) = y6
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_succ]
  rw [pushEnv_zero]


def VarOK (u d : ZFSet.{u}) : Prop :=
  ∃ (v : Var) (k : ℕ), d = vnNat.{u} k ∧ u = varZF.{u} v ∧
    WellScopedVar k v = true

def ClosedW0 (C : ZFSet.{u} → Prop) : Prop :=
  (∀ d u v : ZFSet.{u}, VarOK u d → VarOK v d →
    C (ZFSet.pair (ZFSet.pair (vnNat.{u} 0) (ZFSet.pair u v)) d)) ∧
  (∀ d u v : ZFSet.{u}, VarOK u d → VarOK v d →
    C (ZFSet.pair (ZFSet.pair (vnNat.{u} 1) (ZFSet.pair u v)) d)) ∧
  (∀ (d a : ZFSet.{u}), (∃ k, d = vnNat.{u} k) →
    C (ZFSet.pair a d) →
    C (ZFSet.pair (ZFSet.pair (vnNat.{u} 2) a) d)) ∧
  (∀ (d a b : ZFSet.{u}), (∃ k, d = vnNat.{u} k) →
    C (ZFSet.pair a d) → C (ZFSet.pair b d) →
    C (ZFSet.pair (ZFSet.pair (vnNat.{u} 3) (ZFSet.pair a b)) d)) ∧
  (∀ (k : ℕ) (a : ZFSet.{u}),
    C (ZFSet.pair a (vnNat.{u} (k + 1))) →
    C (ZFSet.pair (ZFSet.pair (vnNat.{u} 4) a) (vnNat.{u} k)))

def ClosedW1 (C : ZFSet.{u} → Prop) : Prop :=
  ClosedW0 C ∧
    (∀ d u v : ZFSet.{u}, VarOK u d → VarOK v d →
      C (ZFSet.pair (ZFSet.pair (vnNat.{u} 5) (ZFSet.pair u v)) d))

theorem atomAntecedent_wellScoped (tag : ℕ) (ds : ℕ) :
    WellScoped (ds + 5) (atomAntecedent tag) = true := by
  unfold atomAntecedent
  unfold WellScoped
  apply andF_wellScoped
  · exact isFiniteOrdAt_wellScoped
      (bound_of_lt (d := ds + 5) (k := 4) (by omega))
  apply andF_wellScoped
  · exact isVarZFAt_wellScoped
      (bound_of_lt (d := ds + 5) (k := 3) (by omega))
      (bound_of_lt (d := ds + 5) (k := 4) (by omega))
  apply andF_wellScoped
  · exact isVarZFAt_wellScoped
      (bound_of_lt (d := ds + 5) (k := 2) (by omega))
      (bound_of_lt (d := ds + 5) (k := 4) (by omega))
  apply andF_wellScoped
  · exact tripleTagAt_wellScoped tag
      (bound_of_lt (d := ds + 5) (k := 1) (by omega))
      (bound_of_lt (d := ds + 5) (k := 3) (by omega))
      (bound_of_lt (d := ds + 5) (k := 2) (by omega))
  · exact isPairAt_wellScoped
      (bound_of_lt (d := ds + 5) (k := 0) (by omega))
      (bound_of_lt (d := ds + 5) (k := 1) (by omega))
      (bound_of_lt (d := ds + 5) (k := 4) (by omega))

theorem nAntecedent_wellScoped (ds : ℕ) :
    WellScoped (ds + 5) nAntecedent = true := by
  unfold nAntecedent
  unfold WellScoped
  apply andF_wellScoped
  · exact isFiniteOrdAt_wellScoped
      (bound_of_lt (d := ds + 5) (k := 4) (by omega))
  apply andF_wellScoped
  · exact isPairAt_wellScoped
      (bound_of_lt (d := ds + 5) (k := 1) (by omega))
      (bound_of_lt (d := ds + 5) (k := 3) (by omega))
      (bound_of_lt (d := ds + 5) (k := 4) (by omega))
  apply andF_wellScoped
  · exact tagPairAt_wellScoped 2
      (bound_of_lt (d := ds + 5) (k := 2) (by omega))
      (bound_of_lt (d := ds + 5) (k := 3) (by omega))
  · exact isPairAt_wellScoped
      (bound_of_lt (d := ds + 5) (k := 0) (by omega))
      (bound_of_lt (d := ds + 5) (k := 2) (by omega))
      (bound_of_lt (d := ds + 5) (k := 4) (by omega))

theorem qAntecedent_wellScoped (ds : ℕ) :
    WellScoped (ds + 6) qAntecedent = true := by
  unfold qAntecedent
  unfold WellScoped
  apply andF_wellScoped
  · exact isFiniteOrdAt_wellScoped
      (bound_of_lt (d := ds + 6) (k := 5) (by omega))
  apply andF_wellScoped
  · exact succAt_wellScoped
      (bound_of_lt (d := ds + 6) (k := 4) (by omega))
      (bound_of_lt (d := ds + 6) (k := 5) (by omega))
  apply andF_wellScoped
  · exact isPairAt_wellScoped
      (bound_of_lt (d := ds + 6) (k := 1) (by omega))
      (bound_of_lt (d := ds + 6) (k := 3) (by omega))
      (bound_of_lt (d := ds + 6) (k := 4) (by omega))
  apply andF_wellScoped
  · exact tagPairAt_wellScoped 4
      (bound_of_lt (d := ds + 6) (k := 2) (by omega))
      (bound_of_lt (d := ds + 6) (k := 3) (by omega))
  · exact isPairAt_wellScoped
      (bound_of_lt (d := ds + 6) (k := 0) (by omega))
      (bound_of_lt (d := ds + 6) (k := 2) (by omega))
      (bound_of_lt (d := ds + 6) (k := 5) (by omega))

theorem cAntecedent_wellScoped (ds : ℕ) :
    WellScoped (ds + 7) cAntecedent = true := by
  unfold cAntecedent
  unfold WellScoped
  apply andF_wellScoped
  · exact isFiniteOrdAt_wellScoped
      (bound_of_lt (d := ds + 7) (k := 6) (by omega))
  apply andF_wellScoped
  · exact isPairAt_wellScoped
      (bound_of_lt (d := ds + 7) (k := 2) (by omega))
      (bound_of_lt (d := ds + 7) (k := 5) (by omega))
      (bound_of_lt (d := ds + 7) (k := 6) (by omega))
  apply andF_wellScoped
  · exact isPairAt_wellScoped
      (bound_of_lt (d := ds + 7) (k := 1) (by omega))
      (bound_of_lt (d := ds + 7) (k := 4) (by omega))
      (bound_of_lt (d := ds + 7) (k := 6) (by omega))
  apply andF_wellScoped
  · exact tripleTagAt_wellScoped 3
      (bound_of_lt (d := ds + 7) (k := 3) (by omega))
      (bound_of_lt (d := ds + 7) (k := 5) (by omega))
      (bound_of_lt (d := ds + 7) (k := 4) (by omega))
  · exact isPairAt_wellScoped
      (bound_of_lt (d := ds + 7) (k := 0) (by omega))
      (bound_of_lt (d := ds + 7) (k := 3) (by omega))
      (bound_of_lt (d := ds + 7) (k := 6) (by omega))

theorem mkeval_atomClauseW0_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {C_idx : Index} (tag : ℕ) (hC : C_idx.toNat < dc)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped ds dc (atomClauseW0 tag C_idx) = true} :
    MKEvalWith trPred (atomClauseW0 tag C_idx) h A senv cenv ↔
      ∀ d u v : ZFSet.{u}, VarOK u d → VarOK v d →
        cenv ⟨C_idx.toNat, hC⟩
          (ZFSet.pair (ZFSet.pair (vnNat.{u} tag) (ZFSet.pair u v)) d) := by
  unfold atomClauseW0
  constructor
  · intro hE d u v hu hv
    rcases hu with ⟨va, k, hdk, hua, hkva⟩
    rcases hv with ⟨vb, l, hdl, hvb, hkvb⟩
    have hkl : k = l := vnNat_injective (hdk.symm.trans hdl)
    subst l
    let P : ZFSet.{u} := ZFSet.pair (vnNat.{u} tag) (ZFSet.pair u v)
    let Q : ZFSet.{u} := ZFSet.pair P d
    let E1 : Fin (ds + 1) → ZFSet.{u} := pushEnv d senv
    let E2 : Fin (ds + 2) → ZFSet.{u} := pushEnv u E1
    let E3 : Fin (ds + 3) → ZFSet.{u} := pushEnv v E2
    let E4 : Fin (ds + 4) → ZFSet.{u} := pushEnv P E3
    let E5 : Fin (ds + 5) → ZFSet.{u} := pushEnv Q E4
    simp only [allMKN] at hE
    rw [mkeval_allMK_iff trPred A senv cenv] at hE
    have h1 := hE d
    rw [mkeval_allMK_iff trPred A E1 cenv] at h1
    have h2 := h1 u
    rw [mkeval_allMK_iff trPred A E2 cenv] at h2
    have h3 := h2 v
    rw [mkeval_allMK_iff trPred A E3 cenv] at h3
    have h4 := h3 P
    rw [mkeval_allMK_iff trPred A E4 cenv] at h4
    have h5 := h4 Q
    have hImp := (mkeval_impMK_iff trPred A E5 cenv).mp h5
    have hv0 : WellScopedVar (ds + 5) (.b .z) = true :=
      bound_zero_pair (ds + 4)
    have hv1 : WellScopedVar (ds + 5) (.b (.s .z)) = true :=
      bound_one_scoped (ds + 3)
    have hv2 : WellScopedVar (ds + 5) (.b (.s (.s .z))) = true :=
      bound_two_scoped (ds + 2)
    have hv3 : WellScopedVar (ds + 5) (.b (.s (.s (.s .z)))) = true := by
      unfold WellScopedVar
      rw [decide_eq_true_eq]
      simp only [Index.toNat_s, Index.toNat_z]
      omega
    have hv4 : WellScopedVar (ds + 5)
        (.b (.s (.s (.s (.s .z))))) = true := by
      unfold WellScopedVar
      rw [decide_eq_true_eq]
      simp only [Index.toNat_s, Index.toNat_z]
      omega
    have hDval : EvalVar (.b (.s (.s (.s (.s .z))))) hv4 A E5 =
        vnNat.{u} k := by
      rw [evalVar_b5_4 A Q P v u d senv hv4, hdk]
    have hantU : WellScoped (ds + 5)
        (andF (isFiniteOrdAt (.b (.s (.s (.s (.s .z))))))
          (andF (isVarZFAt (.b (.s (.s (.s .z))))
                  (.b (.s (.s (.s (.s .z))))))
            (andF (isVarZFAt (.b (.s (.s .z)))
                    (.b (.s (.s (.s (.s .z))))))
              (andF (tripleTagAt (.b (.s .z)) tag
                      (.b (.s (.s (.s .z)))) (.b (.s (.s .z))))
                (isPairAt (.b .z) (.b (.s .z))
                  (.b (.s (.s (.s (.s .z)))))))))) = true := by
      simpa only [atomAntecedent] using atomAntecedent_wellScoped tag ds
    have hAntEval : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (andF (isFiniteOrdAt (.b (.s (.s (.s (.s .z))))))
          (andF (isVarZFAt (.b (.s (.s (.s .z))))
                  (.b (.s (.s (.s (.s .z))))))
            (andF (isVarZFAt (.b (.s (.s .z)))
                    (.b (.s (.s (.s (.s .z))))))
              (andF (tripleTagAt (.b (.s .z)) tag
                      (.b (.s (.s (.s .z)))) (.b (.s (.s .z))))
                (isPairAt (.b .z) (.b (.s .z))
                  (.b (.s (.s (.s (.s .z)))))))))) hantU A E5 := by
      rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E5]
      constructor
      · apply (eval_isFiniteOrdAt_any hv4 A E5).mpr
        exact ⟨k, hDval⟩
      rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E5]
      constructor
      · apply (eval_isVarZFAt_iff hv3 hv4 A E5 hDval).mpr
        refine ⟨va, ?_, hkva⟩
        rw [evalVar_b5_3 A Q P v u d senv hv3, hua]
      rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E5]
      constructor
      · apply (eval_isVarZFAt_iff hv2 hv4 A E5 hDval).mpr
        refine ⟨vb, ?_, hkvb⟩
        rw [evalVar_b5_2 A Q P v u d senv hv2, hvb]
      rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E5]
      constructor
      · apply (eval_tripleTagAt_any tag hv1 hv3 hv2 A E5).mpr
        rw [evalVar_b5_1 A Q P v u d senv hv1,
          evalVar_b5_3 A Q P v u d senv hv3,
          evalVar_b5_2 A Q P v u d senv hv2]
      · apply (eval_isPairAt_any hv0 hv1 hv4 A E5).mpr
        rw [evalVar_b5_0 A Q P v u d senv hv0,
          evalVar_b5_1 A Q P v u d senv hv1,
          evalVar_b5_4 A Q P v u d senv hv4]
    have hConcl := hImp ((mkevalWith_toMK_iff trPred (atomAntecedent tag)
      (atomAntecedent_wellScoped tag ds) _ A E5 cenv).mpr
      (by simpa only [atomAntecedent] using hAntEval))
    dsimp only [MKEvalWith] at hConcl
    rw [evalVar_zero_any_arith A Q E4 _] at hConcl
    simpa only [P, Q] using hConcl
  · intro hClosed
    simp only [allMKN]
    rw [mkeval_allMK_iff trPred A senv cenv]
    intro d1
    rw [mkeval_allMK_iff trPred A (pushEnv d1 senv) cenv]
    intro u1
    rw [mkeval_allMK_iff trPred A (pushEnv u1 (pushEnv d1 senv)) cenv]
    intro v1
    rw [mkeval_allMK_iff trPred A
      (pushEnv v1 (pushEnv u1 (pushEnv d1 senv))) cenv]
    intro p1
    rw [mkeval_allMK_iff trPred A
      (pushEnv p1 (pushEnv v1 (pushEnv u1 (pushEnv d1 senv)))) cenv]
    intro q1
    let E5 : Fin (ds + 5) → ZFSet.{u} :=
      pushEnv q1 (pushEnv p1 (pushEnv v1 (pushEnv u1 (pushEnv d1 senv))))
    rw [mkeval_impMK_iff trPred A E5 cenv]
    intro hAnt
    have hAntEval : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (atomAntecedent tag)
        (atomAntecedent_wellScoped tag ds) A E5 :=
      (mkevalWith_toMK_iff trPred (atomAntecedent tag)
        (atomAntecedent_wellScoped tag ds) _ A E5 cenv).mp hAnt
    have hantU : WellScoped (ds + 5)
        (andF (isFiniteOrdAt (.b (.s (.s (.s (.s .z))))))
          (andF (isVarZFAt (.b (.s (.s (.s .z))))
                  (.b (.s (.s (.s (.s .z))))))
            (andF (isVarZFAt (.b (.s (.s .z)))
                    (.b (.s (.s (.s (.s .z))))))
              (andF (tripleTagAt (.b (.s .z)) tag
                      (.b (.s (.s (.s .z)))) (.b (.s (.s .z))))
                (isPairAt (.b .z) (.b (.s .z))
                  (.b (.s (.s (.s (.s .z)))))))))) = true := by
      simpa only [atomAntecedent] using atomAntecedent_wellScoped tag ds
    have hAntEval' : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (andF (isFiniteOrdAt (.b (.s (.s (.s (.s .z))))))
          (andF (isVarZFAt (.b (.s (.s (.s .z))))
                  (.b (.s (.s (.s (.s .z))))))
            (andF (isVarZFAt (.b (.s (.s .z)))
                    (.b (.s (.s (.s (.s .z))))))
              (andF (tripleTagAt (.b (.s .z)) tag
                      (.b (.s (.s (.s .z)))) (.b (.s (.s .z))))
                (isPairAt (.b .z) (.b (.s .z))
                  (.b (.s (.s (.s (.s .z))))))))))
        hantU A E5 := by
      simpa only [atomAntecedent] using hAntEval
    rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E5] at hAntEval'
    rcases hAntEval' with ⟨hFin, hrest⟩
    rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E5] at hrest
    rcases hrest with ⟨hVarU, hrest⟩
    rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E5] at hrest
    rcases hrest with ⟨hVarV, hrest⟩
    rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E5] at hrest
    rcases hrest with ⟨hTriple, hPair⟩
    have hv0 : WellScopedVar (ds + 5) (.b .z) = true :=
      bound_zero_pair (ds + 4)
    have hv1 : WellScopedVar (ds + 5) (.b (.s .z)) = true :=
      bound_one_scoped (ds + 3)
    have hv2 : WellScopedVar (ds + 5) (.b (.s (.s .z))) = true :=
      bound_two_scoped (ds + 2)
    have hv3 : WellScopedVar (ds + 5) (.b (.s (.s (.s .z)))) = true := by
      unfold WellScopedVar
      rw [decide_eq_true_eq]
      simp only [Index.toNat_s, Index.toNat_z]
      omega
    have hv4 : WellScopedVar (ds + 5)
        (.b (.s (.s (.s (.s .z))))) = true := by
      unfold WellScopedVar
      rw [decide_eq_true_eq]
      simp only [Index.toNat_s, Index.toNat_z]
      omega
    rcases (eval_isFiniteOrdAt_any hv4 A E5).mp hFin with ⟨k, hk⟩
    rw [evalVar_b5_4 A q1 p1 v1 u1 d1 senv hv4] at hk
    have hDval : EvalVar (.b (.s (.s (.s (.s .z))))) hv4 A E5 =
        vnNat.{u} k := by
      rw [evalVar_b5_4 A q1 p1 v1 u1 d1 senv hv4, hk]
    rcases (eval_isVarZFAt_iff hv3 hv4 A E5 hDval).mp hVarU with
      ⟨va, hua, hkva⟩
    rw [evalVar_b5_3 A q1 p1 v1 u1 d1 senv hv3] at hua
    rcases (eval_isVarZFAt_iff hv2 hv4 A E5 hDval).mp hVarV with
      ⟨vb, hvb, hkvb⟩
    rw [evalVar_b5_2 A q1 p1 v1 u1 d1 senv hv2] at hvb
    have hTV := (eval_tripleTagAt_any tag hv1 hv3 hv2 A E5).mp hTriple
    rw [evalVar_b5_1 A q1 p1 v1 u1 d1 senv hv1,
      evalVar_b5_3 A q1 p1 v1 u1 d1 senv hv3,
      evalVar_b5_2 A q1 p1 v1 u1 d1 senv hv2] at hTV
    have hPV := (eval_isPairAt_any hv0 hv1 hv4 A E5).mp hPair
    rw [evalVar_b5_0 A q1 p1 v1 u1 d1 senv hv0,
      evalVar_b5_1 A q1 p1 v1 u1 d1 senv hv1,
      evalVar_b5_4 A q1 p1 v1 u1 d1 senv hv4] at hPV
    have hOKu : VarOK u1 d1 := ⟨va, k, hk, hua, hkva⟩
    have hOKv : VarOK v1 d1 := ⟨vb, k, hk, hvb, hkvb⟩
    have hq : q1 = ZFSet.pair (ZFSet.pair (vnNat.{u} tag) (ZFSet.pair u1 v1)) d1 := by
      rw [hPV, hTV]
    dsimp only [MKEvalWith]
    rw [evalVar_zero_any_arith A q1 (pushEnv p1
      (pushEnv v1 (pushEnv u1 (pushEnv d1 senv)))) _]
    rw [hq]
    exact hClosed d1 u1 v1 hOKu hOKv

theorem mkeval_nClauseW0_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {C_idx : Index} (hC : C_idx.toNat < dc)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped ds dc (nClauseW0 C_idx) = true} :
    MKEvalWith trPred (nClauseW0 C_idx) h A senv cenv ↔
      ∀ (d a : ZFSet.{u}), (∃ k, d = vnNat.{u} k) →
        cenv ⟨C_idx.toNat, hC⟩ (ZFSet.pair a d) →
        cenv ⟨C_idx.toNat, hC⟩
          (ZFSet.pair (ZFSet.pair (vnNat.{u} 2) a) d) := by
  unfold nClauseW0
  constructor
  · intro hE d a hfin hCa
    rcases hfin with ⟨k, hdk⟩
    let P : ZFSet.{u} := ZFSet.pair (vnNat.{u} 2) a
    let Old : ZFSet.{u} := ZFSet.pair a d
    let New : ZFSet.{u} := ZFSet.pair P d
    let E1 : Fin (ds + 1) → ZFSet.{u} := pushEnv d senv
    let E2 : Fin (ds + 2) → ZFSet.{u} := pushEnv a E1
    let E3 : Fin (ds + 3) → ZFSet.{u} := pushEnv P E2
    let E4 : Fin (ds + 4) → ZFSet.{u} := pushEnv Old E3
    let E5 : Fin (ds + 5) → ZFSet.{u} := pushEnv New E4
    simp only [allMKN] at hE
    rw [mkeval_allMK_iff trPred A senv cenv] at hE
    have h1 := hE d
    rw [mkeval_allMK_iff trPred A E1 cenv] at h1
    have h2 := h1 a
    rw [mkeval_allMK_iff trPred A E2 cenv] at h2
    have h3 := h2 P
    rw [mkeval_allMK_iff trPred A E3 cenv] at h3
    have h4 := h3 Old
    rw [mkeval_allMK_iff trPred A E4 cenv] at h4
    have h5 := h4 New
    have hImp := (mkeval_impMK_iff trPred A E5 cenv).mp h5
    have hv0 : WellScopedVar (ds + 5) (.b .z) = true := bound_zero_pair (ds + 4)
    have hv1 : WellScopedVar (ds + 5) (.b (.s .z)) = true := bound_one_scoped (ds + 3)
    have hv2 : WellScopedVar (ds + 5) (.b (.s (.s .z))) = true := bound_two_scoped (ds + 2)
    have hv3 : WellScopedVar (ds + 5) (.b (.s (.s (.s .z)))) = true := by
      unfold WellScopedVar
      rw [decide_eq_true_eq]
      simp only [Index.toNat_s, Index.toNat_z]
      omega
    have hv4 : WellScopedVar (ds + 5) (.b (.s (.s (.s (.s .z))))) = true := by
      unfold WellScopedVar
      rw [decide_eq_true_eq]
      simp only [Index.toNat_s, Index.toNat_z]
      omega
    have hD : EvalVar (.b (.s (.s (.s (.s .z))))) hv4 A E5 = vnNat.{u} k := by
      rw [evalVar_b5_4 A New Old P a d senv hv4, hdk]
    have hant : WellScoped (ds + 5)
        (andF (isFiniteOrdAt (.b (.s (.s (.s (.s .z))))))
          (andF (isPairAt (.b (.s .z)) (.b (.s (.s (.s .z))))
                  (.b (.s (.s (.s (.s .z))))))
            (andF (tagPairAt (.b (.s (.s .z))) 2 (.b (.s (.s (.s .z)))))
              (isPairAt (.b .z) (.b (.s (.s .z)))
                (.b (.s (.s (.s (.s .z))))))))) = true := by
      simpa only [nAntecedent] using nAntecedent_wellScoped ds
    have hMKant : MKFormula.WellScoped (ds + 5) dc
        (Formula.toMK nAntecedent) = true :=
      toMK_wellScoped (nAntecedent_wellScoped ds)
    have hAntEval : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (andF (isFiniteOrdAt (.b (.s (.s (.s (.s .z))))))
          (andF (isPairAt (.b (.s .z)) (.b (.s (.s (.s .z))))
                  (.b (.s (.s (.s (.s .z))))))
            (andF (tagPairAt (.b (.s (.s .z))) 2 (.b (.s (.s (.s .z)))))
              (isPairAt (.b .z) (.b (.s (.s .z)))
                (.b (.s (.s (.s (.s .z))))))))) hant A E5 := by
      rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E5]
      constructor
      · apply (eval_isFiniteOrdAt_any hv4 A E5).mpr
        exact ⟨k, hD⟩
      rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E5]
      constructor
      · apply (eval_isPairAt_any hv1 hv3 hv4 A E5).mpr
        rw [evalVar_b5_1 A New Old P a d senv hv1,
          evalVar_b5_3 A New Old P a d senv hv3,
          evalVar_b5_4 A New Old P a d senv hv4]
      rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E5]
      constructor
      · apply (eval_tagPairAt_any 2 hv2 hv3 A E5).mpr
        rw [evalVar_b5_2 A New Old P a d senv hv2,
          evalVar_b5_3 A New Old P a d senv hv3]
      · apply (eval_isPairAt_any hv0 hv2 hv4 A E5).mpr
        rw [evalVar_b5_0 A New Old P a d senv hv0,
          evalVar_b5_2 A New Old P a d senv hv2,
          evalVar_b5_4 A New Old P a d senv hv4]
    have hAntAnd := hImp ((mkeval_andMK_iff trPred A E5 cenv).mpr
      ⟨(mkevalWith_toMK_iff trPred (nAntecedent) (nAntecedent_wellScoped ds)
        hMKant A E5 cenv).mpr (by simpa only [nAntecedent] using hAntEval),
        (by
          dsimp only [MKEvalWith]
          rw [evalVar_b5_1 A New Old P a d senv hv1]
          exact hCa)⟩)
    have hConcl : cenv ⟨C_idx.toNat, hC⟩ New := by
      dsimp only [MKEvalWith] at hAntAnd
      rw [evalVar_b5_0 A New Old P a d senv hv0] at hAntAnd
      exact hAntAnd
    simpa only [New, P] using hConcl
  · intro hClosed
    simp only [allMKN]
    rw [mkeval_allMK_iff trPred A senv cenv]
    intro d
    rw [mkeval_allMK_iff trPred A (pushEnv d senv) cenv]
    intro a
    rw [mkeval_allMK_iff trPred A (pushEnv a (pushEnv d senv)) cenv]
    intro p
    rw [mkeval_allMK_iff trPred A (pushEnv p (pushEnv a (pushEnv d senv))) cenv]
    intro old
    rw [mkeval_allMK_iff trPred A
      (pushEnv old (pushEnv p (pushEnv a (pushEnv d senv)))) cenv]
    intro new
    let E5 : Fin (ds + 5) → ZFSet.{u} :=
      pushEnv new (pushEnv old (pushEnv p (pushEnv a (pushEnv d senv))))
    rw [mkeval_impMK_iff trPred A E5 cenv]
    intro hAnt
    rcases (mkeval_andMK_iff trPred A E5 cenv).mp hAnt with ⟨hAntF, hOld⟩
    have hAntEval := (mkevalWith_toMK_iff trPred nAntecedent
      (nAntecedent_wellScoped ds) (toMK_wellScoped (nAntecedent_wellScoped ds))
      A E5 cenv).mp hAntF
    have hv0 : WellScopedVar (ds + 5) (.b .z) = true := bound_zero_pair (ds + 4)
    have hv1 : WellScopedVar (ds + 5) (.b (.s .z)) = true := bound_one_scoped (ds + 3)
    have hv2 : WellScopedVar (ds + 5) (.b (.s (.s .z))) = true := bound_two_scoped (ds + 2)
    have hv3 : WellScopedVar (ds + 5) (.b (.s (.s (.s .z)))) = true := by
      unfold WellScopedVar
      rw [decide_eq_true_eq]
      simp only [Index.toNat_s, Index.toNat_z]
      omega
    have hv4 : WellScopedVar (ds + 5) (.b (.s (.s (.s (.s .z))))) = true := by
      unfold WellScopedVar
      rw [decide_eq_true_eq]
      simp only [Index.toNat_s, Index.toNat_z]
      omega
    have hantU : WellScoped (ds + 5)
        (andF (isFiniteOrdAt (.b (.s (.s (.s (.s .z))))))
          (andF (isPairAt (.b (.s .z)) (.b (.s (.s (.s .z))))
                  (.b (.s (.s (.s (.s .z))))))
            (andF (tagPairAt (.b (.s (.s .z))) 2 (.b (.s (.s (.s .z)))))
              (isPairAt (.b .z) (.b (.s (.s .z)))
                (.b (.s (.s (.s (.s .z))))))))) = true := by
      simpa only [nAntecedent] using nAntecedent_wellScoped ds
    have hAntEval' : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (andF (isFiniteOrdAt (.b (.s (.s (.s (.s .z))))))
          (andF (isPairAt (.b (.s .z)) (.b (.s (.s (.s .z))))
                  (.b (.s (.s (.s (.s .z))))))
            (andF (tagPairAt (.b (.s (.s .z))) 2 (.b (.s (.s (.s .z)))))
              (isPairAt (.b .z) (.b (.s (.s .z)))
                (.b (.s (.s (.s (.s .z))))))))) hantU A E5 := by
      simpa only [nAntecedent] using hAntEval
    rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E5] at hAntEval'
    rcases hAntEval' with ⟨hFin, hrest⟩
    rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E5] at hrest
    rcases hrest with ⟨hPairOld, hrest⟩
    rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E5] at hrest
    rcases hrest with ⟨hTag, hPairNew⟩
    rcases (eval_isFiniteOrdAt_any hv4 A E5).mp hFin with ⟨k, hk⟩
    rw [evalVar_b5_4 A new old p a d senv hv4] at hk
    have hOldPair := (eval_isPairAt_any hv1 hv3 hv4 A E5).mp hPairOld
    rw [evalVar_b5_1 A new old p a d senv hv1,
      evalVar_b5_3 A new old p a d senv hv3,
      evalVar_b5_4 A new old p a d senv hv4] at hOldPair
    have hTagVal := (eval_tagPairAt_any 2 hv2 hv3 A E5).mp hTag
    rw [evalVar_b5_2 A new old p a d senv hv2,
      evalVar_b5_3 A new old p a d senv hv3] at hTagVal
    have hNewPair := (eval_isPairAt_any hv0 hv2 hv4 A E5).mp hPairNew
    rw [evalVar_b5_0 A new old p a d senv hv0,
      evalVar_b5_2 A new old p a d senv hv2,
      evalVar_b5_4 A new old p a d senv hv4] at hNewPair
    have holdC : cenv ⟨C_idx.toNat, hC⟩ (ZFSet.pair a d) := by
      dsimp only [MKEvalWith] at hOld
      rw [evalVar_b5_1 A new old p a d senv hv1] at hOld
      simpa only [hOldPair] using hOld
    have hclosed := hClosed d a ⟨k, hk⟩ holdC
    have hnewEq : new = ZFSet.pair (ZFSet.pair (vnNat.{u} 2) a) d := by
      rw [hNewPair, hTagVal]
    dsimp only [MKEvalWith]
    rw [evalVar_b5_0 A new old p a d senv hv0]
    rw [hnewEq]
    exact hclosed

theorem mkeval_qClauseW0_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {C_idx : Index} (hC : C_idx.toNat < dc)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped ds dc (qClauseW0 C_idx) = true} :
    MKEvalWith trPred (qClauseW0 C_idx) h A senv cenv ↔
      ∀ (k : ℕ) (a : ZFSet.{u}),
        cenv ⟨C_idx.toNat, hC⟩ (ZFSet.pair a (vnNat.{u} (k + 1))) →
        cenv ⟨C_idx.toNat, hC⟩
          (ZFSet.pair (ZFSet.pair (vnNat.{u} 4) a) (vnNat.{u} k)) := by
  unfold qClauseW0
  constructor
  · intro hE k a hCa
    let d : ZFSet.{u} := vnNat.{u} k
    let dsx : ZFSet.{u} := vnNat.{u} (k + 1)
    let P : ZFSet.{u} := ZFSet.pair (vnNat.{u} 4) a
    let Old : ZFSet.{u} := ZFSet.pair a dsx
    let New : ZFSet.{u} := ZFSet.pair P d
    let E1 : Fin (ds + 1) → ZFSet.{u} := pushEnv d senv
    let E2 : Fin (ds + 2) → ZFSet.{u} := pushEnv dsx E1
    let E3 : Fin (ds + 3) → ZFSet.{u} := pushEnv a E2
    let E4 : Fin (ds + 4) → ZFSet.{u} := pushEnv P E3
    let E5 : Fin (ds + 5) → ZFSet.{u} := pushEnv Old E4
    let E6 : Fin (ds + 6) → ZFSet.{u} := pushEnv New E5
    simp only [allMKN] at hE
    rw [mkeval_allMK_iff trPred A senv cenv] at hE
    have h1 := hE d
    rw [mkeval_allMK_iff trPred A E1 cenv] at h1
    have h2 := h1 dsx
    rw [mkeval_allMK_iff trPred A E2 cenv] at h2
    have h3 := h2 a
    rw [mkeval_allMK_iff trPred A E3 cenv] at h3
    have h4 := h3 P
    rw [mkeval_allMK_iff trPred A E4 cenv] at h4
    have h5 := h4 Old
    rw [mkeval_allMK_iff trPred A E5 cenv] at h5
    have h6 := h5 New
    have hImp := (mkeval_impMK_iff trPred A E6 cenv).mp h6
    have hv0 : WellScopedVar (ds + 6) (.b .z) = true := bound_zero_pair (ds + 5)
    have hv1 : WellScopedVar (ds + 6) (.b (.s .z)) = true := bound_one_scoped (ds + 4)
    have hv2 : WellScopedVar (ds + 6) (.b (.s (.s .z))) = true := bound_two_scoped (ds + 3)
    have hv3 : WellScopedVar (ds + 6) (.b (.s (.s (.s .z)))) = true := by
      unfold WellScopedVar
      rw [decide_eq_true_eq]
      simp only [Index.toNat_s, Index.toNat_z]
      omega
    have hv4 : WellScopedVar (ds + 6) (.b (.s (.s (.s (.s .z))))) = true := by
      unfold WellScopedVar
      rw [decide_eq_true_eq]
      simp only [Index.toNat_s, Index.toNat_z]
      omega
    have hv5 : WellScopedVar (ds + 6) (.b (.s (.s (.s (.s (.s .z)))))) = true := by
      unfold WellScopedVar
      rw [decide_eq_true_eq]
      simp only [Index.toNat_s, Index.toNat_z]
      omega
    have hantU : WellScoped (ds + 6)
        (andF (isFiniteOrdAt (.b (.s (.s (.s (.s (.s .z)))))))
          (andF (succAt (.b (.s (.s (.s (.s .z)))))
                  (.b (.s (.s (.s (.s (.s .z)))))))
            (andF (isPairAt (.b (.s .z)) (.b (.s (.s (.s .z))))
                    (.b (.s (.s (.s (.s .z))))))
              (andF (tagPairAt (.b (.s (.s .z))) 4 (.b (.s (.s (.s .z)))))
                (isPairAt (.b .z) (.b (.s (.s .z)))
                  (.b (.s (.s (.s (.s (.s .z))))))))))) = true := by
      simpa only [qAntecedent] using qAntecedent_wellScoped ds
    have hMKant : MKFormula.WellScoped (ds + 6) dc
        (Formula.toMK qAntecedent) = true :=
      toMK_wellScoped (qAntecedent_wellScoped ds)
    have hAntEval : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (andF (isFiniteOrdAt (.b (.s (.s (.s (.s (.s .z)))))))
          (andF (succAt (.b (.s (.s (.s (.s .z)))))
                  (.b (.s (.s (.s (.s (.s .z)))))))
            (andF (isPairAt (.b (.s .z)) (.b (.s (.s (.s .z))))
                    (.b (.s (.s (.s (.s .z))))))
              (andF (tagPairAt (.b (.s (.s .z))) 4 (.b (.s (.s (.s .z)))))
                (isPairAt (.b .z) (.b (.s (.s .z)))
                  (.b (.s (.s (.s (.s (.s .z))))))))))) hantU A E6 := by
      rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E6]
      constructor
      · apply (eval_isFiniteOrdAt_any hv5 A E6).mpr
        refine ⟨k, ?_⟩
        rw [evalVar_b6_5 A New Old P a dsx d senv hv5]
      rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E6]
      constructor
      · apply (eval_succAt_any hv4 hv5 A E6).mpr
        rw [evalVar_b6_4 A New Old P a dsx d senv hv4,
          evalVar_b6_5 A New Old P a dsx d senv hv5]
        dsimp only [dsx, d]
        rw [vnNat_succ]
      rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E6]
      constructor
      · apply (eval_isPairAt_any hv1 hv3 hv4 A E6).mpr
        rw [evalVar_b6_1 A New Old P a dsx d senv hv1,
          evalVar_b6_3 A New Old P a dsx d senv hv3,
          evalVar_b6_4 A New Old P a dsx d senv hv4]
      rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E6]
      constructor
      · apply (eval_tagPairAt_any 4 hv2 hv3 A E6).mpr
        rw [evalVar_b6_2 A New Old P a dsx d senv hv2,
          evalVar_b6_3 A New Old P a dsx d senv hv3]
      · apply (eval_isPairAt_any hv0 hv2 hv5 A E6).mpr
        rw [evalVar_b6_0 A New Old P a dsx d senv hv0,
          evalVar_b6_2 A New Old P a dsx d senv hv2,
          evalVar_b6_5 A New Old P a dsx d senv hv5]
    have hAntAnd := hImp ((mkeval_andMK_iff trPred A E6 cenv).mpr
      ⟨(mkevalWith_toMK_iff trPred (qAntecedent) (qAntecedent_wellScoped ds)
        hMKant A E6 cenv).mpr (by simpa only [qAntecedent] using hAntEval),
        (by
          dsimp only [MKEvalWith]
          rw [evalVar_b6_1 A New Old P a dsx d senv hv1]
          exact hCa)⟩)
    have hConcl : cenv ⟨C_idx.toNat, hC⟩ New := by
      dsimp only [MKEvalWith] at hAntAnd
      rw [evalVar_b6_0 A New Old P a dsx d senv hv0] at hAntAnd
      exact hAntAnd
    simpa only [New, P, d] using hConcl
  · intro hClosed
    simp only [allMKN]
    rw [mkeval_allMK_iff trPred A senv cenv]
    intro d
    rw [mkeval_allMK_iff trPred A (pushEnv d senv) cenv]
    intro dsx
    rw [mkeval_allMK_iff trPred A (pushEnv dsx (pushEnv d senv)) cenv]
    intro a
    rw [mkeval_allMK_iff trPred A (pushEnv a (pushEnv dsx (pushEnv d senv))) cenv]
    intro p
    rw [mkeval_allMK_iff trPred A
      (pushEnv p (pushEnv a (pushEnv dsx (pushEnv d senv)))) cenv]
    intro old
    rw [mkeval_allMK_iff trPred A
      (pushEnv old (pushEnv p (pushEnv a (pushEnv dsx (pushEnv d senv))))) cenv]
    intro new
    let E6 : Fin (ds + 6) → ZFSet.{u} :=
      pushEnv new (pushEnv old (pushEnv p (pushEnv a (pushEnv dsx (pushEnv d senv)))))
    rw [mkeval_impMK_iff trPred A E6 cenv]
    intro hAnt
    rcases (mkeval_andMK_iff trPred A E6 cenv).mp hAnt with ⟨hAntF, hOld⟩
    have hAntEval := (mkevalWith_toMK_iff trPred qAntecedent
      (qAntecedent_wellScoped ds) (toMK_wellScoped (qAntecedent_wellScoped ds))
      A E6 cenv).mp hAntF
    have hv0 : WellScopedVar (ds + 6) (.b .z) = true := bound_zero_pair (ds + 5)
    have hv1 : WellScopedVar (ds + 6) (.b (.s .z)) = true := bound_one_scoped (ds + 4)
    have hv2 : WellScopedVar (ds + 6) (.b (.s (.s .z))) = true := bound_two_scoped (ds + 3)
    have hv3 : WellScopedVar (ds + 6) (.b (.s (.s (.s .z)))) = true := by
      unfold WellScopedVar
      rw [decide_eq_true_eq]
      simp only [Index.toNat_s, Index.toNat_z]
      omega
    have hv4 : WellScopedVar (ds + 6) (.b (.s (.s (.s (.s .z))))) = true := by
      unfold WellScopedVar
      rw [decide_eq_true_eq]
      simp only [Index.toNat_s, Index.toNat_z]
      omega
    have hv5 : WellScopedVar (ds + 6) (.b (.s (.s (.s (.s (.s .z)))))) = true := by
      unfold WellScopedVar
      rw [decide_eq_true_eq]
      simp only [Index.toNat_s, Index.toNat_z]
      omega
    have hantU : WellScoped (ds + 6)
        (andF (isFiniteOrdAt (.b (.s (.s (.s (.s (.s .z)))))))
          (andF (succAt (.b (.s (.s (.s (.s .z)))))
                  (.b (.s (.s (.s (.s (.s .z)))))))
            (andF (isPairAt (.b (.s .z)) (.b (.s (.s (.s .z))))
                    (.b (.s (.s (.s (.s .z))))))
              (andF (tagPairAt (.b (.s (.s .z))) 4 (.b (.s (.s (.s .z)))))
                (isPairAt (.b .z) (.b (.s (.s .z)))
                  (.b (.s (.s (.s (.s (.s .z))))))))))) = true := by
      simpa only [qAntecedent] using qAntecedent_wellScoped ds
    have hAntEval' : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (andF (isFiniteOrdAt (.b (.s (.s (.s (.s (.s .z)))))))
          (andF (succAt (.b (.s (.s (.s (.s .z)))))
                  (.b (.s (.s (.s (.s (.s .z)))))))
            (andF (isPairAt (.b (.s .z)) (.b (.s (.s (.s .z))))
                    (.b (.s (.s (.s (.s .z))))))
              (andF (tagPairAt (.b (.s (.s .z))) 4 (.b (.s (.s (.s .z)))))
                (isPairAt (.b .z) (.b (.s (.s .z)))
                  (.b (.s (.s (.s (.s (.s .z))))))))))) hantU A E6 := by
      simpa only [qAntecedent] using hAntEval
    rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E6] at hAntEval'
    rcases hAntEval' with ⟨hFin, hrest⟩
    rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E6] at hrest
    rcases hrest with ⟨hSucc, hrest⟩
    rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E6] at hrest
    rcases hrest with ⟨hOldPair, hrest⟩
    rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E6] at hrest
    rcases hrest with ⟨hTag, hNewPair⟩
    rcases (eval_isFiniteOrdAt_any hv5 A E6).mp hFin with ⟨k, hk⟩
    rw [evalVar_b6_5 A new old p a dsx d senv hv5] at hk
    have hSuccVal := (eval_succAt_any hv4 hv5 A E6).mp hSucc
    rw [evalVar_b6_4 A new old p a dsx d senv hv4,
      evalVar_b6_5 A new old p a dsx d senv hv5, hk, ← vnNat_succ] at hSuccVal
    have hOldPair' := (eval_isPairAt_any hv1 hv3 hv4 A E6).mp hOldPair
    rw [evalVar_b6_1 A new old p a dsx d senv hv1,
      evalVar_b6_3 A new old p a dsx d senv hv3,
      evalVar_b6_4 A new old p a dsx d senv hv4, hSuccVal] at hOldPair'
    have hTagVal := (eval_tagPairAt_any 4 hv2 hv3 A E6).mp hTag
    rw [evalVar_b6_2 A new old p a dsx d senv hv2,
      evalVar_b6_3 A new old p a dsx d senv hv3] at hTagVal
    have hNewPair' := (eval_isPairAt_any hv0 hv2 hv5 A E6).mp hNewPair
    rw [evalVar_b6_0 A new old p a dsx d senv hv0,
      evalVar_b6_2 A new old p a dsx d senv hv2,
      evalVar_b6_5 A new old p a dsx d senv hv5] at hNewPair'
    have holdC : cenv ⟨C_idx.toNat, hC⟩
        (ZFSet.pair a (vnNat.{u} (k + 1))) := by
      dsimp only [MKEvalWith] at hOld
      rw [evalVar_b6_1 A new old p a dsx d senv hv1] at hOld
      simpa only [hOldPair'] using hOld
    have hclosed := hClosed k a holdC
    have hnewEq : new = ZFSet.pair (ZFSet.pair (vnNat.{u} 4) a) (vnNat.{u} k) := by
      rw [hNewPair', hTagVal, hk]
    dsimp only [MKEvalWith]
    rw [evalVar_b6_0 A new old p a dsx d senv hv0]
    rw [hnewEq]
    exact hclosed

theorem mkeval_cClauseW0_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {C_idx : Index} (hC : C_idx.toNat < dc)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped ds dc (cClauseW0 C_idx) = true} :
    MKEvalWith trPred (cClauseW0 C_idx) h A senv cenv ↔
      ∀ (d a b : ZFSet.{u}), (∃ k, d = vnNat.{u} k) →
        cenv ⟨C_idx.toNat, hC⟩ (ZFSet.pair a d) →
        cenv ⟨C_idx.toNat, hC⟩ (ZFSet.pair b d) →
        cenv ⟨C_idx.toNat, hC⟩
          (ZFSet.pair (ZFSet.pair (vnNat.{u} 3) (ZFSet.pair a b)) d) := by
  unfold cClauseW0
  constructor
  · intro hE d a b hfin hCa hCb
    rcases hfin with ⟨k, hdk⟩
    let P : ZFSet.{u} := ZFSet.pair (vnNat.{u} 3) (ZFSet.pair a b)
    let OldA : ZFSet.{u} := ZFSet.pair a d
    let OldB : ZFSet.{u} := ZFSet.pair b d
    let New : ZFSet.{u} := ZFSet.pair P d
    let E1 : Fin (ds + 1) → ZFSet.{u} := pushEnv d senv
    let E2 : Fin (ds + 2) → ZFSet.{u} := pushEnv a E1
    let E3 : Fin (ds + 3) → ZFSet.{u} := pushEnv b E2
    let E4 : Fin (ds + 4) → ZFSet.{u} := pushEnv P E3
    let E5 : Fin (ds + 5) → ZFSet.{u} := pushEnv OldA E4
    let E6 : Fin (ds + 6) → ZFSet.{u} := pushEnv OldB E5
    let E7 : Fin (ds + 7) → ZFSet.{u} := pushEnv New E6
    simp only [allMKN] at hE
    rw [mkeval_allMK_iff trPred A senv cenv] at hE
    have h1 := hE d
    rw [mkeval_allMK_iff trPred A E1 cenv] at h1
    have h2 := h1 a
    rw [mkeval_allMK_iff trPred A E2 cenv] at h2
    have h3 := h2 b
    rw [mkeval_allMK_iff trPred A E3 cenv] at h3
    have h4 := h3 P
    rw [mkeval_allMK_iff trPred A E4 cenv] at h4
    have h5 := h4 OldA
    rw [mkeval_allMK_iff trPred A E5 cenv] at h5
    have h6 := h5 OldB
    rw [mkeval_allMK_iff trPred A E6 cenv] at h6
    have h7 := h6 New
    have hImp := (mkeval_impMK_iff trPred A E7 cenv).mp h7
    have hv0 : WellScopedVar (ds + 7) (.b .z) = true := bound_zero_pair (ds + 6)
    have hv1 : WellScopedVar (ds + 7) (.b (.s .z)) = true := bound_one_scoped (ds + 5)
    have hv2 : WellScopedVar (ds + 7) (.b (.s (.s .z))) = true := bound_two_scoped (ds + 4)
    have hv3 : WellScopedVar (ds + 7) (.b (.s (.s (.s .z)))) = true := by
      unfold WellScopedVar
      rw [decide_eq_true_eq]
      simp only [Index.toNat_s, Index.toNat_z]
      omega
    have hv4 : WellScopedVar (ds + 7) (.b (.s (.s (.s (.s .z))))) = true := by
      unfold WellScopedVar
      rw [decide_eq_true_eq]
      simp only [Index.toNat_s, Index.toNat_z]
      omega
    have hv5 : WellScopedVar (ds + 7) (.b (.s (.s (.s (.s (.s .z)))))) = true := by
      unfold WellScopedVar
      rw [decide_eq_true_eq]
      simp only [Index.toNat_s, Index.toNat_z]
      omega
    have hv6 : WellScopedVar (ds + 7)
        (.b (.s (.s (.s (.s (.s (.s .z))))))) = true := by
      unfold WellScopedVar
      rw [decide_eq_true_eq]
      simp only [Index.toNat_s, Index.toNat_z]
      omega
    have hantU : WellScoped (ds + 7)
        (andF (isFiniteOrdAt (.b (.s (.s (.s (.s (.s (.s .z))))))))
          (andF (isPairAt (.b (.s (.s .z))) (.b (.s (.s (.s (.s (.s .z))))))
                  (.b (.s (.s (.s (.s (.s (.s .z))))))))
            (andF (isPairAt (.b (.s .z)) (.b (.s (.s (.s (.s .z)))))
                    (.b (.s (.s (.s (.s (.s (.s .z))))))))
              (andF (tripleTagAt (.b (.s (.s (.s .z)))) 3
                      (.b (.s (.s (.s (.s (.s .z))))))
                      (.b (.s (.s (.s (.s .z))))))
                (isPairAt (.b .z) (.b (.s (.s (.s .z))))
                  (.b (.s (.s (.s (.s (.s (.s .z)))))))))))) = true := by
      simpa only [cAntecedent] using cAntecedent_wellScoped ds
    have hMKant : MKFormula.WellScoped (ds + 7) dc
        (Formula.toMK cAntecedent) = true :=
      toMK_wellScoped (cAntecedent_wellScoped ds)
    have hAntEval : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (andF (isFiniteOrdAt (.b (.s (.s (.s (.s (.s (.s .z))))))))
          (andF (isPairAt (.b (.s (.s .z))) (.b (.s (.s (.s (.s (.s .z))))))
                  (.b (.s (.s (.s (.s (.s (.s .z))))))))
            (andF (isPairAt (.b (.s .z)) (.b (.s (.s (.s (.s .z)))))
                    (.b (.s (.s (.s (.s (.s (.s .z))))))))
              (andF (tripleTagAt (.b (.s (.s (.s .z)))) 3
                      (.b (.s (.s (.s (.s (.s .z))))))
                      (.b (.s (.s (.s (.s .z))))))
                (isPairAt (.b .z) (.b (.s (.s (.s .z))))
                  (.b (.s (.s (.s (.s (.s (.s .z)))))))))))) hantU A E7 := by
      rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E7]
      constructor
      · apply (eval_isFiniteOrdAt_any hv6 A E7).mpr
        refine ⟨k, ?_⟩
        rw [evalVar_b7_6 A New OldB OldA P b a d senv hv6]
        exact hdk
      rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E7]
      constructor
      · apply (eval_isPairAt_any hv2 hv5 hv6 A E7).mpr
        rw [evalVar_b7_2 A New OldB OldA P b a d senv hv2,
          evalVar_b7_5 A New OldB OldA P b a d senv hv5,
          evalVar_b7_6 A New OldB OldA P b a d senv hv6]
      rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E7]
      constructor
      · apply (eval_isPairAt_any hv1 hv4 hv6 A E7).mpr
        rw [evalVar_b7_1 A New OldB OldA P b a d senv hv1,
          evalVar_b7_4 A New OldB OldA P b a d senv hv4,
          evalVar_b7_6 A New OldB OldA P b a d senv hv6]
      rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E7]
      constructor
      · apply (eval_tripleTagAt_any 3 hv3 hv5 hv4 A E7).mpr
        rw [evalVar_b7_3 A New OldB OldA P b a d senv hv3,
          evalVar_b7_5 A New OldB OldA P b a d senv hv5,
          evalVar_b7_4 A New OldB OldA P b a d senv hv4]
      · apply (eval_isPairAt_any hv0 hv3 hv6 A E7).mpr
        rw [evalVar_b7_0 A New OldB OldA P b a d senv hv0,
          evalVar_b7_3 A New OldB OldA P b a d senv hv3,
          evalVar_b7_6 A New OldB OldA P b a d senv hv6]
    have hAntAnd := hImp ((mkeval_andMK_iff trPred A E7 cenv).mpr
      ⟨(mkeval_andMK_iff trPred A E7 cenv).mpr
        ⟨(mkevalWith_toMK_iff trPred cAntecedent (cAntecedent_wellScoped ds)
          hMKant A E7 cenv).mpr (by simpa only [cAntecedent] using hAntEval),
          (by
            dsimp only [MKEvalWith]
            rw [evalVar_b7_2 A New OldB OldA P b a d senv hv2]
            exact hCa)⟩,
        (by
          dsimp only [MKEvalWith]
          rw [evalVar_b7_1 A New OldB OldA P b a d senv hv1]
          exact hCb)⟩)
    have hConcl : cenv ⟨C_idx.toNat, hC⟩ New := by
      dsimp only [MKEvalWith] at hAntAnd
      rw [evalVar_b7_0 A New OldB OldA P b a d senv hv0] at hAntAnd
      exact hAntAnd
    simpa only [New, P] using hConcl
  · intro hClosed
    simp only [allMKN]
    rw [mkeval_allMK_iff trPred A senv cenv]
    intro d
    rw [mkeval_allMK_iff trPred A (pushEnv d senv) cenv]
    intro a
    rw [mkeval_allMK_iff trPred A (pushEnv a (pushEnv d senv)) cenv]
    intro b
    rw [mkeval_allMK_iff trPred A (pushEnv b (pushEnv a (pushEnv d senv))) cenv]
    intro p
    rw [mkeval_allMK_iff trPred A
      (pushEnv p (pushEnv b (pushEnv a (pushEnv d senv)))) cenv]
    intro oldA
    rw [mkeval_allMK_iff trPred A
      (pushEnv oldA (pushEnv p (pushEnv b (pushEnv a (pushEnv d senv))))) cenv]
    intro oldB
    rw [mkeval_allMK_iff trPred A
      (pushEnv oldB (pushEnv oldA (pushEnv p (pushEnv b (pushEnv a (pushEnv d senv)))))) cenv]
    intro new
    let E7 : Fin (ds + 7) → ZFSet.{u} :=
      pushEnv new (pushEnv oldB (pushEnv oldA
        (pushEnv p (pushEnv b (pushEnv a (pushEnv d senv))))))
    rw [mkeval_impMK_iff trPred A E7 cenv]
    intro hAnt
    rcases (mkeval_andMK_iff trPred A E7 cenv).mp hAnt with ⟨hAntF, hOldB⟩
    rcases (mkeval_andMK_iff trPred A E7 cenv).mp hAntF with ⟨hAntFF, hOldA⟩
    have hAntEval := (mkevalWith_toMK_iff trPred cAntecedent
      (cAntecedent_wellScoped ds) (toMK_wellScoped (cAntecedent_wellScoped ds))
      A E7 cenv).mp hAntFF
    have hv0 : WellScopedVar (ds + 7) (.b .z) = true := bound_zero_pair (ds + 6)
    have hv1 : WellScopedVar (ds + 7) (.b (.s .z)) = true := bound_one_scoped (ds + 5)
    have hv2 : WellScopedVar (ds + 7) (.b (.s (.s .z))) = true := bound_two_scoped (ds + 4)
    have hv3 : WellScopedVar (ds + 7) (.b (.s (.s (.s .z)))) = true := by
      unfold WellScopedVar
      rw [decide_eq_true_eq]
      simp only [Index.toNat_s, Index.toNat_z]
      omega
    have hv4 : WellScopedVar (ds + 7) (.b (.s (.s (.s (.s .z))))) = true := by
      unfold WellScopedVar
      rw [decide_eq_true_eq]
      simp only [Index.toNat_s, Index.toNat_z]
      omega
    have hv5 : WellScopedVar (ds + 7) (.b (.s (.s (.s (.s (.s .z)))))) = true := by
      unfold WellScopedVar
      rw [decide_eq_true_eq]
      simp only [Index.toNat_s, Index.toNat_z]
      omega
    have hv6 : WellScopedVar (ds + 7)
        (.b (.s (.s (.s (.s (.s (.s .z))))))) = true := by
      unfold WellScopedVar
      rw [decide_eq_true_eq]
      simp only [Index.toNat_s, Index.toNat_z]
      omega
    have hantU : WellScoped (ds + 7)
        (andF (isFiniteOrdAt (.b (.s (.s (.s (.s (.s (.s .z))))))))
          (andF (isPairAt (.b (.s (.s .z))) (.b (.s (.s (.s (.s (.s .z))))))
                  (.b (.s (.s (.s (.s (.s (.s .z))))))))
            (andF (isPairAt (.b (.s .z)) (.b (.s (.s (.s (.s .z)))))
                    (.b (.s (.s (.s (.s (.s (.s .z))))))))
              (andF (tripleTagAt (.b (.s (.s (.s .z)))) 3
                      (.b (.s (.s (.s (.s (.s .z))))))
                      (.b (.s (.s (.s (.s .z))))))
                (isPairAt (.b .z) (.b (.s (.s (.s .z))))
                  (.b (.s (.s (.s (.s (.s (.s .z)))))))))))) = true := by
      simpa only [cAntecedent] using cAntecedent_wellScoped ds
    have hAntEval' : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (andF (isFiniteOrdAt (.b (.s (.s (.s (.s (.s (.s .z))))))))
          (andF (isPairAt (.b (.s (.s .z))) (.b (.s (.s (.s (.s (.s .z))))))
                  (.b (.s (.s (.s (.s (.s (.s .z))))))))
            (andF (isPairAt (.b (.s .z)) (.b (.s (.s (.s (.s .z)))))
                    (.b (.s (.s (.s (.s (.s (.s .z))))))))
              (andF (tripleTagAt (.b (.s (.s (.s .z)))) 3
                      (.b (.s (.s (.s (.s (.s .z))))))
                      (.b (.s (.s (.s (.s .z))))))
                (isPairAt (.b .z) (.b (.s (.s (.s .z))))
                  (.b (.s (.s (.s (.s (.s (.s .z)))))))))))) hantU A E7 := by
      simpa only [cAntecedent] using hAntEval
    rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E7] at hAntEval'
    rcases hAntEval' with ⟨hFin, hrest⟩
    rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E7] at hrest
    rcases hrest with ⟨hOldAPair, hrest⟩
    rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E7] at hrest
    rcases hrest with ⟨hOldBPair, hrest⟩
    rw [eval_andF_any (fun x y : ZFSet.{u} => x ∈ y) A E7] at hrest
    rcases hrest with ⟨hTag, hNewPair⟩
    rcases (eval_isFiniteOrdAt_any hv6 A E7).mp hFin with ⟨k, hk⟩
    rw [evalVar_b7_6 A new oldB oldA p b a d senv hv6] at hk
    have hOldAPair' := (eval_isPairAt_any hv2 hv5 hv6 A E7).mp hOldAPair
    rw [evalVar_b7_2 A new oldB oldA p b a d senv hv2,
      evalVar_b7_5 A new oldB oldA p b a d senv hv5,
      evalVar_b7_6 A new oldB oldA p b a d senv hv6, hk] at hOldAPair'
    have hOldBPair' := (eval_isPairAt_any hv1 hv4 hv6 A E7).mp hOldBPair
    rw [evalVar_b7_1 A new oldB oldA p b a d senv hv1,
      evalVar_b7_4 A new oldB oldA p b a d senv hv4,
      evalVar_b7_6 A new oldB oldA p b a d senv hv6, hk] at hOldBPair'
    have hTagVal := (eval_tripleTagAt_any 3 hv3 hv5 hv4 A E7).mp hTag
    rw [evalVar_b7_3 A new oldB oldA p b a d senv hv3,
      evalVar_b7_5 A new oldB oldA p b a d senv hv5,
      evalVar_b7_4 A new oldB oldA p b a d senv hv4] at hTagVal
    have hNewPair' := (eval_isPairAt_any hv0 hv3 hv6 A E7).mp hNewPair
    rw [evalVar_b7_0 A new oldB oldA p b a d senv hv0,
      evalVar_b7_3 A new oldB oldA p b a d senv hv3,
      evalVar_b7_6 A new oldB oldA p b a d senv hv6] at hNewPair'
    have holdAC : cenv ⟨C_idx.toNat, hC⟩ (ZFSet.pair a (vnNat.{u} k)) := by
      dsimp only [MKEvalWith] at hOldA
      rw [evalVar_b7_2 A new oldB oldA p b a d senv hv2] at hOldA
      simpa only [hOldAPair', hk] using hOldA
    have holdBC : cenv ⟨C_idx.toNat, hC⟩ (ZFSet.pair b (vnNat.{u} k)) := by
      dsimp only [MKEvalWith] at hOldB
      rw [evalVar_b7_1 A new oldB oldA p b a d senv hv1] at hOldB
      simpa only [hOldBPair', hk] using hOldB
    have hclosed := hClosed (vnNat.{u} k) a b ⟨k, rfl⟩
      (by simpa only [hk] using holdAC) (by simpa only [hk] using holdBC)
    have hnewEq : new = ZFSet.pair
        (ZFSet.pair (vnNat.{u} 3) (ZFSet.pair a b)) (vnNat.{u} k) := by
      rw [hNewPair', hTagVal, hk]
    dsimp only [MKEvalWith]
    rw [evalVar_b7_0 A new oldB oldA p b a d senv hv0]
    rw [hnewEq]
    exact hclosed

theorem mkeval_isClosedW0_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {C_idx : Index} (hC : C_idx.toNat < dc)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped ds dc (isClosedW0 C_idx) = true} :
    MKEvalWith trPred (isClosedW0 C_idx) h A senv cenv ↔
      ClosedW0 (cenv ⟨C_idx.toNat, hC⟩) := by
  unfold isClosedW0 at h ⊢
  constructor
  · intro hE
    rw [mkeval_andMK_iff trPred A senv cenv] at hE
    rcases hE with ⟨h0, hrest1⟩
    rw [mkeval_andMK_iff trPred A senv cenv] at hrest1
    rcases hrest1 with ⟨h1, hrest2⟩
    rw [mkeval_andMK_iff trPred A senv cenv] at hrest2
    rcases hrest2 with ⟨hn, hrest3⟩
    rw [mkeval_andMK_iff trPred A senv cenv] at hrest3
    rcases hrest3 with ⟨hc, hq⟩
    exact ⟨(mkeval_atomClauseW0_iff trPred 0 hC A senv cenv).mp h0,
      (mkeval_atomClauseW0_iff trPred 1 hC A senv cenv).mp h1,
      (mkeval_nClauseW0_iff trPred hC A senv cenv).mp hn,
      (mkeval_cClauseW0_iff trPred hC A senv cenv).mp hc,
      (mkeval_qClauseW0_iff trPred hC A senv cenv).mp hq⟩
  · rintro ⟨h0, h1, hn, hc, hq⟩
    apply (mkeval_andMK_iff trPred A senv cenv).mpr
    constructor
    · exact (mkeval_atomClauseW0_iff trPred 0 hC A senv cenv).mpr h0
    apply (mkeval_andMK_iff trPred A senv cenv).mpr
    constructor
    · exact (mkeval_atomClauseW0_iff trPred 1 hC A senv cenv).mpr h1
    apply (mkeval_andMK_iff trPred A senv cenv).mpr
    constructor
    · exact (mkeval_nClauseW0_iff trPred hC A senv cenv).mpr hn
    apply (mkeval_andMK_iff trPred A senv cenv).mpr
    constructor
    · exact (mkeval_cClauseW0_iff trPred hC A senv cenv).mpr hc
    · exact (mkeval_qClauseW0_iff trPred hC A senv cenv).mpr hq

theorem mkeval_isClosedW1_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {C_idx : Index} (hC : C_idx.toNat < dc)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped ds dc (isClosedW1 C_idx) = true} :
    MKEvalWith trPred (isClosedW1 C_idx) h A senv cenv ↔
      ClosedW1 (cenv ⟨C_idx.toNat, hC⟩) := by
  unfold isClosedW1 at h ⊢
  constructor
  · intro hE
    rw [mkeval_andMK_iff trPred A senv cenv] at hE
    rcases hE with ⟨h0, h5⟩
    exact ⟨(mkeval_isClosedW0_iff trPred hC A senv cenv).mp h0,
      (mkeval_atomClauseW0_iff trPred 5 hC A senv cenv).mp h5⟩
  · rintro ⟨h0, h5⟩
    apply (mkeval_andMK_iff trPred A senv cenv).mpr
    exact ⟨(mkeval_isClosedW0_iff trPred hC A senv cenv).mpr h0,
      (mkeval_atomClauseW0_iff trPred 5 hC A senv cenv).mpr h5⟩

theorem varOK_varZF_iff {v : Var} {k : ℕ} :
    VarOK (varZF.{u} v) (vnNat.{u} k) ↔ WellScopedVar k v = true := by
  constructor
  · rintro ⟨v', l, hl, hv, hws⟩
    have hkl : k = l := vnNat_injective hl
    subst l
    have hvv : v = v' := varZF_injective hv
    subst v'
    exact hws
  · intro h
    exact ⟨v, k, rfl, rfl, h⟩

def W0Class (q : ZFSet.{u}) : Prop :=
  ∃ (φ : JumpFormula) (k : ℕ), q = ZFSet.pair (astZF.{u} φ) (vnNat.{u} k) ∧
    JumpFormula.WellScoped k φ = true ∧ φ.noTr = true

def W1Class (q : ZFSet.{u}) : Prop :=
  ∃ (φ : JumpFormula) (k : ℕ), q = ZFSet.pair (astZF.{u} φ) (vnNat.{u} k) ∧
    JumpFormula.WellScoped k φ = true

theorem closedW0Class : ClosedW0 W0Class.{u} := by
  refine ⟨?atom0, ?atom1, ?n, ?c, ?q⟩
  · intro d u v hu hv
    rcases hu with ⟨va, k, hdk, hua, hkva⟩
    rcases hv with ⟨vb, l, hdl, hvb, hkvb⟩
    have hkl : k = l := vnNat_injective (hdk.symm.trans hdl)
    subst l
    refine ⟨JumpFormula.e va vb, k, ?_, ?_, rfl⟩
    · rw [hdk, hua, hvb]
      rfl
    · simp only [JumpFormula.WellScoped, Bool.and_eq_true]
      exact ⟨hkva, hkvb⟩
  · intro d u v hu hv
    rcases hu with ⟨va, k, hdk, hua, hkva⟩
    rcases hv with ⟨vb, l, hdl, hvb, hkvb⟩
    have hkl : k = l := vnNat_injective (hdk.symm.trans hdl)
    subst l
    refine ⟨JumpFormula.m va vb, k, ?_, ?_, rfl⟩
    · rw [hdk, hua, hvb]
      rfl
    · simp only [JumpFormula.WellScoped, Bool.and_eq_true]
      exact ⟨hkva, hkvb⟩
  · intro d a hfin hCa
    rcases hfin with ⟨k, hdk⟩
    rcases hCa with ⟨φ, l, hq, hws, hno⟩
    rw [hdk, ZFSet.pair_inj] at hq
    rcases hq with ⟨ha, hl⟩
    have hkl : k = l := vnNat_injective hl
    subst l
    refine ⟨JumpFormula.n φ, k, ?_, ?_, ?_⟩
    · rw [ha, hdk]
      rfl
    · simpa only [JumpFormula.WellScoped] using hws
    · simpa only [JumpFormula.noTr] using hno
  · intro d a b hfin hCa hCb
    rcases hfin with ⟨k, hdk⟩
    rcases hCa with ⟨φ, l, hq, hws, hno⟩
    rw [hdk, ZFSet.pair_inj] at hq
    rcases hq with ⟨ha, hl⟩
    have hkl : k = l := vnNat_injective hl
    subst l
    rcases hCb with ⟨ψ, m, hqb, hwsb, hnob⟩
    rw [hdk, ZFSet.pair_inj] at hqb
    rcases hqb with ⟨hb, hm⟩
    have hkm : k = m := vnNat_injective hm
    subst m
    refine ⟨JumpFormula.c φ ψ, k, ?_, ?_, ?_⟩
    · rw [ha, hb, hdk]
      rfl
    · simp only [JumpFormula.WellScoped, Bool.and_eq_true]
      exact ⟨hws, hwsb⟩
    · simp only [JumpFormula.noTr, Bool.and_eq_true]
      exact ⟨hno, hnob⟩
  · intro k a hCa
    rcases hCa with ⟨φ, l, hq, hws, hno⟩
    rw [ZFSet.pair_inj] at hq
    rcases hq with ⟨ha, hl⟩
    have hlk : l = k + 1 := (vnNat_injective hl).symm
    subst l
    refine ⟨JumpFormula.q φ, k, ?_, ?_, ?_⟩
    · rw [ha]
      rfl
    · simpa only [JumpFormula.WellScoped] using hws
    · simpa only [JumpFormula.noTr] using hno

theorem closedW1Class : ClosedW1 W1Class.{u} := by
  refine ⟨?w0, ?tr⟩
  · refine ⟨?atom0, ?atom1, ?n, ?c, ?q⟩
    · intro d u v hu hv
      rcases hu with ⟨va, k, hdk, hua, hkva⟩
      rcases hv with ⟨vb, l, hdl, hvb, hkvb⟩
      have hkl : k = l := vnNat_injective (hdk.symm.trans hdl)
      subst l
      refine ⟨JumpFormula.e va vb, k, ?_, ?_⟩
      · rw [hdk, hua, hvb]
        rfl
      · simp only [JumpFormula.WellScoped, Bool.and_eq_true]
        exact ⟨hkva, hkvb⟩
    · intro d u v hu hv
      rcases hu with ⟨va, k, hdk, hua, hkva⟩
      rcases hv with ⟨vb, l, hdl, hvb, hkvb⟩
      have hkl : k = l := vnNat_injective (hdk.symm.trans hdl)
      subst l
      refine ⟨JumpFormula.m va vb, k, ?_, ?_⟩
      · rw [hdk, hua, hvb]
        rfl
      · simp only [JumpFormula.WellScoped, Bool.and_eq_true]
        exact ⟨hkva, hkvb⟩
    · intro d a hfin hCa
      rcases hfin with ⟨k, hdk⟩
      rcases hCa with ⟨φ, l, hq, hws⟩
      rw [hdk, ZFSet.pair_inj] at hq
      rcases hq with ⟨ha, hl⟩
      have hkl : k = l := vnNat_injective hl
      subst l
      refine ⟨JumpFormula.n φ, k, ?_, ?_⟩
      · rw [ha, hdk]
        rfl
      · simpa only [JumpFormula.WellScoped] using hws
    · intro d a b hfin hCa hCb
      rcases hfin with ⟨k, hdk⟩
      rcases hCa with ⟨φ, l, hq, hws⟩
      rw [hdk, ZFSet.pair_inj] at hq
      rcases hq with ⟨ha, hl⟩
      have hkl : k = l := vnNat_injective hl
      subst l
      rcases hCb with ⟨ψ, m, hqb, hwsb⟩
      rw [hdk, ZFSet.pair_inj] at hqb
      rcases hqb with ⟨hb, hm⟩
      have hkm : k = m := vnNat_injective hm
      subst m
      refine ⟨JumpFormula.c φ ψ, k, ?_, ?_⟩
      · rw [ha, hb, hdk]
        rfl
      · simp only [JumpFormula.WellScoped, Bool.and_eq_true]
        exact ⟨hws, hwsb⟩
    · intro k a hCa
      rcases hCa with ⟨φ, l, hq, hws⟩
      rw [ZFSet.pair_inj] at hq
      rcases hq with ⟨ha, hl⟩
      have hlk : l = k + 1 := (vnNat_injective hl).symm
      subst l
      refine ⟨JumpFormula.q φ, k, ?_, ?_⟩
      · rw [ha]
        rfl
      · simpa only [JumpFormula.WellScoped] using hws
  · intro d u v hu hv
    rcases hu with ⟨va, k, hdk, hua, hkva⟩
    rcases hv with ⟨vb, l, hdl, hvb, hkvb⟩
    have hkl : k = l := vnNat_injective (hdk.symm.trans hdl)
    subst l
    refine ⟨JumpFormula.tr va vb, k, ?_, ?_⟩
    · rw [hdk, hua, hvb]
      rfl
    · simp only [JumpFormula.WellScoped, Bool.and_eq_true]
      exact ⟨hkva, hkvb⟩

def MemW0 (a d : ZFSet.{u}) : Prop :=
  ∀ C : ZFSet.{u} → Prop, ClosedW0 C → C (ZFSet.pair a d)

def MemW1 (a d : ZFSet.{u}) : Prop :=
  ∀ C : ZFSet.{u} → Prop, ClosedW1 C → C (ZFSet.pair a d)

theorem memW0_iff {a d : ZFSet.{u}} :
    MemW0 a d ↔ ∃ (φ : JumpFormula) (k : ℕ),
      a = astZF.{u} φ ∧ d = vnNat.{u} k ∧
        JumpFormula.WellScoped k φ = true ∧ φ.noTr = true := by
  constructor
  · intro h
    have hc := h W0Class.{u} closedW0Class
    rcases hc with ⟨φ, k, hq, hws, hno⟩
    rw [ZFSet.pair_inj] at hq
    exact ⟨φ, k, hq.1, hq.2, hws, hno⟩
  · rintro ⟨φ, k, ha, hd, hws, hno⟩
    subst a
    subst d
    intro C hC
    induction φ generalizing k with
    | e u v =>
        simp only [JumpFormula.WellScoped, Bool.and_eq_true] at hws
        have hu : VarOK (varZF.{u} u) (vnNat.{u} k) :=
          varOK_varZF_iff.mpr hws.1
        have hv : VarOK (varZF.{u} v) (vnNat.{u} k) :=
          varOK_varZF_iff.mpr hws.2
        exact hC.1 (vnNat.{u} k) (varZF.{u} u) (varZF.{u} v) hu hv
    | m u v =>
        simp only [JumpFormula.WellScoped, Bool.and_eq_true] at hws
        have hu : VarOK (varZF.{u} u) (vnNat.{u} k) :=
          varOK_varZF_iff.mpr hws.1
        have hv : VarOK (varZF.{u} v) (vnNat.{u} k) :=
          varOK_varZF_iff.mpr hws.2
        exact hC.2.1 (vnNat.{u} k) (varZF.{u} u) (varZF.{u} v) hu hv
    | n φ ih =>
        have hws' : JumpFormula.WellScoped k φ = true := by
          simpa only [JumpFormula.WellScoped] using hws
        have hno' : φ.noTr = true := by
          simpa only [JumpFormula.noTr] using hno
        exact hC.2.2.1 (vnNat.{u} k) (astZF.{u} φ) ⟨k, rfl⟩ (ih k hws' hno')
    | c φ ψ ihφ ihψ =>
        simp only [JumpFormula.WellScoped, Bool.and_eq_true] at hws
        simp only [JumpFormula.noTr, Bool.and_eq_true] at hno
        exact hC.2.2.2.1 (vnNat.{u} k) (astZF.{u} φ) (astZF.{u} ψ)
          ⟨k, rfl⟩ (ihφ k hws.1 hno.1) (ihψ k hws.2 hno.2)
    | q φ ih =>
        have hws' : JumpFormula.WellScoped (k + 1) φ = true := by
          simpa only [JumpFormula.WellScoped] using hws
        have hno' : φ.noTr = true := by
          simpa only [JumpFormula.noTr] using hno
        exact hC.2.2.2.2 k (astZF.{u} φ) (ih (k + 1) hws' hno')
    | tr u v =>
        cases hno

theorem memW1_iff {a d : ZFSet.{u}} :
    MemW1 a d ↔ ∃ (φ : JumpFormula) (k : ℕ),
      a = astZF.{u} φ ∧ d = vnNat.{u} k ∧
        JumpFormula.WellScoped k φ = true := by
  constructor
  · intro h
    have hc := h W1Class.{u} closedW1Class
    rcases hc with ⟨φ, k, hq, hws⟩
    rw [ZFSet.pair_inj] at hq
    exact ⟨φ, k, hq.1, hq.2, hws⟩
  · rintro ⟨φ, k, ha, hd, hws⟩
    subst a
    subst d
    intro C hC
    induction φ generalizing k with
    | e u v =>
        simp only [JumpFormula.WellScoped, Bool.and_eq_true] at hws
        exact hC.1.1 (vnNat.{u} k) (varZF.{u} u) (varZF.{u} v)
          (varOK_varZF_iff.mpr hws.1) (varOK_varZF_iff.mpr hws.2)
    | m u v =>
        simp only [JumpFormula.WellScoped, Bool.and_eq_true] at hws
        exact hC.1.2.1 (vnNat.{u} k) (varZF.{u} u) (varZF.{u} v)
          (varOK_varZF_iff.mpr hws.1) (varOK_varZF_iff.mpr hws.2)
    | n φ ih =>
        have hws' : JumpFormula.WellScoped k φ = true := by
          simpa only [JumpFormula.WellScoped] using hws
        exact hC.1.2.2.1 (vnNat.{u} k) (astZF.{u} φ) ⟨k, rfl⟩ (ih k hws')
    | c φ ψ ihφ ihψ =>
        simp only [JumpFormula.WellScoped, Bool.and_eq_true] at hws
        exact hC.1.2.2.2.1 (vnNat.{u} k) (astZF.{u} φ) (astZF.{u} ψ)
          ⟨k, rfl⟩ (ihφ k hws.1) (ihψ k hws.2)
    | q φ ih =>
        have hws' : JumpFormula.WellScoped (k + 1) φ = true := by
          simpa only [JumpFormula.WellScoped] using hws
        exact hC.1.2.2.2.2 k (astZF.{u} φ) (ih (k + 1) hws')
    | tr u v =>
        simp only [JumpFormula.WellScoped, Bool.and_eq_true] at hws
        exact hC.2 (vnNat.{u} k) (varZF.{u} u) (varZF.{u} v)
          (varOK_varZF_iff.mpr hws.1) (varOK_varZF_iff.mpr hws.2)

theorem mkeval_memW0At_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {aVar dVar : Var}
    (ha : WellScopedVar ds aVar = true) (hd : WellScopedVar ds dVar = true)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped ds dc (memW0At aVar dVar) = true} :
    MKEvalWith trPred (memW0At aVar dVar) h A senv cenv ↔
      MemW0 (EvalVar aVar ha A senv) (EvalVar dVar hd A senv) := by
  unfold memW0At at h ⊢
  simp only [allClassMK, MKEvalWith, not_exists, not_not] at h ⊢
  constructor
  · intro hE X hX
    let cenv' : Fin (dc + 1) → (ZFSet.{u} → Prop) := pushClassEnv X cenv
    have hClosedEval :=
      (mkeval_isClosedW0_iff trPred (h := isClosedW0_wellScoped (by simp))
        (C_idx := .z) (by simp) A senv cenv').mpr
        (by
          change ClosedW0 (cenv' ⟨0, by simp⟩)
          change ClosedW0 (cenv' 0)
          change ClosedW0 X
          exact hX)
    have hAll :=
      (mkeval_impMK_iff trPred A senv cenv').mp (hE X) hClosedEval
    let Q : ZFSet.{u} := ZFSet.pair (EvalVar aVar ha A senv) (EvalVar dVar hd A senv)
    have hAllVal := (mkeval_allMK_iff trPred A senv cenv').mp hAll Q
    have hPairEval : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (isPairAt (.b .z) (liftVar aVar) (liftVar dVar))
        (isPairAt_wellScoped (bound_zero_pair ds) (liftVar_wellScoped ha)
          (liftVar_wellScoped hd))
        A (pushEnv Q senv) := by
      apply (eval_isPairAt_any (bound_zero_pair ds) (liftVar_wellScoped ha)
        (liftVar_wellScoped hd) A (pushEnv Q senv)).mpr
      rw [evalVar_zero_any_arith A Q senv _,
        evalVar_liftVar ha A Q senv, evalVar_liftVar hd A Q senv]
    -- the implication is now applied to the pair predicate separately below
    have hAnt :=
      (mkevalWith_toMK_iff trPred (isPairAt (.b .z) (liftVar aVar) (liftVar dVar))
        (isPairAt_wellScoped (bound_zero_pair ds) (liftVar_wellScoped ha)
          (liftVar_wellScoped hd))
        (toMK_wellScoped (isPairAt_wellScoped (bound_zero_pair ds)
          (liftVar_wellScoped ha) (liftVar_wellScoped hd)))
        A (pushEnv Q senv) cenv').mpr hPairEval
    have hQ : MKEvalWith trPred (MKFormula.mc (.b .z) .z)
        _ A (pushEnv Q senv) cenv' :=
      (mkeval_impMK_iff trPred A (pushEnv Q senv) cenv').mp hAllVal hAnt
    dsimp only [MKEvalWith] at hQ
    rw [evalVar_zero_any_arith A Q senv _] at hQ
    change X Q at hQ
    exact hQ
  · intro hMem X
    let cenv' : Fin (dc + 1) → (ZFSet.{u} → Prop) := pushClassEnv X cenv
    apply (mkeval_impMK_iff trPred A senv cenv').mpr
    intro hClosedEval
    have hXeval : MKEvalWith trPred (isClosedW0 .z)
        (by
          apply isClosedW0_wellScoped
          simp) A senv cenv' ↔ ClosedW0 (cenv' ⟨0, by simp⟩) :=
      mkeval_isClosedW0_iff trPred (C_idx := .z) (by simp) A senv cenv'
    have hX : ClosedW0 X := by
      have hc := hXeval.mp hClosedEval
      change ClosedW0 (cenv' ⟨0, by simp⟩) at hc
      change ClosedW0 (cenv' 0) at hc
      change ClosedW0 X at hc
      exact hc
    apply (mkeval_allMK_iff trPred A senv cenv').mpr
    intro y
    apply (mkeval_impMK_iff trPred A (pushEnv y senv) cenv').mpr
    intro hy
    have hy' := (mkevalWith_toMK_iff trPred
      (isPairAt (.b .z) (liftVar aVar) (liftVar dVar))
      (isPairAt_wellScoped (bound_zero_pair ds) (liftVar_wellScoped ha)
        (liftVar_wellScoped hd))
      (toMK_wellScoped (isPairAt_wellScoped (bound_zero_pair ds)
        (liftVar_wellScoped ha) (liftVar_wellScoped hd)))
      A (pushEnv y senv) cenv').mp hy
    have hp := (eval_isPairAt_any (bound_zero_pair ds) (liftVar_wellScoped ha)
      (liftVar_wellScoped hd) A (pushEnv y senv)).mp hy'
    rw [evalVar_zero_any_arith A y senv _,
      evalVar_liftVar ha A y senv, evalVar_liftVar hd A y senv] at hp
    have hyeq : y = ZFSet.pair (EvalVar aVar ha A senv)
        (EvalVar dVar hd A senv) := hp
    dsimp only [MKEvalWith]
    rw [evalVar_zero_any_arith A y senv _]
    rw [hyeq]
    change X (ZFSet.pair (EvalVar aVar ha A senv) (EvalVar dVar hd A senv))
    exact hMem X hX

theorem mkeval_memW1At_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {aVar dVar : Var}
    (ha : WellScopedVar ds aVar = true) (hd : WellScopedVar ds dVar = true)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped ds dc (memW1At aVar dVar) = true} :
    MKEvalWith trPred (memW1At aVar dVar) h A senv cenv ↔
      MemW1 (EvalVar aVar ha A senv) (EvalVar dVar hd A senv) := by
  unfold memW1At at h ⊢
  simp only [allClassMK, MKEvalWith, not_exists, not_not] at h ⊢
  constructor
  · intro hE X hX
    let cenv' : Fin (dc + 1) → (ZFSet.{u} → Prop) := pushClassEnv X cenv
    have hClosedEval :=
      (mkeval_isClosedW1_iff trPred (h := isClosedW1_wellScoped (by simp))
        (C_idx := .z) (by simp) A senv cenv').mpr
        (by
          change ClosedW1 (cenv' ⟨0, by simp⟩)
          change ClosedW1 (cenv' 0)
          change ClosedW1 X
          exact hX)
    have hAll :=
      (mkeval_impMK_iff trPred A senv cenv').mp (hE X) hClosedEval
    let Q : ZFSet.{u} := ZFSet.pair (EvalVar aVar ha A senv) (EvalVar dVar hd A senv)
    have hAllVal := (mkeval_allMK_iff trPred A senv cenv').mp hAll Q
    have hPairEval : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (isPairAt (.b .z) (liftVar aVar) (liftVar dVar))
        (isPairAt_wellScoped (bound_zero_pair ds) (liftVar_wellScoped ha)
          (liftVar_wellScoped hd))
        A (pushEnv Q senv) := by
      apply (eval_isPairAt_any (bound_zero_pair ds) (liftVar_wellScoped ha)
        (liftVar_wellScoped hd) A (pushEnv Q senv)).mpr
      rw [evalVar_zero_any_arith A Q senv _,
        evalVar_liftVar ha A Q senv, evalVar_liftVar hd A Q senv]
    have hAnt :=
      (mkevalWith_toMK_iff trPred (isPairAt (.b .z) (liftVar aVar) (liftVar dVar))
        (isPairAt_wellScoped (bound_zero_pair ds) (liftVar_wellScoped ha)
          (liftVar_wellScoped hd))
        (toMK_wellScoped (isPairAt_wellScoped (bound_zero_pair ds)
          (liftVar_wellScoped ha) (liftVar_wellScoped hd)))
        A (pushEnv Q senv) cenv').mpr hPairEval
    have hQ := (mkeval_impMK_iff trPred A (pushEnv Q senv) cenv').mp hAllVal hAnt
    dsimp only [MKEvalWith] at hQ
    rw [evalVar_zero_any_arith A Q senv _] at hQ
    change X Q at hQ
    exact hQ
  · intro hMem X
    let cenv' : Fin (dc + 1) → (ZFSet.{u} → Prop) := pushClassEnv X cenv
    apply (mkeval_impMK_iff trPred A senv cenv').mpr
    intro hClosedEval
    have hXeval : MKEvalWith trPred (isClosedW1 .z)
        (by
          apply isClosedW1_wellScoped
          simp) A senv cenv' ↔ ClosedW1 (cenv' ⟨0, by simp⟩) :=
      mkeval_isClosedW1_iff trPred (C_idx := .z) (by simp) A senv cenv'
    have hX : ClosedW1 X := by
      have hc := hXeval.mp hClosedEval
      change ClosedW1 (cenv' ⟨0, by simp⟩) at hc
      change ClosedW1 (cenv' 0) at hc
      change ClosedW1 X at hc
      exact hc
    apply (mkeval_allMK_iff trPred A senv cenv').mpr
    intro y
    apply (mkeval_impMK_iff trPred A (pushEnv y senv) cenv').mpr
    intro hy
    have hy' := (mkevalWith_toMK_iff trPred
      (isPairAt (.b .z) (liftVar aVar) (liftVar dVar))
      (isPairAt_wellScoped (bound_zero_pair ds) (liftVar_wellScoped ha)
        (liftVar_wellScoped hd))
      (toMK_wellScoped (isPairAt_wellScoped (bound_zero_pair ds)
        (liftVar_wellScoped ha) (liftVar_wellScoped hd)))
      A (pushEnv y senv) cenv').mp hy
    have hp := (eval_isPairAt_any (bound_zero_pair ds) (liftVar_wellScoped ha)
      (liftVar_wellScoped hd) A (pushEnv y senv)).mp hy'
    rw [evalVar_zero_any_arith A y senv _,
      evalVar_liftVar ha A y senv, evalVar_liftVar hd A y senv] at hp
    have hyeq : y = ZFSet.pair (EvalVar aVar ha A senv)
        (EvalVar dVar hd A senv) := hp
    dsimp only [MKEvalWith]
    rw [evalVar_zero_any_arith A y senv _]
    rw [hyeq]
    change X (ZFSet.pair (EvalVar aVar ha A senv) (EvalVar dVar hd A senv))
    exact hMem X hX

theorem envZF_injective {d : ℕ} :
    Function.Injective (@envZF.{u} d) := by
  induction d with
  | zero =>
      intro a b _
      funext i
      exact Fin.elim0 i
  | succ d ih =>
      intro a b h
      change ZFSet.pair (a 0) (envZF (fun i : Fin d => a i.succ)) =
        ZFSet.pair (b 0) (envZF (fun i : Fin d => b i.succ)) at h
      rw [ZFSet.pair_inj] at h
      funext i
      cases i using Fin.cases with
      | zero => exact h.1
      | succ j =>
          have ht := congrFun (ih h.2) j
          simpa only using ht

theorem eval_envLookupAt_value_iff {d n : ℕ} {envVar kVar valVar : Var}
    (henv : WellScopedVar d envVar = true)
    (hk : WellScopedVar d kVar = true)
    (hval : WellScopedVar d valVar = true)
    (A : ZFSet.{u}) (senv : Fin d → ZFSet.{u})
    (ef : Fin n → ZFSet.{u}) (i : ℕ) (hi : i < n)
    (hE : EvalVar envVar henv A senv = envZF ef)
    (hK : EvalVar kVar hk A senv = vnNat.{u} i)
    {h : WellScoped d (envLookupAt envVar kVar valVar) = true} :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (envLookupAt envVar kVar valVar)
        h A senv ↔
      EvalVar valVar hval A senv = ef ⟨i, hi⟩ := by
  rw [eval_envLookupAt_iff_graph henv hk hval A senv hK]
  constructor
  · rintro ⟨F, hF⟩
    rw [hE] at hF
    exact graphLookupValue_eq ef hi hF
  · intro hV
    refine ⟨envGraph (envZF ef) i, ?_⟩
    rw [hE, hV]
    exact graphLookupValue_envGraph ef hi

/-- Object-language evaluation of a variable code for a term value. -/
def evalTermAt (u x env val : Var) : Formula :=
  orF
    (.q
      (andF (zeroAt (.b .z))
        (andF (tagPairAt (liftVar u) 0 (.b .z))
          (.e (liftVar val) (liftVar x)))))
    (.q
      (andF (isFiniteOrdAt (.b .z))
        (andF (tagPairAt (liftVar u) 1 (.b .z))
          (envLookupAt (liftVar env) (.b .z) (liftVar val)))))

theorem evalTermAt_wellScoped {d : ℕ} {u x env val : Var}
    (hu : WellScopedVar d u = true) (hx : WellScopedVar d x = true)
    (he : WellScopedVar d env = true) (hv : WellScopedVar d val = true) :
    WellScoped d (evalTermAt u x env val) = true := by
  unfold evalTermAt
  apply orF_wellScoped
  · apply q_ws_arith
    apply andF_wellScoped
    · exact zeroAt_wellScoped (bound_zero_pair d)
    apply andF_wellScoped
    · exact tagPairAt_wellScoped 0 (liftVar_wellScoped hu) (bound_zero_pair d)
    · simp only [WellScoped, Bool.and_eq_true]
      exact ⟨liftVar_wellScoped hv, liftVar_wellScoped hx⟩
  · apply q_ws_arith
    apply andF_wellScoped
    · exact isFiniteOrdAt_wellScoped (bound_zero_pair d)
    apply andF_wellScoped
    · exact tagPairAt_wellScoped 1 (liftVar_wellScoped hu) (bound_zero_pair d)
    · exact envLookupAt_wellScoped (liftVar_wellScoped he) (bound_zero_pair d)
        (liftVar_wellScoped hv)

theorem eval_evalTermAt_iff {d : ℕ} {u x env val : Var}
    (hu : WellScopedVar d u = true) (hx : WellScopedVar d x = true)
    (he : WellScopedVar d env = true) (hv : WellScopedVar d val = true)
    (A : ZFSet.{u}) (senv : Fin d → ZFSet.{u})
    (hEnv : ∃ ef : Fin d → ZFSet.{u}, EvalVar env he A senv = envZF ef)
    (v : Var) (hws : WellScopedVar d v = true)
    (hU : EvalVar u hu A senv = varZF.{u} v)
    {h : WellScoped d (evalTermAt u x env val) = true} :
    Eval (fun p q : ZFSet.{u} => p ∈ q) (evalTermAt u x env val) h A senv ↔
      ∃ ef : Fin d → ZFSet.{u}, EvalVar env he A senv = envZF ef ∧
        EvalVar val hv A senv =
          (match v with
            | .x => EvalVar x hx A senv
            | .b i => ef ⟨i.toNat, by simpa [WellScopedVar] using hws⟩) := by
  rcases hEnv with ⟨ef, hef⟩
  unfold evalTermAt at h ⊢
  rw [eval_orF_any (fun p q : ZFSet.{u} => p ∈ q) A senv]
  constructor
  · rintro (hX | hB)
    · rcases (eval_q_any (fun p q : ZFSet.{u} => p ∈ q) A senv).mp hX with
        ⟨z, hz⟩
      rcases (eval_andF_any (fun p q : ZFSet.{u} => p ∈ q) A
        (pushEnv z senv)).mp hz with ⟨hz0, hrest⟩
      rcases (eval_andF_any (fun p q : ZFSet.{u} => p ∈ q) A
        (pushEnv z senv)).mp hrest with ⟨hztag, heq⟩
      have hzv : z = (∅ : ZFSet.{u}) :=
        (eval_zeroAt_any (bound_zero_pair d) A (pushEnv z senv)).mp hz0
      have htag := (eval_tagPairAt_any 0 (liftVar_wellScoped hu)
        (bound_zero_pair d) A (pushEnv z senv)).mp hztag
      rw [evalVar_liftVar hu A z senv, evalVar_zero_any_arith, hzv,
        ← vnNat_zero] at htag
      have hvv : v = .x := by
        cases v with
        | x => rfl
        | b i =>
            rw [hU] at htag
            simp only [varZF, ZFSet.pair_inj, vnNat_injective.eq_iff] at htag
            omega
      subst v
      rcases (eval_andF_any (fun p q : ZFSet.{u} => p ∈ q) A
        (pushEnv z senv)).mp hrest with ⟨_, heqE⟩
      have heq2 := (eval_e_any (liftVar_wellScoped hv) (liftVar_wellScoped hx)
        A (pushEnv z senv)).mp heqE
      rw [evalVar_liftVar hv A z senv, evalVar_liftVar hx A z senv] at heq2
      exact ⟨ef, hef, heq2⟩
    · rcases (eval_q_any (fun p q : ZFSet.{u} => p ∈ q) A senv).mp hB with
        ⟨iSet, hi⟩
      rcases (eval_andF_any (fun p q : ZFSet.{u} => p ∈ q) A
        (pushEnv iSet senv)).mp hi with ⟨hiFin, hrest⟩
      rcases (eval_andF_any (fun p q : ZFSet.{u} => p ∈ q) A
        (pushEnv iSet senv)).mp hrest with ⟨hitag, hlook⟩
      rcases (eval_isFiniteOrdAt_any (bound_zero_pair d) A
        (pushEnv iSet senv)).mp hiFin with ⟨i, hiVal⟩
      rw [evalVar_zero_any_arith A iSet senv _] at hiVal
      have hit := (eval_tagPairAt_any 1 (liftVar_wellScoped hu)
        (bound_zero_pair d) A (pushEnv iSet senv)).mp hitag
      rw [evalVar_liftVar hu A iSet senv, evalVar_zero_any_arith, hiVal] at hit
      have hvbi : v = .b (Index.ofNat i) := by
        cases v with
        | x =>
            rw [hU] at hit
            simp only [varZF, ZFSet.pair_inj, vnNat_injective.eq_iff] at hit
            omega
        | b j =>
            rw [hU] at hit
            simp only [varZF, ZFSet.pair_inj] at hit
            have hij : j = Index.ofNat i := by
              apply Index.toNat_injective
              rw [vnNat_injective hit.2, Index.toNat_ofNat]
            rw [hij]
      subst v
      have hi_lt : i < d := by
        simpa only [WellScopedVar, decide_eq_true_eq, Index.toNat_ofNat] using hws
      have hlook' := (eval_envLookupAt_value_iff (liftVar_wellScoped he)
        (bound_zero_pair d) (liftVar_wellScoped hv) A (pushEnv iSet senv)
        ef i hi_lt
        (by rw [evalVar_liftVar he A iSet senv, hef])
        (by rw [evalVar_zero_any_arith, hiVal])).mp hlook
      refine ⟨ef, hef, ?_⟩
      rw [evalVar_liftVar hv A iSet senv] at hlook'
      simpa only [Index.toNat_ofNat] using hlook'
  · rintro ⟨ef', hef', hval⟩
    rw [hef] at hef'
    have hsame : ef = ef' := envZF_injective hef'
    subst ef'
    cases v with
    | x =>
        left
        apply (eval_q_any (fun p q : ZFSet.{u} => p ∈ q) A senv).mpr
        refine ⟨(∅ : ZFSet.{u}), ?_⟩
        constructor
        · apply (eval_zeroAt_any (bound_zero_pair d) A
            (pushEnv (∅ : ZFSet.{u}) senv)).mpr
          rw [evalVar_zero_any_arith]
        constructor
        · apply (eval_tagPairAt_any 0 (liftVar_wellScoped hu)
            (bound_zero_pair d) A (pushEnv (∅ : ZFSet.{u}) senv)).mpr
          rw [evalVar_liftVar hu A (∅ : ZFSet.{u}) senv,
            evalVar_zero_any_arith, ← vnNat_zero]
          simpa only [varZF] using hU
        · apply (eval_e_any (liftVar_wellScoped hv) (liftVar_wellScoped hx)
            A (pushEnv (∅ : ZFSet.{u}) senv)).mpr
          rw [evalVar_liftVar hv A (∅ : ZFSet.{u}) senv,
            evalVar_liftVar hx A (∅ : ZFSet.{u}) senv]
          simpa only using hval
    | b i =>
        right
        apply (eval_q_any (fun p q : ZFSet.{u} => p ∈ q) A senv).mpr
        let idx : Fin d := ⟨i.toNat, by simpa [WellScopedVar] using hws⟩
        refine ⟨vnNat.{u} i.toNat, ?_⟩
        constructor
        · apply (eval_isFiniteOrdAt_any (bound_zero_pair d) A
            (pushEnv (vnNat.{u} i.toNat) senv)).mpr
          exact ⟨i.toNat, by rw [evalVar_zero_any_arith]⟩
        constructor
        · apply (eval_tagPairAt_any 1 (liftVar_wellScoped hu)
            (bound_zero_pair d) A (pushEnv (vnNat.{u} i.toNat) senv)).mpr
          rw [evalVar_liftVar hu A (vnNat.{u} i.toNat) senv,
            evalVar_zero_any_arith, hU]
          simp only [varZF]
        · apply (eval_envLookupAt_value_iff (liftVar_wellScoped he)
            (bound_zero_pair d) (liftVar_wellScoped hv) A
            (pushEnv (vnNat.{u} i.toNat) senv) ef i.toNat idx.isLt ?_ ?_).mpr
          · rw [evalVar_liftVar hv A (vnNat.{u} i.toNat) senv]
            simpa only [Index.toNat_ofNat] using hval
          · rw [evalVar_liftVar he A (vnNat.{u} i.toNat) senv, hef]
          · rw [evalVar_zero_any_arith]

/-- The canonical truth-tower tuple `(j, ((a, d), (x, env)))`. -/
noncomputable def TowerTuple (j : ℕ) (a d x env : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pair (vnNat.{u} j)
    (ZFSet.pair (ZFSet.pair a d) (ZFSet.pair x env))

/-- Recursive truth clauses for a tower class `T`. -/
def TowerTruth (T : ZFSet.{u} → Prop) (j : ℕ) :
    {d : ℕ} → (φ : JumpFormula) → JumpFormula.WellScoped d φ = true →
      ZFSet.{u} → (Fin d → ZFSet.{u}) → Prop
  | _, .e u v, h, x, env =>
      let h' : WellScopedVar _ u = true ∧ WellScopedVar _ v = true := by
        simpa only [JumpFormula.WellScoped, Bool.and_eq_true] using h
      EvalVar u h'.1 x env = EvalVar v h'.2 x env
  | _, .m u v, h, x, env =>
      let h' : WellScopedVar _ u = true ∧ WellScopedVar _ v = true := by
        simpa only [JumpFormula.WellScoped, Bool.and_eq_true] using h
      EvalVar u h'.1 x env ∈ EvalVar v h'.2 x env
  | _, .n φ, h, x, env =>
      ¬ TowerTruth T j φ (by simpa only [JumpFormula.WellScoped] using h) x env
  | _, .c φ ψ, h, x, env =>
      let h' : JumpFormula.WellScoped _ φ = true ∧
          JumpFormula.WellScoped _ ψ = true := by
        simpa only [JumpFormula.WellScoped, Bool.and_eq_true] using h
      TowerTruth T j φ h'.1 x env ∧ TowerTruth T j ψ h'.2 x env
  | _, .q φ, h, x, env =>
      ∃ y : ZFSet.{u}, TowerTruth T j φ
        (by simpa only [JumpFormula.WellScoped] using h) x (pushEnv y env)
  | _, .tr u v, h, x, env =>
      let h' : WellScopedVar _ u = true ∧ WellScopedVar _ v = true := by
        simpa only [JumpFormula.WellScoped, Bool.and_eq_true] using h
      match j with
      | 0 => False
      | m + 1 =>
          ∃ ψ : JumpFormula, ∃ hvalid : validAtLevel m ψ = true,
            EvalVar u h'.1 x env = astZF.{u} ψ ∧
            T (TowerTuple.{u} m (astZF.{u} ψ) (vnNat.{u} 0)
              (EvalVar v h'.2 x env) (∅ : ZFSet.{u}))

/-- The complete tower-class specification: level zero uses W₀ and higher
levels use W₁, through the recursive truth clauses. -/
def ClosedTower (T : ZFSet.{u} → Prop) : Prop :=
  (∀ (k : ℕ) (φ : JumpFormula) (hws : JumpFormula.WellScoped k φ = true),
    φ.noTr = true → ∀ (x : ZFSet.{u}) (env : Fin k → ZFSet.{u}),
      T (TowerTuple.{u} 0 (astZF.{u} φ) (vnNat.{u} k) x (envZF env)) ↔
        TowerTruth T 0 φ hws x env) ∧
  (∀ (m k : ℕ) (φ : JumpFormula) (hws : JumpFormula.WellScoped k φ = true),
    ∀ (x : ZFSet.{u}) (env : Fin k → ZFSet.{u}),
      T (TowerTuple.{u} (m + 1) (astZF.{u} φ) (vnNat.{u} k) x (envZF env)) ↔
        TowerTruth T (m + 1) φ hws x env)

/-- The semantic truth-tower class. -/
def MirrorTowerClass (t : ZFSet.{u}) : Prop :=
  ∃ (j : ℕ) (φ : JumpFormula) (k : ℕ) (x : ZFSet.{u})
    (env : Fin k → ZFSet.{u}) (hws : JumpFormula.WellScoped k φ = true),
    t = TowerTuple.{u} j (astZF.{u} φ) (vnNat.{u} k) x (envZF env) ∧
      (j = 0 → φ.noTr = true) ∧ JumpEval j φ hws x env

theorem mirrorTowerClass_tuple_iff {j k : ℕ} {φ : JumpFormula}
    {hws : JumpFormula.WellScoped k φ = true}
    {x : ZFSet.{u}} {env : Fin k → ZFSet.{u}} :
    MirrorTowerClass.{u}
        (TowerTuple.{u} j (astZF.{u} φ) (vnNat.{u} k) x (envZF env)) ↔
      (j = 0 → φ.noTr = true) ∧ JumpEval j φ hws x env := by
  constructor
  · intro h
    rcases h with ⟨j', ψ, k', x', env', hws', htup, hno, hjump⟩
    unfold TowerTuple at htup
    simp only [ZFSet.pair_inj] at htup
    rcases htup with ⟨hj, hrest⟩
    rcases hrest with ⟨hrest1, hrest2⟩
    rcases hrest1 with ⟨ha, hd⟩
    rcases hrest2 with ⟨hx, he⟩
    have hj' : j' = j := (vnNat_injective hj).symm
    have hψ : ψ = φ := (astZF_injective ha).symm
    have hk' : k' = k := (vnNat_injective hd).symm
    subst j'; subst ψ; subst k'
    have hx' : x' = x := hx.symm
    have he' : env' = env := (envZF_injective he).symm
    subst x'; subst env'
    refine ⟨?_, ?_⟩
    · intro h0
      exact hno h0
    · exact (jumpEval_proof_irrel (m := j) φ hws' hws x env).mp hjump
  · rintro ⟨hno, hjump⟩
    exact ⟨j, φ, k, x, env, hws, rfl, hno, hjump⟩

theorem towerTruth_mirrorTowerClass (j : ℕ) :
    ∀ {d : ℕ} (φ : JumpFormula) (hws : JumpFormula.WellScoped d φ = true)
      (x : ZFSet.{u}) (env : Fin d → ZFSet.{u}),
      TowerTruth MirrorTowerClass.{u} j φ hws x env ↔ JumpEval j φ hws x env := by
  cases j with
  | zero =>
      intro d φ
      induction φ generalizing d with
      | e u v =>
          intro h x env
          simp only [TowerTruth, JumpEval, JumpEvalWith]
      | m u v =>
          intro h x env
          simp only [TowerTruth, JumpEval, JumpEvalWith]
      | n φ ih =>
          intro h x env
          simp only [TowerTruth, JumpEval, JumpEvalWith]
          exact not_congr (ih (by simpa only [JumpFormula.WellScoped] using h) x env)
      | c φ ψ ihφ ihψ =>
          intro h x env
          have h' : JumpFormula.WellScoped d φ = true ∧
              JumpFormula.WellScoped d ψ = true := by
            simpa only [JumpFormula.WellScoped, Bool.and_eq_true] using h
          simp only [TowerTruth, JumpEval, JumpEvalWith]
          exact and_congr (ihφ h'.1 x env) (ihψ h'.2 x env)
      | q φ ih =>
          intro h x env
          simp only [TowerTruth, JumpEval, JumpEvalWith]
          exact exists_congr (fun y => ih
            (by simpa only [JumpFormula.WellScoped] using h) x (pushEnv y env))
      | tr u v =>
          intro h x env
          simp only [TowerTruth, JumpEval, JumpEvalWith]
  | succ m =>
      intro d φ
      induction φ generalizing d with
      | e u v =>
          intro h x env
          simp only [TowerTruth, JumpEval, JumpEvalWith]
      | m u v =>
          intro h x env
          simp only [TowerTruth, JumpEval, JumpEvalWith]
      | n φ ih =>
          intro h x env
          simp only [TowerTruth, JumpEval, JumpEvalWith]
          exact not_congr (ih (by simpa only [JumpFormula.WellScoped] using h) x env)
      | c φ ψ ihφ ihψ =>
          intro h x env
          have h' : JumpFormula.WellScoped d φ = true ∧
              JumpFormula.WellScoped d ψ = true := by
            simpa only [JumpFormula.WellScoped, Bool.and_eq_true] using h
          simp only [TowerTruth, JumpEval, JumpEvalWith]
          exact and_congr (ihφ h'.1 x env) (ihψ h'.2 x env)
      | q φ ih =>
          intro h x env
          simp only [TowerTruth, JumpEval, JumpEvalWith]
          exact exists_congr (fun y => ih
            (by simpa only [JumpFormula.WellScoped] using h) x (pushEnv y env))
      | tr u v =>
          intro h x env
          simp only [TowerTruth, JumpEval, JumpEvalWith]
          constructor
          · rintro ⟨ψ, hvalid, hψa, hT⟩
            have hT' := (mirrorTowerClass_tuple_iff
              (j := m) (k := 0) (φ := ψ) (hws := validAtLevel_wellScoped hvalid)
              (x := _) (env := Fin.elim0)).mp hT
            refine ⟨ψ, hvalid, hψa, ?_⟩
            exact hT'.2
          · rintro ⟨ψ, hvalid, hψa, hjump⟩
            refine ⟨ψ, hvalid, hψa, ?_⟩
            apply (mirrorTowerClass_tuple_iff
              (j := m) (k := 0) (φ := ψ) (hws := validAtLevel_wellScoped hvalid)
              (x := _) (env := Fin.elim0)).mpr
            exact ⟨by
              intro h0
              subst h0
              exact (validAtLevel_zero_iff.mp hvalid).2, hjump⟩

set_option linter.style.multiGoal false in
theorem closedTower_mirrorTowerClass : ClosedTower MirrorTowerClass.{u} := by
  constructor
  · intro k φ hws hno x env
    rw [mirrorTowerClass_tuple_iff, towerTruth_mirrorTowerClass]
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨by intro _; exact hno, h⟩
  · intro m k φ hws x env
    rw [mirrorTowerClass_tuple_iff, towerTruth_mirrorTowerClass]
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨by intro h0; omega, h⟩

theorem towerTruth_closed_iff {T : ZFSet.{u} → Prop} (hT : ClosedTower T) :
    ∀ (j : ℕ) {d : ℕ} (φ : JumpFormula)
      (hws : JumpFormula.WellScoped d φ = true) (x : ZFSet.{u})
      (env : Fin d → ZFSet.{u}),
      (j = 0 → φ.noTr = true) →
      (TowerTruth T j φ hws x env ↔ JumpEval j φ hws x env) := by
  intro j
  induction j with
  | zero =>
      intro d φ
      revert d
      induction φ
      · intro d hws x env hno
        simp only [TowerTruth, JumpEval, JumpEvalWith]
      · intro d hws x env hno
        simp only [TowerTruth, JumpEval, JumpEvalWith]
      · rename_i ih
        intro d hws x env hno
        simp only [TowerTruth, JumpEval, JumpEvalWith]
        exact not_congr (ih (by simpa only [JumpFormula.WellScoped] using hws) x env
          (by intro _; exact hno rfl))
      · rename_i φ ψ ihφ ihψ
        intro d hws x env hno
        have hh : JumpFormula.WellScoped d φ = true ∧
            JumpFormula.WellScoped d ψ = true := by
          simpa only [JumpFormula.WellScoped, Bool.and_eq_true] using hws
        have hno' : φ.noTr = true ∧ ψ.noTr = true := by
          simpa only [JumpFormula.noTr, Bool.and_eq_true] using hno rfl
        simp only [TowerTruth, JumpEval, JumpEvalWith]
        exact and_congr
          (ihφ hh.1 x env (by intro _; exact hno'.1))
          (ihψ hh.2 x env (by intro _; exact hno'.2))
      · rename_i ih
        intro d hws x env hno
        simp only [TowerTruth, JumpEval, JumpEvalWith]
        exact exists_congr (fun y => ih
          (by simpa only [JumpFormula.WellScoped] using hws) x (pushEnv y env)
          (by intro _; exact hno rfl))
      · intro d hws x env hno
        cases hno rfl
  | succ m ihj =>
      intro d φ
      revert d
      induction φ
      · intro d hws x env hno
        simp only [TowerTruth, JumpEval, JumpEvalWith]
      · intro d hws x env hno
        simp only [TowerTruth, JumpEval, JumpEvalWith]
      · rename_i ih
        intro d hws x env hno
        simp only [TowerTruth, JumpEval, JumpEvalWith]
        exact not_congr (ih (by simpa only [JumpFormula.WellScoped] using hws) x env
          (by intro h0; omega))
      · rename_i φ ψ ihφ ihψ
        intro d hws x env hno
        have hh : JumpFormula.WellScoped d φ = true ∧
            JumpFormula.WellScoped d ψ = true := by
          simpa only [JumpFormula.WellScoped, Bool.and_eq_true] using hws
        simp only [TowerTruth, JumpEval, JumpEvalWith]
        exact and_congr
          (ihφ hh.1 x env (by intro h0; omega))
          (ihψ hh.2 x env (by intro h0; omega))
      · rename_i ih
        intro d hws x env hno
        simp only [TowerTruth, JumpEval, JumpEvalWith]
        exact exists_congr (fun y => ih
          (by simpa only [JumpFormula.WellScoped] using hws) x (pushEnv y env)
          (by intro h0; omega))
      · rename_i u v
        intro d hws x env _
        simp only [TowerTruth, JumpEval, JumpEvalWith]
        constructor
        · rintro ⟨ψ, hvalid, hψa, hTmem⟩
          have hpair : WellScopedVar d u = true ∧ WellScopedVar d v = true := by
            simpa only [JumpFormula.WellScoped, Bool.and_eq_true] using hws
          let varg : ZFSet.{u} := EvalVar v hpair.2 x env
          have hnoψ : m = 0 → ψ.noTr = true := by
            intro h0
            subst h0
            exact (validAtLevel_zero_iff.mp hvalid).2
          have hws0 := validAtLevel_wellScoped hvalid
          have hmem2 : T (TowerTuple.{u} m (astZF.{u} ψ) (vnNat.{u} 0)
              varg (envZF (Fin.elim0 : Fin 0 → ZFSet.{u}))) ↔
              JumpEval m ψ hws0 varg Fin.elim0 := by
            cases m with
            | zero =>
                exact (hT.1 0 ψ hws0 (hnoψ rfl) varg Fin.elim0).trans
                  (ihj (d := 0) ψ hws0 varg Fin.elim0 hnoψ)
            | succ m0 =>
                exact (hT.2 m0 0 ψ hws0 varg Fin.elim0).trans
                  (ihj (d := 0) ψ hws0 varg Fin.elim0 (by intro h0; omega))
          have hTmem' : T (TowerTuple.{u} m (astZF.{u} ψ) (vnNat.{u} 0)
              varg (envZF (Fin.elim0 : Fin 0 → ZFSet.{u}))) := by
            simpa only [varg, envZF] using hTmem
          exact ⟨ψ, hvalid, hψa, hmem2.mp hTmem'⟩
        · rintro ⟨ψ, hvalid, hψa, hjump⟩
          have hpair : WellScopedVar d u = true ∧ WellScopedVar d v = true := by
            simpa only [JumpFormula.WellScoped, Bool.and_eq_true] using hws
          let varg : ZFSet.{u} := EvalVar v hpair.2 x env
          have hnoψ : m = 0 → ψ.noTr = true := by
            intro h0
            subst h0
            exact (validAtLevel_zero_iff.mp hvalid).2
          have hws0 := validAtLevel_wellScoped hvalid
          have hmem2 : T (TowerTuple.{u} m (astZF.{u} ψ) (vnNat.{u} 0)
              varg (envZF (Fin.elim0 : Fin 0 → ZFSet.{u}))) ↔
              JumpEval m ψ hws0 varg Fin.elim0 := by
            cases m with
            | zero =>
                exact (hT.1 0 ψ hws0 (hnoψ rfl) varg Fin.elim0).trans
                  (ihj (d := 0) ψ hws0 varg Fin.elim0 hnoψ)
            | succ m0 =>
                exact (hT.2 m0 0 ψ hws0 varg Fin.elim0).trans
                  (ihj (d := 0) ψ hws0 varg Fin.elim0 (by intro h0; omega))
          exact ⟨ψ, hvalid, hψa, hmem2.mpr hjump⟩

theorem closedTower_unique {T : ZFSet.{u} → Prop} (hT : ClosedTower T) :
    ∀ (j : ℕ) {d : ℕ} (φ : JumpFormula)
      (hws : JumpFormula.WellScoped d φ = true) (x : ZFSet.{u})
      (env : Fin d → ZFSet.{u}),
      (j = 0 → φ.noTr = true) →
      (T (TowerTuple.{u} j (astZF.{u} φ) (vnNat.{u} d) x (envZF env)) ↔
        JumpEval j φ hws x env) := by
  intro j d φ hws x env hno
  cases j with
  | zero =>
      rw [hT.1 d φ hws (hno rfl) x env]
      exact towerTruth_closed_iff hT 0 φ hws x env hno
  | succ m =>
      rw [hT.2 m d φ hws x env]
      exact towerTruth_closed_iff hT (m + 1) φ hws x env hno

def TowerTupleSet (J a d x env : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pair J (ZFSet.pair (ZFSet.pair a d) (ZFSet.pair x env))

theorem TowerTuple_eq_set (j : ℕ) (a d x env : ZFSet.{u}) :
    TowerTuple.{u} j a d x env = TowerTupleSet (vnNat.{u} j) a d x env := rfl

/-- Object-language assertion that `q = (J, ((a, d), (x, env)))`. -/
def towerTupleAtF (q J a d x env : Var) : Formula :=
  .q (.q (.q
    (andF (isPairAt (.b (.s (.s .z))) (liftVarPow 3 a) (liftVarPow 3 d))
      (andF (isPairAt (.b (.s .z)) (liftVarPow 3 x) (liftVarPow 3 env))
        (andF (isPairAt (.b .z) (.b (.s (.s .z))) (.b (.s .z)))
          (isPairAt (liftVarPow 3 q) (liftVarPow 3 J) (.b .z)))))))

theorem towerTupleAtF_wellScoped {d : ℕ} {q J a dv x env : Var}
    (hq : WellScopedVar d q = true) (hJ : WellScopedVar d J = true)
    (ha : WellScopedVar d a = true) (hdv : WellScopedVar d dv = true)
    (hx : WellScopedVar d x = true) (henv : WellScopedVar d env = true) :
    WellScoped d (towerTupleAtF q J a dv x env) = true := by
  unfold towerTupleAtF
  apply q_ws_arith
  apply q_ws_arith
  apply q_ws_arith
  apply andF_wellScoped
  · exact isPairAt_wellScoped (bound_two_scoped d)
      (liftVarPow_wellScoped ha 3) (liftVarPow_wellScoped hdv 3)
  apply andF_wellScoped
  · exact isPairAt_wellScoped (bound_one_scoped (d + 1))
      (liftVarPow_wellScoped hx 3) (liftVarPow_wellScoped henv 3)
  apply andF_wellScoped
  · exact isPairAt_wellScoped (bound_zero_pair (d + 2))
      (bound_two_scoped d) (bound_one_scoped (d + 1))
  · exact isPairAt_wellScoped (liftVarPow_wellScoped hq 3)
      (liftVarPow_wellScoped hJ 3) (bound_zero_pair (d + 2))

theorem evalVar_two_stack_any_arith {M : Type u} {d : ℕ}
    (a p1 p2 p3 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 3) (.b (.s (.s .z))) = true) :
    EvalVar (.b (.s (.s .z))) hv a
        (pushEnv p3 (pushEnv p2 (pushEnv p1 env))) = p1 := by
  rw [evalVar_bound_under_push_arith (d := d + 2) (i := .s .z) a p3
      (pushEnv p2 (pushEnv p1 env)) (hv := bound_one_scoped d) (hv' := hv)]
  rw [evalVar_bound_under_push_arith (d := d + 1) (i := .z) a p2
      (pushEnv p1 env) (hv := bound_zero_pair d) (hv' := bound_one_scoped d)]
  exact evalVar_zero_any_arith a p1 env (bound_zero_pair d)

theorem evalVar_one_stack_any_arith {M : Type u} {d : ℕ}
    (a p1 p2 p3 : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 3) (.b (.s .z)) = true) :
    EvalVar (.b (.s .z)) hv a
        (pushEnv p3 (pushEnv p2 (pushEnv p1 env))) = p2 := by
  rw [evalVar_bound_under_push_arith (d := d + 2) (i := .z) a p3
      (pushEnv p2 (pushEnv p1 env)) (hv := bound_zero_pair (d + 1)) (hv' := hv)]
  exact evalVar_zero_any_arith a p2 (pushEnv p1 env) (bound_zero_pair (d + 1))

theorem eval_towerTupleAtF_iff {d : ℕ} {q J a dv x env : Var}
    (hq : WellScopedVar d q = true) (hJ : WellScopedVar d J = true)
    (ha : WellScopedVar d a = true) (hdv : WellScopedVar d dv = true)
    (hx : WellScopedVar d x = true) (henv : WellScopedVar d env = true)
    {h : WellScoped d (towerTupleAtF q J a dv x env) = true}
    (A : ZFSet.{u}) (senv : Fin d → ZFSet.{u}) :
    Eval (fun p q : ZFSet.{u} => p ∈ q) (towerTupleAtF q J a dv x env) h A senv ↔
      EvalVar q hq A senv = TowerTupleSet.{u} (EvalVar J hJ A senv)
        (EvalVar a ha A senv) (EvalVar dv hdv A senv)
        (EvalVar x hx A senv) (EvalVar env henv A senv) := by
  unfold towerTupleAtF at h ⊢
  constructor
  · intro hE
    rcases (eval_q_any (fun p q : ZFSet.{u} => p ∈ q) A senv).mp hE with ⟨p1, h1⟩
    rcases (eval_q_any (fun p q : ZFSet.{u} => p ∈ q) A
      (pushEnv p1 senv)).mp h1 with ⟨p2, h2⟩
    rcases (eval_q_any (fun p q : ZFSet.{u} => p ∈ q) A
      (pushEnv p2 (pushEnv p1 senv))).mp h2 with ⟨p3, h3⟩
    rcases (eval_andF_any (fun p q : ZFSet.{u} => p ∈ q) A
      (pushEnv p3 (pushEnv p2 (pushEnv p1 senv)))).mp h3 with ⟨hs1, hr1⟩
    rcases (eval_andF_any (fun p q : ZFSet.{u} => p ∈ q) A
      (pushEnv p3 (pushEnv p2 (pushEnv p1 senv)))).mp hr1 with ⟨hs2, hr2⟩
    rcases (eval_andF_any (fun p q : ZFSet.{u} => p ∈ q) A
      (pushEnv p3 (pushEnv p2 (pushEnv p1 senv)))).mp hr2 with ⟨hs3, hs4⟩
    have hsp1 := (eval_isPairAt_any (bound_two_scoped d)
      (liftVarPow_wellScoped ha 3) (liftVarPow_wellScoped hdv 3)
      A (pushEnv p3 (pushEnv p2 (pushEnv p1 senv)))).mp hs1
    have hsp2 := (eval_isPairAt_any (bound_one_scoped (d + 1))
      (liftVarPow_wellScoped hx 3) (liftVarPow_wellScoped henv 3)
      A (pushEnv p3 (pushEnv p2 (pushEnv p1 senv)))).mp hs2
    have hsp3 := (eval_isPairAt_any (bound_zero_pair (d + 2))
      (bound_two_scoped d) (bound_one_scoped (d + 1))
      A (pushEnv p3 (pushEnv p2 (pushEnv p1 senv)))).mp hs3
    have hsp4 := (eval_isPairAt_any (liftVarPow_wellScoped hq 3)
      (liftVarPow_wellScoped hJ 3) (bound_zero_pair (d + 2))
      A (pushEnv p3 (pushEnv p2 (pushEnv p1 senv)))).mp hs4
    rw [evalVar_liftVarPow3_any ha _ A p1 p2 p3 senv,
      evalVar_liftVarPow3_any hdv _ A p1 p2 p3 senv] at hsp1
    rw [evalVar_liftVarPow3_any hx _ A p1 p2 p3 senv,
      evalVar_liftVarPow3_any henv _ A p1 p2 p3 senv] at hsp2
    rw [evalVar_liftVarPow3_any hq _ A p1 p2 p3 senv,
      evalVar_liftVarPow3_any hJ _ A p1 p2 p3 senv] at hsp4
    rw [hsp1, hsp2] at hsp3
    rw [hsp3] at hsp4
    exact hsp4
  · intro hqEq
    let p1 : ZFSet.{u} := ZFSet.pair (EvalVar a ha A senv) (EvalVar dv hdv A senv)
    let p2 : ZFSet.{u} := ZFSet.pair (EvalVar x hx A senv) (EvalVar env henv A senv)
    let p3 : ZFSet.{u} := ZFSet.pair p1 p2
    apply (eval_q_any (fun p q : ZFSet.{u} => p ∈ q) A senv).mpr
    refine ⟨p1, ?_⟩
    apply (eval_q_any (fun p q : ZFSet.{u} => p ∈ q) A (pushEnv p1 senv)).mpr
    refine ⟨p2, ?_⟩
    apply (eval_q_any (fun p q : ZFSet.{u} => p ∈ q) A
      (pushEnv p2 (pushEnv p1 senv))).mpr
    refine ⟨p3, ?_⟩
    apply (eval_andF_any (fun p q : ZFSet.{u} => p ∈ q) A
      (pushEnv p3 (pushEnv p2 (pushEnv p1 senv)))).mpr
    constructor
    · apply (eval_isPairAt_any (bound_two_scoped d)
        (liftVarPow_wellScoped ha 3) (liftVarPow_wellScoped hdv 3) A _).mpr
      rw [evalVar_liftVarPow3_any ha _ A p1 p2 p3 senv,
        evalVar_liftVarPow3_any hdv _ A p1 p2 p3 senv,
        evalVar_two_stack_any_arith A p1 p2 p3 senv (bound_two_scoped d)]
    apply (eval_andF_any (fun p q : ZFSet.{u} => p ∈ q) A _).mpr
    constructor
    · apply (eval_isPairAt_any (bound_one_scoped (d + 1))
        (liftVarPow_wellScoped hx 3) (liftVarPow_wellScoped henv 3) A _).mpr
      rw [evalVar_liftVarPow3_any hx _ A p1 p2 p3 senv,
        evalVar_liftVarPow3_any henv _ A p1 p2 p3 senv,
        evalVar_one_stack_any_arith A p1 p2 p3 senv (bound_one_scoped (d + 1))]
    apply (eval_andF_any (fun p q : ZFSet.{u} => p ∈ q) A _).mpr
    constructor
    · apply (eval_isPairAt_any (bound_zero_pair (d + 2))
        (bound_two_scoped d) (bound_one_scoped (d + 1)) A _).mpr
      rw [evalVar_zero_any_arith A p3 (pushEnv p2 (pushEnv p1 senv))
        (bound_zero_pair (d + 2))]
      rfl
    · apply (eval_isPairAt_any (liftVarPow_wellScoped hq 3)
        (liftVarPow_wellScoped hJ 3) (bound_zero_pair (d + 2)) A _).mpr
      rw [evalVar_liftVarPow3_any hq _ A p1 p2 p3 senv,
        evalVar_liftVarPow3_any hJ _ A p1 p2 p3 senv,
        evalVar_zero_any_arith A p3 (pushEnv p2 (pushEnv p1 senv))
          (bound_zero_pair (d + 2))]
      simpa only [p1, p2, p3, TowerTupleSet] using hqEq

theorem mkeval_notMK_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {φ : MKFormula}
    {h : MKFormula.WellScoped ds dc (notMK φ) = true}
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) :
    MKEvalWith trPred (notMK φ) h A senv cenv ↔
      ¬ MKEvalWith trPred φ (by simpa only [notMK, MKFormula.WellScoped] using h)
        A senv cenv := by
  unfold notMK at h ⊢
  simp only [MKEvalWith]

theorem mkeval_orMK_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {φ ψ : MKFormula}
    {h : MKFormula.WellScoped ds dc (orMK φ ψ) = true}
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) :
    MKEvalWith trPred (orMK φ ψ) h A senv cenv ↔
      MKEvalWith trPred φ
          (by
            have hh : MKFormula.WellScoped ds dc φ = true ∧
                MKFormula.WellScoped ds dc ψ = true := by
              simpa only [orMK, MKFormula.WellScoped, Bool.and_eq_true] using h
            exact hh.1) A senv cenv ∨
        MKEvalWith trPred ψ
          (by
            have hh : MKFormula.WellScoped ds dc φ = true ∧
                MKFormula.WellScoped ds dc ψ = true := by
              simpa only [orMK, MKFormula.WellScoped, Bool.and_eq_true] using h
            exact hh.2) A senv cenv := by
  unfold orMK at h ⊢
  simp only [MKEvalWith, not_and_or, not_not]

def towerGuardMK (J a dv : Var) : MKFormula :=
  andMK (Formula.toMK (isFiniteOrdAt J))
    (orMK (andMK (Formula.toMK (zeroAt J)) (memW0At a dv))
      (andMK (notMK (Formula.toMK (zeroAt J))) (memW1At a dv)))

theorem towerGuardMK_wellScoped {ds dc : ℕ} {J a dv : Var}
    (hJ : WellScopedVar ds J = true) (ha : WellScopedVar ds a = true)
    (hd : WellScopedVar ds dv = true) :
    MKFormula.WellScoped ds dc (towerGuardMK J a dv) = true := by
  unfold towerGuardMK
  apply andMK_wellScoped
  · exact toMK_wellScoped (isFiniteOrdAt_wellScoped hJ)
  apply orMK_wellScoped
  · apply andMK_wellScoped
    · exact toMK_wellScoped (zeroAt_wellScoped hJ)
    · exact memW0At_wellScoped ha hd
  · apply andMK_wellScoped
    · apply notMK_wellScoped
      exact toMK_wellScoped (zeroAt_wellScoped hJ)
    · exact memW1At_wellScoped ha hd

theorem mkeval_towerGuardMK_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} {J a dv : Var}
    (hJ : WellScopedVar ds J = true) (ha : WellScopedVar ds a = true)
    (hd : WellScopedVar ds dv = true)
    (A : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop))
    {h : MKFormula.WellScoped ds dc (towerGuardMK J a dv) = true} :
    MKEvalWith trPred (towerGuardMK J a dv) h A senv cenv ↔
      (∃ m : ℕ, EvalVar J hJ A senv = vnNat.{u} m) ∧
        ((EvalVar J hJ A senv = ∅ ∧
            MemW0 (EvalVar a ha A senv) (EvalVar dv hd A senv)) ∨
          (EvalVar J hJ A senv ≠ ∅ ∧
            MemW1 (EvalVar a ha A senv) (EvalVar dv hd A senv))) := by
  unfold towerGuardMK at h ⊢
  rw [mkeval_andMK_iff trPred A senv cenv]
  constructor
  · rintro ⟨hf, hrest⟩
    have hf' := (mkevalWith_toMK_iff trPred (isFiniteOrdAt J)
      (isFiniteOrdAt_wellScoped hJ)
      (toMK_wellScoped (isFiniteOrdAt_wellScoped hJ)) A senv cenv).mp hf
    constructor
    · exact (eval_isFiniteOrdAt_any hJ A senv).mp hf'
    rw [mkeval_orMK_iff trPred A senv cenv] at hrest
    rcases hrest with hz | hnz
    · left
      rw [mkeval_andMK_iff trPred A senv cenv] at hz
      rcases hz with ⟨hzero, hmem⟩
      have hz' := (mkevalWith_toMK_iff trPred (zeroAt J)
        (zeroAt_wellScoped hJ) (toMK_wellScoped (zeroAt_wellScoped hJ))
        A senv cenv).mp hzero
      exact ⟨(eval_zeroAt_any hJ A senv).mp hz',
        (mkeval_memW0At_iff trPred ha hd A senv cenv).mp hmem⟩
    · right
      rw [mkeval_andMK_iff trPred A senv cenv] at hnz
      rcases hnz with ⟨hnz0, hmem⟩
      have hnz' := (mkeval_notMK_iff trPred A senv cenv).mp hnz0
      constructor
      · intro hzEq
        apply hnz'
        apply (mkevalWith_toMK_iff trPred (zeroAt J)
          (zeroAt_wellScoped hJ) (toMK_wellScoped (zeroAt_wellScoped hJ))
          A senv cenv).mpr
        exact (eval_zeroAt_any hJ A senv).mpr hzEq
      · exact (mkeval_memW1At_iff trPred ha hd A senv cenv).mp hmem
  · rintro ⟨hfin, hcases⟩
    constructor
    · apply (mkevalWith_toMK_iff trPred (isFiniteOrdAt J)
        (isFiniteOrdAt_wellScoped hJ)
        (toMK_wellScoped (isFiniteOrdAt_wellScoped hJ)) A senv cenv).mpr
      exact (eval_isFiniteOrdAt_any hJ A senv).mpr hfin
    apply (mkeval_orMK_iff trPred A senv cenv).mpr
    rcases hcases with ⟨hz, hm⟩ | ⟨hnz, hm⟩
    · left
      apply (mkeval_andMK_iff trPred A senv cenv).mpr
      constructor
      · apply (mkevalWith_toMK_iff trPred (zeroAt J)
          (zeroAt_wellScoped hJ) (toMK_wellScoped (zeroAt_wellScoped hJ))
          A senv cenv).mpr
        exact (eval_zeroAt_any hJ A senv).mpr hz
      · exact (mkeval_memW0At_iff trPred ha hd A senv cenv).mpr hm
    · right
      apply (mkeval_andMK_iff trPred A senv cenv).mpr
      constructor
      · apply (mkeval_notMK_iff trPred A senv cenv).mpr
        intro hE
        have hzEq := (eval_zeroAt_any hJ A senv).mp
          ((mkevalWith_toMK_iff trPred (zeroAt J)
            (zeroAt_wellScoped hJ) (toMK_wellScoped (zeroAt_wellScoped hJ))
            A senv cenv).mp hE)
        exact hnz hzEq
      · exact (mkeval_memW1At_iff trPred ha hd A senv cenv).mpr hm

/-- Semantic value of a variable code in an arbitrary environment code. -/
def TermCodeVal (u x env val : ZFSet.{u}) : Prop :=
  ∃ v : Var, u = varZF.{u} v ∧
    (match v with
      | .x => val = x
      | .b i => ∃ F : ZFSet.{u}, GraphLookupValue F env val i.toNat)

theorem eval_evalTermAt_iff_graph {d : ℕ} {u x env val : Var}
    (hu : WellScopedVar d u = true) (hx : WellScopedVar d x = true)
    (he : WellScopedVar d env = true) (hv : WellScopedVar d val = true)
    (A : ZFSet.{u}) (senv : Fin d → ZFSet.{u})
    {h : WellScoped d (evalTermAt u x env val) = true} :
    Eval (fun p q : ZFSet.{u} => p ∈ q) (evalTermAt u x env val) h A senv ↔
      TermCodeVal.{u} (EvalVar u hu A senv) (EvalVar x hx A senv)
        (EvalVar env he A senv) (EvalVar val hv A senv) := by
  unfold evalTermAt at h ⊢
  rw [eval_orF_any (fun p q : ZFSet.{u} => p ∈ q) A senv]
  constructor
  · rintro (hX | hB)
    · rcases (eval_q_any (fun p q : ZFSet.{u} => p ∈ q) A senv).mp hX with
        ⟨z, hz⟩
      rcases (eval_andF_any (fun p q : ZFSet.{u} => p ∈ q) A
        (pushEnv z senv)).mp hz with ⟨hz0, hrest⟩
      rcases (eval_andF_any (fun p q : ZFSet.{u} => p ∈ q) A
        (pushEnv z senv)).mp hrest with ⟨hztag, heq⟩
      have hzv : z = (∅ : ZFSet.{u}) :=
        (eval_zeroAt_any (bound_zero_pair d) A (pushEnv z senv)).mp hz0
      have htag := (eval_tagPairAt_any 0 (liftVar_wellScoped hu)
        (bound_zero_pair d) A (pushEnv z senv)).mp hztag
      rw [evalVar_liftVar hu A z senv, evalVar_zero_any_arith, hzv,
        ← vnNat_zero] at htag
      rcases (eval_andF_any (fun p q : ZFSet.{u} => p ∈ q) A
        (pushEnv z senv)).mp hrest with ⟨_, heqE⟩
      have heq2 := (eval_e_any (liftVar_wellScoped hv) (liftVar_wellScoped hx)
        A (pushEnv z senv)).mp heqE
      rw [evalVar_liftVar hv A z senv, evalVar_liftVar hx A z senv] at heq2
      refine ⟨.x, ?_, ?_⟩
      · simpa only [varZF] using htag
      · exact heq2
    · rcases (eval_q_any (fun p q : ZFSet.{u} => p ∈ q) A senv).mp hB with
        ⟨iSet, hi⟩
      rcases (eval_andF_any (fun p q : ZFSet.{u} => p ∈ q) A
        (pushEnv iSet senv)).mp hi with ⟨hiFin, hrest⟩
      rcases (eval_andF_any (fun p q : ZFSet.{u} => p ∈ q) A
        (pushEnv iSet senv)).mp hrest with ⟨hitag, hlook⟩
      rcases (eval_isFiniteOrdAt_any (bound_zero_pair d) A
        (pushEnv iSet senv)).mp hiFin with ⟨i, hiVal⟩
      rw [evalVar_zero_any_arith A iSet senv _] at hiVal
      have hit := (eval_tagPairAt_any 1 (liftVar_wellScoped hu)
        (bound_zero_pair d) A (pushEnv iSet senv)).mp hitag
      rw [evalVar_liftVar hu A iSet senv, evalVar_zero_any_arith, hiVal] at hit
      have hgraph := (eval_envLookupAt_iff_graph (liftVar_wellScoped he)
        (bound_zero_pair d) (liftVar_wellScoped hv) A (pushEnv iSet senv)
        (by rw [evalVar_zero_any_arith, hiVal])).mp hlook
      rw [evalVar_liftVar he A iSet senv, evalVar_liftVar hv A iSet senv] at hgraph
      rcases hgraph with ⟨F, hF⟩
      refine ⟨.b (Index.ofNat i), ?_, F, ?_⟩
      · simpa only [varZF, Index.toNat_ofNat] using hit
      · simpa only [Index.toNat_ofNat] using hF
  · rintro ⟨v, hU, hVal⟩
    cases v with
    | x =>
        left
        apply (eval_q_any (fun p q : ZFSet.{u} => p ∈ q) A senv).mpr
        refine ⟨(∅ : ZFSet.{u}), ?_⟩
        constructor
        · apply (eval_zeroAt_any (bound_zero_pair d) A
            (pushEnv (∅ : ZFSet.{u}) senv)).mpr
          rw [evalVar_zero_any_arith]
        constructor
        · apply (eval_tagPairAt_any 0 (liftVar_wellScoped hu)
            (bound_zero_pair d) A (pushEnv (∅ : ZFSet.{u}) senv)).mpr
          rw [evalVar_liftVar hu A (∅ : ZFSet.{u}) senv,
            evalVar_zero_any_arith, ← vnNat_zero]
          simpa only [varZF] using hU
        · apply (eval_e_any (liftVar_wellScoped hv) (liftVar_wellScoped hx)
            A (pushEnv (∅ : ZFSet.{u}) senv)).mpr
          rw [evalVar_liftVar hv A (∅ : ZFSet.{u}) senv,
            evalVar_liftVar hx A (∅ : ZFSet.{u}) senv]
          exact hVal
    | b i =>
        right
        rcases hVal with ⟨F, hF⟩
        apply (eval_q_any (fun p q : ZFSet.{u} => p ∈ q) A senv).mpr
        refine ⟨vnNat.{u} i.toNat, ?_⟩
        constructor
        · apply (eval_isFiniteOrdAt_any (bound_zero_pair d) A
            (pushEnv (vnNat.{u} i.toNat) senv)).mpr
          exact ⟨i.toNat, by rw [evalVar_zero_any_arith]⟩
        constructor
        · apply (eval_tagPairAt_any 1 (liftVar_wellScoped hu)
            (bound_zero_pair d) A (pushEnv (vnNat.{u} i.toNat) senv)).mpr
          rw [evalVar_liftVar hu A (vnNat.{u} i.toNat) senv,
            evalVar_zero_any_arith, hU]
          simp only [varZF]
        · apply (eval_envLookupAt_iff_graph (liftVar_wellScoped he)
            (bound_zero_pair d) (liftVar_wellScoped hv) A
            (pushEnv (vnNat.{u} i.toNat) senv) ?_).mpr
          · exact ⟨F, by
              rw [evalVar_liftVar he A (vnNat.{u} i.toNat) senv,
                evalVar_liftVar hv A (vnNat.{u} i.toNat) senv]
              simpa only [Index.toNat_ofNat] using hF⟩
          · rw [evalVar_zero_any_arith]

def dbVar (i : ℕ) : Var := .b (Index.ofNat i)

end SeventhDay
