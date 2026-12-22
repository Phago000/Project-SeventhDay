/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.MKMirrorTowerSound

/-! Extended semantic tower model and environment-lookup helpers for existence. -/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false

theorem envPrefix_tail_pair {E : ZFSet.{u}} {d : ℕ} (h : EnvPrefixVal E d) :
    ∀ i < d, ∃ a s : ZFSet.{u}, envTail E i = ZFSet.pair a s := by
  intro i
  refine Nat.strong_induction_on i ?_
  intro i ih hi
  have hstep_lookup : ∀ (k : ℕ), k < d →
      (∀ j < k, ∃ a s : ZFSet.{u}, envTail E j = ZFSet.pair a s) →
      ∃ a s : ZFSet.{u}, envTail E k = ZFSet.pair a s := by
    intro k hk hprev
    rcases h k hk with ⟨V, F, hF⟩
    rcases hF with ⟨hfunc, hbase, hstep, hroot⟩
    have hchain : ∀ j ≤ k, ZFSet.pair (vnNat.{u} j) (envTail E j) ∈ F := by
      intro j hj
      induction j with
      | zero =>
          simpa only [envTail, vnNat_zero] using hbase
      | succ j ihj =>
          have hjk : j < k := by omega
          rcases hprev j hjk with ⟨a, s, hs⟩
          have hstepj := hstep j (envTail E j) s hjk (ihj (by omega)) ⟨a, hs⟩
          simpa only [envTail, hs, zfSnd_pair] using hstepj
    rcases hroot with ⟨rest, hr⟩
    have huniq := hfunc.2 (vnNat.{u} k) (envTail E k) (ZFSet.pair V rest)
      (hchain k (le_refl k)) hr
    exact ⟨V, rest, huniq⟩
  exact hstep_lookup i hi (fun j hj => ih j hj (by omega))

theorem graphLookupValue_eq_envNth {E : ZFSet.{u}} {d : ℕ} (hprefix : EnvPrefixVal E d)
    {F V : ZFSet.{u}} {k : ℕ} (hk : k < d) (hF : GraphLookupValue F E V k) :
    V = envNth E k := by
  rcases hF with ⟨hfunc, hbase, hstep, hroot⟩
  have hpair := envPrefix_tail_pair hprefix
  have hchain : ∀ j ≤ k, ZFSet.pair (vnNat.{u} j) (envTail E j) ∈ F := by
    intro j hj
    induction j with
    | zero =>
        simpa only [envTail, vnNat_zero] using hbase
    | succ j ihj =>
        have hjk : j < k := by omega
        rcases hpair j (by omega) with ⟨a, s, hs⟩
        have hstepj := hstep j (envTail E j) s hjk (ihj (by omega)) ⟨a, hs⟩
        simpa only [envTail, hs, zfSnd_pair] using hstepj
  rcases hroot with ⟨rest, hr⟩
  have huniq := hfunc.2 (vnNat.{u} k) (envTail E k) (ZFSet.pair V rest)
    (hchain k (le_refl k)) hr
  symm
  rw [envNth_eq_fst_tail, huniq, zfFst_pair]

theorem graphLookupValue_envGraph_of_tailPair {E : ZFSet.{u}} {k : ℕ}
    (hk : ∃ a s : ZFSet.{u}, envTail E k = ZFSet.pair a s) :
    GraphLookupValue (envGraph E k) E (envNth E k) k := by
  refine ⟨?func, ?base, ?step, ?root⟩
  · constructor
    · intro i hi
      rcases mem_vnNat_iff.mp hi with ⟨j, hj, rfl⟩
      refine ⟨envTail E j, ?_⟩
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
    simp only [envTail]
  · intro i p s hik hp hps
    rw [mem_envGraph_iff] at hp
    rcases hp with ⟨j, hjEq⟩
    rw [ZFSet.pair_inj] at hjEq
    rcases hjEq with ⟨hvn, htailp⟩
    have hji : j.val = i := (vnNat_injective hvn).symm
    have htaili : p = envTail E i := by
      rw [htailp, hji]
    rcases hps with ⟨a, ha⟩
    have htailPair : envTail E i = ZFSet.pair a s := by
      rw [← htaili]
      exact ha
    have hnext : envTail E (i + 1) = s := by
      change zfSnd (envTail E i) = s
      rw [htailPair, zfSnd_pair]
    rw [mem_envGraph_iff]
    refine ⟨⟨i + 1, by omega⟩, ?_⟩
    rw [hnext]
  · rcases hk with ⟨a, rest, hrest⟩
    refine ⟨rest, ?_⟩
    rw [mem_envGraph_iff]
    refine ⟨⟨k, by omega⟩, ?_⟩
    rw [hrest]
    simp only [envNth_eq_fst_tail, hrest, zfFst_pair]

noncomputable def envOfPrefix (E : ZFSet.{u}) (d : ℕ) : Fin d → ZFSet.{u} :=
  fun i => envNth E i.val

theorem envPrefix_pair {E : ZFSet.{u}} {d : ℕ} (y : ZFSet.{u})
    (h : EnvPrefixVal E d) : EnvPrefixVal (ZFSet.pair y E) (d + 1) := by
  intro i hi
  by_cases hi0 : i = 0
  · subst i
    refine ⟨envNth (ZFSet.pair y E) 0, envGraph (ZFSet.pair y E) 0, ?_⟩
    apply graphLookupValue_envGraph_of_tailPair
    refine ⟨y, E, ?_⟩
    simp only [envTail]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    have hjd : j < d := by omega
    have htail : envTail (ZFSet.pair y E) (j + 1) = envTail E j := by
      rw [envTail_succ_eq, zfSnd_pair]
    have hpair : ∃ a s : ZFSet.{u}, envTail (ZFSet.pair y E) (j + 1) = ZFSet.pair a s := by
      rw [htail]
      exact envPrefix_tail_pair h j hjd
    refine ⟨envNth (ZFSet.pair y E) (j + 1), envGraph (ZFSet.pair y E) (j + 1), ?_⟩
    exact graphLookupValue_envGraph_of_tailPair hpair

theorem envOfPrefix_pair (y E : ZFSet.{u}) (d : ℕ) :
    envOfPrefix (ZFSet.pair y E) (d + 1) = pushEnv y (envOfPrefix E d) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp only [envOfPrefix, Fin.val_zero, envNth, zfFst_pair, pushEnv_zero]
  · intro j
    simp only [envOfPrefix, Fin.val_succ, envNth, zfSnd_pair, pushEnv_succ]

theorem termCodeVal_varZF_envOfPrefix_iff {E : ZFSet.{u}} {d : ℕ}
    (hprefix : EnvPrefixVal E d) {v : Var} (hv : WellScopedVar d v = true)
    (x val : ZFSet.{u}) :
    TermCodeVal (varZF v) x E val ↔
      val = EvalVar v hv x (envOfPrefix E d) := by
  cases v with
  | x =>
      unfold TermCodeVal
      constructor
      · rintro ⟨v', hv', hval⟩
        have hvx : v' = .x := varZF_injective hv'.symm
        subst hvx
        simpa [EvalVar] using hval
      · intro hval
        exact ⟨.x, rfl, by simpa [EvalVar] using hval⟩
  | b i =>
      have hi : i.toNat < d := by
        have hb := hv
        simp only [WellScopedVar] at hb
        exact of_decide_eq_true hb
      unfold TermCodeVal
      constructor
      · rintro ⟨v', hv', hval⟩
        have hv'eq : v' = .b i := varZF_injective hv'.symm
        subst hv'eq
        rcases hval with ⟨F, hF⟩
        have hV := graphLookupValue_eq_envNth hprefix hi hF
        simpa [EvalVar, envOfPrefix] using hV
      · intro hval
        have hval' : val = envNth E i.toNat := by
          simpa [EvalVar, envOfPrefix] using hval
        rcases hprefix i.toNat hi with ⟨V, F, hF⟩
        have hV := graphLookupValue_eq_envNth hprefix hi hF
        refine ⟨.b i, rfl, ?_⟩
        refine ⟨F, ?_⟩
        rw [hval', ← hV]
        exact hF

def MirrorTowerClassExt (t : ZFSet.{u}) : Prop :=
  ∃ (j : ℕ) (φ : JumpFormula) (d : ℕ) (x E : ZFSet.{u})
    (hws : JumpFormula.WellScoped d φ = true),
    t = TowerTuple.{u} j (astZF.{u} φ) (vnNat.{u} d) x E ∧
      (j = 0 → φ.noTr = true) ∧
      EnvPrefixVal E d ∧
      JumpEval j φ hws x (envOfPrefix E d)

theorem mirrorTowerClassExt_tuple_iff {j d : ℕ} {φ : JumpFormula}
    {hws : JumpFormula.WellScoped d φ = true}
    {x E : ZFSet.{u}} (hprefix : EnvPrefixVal E d) :
    MirrorTowerClassExt.{u}
        (TowerTuple.{u} j (astZF.{u} φ) (vnNat.{u} d) x E) ↔
      (j = 0 → φ.noTr = true) ∧
        JumpEval j φ hws x (envOfPrefix E d) := by
  constructor
  · intro h
    rcases h with ⟨j', ψ, d', x', E', hws', htup, hno, hp', hjump⟩
    unfold TowerTuple at htup
    simp only [ZFSet.pair_inj] at htup
    rcases htup with ⟨hj, hrest⟩
    rcases hrest with ⟨hrest1, hrest2⟩
    rcases hrest1 with ⟨ha, hd⟩
    rcases hrest2 with ⟨hx, he⟩
    have hj' : j' = j := (vnNat_injective hj).symm
    have hψ : ψ = φ := (astZF_injective ha).symm
    have hd' : d' = d := (vnNat_injective hd).symm
    subst j'; subst ψ; subst d'
    have hx' : x' = x := hx.symm
    have he' : E' = E := he.symm
    subst x'; subst E'
    refine ⟨?_, ?_⟩
    · intro h0
      exact hno h0
    · exact (jumpEval_proof_irrel (m := j) φ hws' hws x (envOfPrefix E d)).mp hjump
  · rintro ⟨hno, hjump⟩
    exact ⟨j, φ, d, x, E, hws, rfl, hno, hprefix, hjump⟩

theorem envOfPrefix_envZF {d : ℕ} (env : Fin d → ZFSet.{u}) :
    envOfPrefix (envZF env) d = env := by
  funext i
  exact envNth_envZF env i.val i.isLt



theorem astZF_eq_n_iff {φ : JumpFormula} {b : ZFSet.{u}} :
    astZF.{u} φ = ZFSet.pair (vnNat.{u} 2) b ↔
      ∃ ψ : JumpFormula, φ = .n ψ ∧ astZF.{u} ψ = b := by
  cases φ <;> simp [astZF, ZFSet.pair_inj, vnNat_injective.eq_iff]

theorem astZF_eq_c_iff {φ : JumpFormula} {b c : ZFSet.{u}} :
    astZF.{u} φ = ZFSet.pair (vnNat.{u} 3) (ZFSet.pair b c) ↔
      ∃ ψ χ : JumpFormula, φ = .c ψ χ ∧ astZF.{u} ψ = b ∧ astZF.{u} χ = c := by
  cases φ <;> simp [astZF, ZFSet.pair_inj, vnNat_injective.eq_iff]

theorem astZF_eq_q_iff {φ : JumpFormula} {b : ZFSet.{u}} :
    astZF.{u} φ = ZFSet.pair (vnNat.{u} 4) b ↔
      ∃ ψ : JumpFormula, φ = .q ψ ∧ astZF.{u} ψ = b := by
  cases φ <;> simp [astZF, ZFSet.pair_inj, vnNat_injective.eq_iff]

theorem astZF_eq_tr_iff {φ : JumpFormula} {u v : ZFSet.{u}} :
    astZF.{u} φ = ZFSet.pair (vnNat.{u} 5) (ZFSet.pair u v) ↔
      ∃ a b : Var, φ = .tr a b ∧ varZF.{u} a = u ∧ varZF.{u} b = v := by
  cases φ <;> simp [astZF, ZFSet.pair_inj, vnNat_injective.eq_iff]

end SeventhDay
