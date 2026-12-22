/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.UniverseSatSound

/-! Existence of a satisfaction class for every set universe. -/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
set_option linter.style.longLine false
set_option linter.longDeclaration false

theorem setSatClassExt_tuple_iff {U : ZFSet.{u}} {ds dc : ℕ}
    {φ : MKFormula} (hws : MKFormula.WellScoped ds dc φ = true)
    (hno : φ.noTr = true) (x senv cenv : ZFSet.{u})
    (hpreS : EnvPrefixVal senv ds) (hpreC : EnvPrefixVal cenv dc) :
    SetSatClassExt U (TowerTupleSet.{u} (vnNat.{u} ds) (mkAstZF.{u} φ)
        (vnNat.{u} dc) x (ZFSet.pair senv cenv)) ↔
      SecondOrderSetEval (U := U) φ hws hno x
        (envOfPrefix senv ds) (envOfPrefix cenv dc) := by
  unfold SetSatClassExt
  constructor
  · rintro ⟨J,a,dv,x',env',senv',cenv',ds',dc',ψ,hws',hno',hg,ha,heval⟩
    rcases hg with ⟨hq,hJ,hDv,hEnv,hpreS',hpreC'⟩
    have ht : TowerTupleSet.{u} (vnNat.{u} ds) (mkAstZF.{u} φ)
        (vnNat.{u} dc) x (ZFSet.pair senv cenv) =
        TowerTupleSet.{u} J a dv x' env' := hq
    unfold TowerTupleSet at ht
    simp only [ZFSet.pair_inj] at ht
    rcases ht with ⟨hJeq, htail⟩
    rcases htail with ⟨hhead, hrest⟩
    rcases hhead with ⟨haEq, hdvEq⟩
    rcases hrest with ⟨hxEq, henvEq⟩
    rw [hJ] at hJeq
    rw [hDv] at hdvEq
    rw [hEnv] at henvEq
    have hds : ds' = ds := (vnNat_injective hJeq).symm
    have hdc : dc' = dc := (vnNat_injective hdvEq).symm
    rcases ZFSet.pair_inj.mp henvEq with ⟨hsenvEq, hcenvEq⟩
    have hφ : ψ = φ := mkAstZF_injective (ha.symm.trans haEq.symm)
    subst ψ
    have ha' : a = mkAstZF φ := ha
    subst a
    subst ds'
    subst dc'
    subst x'
    subst senv'
    subst cenv'
    exact heval
  · intro heval
    refine ⟨vnNat ds, mkAstZF φ, vnNat dc, x, ZFSet.pair senv cenv,
      senv, cenv, ds, dc, φ, hws, hno,
      ⟨rfl, rfl, rfl, rfl, hpreS, hpreC⟩, rfl, heval⟩

theorem setSatClassExt_iff_guard {U : ZFSet.{u}}
    {q J a dv x env senv cenv : ZFSet.{u}} {ds dc : ℕ}
    (hg : SetSatGuard q J a dv x env senv cenv ds dc) :
    SetSatClassExt U q ↔
      ∃ (φ : MKFormula) (hws : MKFormula.WellScoped ds dc φ = true)
        (_hno : φ.noTr = true),
        a = mkAstZF.{u} φ ∧
          SecondOrderSetEval (U := U) φ hws _hno x
            (envOfPrefix senv ds) (envOfPrefix cenv dc) := by
  unfold SetSatClassExt
  constructor
  · rintro ⟨J',a',dv',x',env',senv',cenv',ds',dc',φ,hws,hno,hg',ha,heval⟩
    rcases hg with ⟨hq,hJ,hDv,hEnv,_,_⟩
    rcases hg' with ⟨hq',hJ',hDv',hEnv',hpreS',hpreC'⟩
    have ht : TowerTupleSet.{u} J a dv x env =
        TowerTupleSet.{u} J' a' dv' x' env' := by
      rw [← hq, ← hq']
    unfold TowerTupleSet at ht
    simp only [ZFSet.pair_inj] at ht
    rcases ht with ⟨hJJ, htail⟩
    rcases htail with ⟨hhead, hrest⟩
    rcases hhead with ⟨haa, hdd⟩
    rcases hrest with ⟨hxx, hee⟩
    rw [hJ, hJ'] at hJJ
    rw [hDv, hDv'] at hdd
    rw [hEnv, hEnv'] at hee
    have hss : ds' = ds := (vnNat_injective hJJ).symm
    have hcc : dc' = dc := (vnNat_injective hdd).symm
    rcases ZFSet.pair_inj.mp hee with ⟨hse, hce⟩
    subst ds'
    subst dc'
    subst a'
    subst x'
    subst env'
    subst senv'
    subst cenv'
    exact ⟨φ, hws, hno, haa, heval⟩
  · rintro ⟨φ,hws,hno,ha,heval⟩
    have hgcanon : SetSatGuard q (vnNat ds) (mkAstZF φ) (vnNat dc) x
        (ZFSet.pair senv cenv) senv cenv ds dc := by
      simpa only [hg.2.1, hg.2.2.1, hg.2.2.2.1, ha] using hg
    refine ⟨vnNat ds, mkAstZF φ, vnNat dc, x, ZFSet.pair senv cenv,
      senv, cenv, ds, dc, φ, hws, hno,
      hgcanon, rfl, heval⟩

theorem mkAstZF_eq_n_iff {φ : MKFormula} {b : ZFSet.{u}} :
    mkAstZF.{u} φ = ZFSet.pair (vnNat.{u} 3) b ↔
      ∃ ψ : MKFormula, φ = .n ψ ∧ mkAstZF.{u} ψ = b := by
  cases φ <;> simp [mkAstZF, ZFSet.pair_inj, vnNat_injective.eq_iff]

theorem mkAstZF_eq_c_iff {φ : MKFormula} {b c : ZFSet.{u}} :
    mkAstZF.{u} φ = ZFSet.pair (vnNat.{u} 4) (ZFSet.pair b c) ↔
      ∃ ψ χ : MKFormula,
        φ = .c ψ χ ∧ mkAstZF.{u} ψ = b ∧ mkAstZF.{u} χ = c := by
  cases φ <;> simp [mkAstZF, ZFSet.pair_inj, vnNat_injective.eq_iff]

theorem mkAstZF_eq_q_iff {φ : MKFormula} {b : ZFSet.{u}} :
    mkAstZF.{u} φ = ZFSet.pair (vnNat.{u} 5) b ↔
      ∃ ψ : MKFormula, φ = .q ψ ∧ mkAstZF.{u} ψ = b := by
  cases φ <;> simp [mkAstZF, ZFSet.pair_inj, vnNat_injective.eq_iff]

theorem mkAstZF_eq_qc_iff {φ : MKFormula} {b : ZFSet.{u}} :
    mkAstZF.{u} φ = ZFSet.pair (vnNat.{u} 6) b ↔
      ∃ ψ : MKFormula, φ = .qc ψ ∧ mkAstZF.{u} ψ = b := by
  cases φ <;> simp [mkAstZF, ZFSet.pair_inj, vnNat_injective.eq_iff]

theorem mem_envOfPrefix_iff_graphLookup {E : ZFSet.{u}} {dc : ℕ}
    (hpre : EnvPrefixVal E dc) {k : ℕ} (hk : k < dc) {val : ZFSet.{u}} :
    val ∈ envOfPrefix E dc ⟨k, hk⟩ ↔
      ∃ (F classVal : ZFSet.{u}), GraphLookupValue.{u} F E classVal k ∧
        val ∈ classVal := by
  constructor
  · intro hmem
    rcases hpre k hk with ⟨V, F, hF⟩
    have hV := graphLookupValue_eq_envNth hpre hk hF
    exact ⟨F, V, hF, by simpa only [envOfPrefix, hV] using hmem⟩
  · rintro ⟨F, classVal, hF, hmem⟩
    have hV := graphLookupValue_eq_envNth hpre hk hF
    simpa only [envOfPrefix, hV] using hmem

/-!
The raw-guard class below supersedes this aborted attempt.  Raw guards admit
malformed syntax trees, so existence must be built by well-founded recursion
on the rank of the syntax code rather than by the canonical-only class.

theorem setSatClassExt_axioms (U : ZFSet.{u}) :
    SetSatAxioms U (SetSatClassExt U) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q J a dv x env senv cenv u v val1 val2 ds dc hg hshape hu hv ht1 ht2
    rcases hu with ⟨vu, rfl, huv⟩
    rcases hv with ⟨vv, rfl, hvv⟩
    have hws : MKFormula.WellScoped ds dc (.e vu vv) = true := by
      simp only [MKFormula.WellScoped, Bool.and_eq_true]
      exact ⟨huv, hvv⟩
    have hq : q = TowerTupleSet.{u} (vnNat.{u} ds) (mkAstZF.{u} (.e vu vv))
        (vnNat.{u} dc) x (ZFSet.pair senv cenv) := by
      rw [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hshape]
      rfl
    have hExt := setSatClassExt_tuple_iff (U := U) hws rfl x senv cenv
      hg.2.2.2.2.1 hg.2.2.2.2.2
    have ht1' := (termCodeVal_varZF_envOfPrefix_iff hg.2.2.2.2.1 huv x val1).mp ht1
    have ht2' := (termCodeVal_varZF_envOfPrefix_iff hg.2.2.2.2.1 hvv x val2).mp ht2
    rw [hq, ht1', ht2']
    exact hExt.trans (by simp only [SecondOrderSetEval])
  · intro q J a dv x env senv cenv u v val1 val2 ds dc hg hshape hu hv ht1 ht2
    rcases hu with ⟨vu, rfl, huv⟩
    rcases hv with ⟨vv, rfl, hvv⟩
    have hws : MKFormula.WellScoped ds dc (.m vu vv) = true := by
      simp only [MKFormula.WellScoped, Bool.and_eq_true]
      exact ⟨huv, hvv⟩
    have hq : q = TowerTupleSet.{u} (vnNat.{u} ds) (mkAstZF.{u} (.m vu vv))
        (vnNat.{u} dc) x (ZFSet.pair senv cenv) := by
      rw [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hshape]
      rfl
    have hExt := setSatClassExt_tuple_iff (U := U) hws rfl x senv cenv
      hg.2.2.2.2.1 hg.2.2.2.2.2
    have ht1' := (termCodeVal_varZF_envOfPrefix_iff hg.2.2.2.2.1 huv x val1).mp ht1
    have ht2' := (termCodeVal_varZF_envOfPrefix_iff hg.2.2.2.2.1 hvv x val2).mp ht2
    rw [hq, ht1', ht2']
    exact hExt.trans (by simp only [SecondOrderSetEval])
  · intro q J a dv x env senv cenv u idx valU ds dc idxN hg hshape hu hidx hidxC htU
    rcases hu with ⟨vu, rfl, huv⟩
    subst idx
    let cidx : Index := Index.ofNat idxN
    have hws : MKFormula.WellScoped ds dc (.mc vu cidx) = true := by
      simp only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨huv, by simpa only [cidx, Index.toNat_ofNat] using hidxC⟩
    have hq : q = TowerTupleSet.{u} (vnNat.{u} ds) (mkAstZF.{u} (.mc vu cidx))
        (vnNat.{u} dc) x (ZFSet.pair senv cenv) := by
      rw [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hshape]
      simp only [cidx, mkAstZF, Index.toNat_ofNat]
    have hExt := setSatClassExt_tuple_iff (U := U) hws rfl x senv cenv
      hg.2.2.2.2.1 hg.2.2.2.2.2
    have htU' := (termCodeVal_varZF_envOfPrefix_iff hg.2.2.2.2.1 huv x valU).mp htU
    rw [hq, htU']
    have hExt' := hExt
    simp only [SecondOrderSetEval, cidx, Index.toNat_ofNat] at hExt'
    exact hExt'.trans (mem_envOfPrefix_iff_graphLookup hg.2.2.2.2.2 hidxC)
-/

/-- The second component of a Kuratowski pair has strictly smaller rank. -/
theorem rank_lt_pair_snd (x y : ZFSet.{u}) :
    ZFSet.rank y < ZFSet.rank (ZFSet.pair x y) := by
  have hy : y ∈ ({x, y} : ZFSet.{u}) := by simp
  have hp : ({x, y} : ZFSet.{u}) ∈ ZFSet.pair x y := by
    simp [ZFSet.pair]
  exact (ZFSet.rank_lt_of_mem hy).trans (ZFSet.rank_lt_of_mem hp)

theorem rank_lt_pair_fst_of_snd (t b c : ZFSet.{u}) :
    ZFSet.rank b < ZFSet.rank (ZFSet.pair t (ZFSet.pair b c)) := by
  have hb : b ∈ ({b, c} : ZFSet.{u}) := by simp
  have hp : ({b, c} : ZFSet.{u}) ∈ ZFSet.pair b c := by
    simp [ZFSet.pair]
  exact ((ZFSet.rank_lt_of_mem hb).trans (ZFSet.rank_lt_of_mem hp)).trans
    (rank_lt_pair_snd t (ZFSet.pair b c))

theorem rank_lt_pair_snd_of_snd (t b c : ZFSet.{u}) :
    ZFSet.rank c < ZFSet.rank (ZFSet.pair t (ZFSet.pair b c)) := by
  have hc : c ∈ ({b, c} : ZFSet.{u}) := by simp
  have hp : ({b, c} : ZFSet.{u}) ∈ ZFSet.pair b c := by
    simp [ZFSet.pair]
  exact ((ZFSet.rank_lt_of_mem hc).trans (ZFSet.rank_lt_of_mem hp)).trans
    (rank_lt_pair_snd t (ZFSet.pair b c))

noncomputable def SetSatTuple (a : ZFSet.{u}) (ds dc : ℕ) (a0 senv cenv : ZFSet.{u}) : ZFSet.{u} :=
  TowerTupleSet.{u} (vnNat.{u} ds) a (vnNat.{u} dc) a0
    (ZFSet.pair senv cenv)

noncomputable def rawSetSatBody (U : ZFSet.{u}) (a : ZFSet.{u})
    (raw : (b : ZFSet.{u}) → ZFSet.rank.{u} b < ZFSet.rank.{u} a →
      ℕ → ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop)
    (ds dc : ℕ) (a0 senv cenv : ZFSet.{u}) : Prop :=
  (∃ (u v valU valV : ZFSet.{u}), a = ZFSet.pair (vnNat 0) (ZFSet.pair u v) ∧
      TermCodeVal u a0 senv valU ∧ TermCodeVal v a0 senv valV ∧ valU = valV) ∨
  (∃ (u v valU valV : ZFSet.{u}), a = ZFSet.pair (vnNat 1) (ZFSet.pair u v) ∧
      TermCodeVal u a0 senv valU ∧ TermCodeVal v a0 senv valV ∧ valU ∈ valV) ∨
  (∃ (u idx valU : ZFSet.{u}) (idxN : ℕ) (classVal F : ZFSet.{u}),
      a = ZFSet.pair (vnNat 2) (ZFSet.pair u idx) ∧ idx = vnNat idxN ∧ idxN < dc ∧
        TermCodeVal u a0 senv valU ∧
        GraphLookupValue F cenv classVal idxN ∧ valU ∈ classVal) ∨
  (∃ (b : ZFSet.{u}) (h : ZFSet.rank.{u} b < ZFSet.rank.{u} a),
      a = ZFSet.pair (vnNat 3) b ∧ ¬ raw b h ds dc a0 senv cenv) ∨
  (∃ (b c : ZFSet.{u}) (hb : ZFSet.rank.{u} b < ZFSet.rank.{u} a)
      (hc : ZFSet.rank.{u} c < ZFSet.rank.{u} a),
      a = ZFSet.pair (vnNat 4) (ZFSet.pair b c) ∧
        raw b hb ds dc a0 senv cenv ∧ raw c hc ds dc a0 senv cenv) ∨
  (∃ (b : ZFSet.{u}) (h : ZFSet.rank.{u} b < ZFSet.rank.{u} a),
      a = ZFSet.pair (vnNat 5) b ∧
        ∃ y : ZFSet.{u}, y ∈ U ∧ raw b h (ds + 1) dc a0 (ZFSet.pair y senv) cenv) ∨
  (∃ (b : ZFSet.{u}) (h : ZFSet.rank.{u} b < ZFSet.rank.{u} a),
      a = ZFSet.pair (vnNat 6) b ∧
        ∃ X : ZFSet.{u}, (∀ w : ZFSet.{u}, w ∈ X → w ∈ U) ∧
          raw b h ds (dc + 1) a0 senv (ZFSet.pair X cenv))

noncomputable def rawSetSat (U : ZFSet.{u}) :
    ZFSet.{u} → ℕ → ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop :=
  WellFounded.fix (InvImage.wf ZFSet.rank Ordinal.lt_wf)
    (fun a raw ds dc a0 senv cenv => rawSetSatBody U a raw ds dc a0 senv cenv)

theorem rawSetSat_eq (U : ZFSet.{u}) (a : ZFSet.{u}) (ds dc : ℕ)
    (a0 senv cenv : ZFSet.{u}) :
    rawSetSat U a ds dc a0 senv cenv ↔
      rawSetSatBody U a (fun b _ => rawSetSat U b) ds dc a0 senv cenv := by
  unfold rawSetSat
  rw [WellFounded.fix_eq]
  rfl

noncomputable def rawSetSatClass (U : ZFSet.{u}) (q : ZFSet.{u}) : Prop :=
  ∃ (a : ZFSet.{u}) (ds dc : ℕ) (a0 senv cenv : ZFSet.{u}),
    q = SetSatTuple a ds dc a0 senv cenv ∧ rawSetSat U a ds dc a0 senv cenv

theorem rawSetSatClass_tuple_iff (U : ZFSet.{u}) (a : ZFSet.{u}) (ds dc : ℕ)
    (a0 senv cenv : ZFSet.{u}) :
    rawSetSatClass U (SetSatTuple a ds dc a0 senv cenv) ↔
      rawSetSat U a ds dc a0 senv cenv := by
  unfold rawSetSatClass
  constructor
  · rintro ⟨a', ds', dc', a0', senv', cenv', hq, hraw⟩
    unfold SetSatTuple TowerTupleSet at hq
    simp only [ZFSet.pair_inj] at hq
    rcases hq with ⟨hds, htail⟩
    rcases htail with ⟨hhead, hrest⟩
    rcases hhead with ⟨ha, hdc⟩
    rcases hrest with ⟨ha0, henv⟩
    have hds' : ds' = ds := (vnNat_injective hds).symm
    have hdc' : dc' = dc := (vnNat_injective hdc).symm
    have ha' : a' = a := ha.symm
    have ha0' : a0' = a0 := ha0.symm
    rcases henv with ⟨hsenv, hcenv⟩
    subst ds'
    subst dc'
    subst a'
    subst a0'
    subst senv'
    subst cenv'
    exact hraw
  · intro hraw
    exact ⟨a, ds, dc, a0, senv, cenv, rfl, hraw⟩

theorem rawSetSatClass_tower_iff (U : ZFSet.{u}) (a : ZFSet.{u}) (ds dc : ℕ)
    (a0 senv cenv : ZFSet.{u}) :
    rawSetSatClass U (TowerTupleSet.{u} (vnNat ds) a (vnNat dc) a0 (ZFSet.pair senv cenv)) ↔
      rawSetSat U a ds dc a0 senv cenv :=
  rawSetSatClass_tuple_iff U a ds dc a0 senv cenv

theorem rawSetSat_tag0 (U : ZFSet.{u}) {u v : ZFSet.{u}} {ds dc : ℕ}
    {a0 senv cenv : ZFSet.{u}} :
    rawSetSat U (ZFSet.pair (vnNat 0) (ZFSet.pair u v)) ds dc a0 senv cenv ↔
      ∃ valU valV : ZFSet.{u}, TermCodeVal u a0 senv valU ∧
        TermCodeVal v a0 senv valV ∧ valU = valV := by
  rw [rawSetSat_eq]
  simp [rawSetSatBody, ZFSet.pair_inj, vnNat_injective.eq_iff]

theorem rawSetSat_tag1 (U : ZFSet.{u}) {u v : ZFSet.{u}} {ds dc : ℕ}
    {a0 senv cenv : ZFSet.{u}} :
    rawSetSat U (ZFSet.pair (vnNat 1) (ZFSet.pair u v)) ds dc a0 senv cenv ↔
      ∃ valU valV : ZFSet.{u}, TermCodeVal u a0 senv valU ∧
        TermCodeVal v a0 senv valV ∧ valU ∈ valV := by
  rw [rawSetSat_eq]
  simp [rawSetSatBody, ZFSet.pair_inj, vnNat_injective.eq_iff]

theorem rawSetSat_tag2 (U : ZFSet.{u}) {u idx : ZFSet.{u}} {ds dc : ℕ}
    {a0 senv cenv : ZFSet.{u}} :
    rawSetSat U (ZFSet.pair (vnNat 2) (ZFSet.pair u idx)) ds dc a0 senv cenv ↔
      ∃ (valU : ZFSet.{u}) (idxN : ℕ) (classVal F : ZFSet.{u}),
        idx = vnNat idxN ∧ idxN < dc ∧ TermCodeVal u a0 senv valU ∧
          GraphLookupValue F cenv classVal idxN ∧ valU ∈ classVal := by
  rw [rawSetSat_eq]
  simp [rawSetSatBody, ZFSet.pair_inj, vnNat_injective.eq_iff]

theorem rawSetSat_tag3 (U : ZFSet.{u}) {b : ZFSet.{u}} {ds dc : ℕ}
    {a0 senv cenv : ZFSet.{u}} :
    rawSetSat U (ZFSet.pair (vnNat 3) b) ds dc a0 senv cenv ↔
      ¬ rawSetSat U b ds dc a0 senv cenv := by
  rw [rawSetSat_eq]
  simp [rawSetSatBody, ZFSet.pair_inj, vnNat_injective.eq_iff]
  intro _
  exact rank_lt_pair_snd (vnNat 3) b

theorem rawSetSat_tag4 (U : ZFSet.{u}) {b c : ZFSet.{u}} {ds dc : ℕ}
    {a0 senv cenv : ZFSet.{u}} {hb : ZFSet.rank.{u} b < ZFSet.rank.{u} (ZFSet.pair (vnNat 4) (ZFSet.pair b c))}
    {hc : ZFSet.rank.{u} c < ZFSet.rank.{u} (ZFSet.pair (vnNat 4) (ZFSet.pair b c))} :
    rawSetSat U (ZFSet.pair (vnNat 4) (ZFSet.pair b c)) ds dc a0 senv cenv ↔
      rawSetSat U b ds dc a0 senv cenv ∧ rawSetSat U c ds dc a0 senv cenv := by
  rw [rawSetSat_eq]
  simp [rawSetSatBody, ZFSet.pair_inj, vnNat_injective.eq_iff]
  simp [hb, hc]

theorem rawSetSat_tag5 (U : ZFSet.{u}) {b : ZFSet.{u}} {ds dc : ℕ}
    {a0 senv cenv : ZFSet.{u}} :
    rawSetSat U (ZFSet.pair (vnNat 5) b) ds dc a0 senv cenv ↔
      ∃ y : ZFSet.{u}, y ∈ U ∧
        rawSetSat U b (ds + 1) dc a0 (ZFSet.pair y senv) cenv := by
  rw [rawSetSat_eq]
  simp [rawSetSatBody, ZFSet.pair_inj, vnNat_injective.eq_iff]
  intro _ _ _
  exact rank_lt_pair_snd (vnNat 5) b

theorem rawSetSat_tag6 (U : ZFSet.{u}) {b : ZFSet.{u}} {ds dc : ℕ}
    {a0 senv cenv : ZFSet.{u}} :
    rawSetSat U (ZFSet.pair (vnNat 6) b) ds dc a0 senv cenv ↔
      ∃ X : ZFSet.{u}, (∀ w : ZFSet.{u}, w ∈ X → w ∈ U) ∧
        rawSetSat U b ds (dc + 1) a0 senv (ZFSet.pair X cenv) := by
  rw [rawSetSat_eq]
  simp [rawSetSatBody, ZFSet.pair_inj, vnNat_injective.eq_iff]
  intro _ _ _
  exact rank_lt_pair_snd (vnNat 6) b

theorem rawSetSatClass_axioms (U : ZFSet.{u}) :
    SetSatAxioms U (rawSetSatClass U) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q J a dv x env senv cenv u v val1 val2 ds dc hg hshape hu hv ht1 ht2
    rcases hg with ⟨rfl, rfl, rfl, rfl, hpreS, hpreC⟩
    rcases hu with ⟨vu, rfl, hvu⟩
    rcases hv with ⟨vv, rfl, hvv⟩
    change rawSetSatClass U (SetSatTuple a ds dc x senv cenv) ↔ val1 = val2
    rw [rawSetSatClass_tuple_iff, hshape, rawSetSat_tag0]
    constructor
    · rintro ⟨valU, valV, htU, htV, hUV⟩
      have h1 : val1 = EvalVar vu hvu x (envOfPrefix senv ds) :=
        (termCodeVal_varZF_envOfPrefix_iff hpreS hvu x val1).mp ht1
      have hU : valU = EvalVar vu hvu x (envOfPrefix senv ds) :=
        (termCodeVal_varZF_envOfPrefix_iff hpreS hvu x valU).mp htU
      have h2 : val2 = EvalVar vv hvv x (envOfPrefix senv ds) :=
        (termCodeVal_varZF_envOfPrefix_iff hpreS hvv x val2).mp ht2
      have hV : valV = EvalVar vv hvv x (envOfPrefix senv ds) :=
        (termCodeVal_varZF_envOfPrefix_iff hpreS hvv x valV).mp htV
      calc
        val1 = EvalVar vu hvu x (envOfPrefix senv ds) := h1
        _ = valU := hU.symm
        _ = valV := hUV
        _ = val2 := hV.trans h2.symm
    · intro hEq
      exact ⟨val1, val2, ht1, ht2, hEq⟩
  · intro q J a dv x env senv cenv u v val1 val2 ds dc hg hshape hu hv ht1 ht2
    rcases hg with ⟨rfl, rfl, rfl, rfl, hpreS, hpreC⟩
    rcases hu with ⟨vu, rfl, hvu⟩
    rcases hv with ⟨vv, rfl, hvv⟩
    change rawSetSatClass U (SetSatTuple a ds dc x senv cenv) ↔ val1 ∈ val2
    rw [rawSetSatClass_tuple_iff, hshape, rawSetSat_tag1]
    constructor
    · rintro ⟨valU, valV, htU, htV, hmem⟩
      have h1 : val1 = EvalVar vu hvu x (envOfPrefix senv ds) :=
        (termCodeVal_varZF_envOfPrefix_iff hpreS hvu x val1).mp ht1
      have hU : valU = EvalVar vu hvu x (envOfPrefix senv ds) :=
        (termCodeVal_varZF_envOfPrefix_iff hpreS hvu x valU).mp htU
      have h2 : val2 = EvalVar vv hvv x (envOfPrefix senv ds) :=
        (termCodeVal_varZF_envOfPrefix_iff hpreS hvv x val2).mp ht2
      have hV : valV = EvalVar vv hvv x (envOfPrefix senv ds) :=
        (termCodeVal_varZF_envOfPrefix_iff hpreS hvv x valV).mp htV
      rw [h1, h2]
      simpa only [hU, hV] using hmem
    · intro hmem
      exact ⟨val1, val2, ht1, ht2, hmem⟩
  · intro q J a dv x env senv cenv u idx valU ds dc idxN hg hshape hu hidx hidxC htU
    rcases hg with ⟨rfl, rfl, rfl, rfl, hpreS, hpreC⟩
    rcases hu with ⟨vu, rfl, hvu⟩
    subst idx
    change rawSetSatClass U (SetSatTuple a ds dc x senv cenv) ↔
      ∃ (F classVal : ZFSet.{u}), GraphLookupValue F cenv classVal idxN ∧ valU ∈ classVal
    rw [rawSetSatClass_tuple_iff, hshape, rawSetSat_tag2]
    constructor
    · intro hR
      rcases hR with ⟨valU', idxM, classVal, F, hidxEq, hidxM, htU', hgraph, hmem⟩
      have hIdx : idxM = idxN := (vnNat_injective hidxEq).symm
      subst idxM
      have h1 : valU = EvalVar vu hvu x (envOfPrefix senv ds) :=
        (termCodeVal_varZF_envOfPrefix_iff hpreS hvu x valU).mp htU
      have h2 : valU' = EvalVar vu hvu x (envOfPrefix senv ds) :=
        (termCodeVal_varZF_envOfPrefix_iff hpreS hvu x valU').mp htU'
      have hvalEq : valU' = valU := h2.trans h1.symm
      have hmem' : valU ∈ classVal := by simpa only [hvalEq] using hmem
      exact ⟨F, classVal, hgraph, hmem'⟩
    · rintro ⟨F, classVal, hgraph, hmem⟩
      exact ⟨valU, idxN, classVal, F, rfl, hidxC, htU, hgraph, hmem⟩
  · intro q J a dv x env senv cenv b qb ds dc hg hshape hqb
    rcases hg with ⟨rfl, rfl, rfl, rfl, hpreS, hpreC⟩
    rw [hqb]
    change rawSetSatClass U (SetSatTuple a ds dc x senv cenv) ↔
      ¬ rawSetSatClass U (SetSatTuple b ds dc x senv cenv)
    rw [rawSetSatClass_tuple_iff, rawSetSatClass_tuple_iff, hshape, rawSetSat_tag3]
  · intro q J a dv x env senv cenv b c qb qc ds dc hg hshape hqb hqc
    rcases hg with ⟨rfl, rfl, rfl, rfl, hpreS, hpreC⟩
    rw [hqb, hqc]
    change rawSetSatClass U (SetSatTuple a ds dc x senv cenv) ↔
      rawSetSatClass U (SetSatTuple b ds dc x senv cenv) ∧
        rawSetSatClass U (SetSatTuple c ds dc x senv cenv)
    rw [rawSetSatClass_tuple_iff, rawSetSatClass_tuple_iff,
      rawSetSatClass_tuple_iff, hshape,
      rawSetSat_tag4
        (hb := rank_lt_pair_fst_of_snd (vnNat 4) b c)
        (hc := rank_lt_pair_snd_of_snd (vnNat 4) b c)]
  · intro q J a dv x env senv cenv b ds dc hg hshape
    rcases hg with ⟨rfl, rfl, rfl, rfl, hpreS, hpreC⟩
    rw [rawSetSatClass_tower_iff, hshape, rawSetSat_tag5]
    constructor
    · rintro ⟨y, hy, hraw⟩
      refine ⟨y, SetSatTuple b (ds + 1) dc x (ZFSet.pair y senv) cenv,
        vnNat (ds + 1), ZFSet.pair (ZFSet.pair y senv) cenv,
        ZFSet.pair y senv, hy, vnNat_succ ds, rfl, rfl, rfl, ?_⟩
      exact (rawSetSatClass_tuple_iff U b (ds + 1) dc x
        (ZFSet.pair y senv) cenv).mpr hraw
    · rintro ⟨y, qc, Jc, envP, envPY, hy, hJc, hEnvP, hEnvPY, hqc, hSqc⟩
      have hJcEq : Jc = vnNat (ds + 1) := by
        rw [hJc, ← vnNat_succ ds]
      have hEPeq : envP = ZFSet.pair (ZFSet.pair y senv) cenv := by
        rw [hEnvP, hEnvPY]
      have hqc' : qc = SetSatTuple b (ds + 1) dc x (ZFSet.pair y senv) cenv := by
        rw [hqc, hJcEq, hEPeq]
        rfl
      refine ⟨y, hy, ?_⟩
      rw [← rawSetSatClass_tuple_iff, ← hqc']
      exact hSqc
  · intro q J a dv x env senv cenv b ds dc hg hshape
    rcases hg with ⟨rfl, rfl, rfl, rfl, hpreS, hpreC⟩
    rw [rawSetSatClass_tower_iff, hshape, rawSetSat_tag6]
    constructor
    · rintro ⟨X, hsub, hraw⟩
      refine ⟨X, SetSatTuple b ds (dc + 1) x senv (ZFSet.pair X cenv),
        vnNat (dc + 1), ZFSet.pair senv (ZFSet.pair X cenv),
        ZFSet.pair X cenv, hsub, vnNat_succ dc, rfl, rfl, rfl, ?_⟩
      exact (rawSetSatClass_tuple_iff U b ds (dc + 1) x senv
        (ZFSet.pair X cenv)).mpr hraw
    · rintro ⟨X, qc, dvc, envP, envCX, hsub, hdvc, hEnvP, hEnvCX, hqc, hSqc⟩
      have hdvcEq : dvc = vnNat (dc + 1) := by
        rw [hdvc, ← vnNat_succ dc]
      have hEPeq : envP = ZFSet.pair senv (ZFSet.pair X cenv) := by
        rw [hEnvP, hEnvCX]
      have hqc' : qc = SetSatTuple b ds (dc + 1) x senv (ZFSet.pair X cenv) := by
        rw [hqc, hdvcEq, hEPeq]
        rfl
      refine ⟨X, hsub, ?_⟩
      rw [← rawSetSatClass_tuple_iff, ← hqc']
      exact hSqc

end SeventhDay
