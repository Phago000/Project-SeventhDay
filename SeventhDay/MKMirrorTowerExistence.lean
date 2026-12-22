/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.MKMirrorTowerExt

/-! Existence of the truth-tower class `MirrorTowerClassExt`. -/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
set_option linter.longDeclaration false

set_option maxHeartbeats 1600000 in -- extending all six truth-tower clauses needs headroom
theorem towerAxioms_mirrorTowerClassExt :
    TowerAxioms.{u} (MirrorTowerClassExt.{u}) := by
  constructor
  · intro q J a dv x env u v val1 val2 hq hguard hshape ht1 ht2
    rcases hguard with ⟨hJmem, hbody, hpre⟩
    rcases hpre with ⟨e, hdvEq, hprefix⟩
    rcases hJmem with ⟨j, hJ⟩
    have ht1' := ht1
    have ht2' := ht2
    rcases ht1 with ⟨νu, hu, _⟩
    rcases ht2 with ⟨νv, hv, _⟩
    rw [hu] at ht1'
    rw [hv] at ht2'
    have hshape' : a = astZF (.e νu νv) := by
      rw [hshape, hu, hv]
      rfl
    rcases hbody with ⟨hJ0, hW0⟩ | ⟨hJne, hW1⟩
    · rcases memW0_iff.mp hW0 with ⟨φ, k, ha, hdvW, hws, hnoφ⟩
      have hφ : φ = .e νu νv := by
        apply astZF_injective
        rw [← ha, hshape']
      subst φ
      have hke : k = e := vnNat_injective (hdvW.symm.trans hdvEq)
      subst k
      have hvn0 : vnNat.{u} j = ∅ := hJ.symm.trans hJ0
      have hj0 : j = 0 := by
        cases j with
        | zero => rfl
        | succ j => exact absurd hvn0 (vnNat_succ_ne_empty j)
      subst j
      have hws' := hws
      simp only [JumpFormula.WellScoped, Bool.and_eq_true] at hws'
      have huVal : val1 = EvalVar νu hws'.1 x (envOfPrefix env e) :=
        (termCodeVal_varZF_envOfPrefix_iff hprefix hws'.1 x val1).mp ht1'
      have hvVal : val2 = EvalVar νv hws'.2 x (envOfPrefix env e) :=
        (termCodeVal_varZF_envOfPrefix_iff hprefix hws'.2 x val2).mp ht2'
      have heq : q = TowerTuple.{u} 0 (astZF.{u} (.e νu νv)) (vnNat.{u} e) x env := by
        rw [hq, hJ, ha, hdvW]
        exact (TowerTuple_eq_set.{u} 0 _ _ _ _).symm
      have hExt := mirrorTowerClassExt_tuple_iff
        (j := 0) (d := e) (φ := .e νu νv) (hws := hws) (x := x) (E := env) hprefix
      rw [← heq] at hExt
      rw [hExt]
      have hjump : JumpEval 0 (.e νu νv) hws x (envOfPrefix env e) ↔
          EvalVar νu hws'.1 x (envOfPrefix env e) =
            EvalVar νv hws'.2 x (envOfPrefix env e) := by
        simp only [JumpEval, JumpEvalWith]
      constructor
      · rintro ⟨_, hj⟩
        exact huVal.trans ((hjump.mp hj).trans hvVal.symm)
      · intro hval
        refine ⟨by intro _; exact hnoφ, hjump.mpr ?_⟩
        exact huVal.symm.trans (hval.trans hvVal)
    · rcases memW1_iff.mp hW1 with ⟨φ, k, ha, hdvW, hws⟩
      have hφ : φ = .e νu νv := by
        apply astZF_injective
        rw [← ha, hshape']
      subst φ
      have hke : k = e := vnNat_injective (hdvW.symm.trans hdvEq)
      subst k
      have hjne : j ≠ 0 := by
        intro h0
        apply hJne
        rw [hJ, h0]
        exact vnNat_zero
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjne
      have hws' := hws
      simp only [JumpFormula.WellScoped, Bool.and_eq_true] at hws'
      have huVal : val1 = EvalVar νu hws'.1 x (envOfPrefix env e) :=
        (termCodeVal_varZF_envOfPrefix_iff hprefix hws'.1 x val1).mp ht1'
      have hvVal : val2 = EvalVar νv hws'.2 x (envOfPrefix env e) :=
        (termCodeVal_varZF_envOfPrefix_iff hprefix hws'.2 x val2).mp ht2'
      have heq : q = TowerTuple.{u} (j' + 1) (astZF.{u} (.e νu νv))
          (vnNat.{u} e) x env := by
        rw [hq, hJ, ha, hdvW]
        exact (TowerTuple_eq_set.{u} (j' + 1) _ _ _ _).symm
      have hExt := mirrorTowerClassExt_tuple_iff
        (j := j' + 1) (d := e) (φ := .e νu νv) (hws := hws) (x := x) (E := env) hprefix
      rw [← heq] at hExt
      rw [hExt]
      have hjump : JumpEval (j' + 1) (.e νu νv) hws x (envOfPrefix env e) ↔
          EvalVar νu hws'.1 x (envOfPrefix env e) =
            EvalVar νv hws'.2 x (envOfPrefix env e) := by
        simp only [JumpEval, JumpEvalWith]
      constructor
      · rintro ⟨_, hj⟩
        exact huVal.trans ((hjump.mp hj).trans hvVal.symm)
      · intro hval
        refine ⟨by intro h0; omega, hjump.mpr ?_⟩
        exact huVal.symm.trans (hval.trans hvVal)
  · constructor
    · intro q J a dv x env u v val1 val2 hq hguard hshape ht1 ht2
      rcases hguard with ⟨hJmem, hbody, hpre⟩
      rcases hpre with ⟨e, hdvEq, hprefix⟩
      rcases hJmem with ⟨j, hJ⟩
      have ht1' := ht1
      have ht2' := ht2
      rcases ht1 with ⟨νu, hu, _⟩
      rcases ht2 with ⟨νv, hv, _⟩
      rw [hu] at ht1'
      rw [hv] at ht2'
      have hshape' : a = astZF (.m νu νv) := by
        rw [hshape, hu, hv]
        rfl
      rcases hbody with ⟨hJ0, hW0⟩ | ⟨hJne, hW1⟩
      · rcases memW0_iff.mp hW0 with ⟨φ, k, ha, hdvW, hws, hnoφ⟩
        have hφ : φ = .m νu νv := by
          apply astZF_injective
          rw [← ha, hshape']
        subst φ
        have hke : k = e := vnNat_injective (hdvW.symm.trans hdvEq)
        subst k
        have hvn0 : vnNat.{u} j = ∅ := hJ.symm.trans hJ0
        have hj0 : j = 0 := by
          cases j with
          | zero => rfl
          | succ j => exact absurd hvn0 (vnNat_succ_ne_empty j)
        subst j
        have hws' := hws
        simp only [JumpFormula.WellScoped, Bool.and_eq_true] at hws'
        have huVal : val1 = EvalVar νu hws'.1 x (envOfPrefix env e) :=
          (termCodeVal_varZF_envOfPrefix_iff hprefix hws'.1 x val1).mp ht1'
        have hvVal : val2 = EvalVar νv hws'.2 x (envOfPrefix env e) :=
          (termCodeVal_varZF_envOfPrefix_iff hprefix hws'.2 x val2).mp ht2'
        have heq : q = TowerTuple.{u} 0 (astZF.{u} (.m νu νv)) (vnNat.{u} e) x env := by
          rw [hq, hJ, ha, hdvW]
          exact (TowerTuple_eq_set.{u} 0 _ _ _ _).symm
        have hExt := mirrorTowerClassExt_tuple_iff
          (j := 0) (d := e) (φ := .m νu νv) (hws := hws) (x := x) (E := env) hprefix
        rw [← heq] at hExt
        rw [hExt]
        have hjump : JumpEval 0 (.m νu νv) hws x (envOfPrefix env e) ↔
            EvalVar νu hws'.1 x (envOfPrefix env e) ∈
              EvalVar νv hws'.2 x (envOfPrefix env e) := by
          simp only [JumpEval, JumpEvalWith]
        constructor
        · rintro ⟨_, hj⟩
          rw [huVal, hvVal]; exact hjump.mp hj
        · intro hval
          refine ⟨by intro _; exact hnoφ, hjump.mpr ?_⟩
          rw [← huVal, ← hvVal]; exact hval
      · rcases memW1_iff.mp hW1 with ⟨φ, k, ha, hdvW, hws⟩
        have hφ : φ = .m νu νv := by
          apply astZF_injective
          rw [← ha, hshape']
        subst φ
        have hke : k = e := vnNat_injective (hdvW.symm.trans hdvEq)
        subst k
        have hjne : j ≠ 0 := by
          intro h0
          apply hJne
          rw [hJ, h0]
          exact vnNat_zero
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjne
        have hws' := hws
        simp only [JumpFormula.WellScoped, Bool.and_eq_true] at hws'
        have huVal : val1 = EvalVar νu hws'.1 x (envOfPrefix env e) :=
          (termCodeVal_varZF_envOfPrefix_iff hprefix hws'.1 x val1).mp ht1'
        have hvVal : val2 = EvalVar νv hws'.2 x (envOfPrefix env e) :=
          (termCodeVal_varZF_envOfPrefix_iff hprefix hws'.2 x val2).mp ht2'
        have heq : q = TowerTuple.{u} (j' + 1) (astZF.{u} (.m νu νv))
            (vnNat.{u} e) x env := by
          rw [hq, hJ, ha, hdvW]
          exact (TowerTuple_eq_set.{u} (j' + 1) _ _ _ _).symm
        have hExt := mirrorTowerClassExt_tuple_iff
          (j := j' + 1) (d := e) (φ := .m νu νv) (hws := hws) (x := x) (E := env) hprefix
        rw [← heq] at hExt
        rw [hExt]
        have hjump : JumpEval (j' + 1) (.m νu νv) hws x (envOfPrefix env e) ↔
            EvalVar νu hws'.1 x (envOfPrefix env e) ∈
              EvalVar νv hws'.2 x (envOfPrefix env e) := by
          simp only [JumpEval, JumpEvalWith]
        constructor
        · rintro ⟨_, hj⟩
          rw [huVal, hvVal]; exact hjump.mp hj
        · intro hval
          refine ⟨by intro h0; omega, hjump.mpr ?_⟩
          rw [← huVal, ← hvVal]; exact hval
    · constructor
      · intro q J a dv x env b qb hq hguard hshape hqb
        rcases hguard with ⟨hJmem, hbody, hpre⟩
        rcases hpre with ⟨e, hdvEq, hprefix⟩
        rcases hJmem with ⟨j, hJ⟩
        rcases hbody with ⟨hJ0, hW0⟩ | ⟨hJne, hW1⟩
        · rcases memW0_iff.mp hW0 with ⟨φ, k, ha, hdvW, hws, hnoφ⟩
          have hshapeAst : astZF.{u} φ = ZFSet.pair (vnNat.{u} 2) b := by
            rw [← ha]
            exact hshape
          rcases (astZF_eq_n_iff.mp hshapeAst) with ⟨ψ, hφ, hb⟩
          subst φ
          have hke : k = e := vnNat_injective (hdvW.symm.trans hdvEq)
          subst k
          have hvn0 : vnNat.{u} j = ∅ := hJ.symm.trans hJ0
          have hj0 : j = 0 := by
            cases j with
            | zero => rfl
            | succ j => exact absurd hvn0 (vnNat_succ_ne_empty j)
          subst j
          have hws' : JumpFormula.WellScoped e ψ = true := by
            simpa only [JumpFormula.WellScoped] using hws
          have hnoψ : ψ.noTr = true := by
            simpa only [JumpFormula.noTr] using hnoφ
          have heq_q : q = TowerTuple.{u} 0 (astZF.{u} (.n ψ)) (vnNat.{u} e) x env := by
            rw [hq, hJ, ha, hdvW]
            exact (TowerTuple_eq_set.{u} 0 _ _ _ _).symm
          have heq_b : qb = TowerTuple.{u} 0 (astZF.{u} ψ) (vnNat.{u} e) x env := by
            rw [hqb, hJ, hb, hdvW]
            exact (TowerTuple_eq_set.{u} 0 _ _ _ _).symm
          have hExtq := mirrorTowerClassExt_tuple_iff
            (j := 0) (d := e) (φ := .n ψ) (hws := hws) (x := x) (E := env) hprefix
          rw [← heq_q] at hExtq
          have hExtb := mirrorTowerClassExt_tuple_iff
            (j := 0) (d := e) (φ := ψ) (hws := hws') (x := x) (E := env) hprefix
          rw [← heq_b] at hExtb
          have hjump : JumpEval 0 (.n ψ) hws x (envOfPrefix env e) ↔
              ¬ JumpEval 0 ψ hws' x (envOfPrefix env e) := by
            simp only [JumpEval, JumpEvalWith]
          rw [hExtq, hExtb]
          constructor
          · rintro ⟨_, hj⟩
            rw [hjump] at hj
            intro hb'
            exact hj hb'.2
          · intro hnot
            refine ⟨by intro _; exact hnoφ, hjump.mpr ?_⟩
            intro hψjump
            exact hnot ⟨by intro _; exact hnoψ, hψjump⟩
        · rcases memW1_iff.mp hW1 with ⟨φ, k, ha, hdvW, hws⟩
          have hshapeAst : astZF.{u} φ = ZFSet.pair (vnNat.{u} 2) b := by
            rw [← ha]
            exact hshape
          rcases (astZF_eq_n_iff.mp hshapeAst) with ⟨ψ, hφ, hb⟩
          subst φ
          have hke : k = e := vnNat_injective (hdvW.symm.trans hdvEq)
          subst k
          have hjne : j ≠ 0 := by
            intro h0
            apply hJne
            rw [hJ, h0]
            exact vnNat_zero
          obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjne
          have hws' : JumpFormula.WellScoped e ψ = true := by
            simpa only [JumpFormula.WellScoped] using hws
          have heq_q : q = TowerTuple.{u} (j' + 1) (astZF.{u} (.n ψ))
              (vnNat.{u} e) x env := by
            rw [hq, hJ, ha, hdvW]
            exact (TowerTuple_eq_set.{u} (j' + 1) _ _ _ _).symm
          have heq_b : qb = TowerTuple.{u} (j' + 1) (astZF.{u} ψ)
              (vnNat.{u} e) x env := by
            rw [hqb, hJ, hb, hdvW]
            exact (TowerTuple_eq_set.{u} (j' + 1) _ _ _ _).symm
          have hExtq := mirrorTowerClassExt_tuple_iff
            (j := j' + 1) (d := e) (φ := .n ψ) (hws := hws) (x := x) (E := env) hprefix
          rw [← heq_q] at hExtq
          have hExtb := mirrorTowerClassExt_tuple_iff
            (j := j' + 1) (d := e) (φ := ψ) (hws := hws') (x := x) (E := env) hprefix
          rw [← heq_b] at hExtb
          have hjump : JumpEval (j' + 1) (.n ψ) hws x (envOfPrefix env e) ↔
              ¬ JumpEval (j' + 1) ψ hws' x (envOfPrefix env e) := by
            simp only [JumpEval, JumpEvalWith]
          rw [hExtq, hExtb]
          constructor
          · rintro ⟨_, hj⟩
            rw [hjump] at hj
            intro hb'
            exact hj hb'.2
          · intro hnot
            refine ⟨by intro h0; omega, hjump.mpr ?_⟩
            intro hψjump
            exact hnot ⟨by intro h0; omega, hψjump⟩
      · constructor
        · intro q J a dv x env b c qb qc hq hguard hshape hqb hqc
          rcases hguard with ⟨hJmem, hbody, hpre⟩
          rcases hpre with ⟨e, hdvEq, hprefix⟩
          rcases hJmem with ⟨j, hJ⟩
          rcases hbody with ⟨hJ0, hW0⟩ | ⟨hJne, hW1⟩
          · rcases memW0_iff.mp hW0 with ⟨φ, k, ha, hdvW, hws, hnoφ⟩
            have hshapeAst : astZF.{u} φ =
                ZFSet.pair (vnNat.{u} 3) (ZFSet.pair b c) := by
              rw [← ha]
              exact hshape
            rcases (astZF_eq_c_iff.mp hshapeAst) with ⟨ψ, χ, hφ, hb, hc⟩
            subst φ
            have hke : k = e := vnNat_injective (hdvW.symm.trans hdvEq)
            subst k
            have hvn0 : vnNat.{u} j = ∅ := hJ.symm.trans hJ0
            have hj0 : j = 0 := by
              cases j with
              | zero => rfl
              | succ j => exact absurd hvn0 (vnNat_succ_ne_empty j)
            subst j
            have hwsSplit := hws
            simp only [JumpFormula.WellScoped, Bool.and_eq_true] at hwsSplit
            have hwsψ : JumpFormula.WellScoped e ψ = true := hwsSplit.1
            have hwsχ : JumpFormula.WellScoped e χ = true := hwsSplit.2
            have hnoSplit := hnoφ
            simp only [JumpFormula.noTr, Bool.and_eq_true] at hnoSplit
            have hnoψ : ψ.noTr = true := hnoSplit.1
            have hnoχ : χ.noTr = true := hnoSplit.2
            have heq_q : q = TowerTuple.{u} 0 (astZF.{u} (.c ψ χ))
                (vnNat.{u} e) x env := by
              rw [hq, hJ, ha, hdvW]
              exact (TowerTuple_eq_set.{u} 0 _ _ _ _).symm
            have heq_b : qb = TowerTuple.{u} 0 (astZF.{u} ψ)
                (vnNat.{u} e) x env := by
              rw [hqb, hJ, hb, hdvW]
              exact (TowerTuple_eq_set.{u} 0 _ _ _ _).symm
            have heq_c : qc = TowerTuple.{u} 0 (astZF.{u} χ)
                (vnNat.{u} e) x env := by
              rw [hqc, hJ, hc, hdvW]
              exact (TowerTuple_eq_set.{u} 0 _ _ _ _).symm
            have hExtq := mirrorTowerClassExt_tuple_iff
              (j := 0) (d := e) (φ := .c ψ χ) (hws := hws) (x := x) (E := env) hprefix
            rw [← heq_q] at hExtq
            have hExtb := mirrorTowerClassExt_tuple_iff
              (j := 0) (d := e) (φ := ψ) (hws := hwsψ) (x := x) (E := env) hprefix
            rw [← heq_b] at hExtb
            have hExtc := mirrorTowerClassExt_tuple_iff
              (j := 0) (d := e) (φ := χ) (hws := hwsχ) (x := x) (E := env) hprefix
            rw [← heq_c] at hExtc
            have hjump : JumpEval 0 (.c ψ χ) hws x (envOfPrefix env e) ↔
                JumpEval 0 ψ hwsψ x (envOfPrefix env e) ∧
                  JumpEval 0 χ hwsχ x (envOfPrefix env e) := by
              simp only [JumpEval, JumpEvalWith]
            rw [hExtq, hExtb, hExtc]
            constructor
            · rintro ⟨_, hj⟩
              rw [hjump] at hj
              exact ⟨⟨by intro _; exact hnoψ, hj.1⟩,
                ⟨by intro _; exact hnoχ, hj.2⟩⟩
            · rintro ⟨⟨_, hjψ⟩, ⟨_, hjχ⟩⟩
              exact ⟨by intro _; exact hnoφ, hjump.mpr ⟨hjψ, hjχ⟩⟩
          · rcases memW1_iff.mp hW1 with ⟨φ, k, ha, hdvW, hws⟩
            have hshapeAst : astZF.{u} φ =
                ZFSet.pair (vnNat.{u} 3) (ZFSet.pair b c) := by
              rw [← ha]
              exact hshape
            rcases (astZF_eq_c_iff.mp hshapeAst) with ⟨ψ, χ, hφ, hb, hc⟩
            subst φ
            have hke : k = e := vnNat_injective (hdvW.symm.trans hdvEq)
            subst k
            have hjne : j ≠ 0 := by
              intro h0
              apply hJne
              rw [hJ, h0]
              exact vnNat_zero
            obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjne
            have hwsSplit := hws
            simp only [JumpFormula.WellScoped, Bool.and_eq_true] at hwsSplit
            have hwsψ : JumpFormula.WellScoped e ψ = true := hwsSplit.1
            have hwsχ : JumpFormula.WellScoped e χ = true := hwsSplit.2
            have heq_q : q = TowerTuple.{u} (j' + 1) (astZF.{u} (.c ψ χ))
                (vnNat.{u} e) x env := by
              rw [hq, hJ, ha, hdvW]
              exact (TowerTuple_eq_set.{u} (j' + 1) _ _ _ _).symm
            have heq_b : qb = TowerTuple.{u} (j' + 1) (astZF.{u} ψ)
                (vnNat.{u} e) x env := by
              rw [hqb, hJ, hb, hdvW]
              exact (TowerTuple_eq_set.{u} (j' + 1) _ _ _ _).symm
            have heq_c : qc = TowerTuple.{u} (j' + 1) (astZF.{u} χ)
                (vnNat.{u} e) x env := by
              rw [hqc, hJ, hc, hdvW]
              exact (TowerTuple_eq_set.{u} (j' + 1) _ _ _ _).symm
            have hExtq := mirrorTowerClassExt_tuple_iff
              (j := j' + 1) (d := e) (φ := .c ψ χ) (hws := hws) (x := x) (E := env) hprefix
            rw [← heq_q] at hExtq
            have hExtb := mirrorTowerClassExt_tuple_iff
              (j := j' + 1) (d := e) (φ := ψ) (hws := hwsψ) (x := x) (E := env) hprefix
            rw [← heq_b] at hExtb
            have hExtc := mirrorTowerClassExt_tuple_iff
              (j := j' + 1) (d := e) (φ := χ) (hws := hwsχ) (x := x) (E := env) hprefix
            rw [← heq_c] at hExtc
            have hjump : JumpEval (j' + 1) (.c ψ χ) hws x (envOfPrefix env e) ↔
                JumpEval (j' + 1) ψ hwsψ x (envOfPrefix env e) ∧
                  JumpEval (j' + 1) χ hwsχ x (envOfPrefix env e) := by
              simp only [JumpEval, JumpEvalWith]
            rw [hExtq, hExtb, hExtc]
            constructor
            · rintro ⟨_, hj⟩
              rw [hjump] at hj
              exact ⟨⟨by intro h0; omega, hj.1⟩,
                ⟨by intro h0; omega, hj.2⟩⟩
            · rintro ⟨⟨_, hjψ⟩, ⟨_, hjχ⟩⟩
              exact ⟨by intro h0; omega, hjump.mpr ⟨hjψ, hjχ⟩⟩
        · constructor
          · intro q J a dv dsucc x env b hq hguard hshape hsucc
            rcases hguard with ⟨hJmem, hbody, hpre⟩
            rcases hpre with ⟨e, hdvEq, hprefix⟩
            rcases hJmem with ⟨j, hJ⟩
            have hdsuccEq : dsucc = vnNat.{u} (e + 1) := by
              rw [hsucc, hdvEq]
              exact (vnNat_succ e).symm
            rcases hbody with ⟨hJ0, hW0⟩ | ⟨hJne, hW1⟩
            · rcases memW0_iff.mp hW0 with ⟨φ, k, ha, hdvW, hws, hnoφ⟩
              have hshapeAst : astZF.{u} φ = ZFSet.pair (vnNat.{u} 4) b := by
                rw [← ha]
                exact hshape
              rcases (astZF_eq_q_iff.mp hshapeAst) with ⟨ψ, hφ, hb⟩
              subst φ
              have hke : k = e := vnNat_injective (hdvW.symm.trans hdvEq)
              subst k
              have hvn0 : vnNat.{u} j = ∅ := hJ.symm.trans hJ0
              have hj0 : j = 0 := by
                cases j with
                | zero => rfl
                | succ j => exact absurd hvn0 (vnNat_succ_ne_empty j)
              subst j
              have hwsψ : JumpFormula.WellScoped (e + 1) ψ = true := by
                simpa only [JumpFormula.WellScoped] using hws
              have hnoψ : ψ.noTr = true := by
                simpa only [JumpFormula.noTr] using hnoφ
              have heq_q : q = TowerTuple.{u} 0 (astZF.{u} (.q ψ))
                  (vnNat.{u} e) x env := by
                rw [hq, hJ, ha, hdvW]
                exact (TowerTuple_eq_set.{u} 0 _ _ _ _).symm
              have hExtq := mirrorTowerClassExt_tuple_iff
                (j := 0) (d := e) (φ := .q ψ) (hws := hws) (x := x) (E := env) hprefix
              rw [← heq_q] at hExtq
              have hpoint : ∀ y : ZFSet.{u},
                  (∀ qc envP : ZFSet.{u}, envP = ZFSet.pair y env →
                    qc = TowerTupleSet.{u} J b dsucc x envP →
                    ¬ MirrorTowerClassExt qc) ↔
                  ¬ ((0 = 0 → ψ.noTr = true) ∧
                    JumpEval 0 ψ hwsψ x (pushEnv y (envOfPrefix env e))) := by
                intro y
                constructor
                · intro Hy hc
                  have hq0 : TowerTupleSet.{u} J b dsucc x (ZFSet.pair y env) =
                      TowerTuple.{u} 0 (astZF.{u} ψ) (vnNat.{u} (e + 1)) x
                        (ZFSet.pair y env) := by
                    rw [hJ, hb, hdsuccEq]
                    exact (TowerTuple_eq_set.{u} 0 _ _ _ _).symm
                  have hprePair : EnvPrefixVal (ZFSet.pair y env) (e + 1) :=
                    envPrefix_pair y hprefix
                  have hExtc := mirrorTowerClassExt_tuple_iff
                    (j := 0) (d := e + 1) (φ := ψ) (hws := hwsψ)
                    (x := x) (E := ZFSet.pair y env) hprePair
                  have hcExt : MirrorTowerClassExt
                      (TowerTupleSet.{u} J b dsucc x (ZFSet.pair y env)) := by
                    rw [hq0, hExtc, envOfPrefix_pair]
                    exact hc
                  exact Hy (TowerTupleSet.{u} J b dsucc x (ZFSet.pair y env))
                    (ZFSet.pair y env) rfl rfl hcExt
                · intro Hn qc envP henv hqc hExtc
                  subst envP
                  subst qc
                  have hq0 : TowerTupleSet.{u} J b dsucc x (ZFSet.pair y env) =
                      TowerTuple.{u} 0 (astZF.{u} ψ) (vnNat.{u} (e + 1)) x
                        (ZFSet.pair y env) := by
                    rw [hJ, hb, hdsuccEq]
                    exact (TowerTuple_eq_set.{u} 0 _ _ _ _).symm
                  have hprePair : EnvPrefixVal (ZFSet.pair y env) (e + 1) :=
                    envPrefix_pair y hprefix
                  have hExtc' := mirrorTowerClassExt_tuple_iff
                    (j := 0) (d := e + 1) (φ := ψ) (hws := hwsψ)
                    (x := x) (E := ZFSet.pair y env) hprePair
                  rw [hq0, hExtc', envOfPrefix_pair] at hExtc
                  exact Hn hExtc
              have hjumpq : JumpEval 0 (.q ψ) hws x (envOfPrefix env e) ↔
                  ∃ y : ZFSet.{u}, JumpEval 0 ψ hwsψ x
                    (pushEnv y (envOfPrefix env e)) := by
                simp only [JumpEval, JumpEvalWith]
              have hQuant : (∀ y qc envP : ZFSet.{u}, envP = ZFSet.pair y env →
                    qc = TowerTupleSet.{u} J b dsucc x envP →
                    ¬ MirrorTowerClassExt qc) ↔
                  ∀ y : ZFSet.{u}, ¬ ((0 = 0 → ψ.noTr = true) ∧
                    JumpEval 0 ψ hwsψ x (pushEnv y (envOfPrefix env e))) := by
                constructor
                · intro H y
                  exact (hpoint y).mp (fun qc envP henv hqc => H y qc envP henv hqc)
                · intro H y qc envP henv hqc
                  exact (hpoint y).mpr (H y) qc envP henv hqc
              have hExists : ¬ (∀ y : ZFSet.{u}, ¬ ((0 = 0 → ψ.noTr = true) ∧
                    JumpEval 0 ψ hwsψ x (pushEnv y (envOfPrefix env e)))) ↔
                  (0 = 0 → ψ.noTr = true) ∧
                    ∃ y : ZFSet.{u}, JumpEval 0 ψ hwsψ x
                      (pushEnv y (envOfPrefix env e)) := by
                constructor
                · intro H
                  have hc0 : (0 = 0 → ψ.noTr = true) := by
                    by_contra hnot
                    apply H
                    intro y hpair
                    exact hnot hpair.1
                  refine ⟨hc0, ?_⟩
                  by_contra hnotex
                  apply H
                  intro y hpair
                  exact hnotex ⟨y, hpair.2⟩
                · rintro ⟨hc0, y, hj⟩ H
                  exact H y ⟨hc0, hj⟩
              rw [hExtq, hQuant, hExists, hjumpq]
              simp only [JumpFormula.noTr, hnoψ]
            · rcases memW1_iff.mp hW1 with ⟨φ, k, ha, hdvW, hws⟩
              have hshapeAst : astZF.{u} φ = ZFSet.pair (vnNat.{u} 4) b := by
                rw [← ha]
                exact hshape
              rcases (astZF_eq_q_iff.mp hshapeAst) with ⟨ψ, hφ, hb⟩
              subst φ
              have hke : k = e := vnNat_injective (hdvW.symm.trans hdvEq)
              subst k
              have hjne : j ≠ 0 := by
                intro h0
                apply hJne
                rw [hJ, h0]
                exact vnNat_zero
              obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjne
              have hwsψ : JumpFormula.WellScoped (e + 1) ψ = true := by
                simpa only [JumpFormula.WellScoped] using hws
              have heq_q : q = TowerTuple.{u} (j' + 1) (astZF.{u} (.q ψ))
                  (vnNat.{u} e) x env := by
                rw [hq, hJ, ha, hdvW]
                exact (TowerTuple_eq_set.{u} (j' + 1) _ _ _ _).symm
              have hExtq := mirrorTowerClassExt_tuple_iff
                (j := j' + 1) (d := e) (φ := .q ψ) (hws := hws) (x := x) (E := env) hprefix
              rw [← heq_q] at hExtq
              have hpoint : ∀ y : ZFSet.{u},
                  (∀ qc envP : ZFSet.{u}, envP = ZFSet.pair y env →
                    qc = TowerTupleSet.{u} J b dsucc x envP →
                    ¬ MirrorTowerClassExt qc) ↔
                  ¬ ((j' + 1 = 0 → ψ.noTr = true) ∧
                    JumpEval (j' + 1) ψ hwsψ x (pushEnv y (envOfPrefix env e))) := by
                intro y
                constructor
                · intro Hy hc
                  have hq0 : TowerTupleSet.{u} J b dsucc x (ZFSet.pair y env) =
                      TowerTuple.{u} (j' + 1) (astZF.{u} ψ) (vnNat.{u} (e + 1)) x
                        (ZFSet.pair y env) := by
                    rw [hJ, hb, hdsuccEq]
                    exact (TowerTuple_eq_set.{u} (j' + 1) _ _ _ _).symm
                  have hprePair : EnvPrefixVal (ZFSet.pair y env) (e + 1) :=
                    envPrefix_pair y hprefix
                  have hExtc := mirrorTowerClassExt_tuple_iff
                    (j := j' + 1) (d := e + 1) (φ := ψ) (hws := hwsψ)
                    (x := x) (E := ZFSet.pair y env) hprePair
                  have hcExt : MirrorTowerClassExt
                      (TowerTupleSet.{u} J b dsucc x (ZFSet.pair y env)) := by
                    rw [hq0, hExtc, envOfPrefix_pair]
                    exact hc
                  exact Hy (TowerTupleSet.{u} J b dsucc x (ZFSet.pair y env))
                    (ZFSet.pair y env) rfl rfl hcExt
                · intro Hn qc envP henv hqc hExtc
                  subst envP
                  subst qc
                  have hq0 : TowerTupleSet.{u} J b dsucc x (ZFSet.pair y env) =
                      TowerTuple.{u} (j' + 1) (astZF.{u} ψ) (vnNat.{u} (e + 1)) x
                        (ZFSet.pair y env) := by
                    rw [hJ, hb, hdsuccEq]
                    exact (TowerTuple_eq_set.{u} (j' + 1) _ _ _ _).symm
                  have hprePair : EnvPrefixVal (ZFSet.pair y env) (e + 1) :=
                    envPrefix_pair y hprefix
                  have hExtc' := mirrorTowerClassExt_tuple_iff
                    (j := j' + 1) (d := e + 1) (φ := ψ) (hws := hwsψ)
                    (x := x) (E := ZFSet.pair y env) hprePair
                  rw [hq0, hExtc', envOfPrefix_pair] at hExtc
                  exact Hn hExtc
              have hjumpq : JumpEval (j' + 1) (.q ψ) hws x (envOfPrefix env e) ↔
                  ∃ y : ZFSet.{u}, JumpEval (j' + 1) ψ hwsψ x
                    (pushEnv y (envOfPrefix env e)) := by
                simp only [JumpEval, JumpEvalWith]
              have hQuant : (∀ y qc envP : ZFSet.{u}, envP = ZFSet.pair y env →
                    qc = TowerTupleSet.{u} J b dsucc x envP →
                    ¬ MirrorTowerClassExt qc) ↔
                  ∀ y : ZFSet.{u}, ¬ ((j' + 1 = 0 → ψ.noTr = true) ∧
                    JumpEval (j' + 1) ψ hwsψ x (pushEnv y (envOfPrefix env e))) := by
                constructor
                · intro H y
                  exact (hpoint y).mp (fun qc envP henv hqc => H y qc envP henv hqc)
                · intro H y qc envP henv hqc
                  exact (hpoint y).mpr (H y) qc envP henv hqc
              have hExists : ¬ (∀ y : ZFSet.{u}, ¬ ((j' + 1 = 0 → ψ.noTr = true) ∧
                    JumpEval (j' + 1) ψ hwsψ x (pushEnv y (envOfPrefix env e)))) ↔
                  (j' + 1 = 0 → ψ.noTr = true) ∧
                    ∃ y : ZFSet.{u}, JumpEval (j' + 1) ψ hwsψ x
                      (pushEnv y (envOfPrefix env e)) := by
                constructor
                · intro H
                  have hc0 : (j' + 1 = 0 → ψ.noTr = true) := by
                    intro h0
                    omega
                  refine ⟨hc0, ?_⟩
                  by_contra hnotex
                  apply H
                  intro y hpair
                  exact hnotex ⟨y, hpair.2⟩
                · rintro ⟨hc0, y, hj⟩ H
                  exact H y ⟨hc0, hj⟩
              rw [hExtq, hQuant, hExists, hjumpq]
              constructor
              · rintro ⟨_, y, hj⟩
                exact ⟨by intro h0; omega, y, hj⟩
              · rintro ⟨_, y, hj⟩
                exact ⟨by intro h0; omega, y, hj⟩
          · intro q j0 J a dv x env u v valU valV dz ez qlow
              hq hguard hshape htU htV hdz hez hlow
            rcases hguard with ⟨hOld, hpre⟩
            rcases hOld with ⟨hJmem, hJsucc, hJne, hMemW1⟩
            rcases hpre with ⟨e, hdvEq, hprefix⟩
            rcases hJmem with ⟨j, hJ⟩
            have htU' := htU
            have htV' := htV
            rcases htU with ⟨νu, hu, _⟩
            rcases htV with ⟨νv, hv, _⟩
            rw [hu] at htU'
            rw [hv] at htV'
            have hshape' : a = astZF (.tr νu νv) := by
              rw [hshape, hu, hv]
              rfl
            rcases memW1_iff.mp hMemW1 with ⟨φ, k, ha, hdvW, hws⟩
            have hφ : φ = .tr νu νv := by
              apply astZF_injective
              rw [← ha]
              exact hshape'
            subst φ
            have hke : k = e := vnNat_injective (hdvW.symm.trans hdvEq)
            subst k
            have hjne : j ≠ 0 := by
              intro h0
              apply hJne
              rw [hJ, h0]
              exact vnNat_zero
            obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjne
            have hj0mem : j0 ∈ vnNat.{u} (j' + 1) := by
              rw [← hJ, hJsucc]
              simp
            rcases mem_vnNat_iff.mp hj0mem with ⟨k, hklt, hjk⟩
            have hJeqvn : vnNat.{u} (j' + 1) = j0 ∪ {j0} := hJ.symm.trans hJsucc
            have hvnk : vnNat.{u} (j' + 1) = vnNat.{u} (k + 1) := by
              rw [hJeqvn, hjk, ← vnNat_succ k]
            have hkeq : k = j' := by
              have := vnNat_injective hvnk
              omega
            have hj0eq : j0 = vnNat.{u} j' := hjk.trans (by rw [hkeq])
            have hwsSplit := hws
            simp only [JumpFormula.WellScoped, Bool.and_eq_true] at hwsSplit
            have hνu : WellScopedVar e νu = true := hwsSplit.1
            have hνv : WellScopedVar e νv = true := hwsSplit.2
            have huVal : valU = EvalVar νu hνu x (envOfPrefix env e) :=
              (termCodeVal_varZF_envOfPrefix_iff hprefix hνu x valU).mp htU'
            have hvVal : valV = EvalVar νv hνv x (envOfPrefix env e) :=
              (termCodeVal_varZF_envOfPrefix_iff hprefix hνv x valV).mp htV'
            have heq_q : q = TowerTuple.{u} (j' + 1) (astZF.{u} (.tr νu νv))
                (vnNat.{u} e) x env := by
              rw [hq, hJ, ha, hdvW]
              exact (TowerTuple_eq_set.{u} (j' + 1) _ _ _ _).symm
            have hExtq := mirrorTowerClassExt_tuple_iff
              (j := j' + 1) (d := e) (φ := .tr νu νv) (hws := hws)
              (x := x) (E := env) hprefix
            rw [← heq_q] at hExtq
            have hjump : JumpEval (j' + 1) (.tr νu νv) hws x (envOfPrefix env e) ↔
                ∃ (ψ : JumpFormula) (hvalid : validAtLevel j' ψ = true),
                  valU = astZF.{u} ψ ∧
                    JumpEval j' ψ ((Bool.and_eq_true _ _).mp hvalid).1
                      valV Fin.elim0 := by
              simp only [JumpEval, JumpEvalWith, huVal, hvVal]
            have hNoTr : (j' + 1 = 0 → (JumpFormula.tr νu νv).noTr = true) := by
              intro h0
              omega
            have hL : (j' + 1 = 0 → (JumpFormula.tr νu νv).noTr = true) ∧
                  JumpEval (j' + 1) (.tr νu νv) hws x (envOfPrefix env e) ↔
                ∃ (ψ : JumpFormula) (hvalid : validAtLevel j' ψ = true),
                  valU = astZF.{u} ψ ∧
                    JumpEval j' ψ ((Bool.and_eq_true _ _).mp hvalid).1
                      valV Fin.elim0 := by
              constructor
              · intro h
                exact hjump.mp h.2
              · intro h
                exact ⟨hNoTr, hjump.mpr h⟩
            have hpreEmpty : EnvPrefixVal (∅ : ZFSet.{u}) 0 := by
              intro i hi
              omega
            have hEnvEmpty : envOfPrefix (∅ : ZFSet.{u}) 0 = Fin.elim0 := by
              funext i
              exact Fin.elim0 i
            have hLowExt : ∀ (ψ : JumpFormula)
                (hvalid : validAtLevel j' ψ = true)
                (ha : valU = astZF.{u} ψ),
                MirrorTowerClassExt qlow ↔
                  JumpEval j' ψ ((Bool.and_eq_true _ _).mp hvalid).1
                    valV Fin.elim0 := by
              intro ψ hvalid ha
              have hws0 : JumpFormula.WellScoped 0 ψ = true :=
                ((Bool.and_eq_true _ _).mp hvalid).1
              have hnoψ : (j' = 0 → ψ.noTr = true) := by
                intro h0
                subst h0
                have hvsplit := hvalid
                simp only [validAtLevel, Bool.and_eq_true] at hvsplit
                simpa using hvsplit.2
              have hlowEq : qlow = TowerTuple.{u} j' (astZF.{u} ψ)
                  (vnNat.{u} 0) valV ∅ := by
                rw [hlow, hj0eq, ha, hdz, hez, vnNat_zero]
                exact (TowerTuple_eq_set.{u} j' _ _ _ _).symm
              have hExtLow := mirrorTowerClassExt_tuple_iff
                (j := j') (d := 0) (φ := ψ) (hws := hws0)
                (x := valV) (E := ∅) hpreEmpty
              rw [← hlowEq, hEnvEmpty] at hExtLow
              rw [hExtLow]
              constructor
              · exact fun h => h.2
              · intro h
                exact ⟨hnoψ, h⟩
            have hVT := validTarget_iff (valU) j'
            rw [hExtq, hj0eq, hdz, hL]
            rw [hVT]
            constructor
            · rintro ⟨ψ, hvalid, ha, hj⟩
              exact ⟨⟨ψ, hvalid, ha⟩, (hLowExt ψ hvalid ha).mpr hj⟩
            · rintro ⟨⟨ψ, hvalid, ha⟩, hExtLow⟩
              exact ⟨ψ, hvalid, ha, (hLowExt ψ hvalid ha).mp hExtLow⟩

end SeventhDay
