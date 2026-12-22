/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.UniverseSatFormula

/-! Soundness of any guarded satisfaction class against the set-universe
second-order semantics. -/

@[expose] public section

namespace SeventhDay

universe u

set_option linter.constructorNameAsVariable false
set_option linter.style.longLine false
set_option linter.longDeclaration false

set_option maxHeartbeats 3200000 in
-- Dependent recursion through seven reflected clauses needs elaboration headroom.
theorem setSatAxioms_sound {U : ZFSet.{u}} {S : ZFSet.{u} → Prop}
    (hS : SetSatAxioms U S) :
    ∀ {ds dc : ℕ} (φ : MKFormula)
      (hws : MKFormula.WellScoped ds dc φ = true) (hno : φ.noTr = true)
      (x senv cenv : ZFSet.{u}),
      EnvPrefixVal senv ds → EnvPrefixVal cenv dc →
      (S (TowerTupleSet.{u} (vnNat.{u} ds) (mkAstZF.{u} φ)
          (vnNat.{u} dc) x (ZFSet.pair senv cenv)) ↔
        SecondOrderSetEval (U := U) φ hws hno x
          (envOfPrefix senv ds) (envOfPrefix cenv dc)) := by
  rcases hS with ⟨hE, hM, hMC, hN, hC, hQ, hQC⟩
  intro ds dc φ
  induction φ generalizing ds dc with
  | e u v =>
      intro hws hno x senv cenv hpreS hpreC
      have hp : WellScopedVar ds u = true ∧ WellScopedVar ds v = true := by
        simpa only [MKFormula.WellScoped, Bool.and_eq_true] using hws
      let q := TowerTupleSet.{u} (vnNat.{u} ds) (mkAstZF.{u} (.e u v))
        (vnNat.{u} dc) x (ZFSet.pair senv cenv)
      have hg : SetSatGuard q (vnNat.{u} ds) (mkAstZF.{u} (.e u v))
          (vnNat.{u} dc) x (ZFSet.pair senv cenv) senv cenv ds dc :=
        ⟨rfl, rfl, rfl, rfl, hpreS, hpreC⟩
      have hIu : IsVarCodeAt ds (varZF.{u} u) := ⟨u, rfl, hp.1⟩
      have hIv : IsVarCodeAt ds (varZF.{u} v) := ⟨v, rfl, hp.2⟩
      have htu : TermCodeVal.{u} (varZF.{u} u) x senv
          (EvalVar u hp.1 x (envOfPrefix senv ds)) :=
        (termCodeVal_varZF_envOfPrefix_iff hpreS hp.1 x _).mpr rfl
      have htv : TermCodeVal.{u} (varZF.{u} v) x senv
          (EvalVar v hp.2 x (envOfPrefix senv ds)) :=
        (termCodeVal_varZF_envOfPrefix_iff hpreS hp.2 x _).mpr rfl
      have hClause := hE q (vnNat ds) (mkAstZF (.e u v)) (vnNat dc) x
        (ZFSet.pair senv cenv) senv cenv (varZF u) (varZF v) _ _ ds dc
        hg rfl hIu hIv htu htv
      exact hClause
  | m u v =>
      intro hws hno x senv cenv hpreS hpreC
      have hp : WellScopedVar ds u = true ∧ WellScopedVar ds v = true := by
        simpa only [MKFormula.WellScoped, Bool.and_eq_true] using hws
      let q := TowerTupleSet.{u} (vnNat.{u} ds) (mkAstZF.{u} (.m u v))
        (vnNat.{u} dc) x (ZFSet.pair senv cenv)
      have hg : SetSatGuard q (vnNat.{u} ds) (mkAstZF.{u} (.m u v))
          (vnNat.{u} dc) x (ZFSet.pair senv cenv) senv cenv ds dc :=
        ⟨rfl, rfl, rfl, rfl, hpreS, hpreC⟩
      have hIu : IsVarCodeAt ds (varZF.{u} u) := ⟨u, rfl, hp.1⟩
      have hIv : IsVarCodeAt ds (varZF.{u} v) := ⟨v, rfl, hp.2⟩
      have htu : TermCodeVal.{u} (varZF.{u} u) x senv
          (EvalVar u hp.1 x (envOfPrefix senv ds)) :=
        (termCodeVal_varZF_envOfPrefix_iff hpreS hp.1 x _).mpr rfl
      have htv : TermCodeVal.{u} (varZF.{u} v) x senv
          (EvalVar v hp.2 x (envOfPrefix senv ds)) :=
        (termCodeVal_varZF_envOfPrefix_iff hpreS hp.2 x _).mpr rfl
      have hClause := hM q (vnNat ds) (mkAstZF (.m u v)) (vnNat dc) x
        (ZFSet.pair senv cenv) senv cenv (varZF u) (varZF v) _ _ ds dc
        hg rfl hIu hIv htu htv
      exact hClause
  | mc u idx =>
      intro hws hno x senv cenv hpreS hpreC
      have hp : WellScopedVar ds u = true ∧ idx.toNat < dc := by
        simpa only [MKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq] using hws
      let idxN := idx.toNat
      let q := TowerTupleSet.{u} (vnNat.{u} ds) (mkAstZF.{u} (.mc u idx))
        (vnNat.{u} dc) x (ZFSet.pair senv cenv)
      have hg : SetSatGuard q (vnNat ds) (mkAstZF (.mc u idx))
          (vnNat dc) x (ZFSet.pair senv cenv) senv cenv ds dc :=
        ⟨rfl, rfl, rfl, rfl, hpreS, hpreC⟩
      have huI : IsVarCodeAt ds (varZF.{u} u) := ⟨u, rfl, hp.1⟩
      have htu : TermCodeVal.{u} (varZF.{u} u) x senv
          (EvalVar u hp.1 x (envOfPrefix senv ds)) :=
        (termCodeVal_varZF_envOfPrefix_iff hpreS hp.1 x _).mpr rfl
      have hClause := hMC q (vnNat ds) (mkAstZF (.mc u idx)) (vnNat dc) x
        (ZFSet.pair senv cenv) senv cenv (varZF u) (vnNat idxN) _ ds dc idxN
        hg rfl huI rfl hp.2 htu
      have hgraph : (∃ (F classVal : ZFSet.{u}),
          GraphLookupValue.{u} F cenv classVal idxN ∧
            EvalVar u hp.1 x (envOfPrefix senv ds) ∈ classVal) ↔
          EvalVar u hp.1 x (envOfPrefix senv ds) ∈
            envOfPrefix cenv dc ⟨idxN, hp.2⟩ := by
        constructor
        · rintro ⟨F, classVal, hF, hmem⟩
          have hV := graphLookupValue_eq_envNth hpreC hp.2 hF
          simpa only [envOfPrefix, hV] using hmem
        · intro hmem
          rcases hpreC idxN hp.2 with ⟨V, F, hF⟩
          have hV := graphLookupValue_eq_envNth hpreC hp.2 hF
          exact ⟨F, V, hF,
            by simpa only [envOfPrefix, hV] using hmem⟩
      exact hClause.trans hgraph
  | n φ ih =>
      intro hws hno x senv cenv hpreS hpreC
      have hws' : MKFormula.WellScoped ds dc φ = true := by
        simpa only [MKFormula.WellScoped] using hws
      have hno' : φ.noTr = true := by
        simpa only [MKFormula.noTr] using hno
      let q := TowerTupleSet.{u} (vnNat ds) (mkAstZF (.n φ)) (vnNat dc) x
        (ZFSet.pair senv cenv)
      let qb := TowerTupleSet.{u} (vnNat ds) (mkAstZF φ) (vnNat dc) x
        (ZFSet.pair senv cenv)
      have hg : SetSatGuard q (vnNat ds) (mkAstZF (.n φ)) (vnNat dc) x
          (ZFSet.pair senv cenv) senv cenv ds dc :=
        ⟨rfl, rfl, rfl, rfl, hpreS, hpreC⟩
      have hClause := hN q (vnNat ds) (mkAstZF (.n φ)) (vnNat dc) x
        (ZFSet.pair senv cenv) senv cenv (mkAstZF φ) qb ds dc hg rfl rfl
      have hi := ih hws' hno' x senv cenv hpreS hpreC
      simp only [SecondOrderSetEval]
      exact hClause.trans (not_congr hi)
  | c φ ψ ihφ ihψ =>
      intro hws hno x senv cenv hpreS hpreC
      have hp : MKFormula.WellScoped ds dc φ = true ∧
          MKFormula.WellScoped ds dc ψ = true := by
        simpa only [MKFormula.WellScoped, Bool.and_eq_true] using hws
      have hnop : φ.noTr = true ∧ ψ.noTr = true := by
        simpa only [MKFormula.noTr, Bool.and_eq_true] using hno
      let q := TowerTupleSet.{u} (vnNat ds) (mkAstZF (.c φ ψ)) (vnNat dc) x
        (ZFSet.pair senv cenv)
      let qb := TowerTupleSet.{u} (vnNat ds) (mkAstZF φ) (vnNat dc) x
        (ZFSet.pair senv cenv)
      let qc := TowerTupleSet.{u} (vnNat ds) (mkAstZF ψ) (vnNat dc) x
        (ZFSet.pair senv cenv)
      have hg : SetSatGuard q (vnNat ds) (mkAstZF (.c φ ψ)) (vnNat dc) x
          (ZFSet.pair senv cenv) senv cenv ds dc :=
        ⟨rfl, rfl, rfl, rfl, hpreS, hpreC⟩
      have hClause := hC q (vnNat ds) (mkAstZF (.c φ ψ)) (vnNat dc) x
        (ZFSet.pair senv cenv) senv cenv (mkAstZF φ) (mkAstZF ψ) qb qc ds dc
        hg rfl rfl rfl
      have hiφ := ihφ hp.1 hnop.1 x senv cenv hpreS hpreC
      have hiψ := ihψ hp.2 hnop.2 x senv cenv hpreS hpreC
      simp only [SecondOrderSetEval]
      exact hClause.trans (and_congr hiφ hiψ)
  | q φ ih =>
      intro hws hno x senv cenv hpreS hpreC
      have hws' : MKFormula.WellScoped (ds + 1) dc φ = true := by
        simpa only [MKFormula.WellScoped] using hws
      have hno' : φ.noTr = true := by
        simpa only [MKFormula.noTr] using hno
      let q := TowerTupleSet.{u} (vnNat ds) (mkAstZF (.q φ)) (vnNat dc) x
        (ZFSet.pair senv cenv)
      have hg : SetSatGuard q (vnNat ds) (mkAstZF (.q φ)) (vnNat dc) x
          (ZFSet.pair senv cenv) senv cenv ds dc :=
        ⟨rfl, rfl, rfl, rfl, hpreS, hpreC⟩
      have hClause := hQ q (vnNat ds) (mkAstZF (.q φ)) (vnNat dc) x
        (ZFSet.pair senv cenv) senv cenv (mkAstZF φ) ds dc hg rfl
      have hex : (∃ (y qc Jc envP envPY : ZFSet.{u}),
          y ∈ U ∧ Jc = vnNat ds ∪ {vnNat ds} ∧
            envP = ZFSet.pair envPY cenv ∧ envPY = ZFSet.pair y senv ∧
            qc = TowerTupleSet.{u} Jc (mkAstZF φ) (vnNat dc) x envP ∧
            S qc) ↔
          ∃ y : ZFSet.{u}, y ∈ U ∧
            SecondOrderSetEval (U := U) φ hws' hno' x
              (pushEnv y (envOfPrefix senv ds)) (envOfPrefix cenv dc) := by
        constructor
        · rintro ⟨y, qc, Jc, envP, envPY, hy, hJc, hEnvP, hEnvPY, hqc, hSqc⟩
          have hJeq : Jc = vnNat (ds + 1) := by
            rw [hJc, ← vnNat_succ ds]
          have hEPeq : envP = ZFSet.pair (ZFSet.pair y senv) cenv := by
            rw [hEnvP, hEnvPY]
          have hSqc' : S (TowerTupleSet.{u} (vnNat (ds + 1))
              (mkAstZF φ) (vnNat dc) x
                (ZFSet.pair (ZFSet.pair y senv) cenv)) := by
            simpa only [hqc, hJeq, hEPeq] using hSqc
          have hi := ih hws' hno' x (ZFSet.pair y senv) cenv
            (envPrefix_pair y hpreS) hpreC
          have hEv := hi.mp hSqc'
          rw [envOfPrefix_pair y senv ds] at hEv
          exact ⟨y, hy, hEv⟩
        · rintro ⟨y, hy, hEv⟩
          refine ⟨y,
            TowerTupleSet.{u} (vnNat (ds + 1)) (mkAstZF φ) (vnNat dc) x
              (ZFSet.pair (ZFSet.pair y senv) cenv),
            vnNat (ds + 1), ZFSet.pair (ZFSet.pair y senv) cenv,
            ZFSet.pair y senv, hy, ?_, rfl, rfl, rfl, ?_⟩
          · exact vnNat_succ ds
          · have hi := ih hws' hno' x (ZFSet.pair y senv) cenv
              (envPrefix_pair y hpreS) hpreC
            apply hi.mpr
            rw [envOfPrefix_pair y senv ds]
            exact hEv
      simp only [SecondOrderSetEval]
      exact hClause.trans hex
  | qc φ ih =>
      intro hws hno x senv cenv hpreS hpreC
      have hws' : MKFormula.WellScoped ds (dc + 1) φ = true := by
        simpa only [MKFormula.WellScoped] using hws
      have hno' : φ.noTr = true := by
        simpa only [MKFormula.noTr] using hno
      let q := TowerTupleSet.{u} (vnNat ds) (mkAstZF (.qc φ)) (vnNat dc) x
        (ZFSet.pair senv cenv)
      have hg : SetSatGuard q (vnNat ds) (mkAstZF (.qc φ)) (vnNat dc) x
          (ZFSet.pair senv cenv) senv cenv ds dc :=
        ⟨rfl, rfl, rfl, rfl, hpreS, hpreC⟩
      have hClause := hQC q (vnNat ds) (mkAstZF (.qc φ)) (vnNat dc) x
        (ZFSet.pair senv cenv) senv cenv (mkAstZF φ) ds dc hg rfl
      have hex : (∃ (X qc dvc envP envCX : ZFSet.{u}),
          X ⊆ U ∧ dvc = vnNat dc ∪ {vnNat dc} ∧
            envP = ZFSet.pair senv envCX ∧ envCX = ZFSet.pair X cenv ∧
            qc = TowerTupleSet.{u} (vnNat ds) (mkAstZF φ) dvc x envP ∧
            S qc) ↔
          ∃ X : ZFSet.{u}, X ∈ ZFSet.powerset U ∧
            SecondOrderSetEval (U := U) φ hws' hno' x
              (envOfPrefix senv ds) (pushEnv X (envOfPrefix cenv dc)) := by
        constructor
        · rintro ⟨X, qc, dvc, envP, envCX, hsub, hdvc, hEnvP, hEnvCX, hqc, hSqc⟩
          have hDeq : dvc = vnNat (dc + 1) := by
            rw [hdvc, ← vnNat_succ dc]
          have hEPeq : envP = ZFSet.pair senv (ZFSet.pair X cenv) := by
            rw [hEnvP, hEnvCX]
          have hSqc' : S (TowerTupleSet.{u} (vnNat ds)
              (mkAstZF φ) (vnNat (dc + 1)) x
                (ZFSet.pair senv (ZFSet.pair X cenv))) := by
            simpa only [hqc, hDeq, hEPeq] using hSqc
          have hi := ih hws' hno' x senv (ZFSet.pair X cenv)
            hpreS (envPrefix_pair X hpreC)
          have hEv := hi.mp hSqc'
          rw [envOfPrefix_pair X cenv dc] at hEv
          exact ⟨X, ZFSet.mem_powerset.mpr hsub, hEv⟩
        · rintro ⟨X, hpow, hEv⟩
          have hsub : X ⊆ U := ZFSet.mem_powerset.mp hpow
          refine ⟨X,
            TowerTupleSet.{u} (vnNat ds) (mkAstZF φ) (vnNat (dc + 1)) x
              (ZFSet.pair senv (ZFSet.pair X cenv)),
            vnNat (dc + 1), ZFSet.pair senv (ZFSet.pair X cenv),
            ZFSet.pair X cenv, hsub, vnNat_succ dc, rfl, rfl, rfl, ?_⟩
          have hi := ih hws' hno' x senv (ZFSet.pair X cenv)
            hpreS (envPrefix_pair X hpreC)
          apply hi.mpr
          rw [envOfPrefix_pair X cenv dc]
          exact hEv
      simp only [SecondOrderSetEval]
      exact hClause.trans hex
  | tr u v =>
      intro hws hno x senv cenv hpreS hpreC
      simp only [MKFormula.noTr] at hno
      cases hno

end SeventhDay
