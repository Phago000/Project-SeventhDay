module

public import SeventhDay

/-! M3 final audit: kernel dependency report for the M1 + M2a + M2b + M3 core
definitions, main theorems, compactness triples, and negative probes. -/

public section

-- M1: RayoV layer and its compactness triple.
#print axioms SeventhDay.RayoV
#print axioms SeventhDay.lt_rayoV_self
#print axioms SeventhDay.rayoV_not_computable
#print axioms SeventhDay.finite_rayoVCandidates
#print axioms SeventhDay.rayoV_le_iff
#print axioms SeventhDay.pred_rayoV_eq_zero_or_mem
#print axioms SeventhDay.lt_rayoV_of_name

-- M2a: mirror hall layer and its compactness triple.
#print axioms SeventhDay.MirrorHier
#print axioms SeventhDay.mirrorHier_step_strict_lt
#print axioms SeventhDay.mirrorHallNumber
#print axioms SeventhDay.rayoV_lt_mirrorHallNumber
#print axioms SeventhDay.finite_mirrorCandidates
#print axioms SeventhDay.mirrorHier_le_iff
#print axioms SeventhDay.pred_mirrorHier_eq_zero_or_mem
#print axioms SeventhDay.lt_mirrorHier_of_name

-- M2a: pure MK layer and its compactness triple.
#print axioms SeventhDay.RayoMK
#print axioms SeventhDay.rayoMK_dominates_mirrorDiag
#print axioms SeventhDay.mirrorHallNumber_lt_rayoMK
#print axioms SeventhDay.finite_rayoMKCandidates
#print axioms SeventhDay.rayoMK_le_iff
#print axioms SeventhDay.pred_rayoMK_eq_zero_or_mem
#print axioms SeventhDay.lt_rayoMK_of_name

-- M2b: MK truth ladder and its compactness triple.
#print axioms SeventhDay.MKHier
#print axioms SeventhDay.mkHier_zero_eq_rayoMK
#print axioms SeventhDay.mkHier_step_strict_lt
#print axioms SeventhDay.mkHier_mono_level
#print axioms SeventhDay.rayoMK_lt_mkHier_one
#print axioms SeventhDay.finite_mkCandidates
#print axioms SeventhDay.mkHier_le_iff
#print axioms SeventhDay.pred_mkHier_eq_zero_or_mem
#print axioms SeventhDay.lt_mkHier_of_name

-- M2b: universe-chain domination.
#print axioms SeventhDay.UniverseChainMKDiag
#print axioms SeventhDay.rayoMK_dominates_pureMK_universe_chain
#print axioms SeventhDay.mkHier_dominates_definable_universe_chain

-- M3: the SeventhDay number module, all public declarations.
#print axioms SeventhDay.SeventhDayFn
#print axioms SeventhDay.seventhDayNumber
#print axioms SeventhDay.lt_mkHier_self
#print axioms SeventhDay.mkHier_iter_mono_of_ge
#print axioms SeventhDay.lt_seventhDayFn_self
#print axioms SeventhDay.seventhDayFn_iter_strict_mono
#print axioms SeventhDay.mkHier_one_lt_seventhDayFn_googol
#print axioms SeventhDay.seventhDayFn_googol_lt_seventhDayNumber
#print axioms SeventhDay.concrete_flagship_chain
#print axioms SeventhDay.iterD
#print axioms SeventhDay.iterGraph
#print axioms SeventhDay.iterInit
#print axioms SeventhDay.iterFinal
#print axioms SeventhDay.iterStep
#print axioms SeventhDay.mkIterTemplate
#print axioms SeventhDay.mkIterTemplate_wellScoped
#print axioms SeventhDay.eval_mkIterTemplate_iff
#print axioms SeventhDay.mkIterFormula
#print axioms SeventhDay.mkIterFormula_wellScoped
#print axioms SeventhDay.mkIterFormula_names
#print axioms SeventhDay.exists_mkIterFormula_len_self
#print axioms SeventhDay.seventhDayFn_dominates_mkHier_iter
#print axioms SeventhDay.seventhDayFn_dominates_rayoMK
#print axioms SeventhDay.seventhDayFn_dominates_rayoV
#print axioms SeventhDay.seventhDayFn_dominates_mirrorHier
#print axioms SeventhDay.seventhDayFn_not_computable
#print axioms SeventhDay.seventhDayNumber_pos

/-! Negative regression probes. -/

example (φ : SeventhDay.MKFormula) :
    ¬ SeventhDay.MKAstLenLe.{0} (SeventhDay.mkAstZF.{0} φ)
        (SeventhDay.vnNat.{0} 0) :=
  SeventhDay.mkAstLenLe_zero_false φ

example : SeventhDay.mkIterTemplate.noTr = false := by decide

example : ¬ (SeventhDay.MKFormula.WellScoped 0 0 SeventhDay.mkIterTemplate = true) := by
  decide

example : ¬ (10 ^ 10 ≤ 0) := by decide

end
