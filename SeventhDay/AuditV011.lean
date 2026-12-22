module

public import SeventhDay

/-! v0.1.1 audit: kernel dependency report for every public declaration of
`InternalUniverseChain.lean`, plus a negative probe for the internal naming
restriction. -/

public section

#print axioms SeventhDay.jumpAlphabetSet
#print axioms SeventhDay.mkAlphabetSet
#print axioms SeventhDay.jumpAlphabetSet_card
#print axioms SeventhDay.mkAlphabetSet_card
#print axioms SeventhDay.jumpEncode_mem_alphabet
#print axioms SeventhDay.mkEncode_mem_alphabet
#print axioms SeventhDay.pred_universeChainMKDiag_eq_zero_or_mem
#print axioms SeventhDay.InternalChainName
#print axioms SeventhDay.internalChainName_unique
#print axioms SeventhDay.InternalChainCandidates
#print axioms SeventhDay.finite_internalChainCandidates
#print axioms SeventhDay.InternalUniverseChainMKDiag
#print axioms SeventhDay.lt_internalUniverseChainMKDiag_of_name
#print axioms SeventhDay.internalUniverseChainMKDiag_le_iff
#print axioms SeventhDay.pred_internalUniverseChainMKDiag_eq_zero_or_mem
#print axioms SeventhDay.internalUniverseChainMKDiag_mono_budget
#print axioms SeventhDay.guardInU
#print axioms SeventhDay.guardInU_len
#print axioms SeventhDay.guardInU_wellScoped
#print axioms SeventhDay.guardInU_noTr
#print axioms SeventhDay.internalChainName_to_chainName
#print axioms SeventhDay.internalChainCandidates_subset_shift
#print axioms SeventhDay.internalUniverseChainMKDiag_le_shift
#print axioms SeventhDay.exists_superDiagFormula_shift5_len_self
#print axioms SeventhDay.rayoMK_dominates_pureMK_internal_universe_chain
#print axioms SeventhDay.mkHier_dominates_definable_internal_universe_chain
#print axioms SeventhDay.internalChainName_mem_domain
#print axioms SeventhDay.internalChainName_empty_of_transitive

-- Confirm the external-only counterexample U = {{∅}} cannot internally name 0:
example : ¬ ∃ φ : SeventhDay.MKFormula,
    SeventhDay.InternalChainName.{0} (fun _ => ({{∅}} : ZFSet.{0})) 0 φ 0 := by
  rintro ⟨φ, h⟩
  have hmem := SeventhDay.internalChainName_mem_domain h
  rw [SeventhDay.vnNat_zero, ZFSet.mem_singleton] at hmem
  have h0 : (∅ : ZFSet.{0}) ∈ ({∅} : ZFSet.{0}) := ZFSet.mem_singleton.mpr rfl
  rw [← hmem] at h0
  exact ZFSet.notMem_empty ∅ h0

end
