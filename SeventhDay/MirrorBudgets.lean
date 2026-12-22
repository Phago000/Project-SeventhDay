/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.MirrorSoundness

/-!
# Concrete character budgets for the reverse validator

The tree-recursive length measure avoids the deep list recursion of `List.length`
on large, closed syntax trees.  It gives kernel-checkable concrete budgets for
the validator helpers and the mirror-step template.
-/

@[expose] public section

namespace SeventhDay

universe u

/-- Tree-recursive nine-character formula length. -/
def formulaLenTree : Formula → ℕ
  | .e u v => 1 + (encodeVar u).length + (encodeVar v).length
  | .m u v => 1 + (encodeVar u).length + (encodeVar v).length
  | .n φ => 1 + formulaLenTree φ
  | .c φ ψ => 1 + formulaLenTree φ + formulaLenTree ψ
  | .q φ => 1 + formulaLenTree φ

theorem formulaLenTree_eq_len (φ : Formula) :
    formulaLenTree φ = φ.len := by
  induction φ with
  | e u v =>
      simp only [formulaLenTree, Formula.len, encode, List.length_cons,
        List.length_append]
      omega
  | m u v =>
      simp only [formulaLenTree, Formula.len, encode, List.length_cons,
        List.length_append]
      omega
  | n φ ih =>
      simp only [formulaLenTree, Formula.len, encode, List.length_cons, ih]
      omega
  | c φ ψ ihφ ihψ =>
      simp only [formulaLenTree, Formula.len, encode, List.length_cons,
        List.length_append, ihφ, ihψ]
      omega
  | q φ ih =>
      simp only [formulaLenTree, Formula.len, encode, List.length_cons, ih]
      omega

theorem termLenAt_len :
    (termLenAt (.b .z) (.b (.s .z))).len ≤ 2000 := by
  rw [← formulaLenTree_eq_len]
  decide

theorem binopClauseAt_len :
    (binopClauseAt 5 (.b .z) (.b .z)).len ≤ 6000 := by
  rw [← formulaLenTree_eq_len]
  decide

theorem unopClauseAt_len :
    (unopClauseAt 2 (.b .z) (.b .z) (.b .z)).len ≤ 2000 := by
  rw [← formulaLenTree_eq_len]
  decide

theorem conjClauseAt_len :
    (conjClauseAt (.b .z) (.b .z) (.b .z)).len ≤ 5000 := by
  rw [← formulaLenTree_eq_len]
  decide

theorem astLenLeAt_len :
    (astLenLeAt .x (.b .z)).len ≤ 30000 := by
  rw [← formulaLenTree_eq_len]
  decide

end SeventhDay
