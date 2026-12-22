/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.ClassPrimrec
public import SeventhDay.RayoClass
public import Mathlib.Computability.PartrecCode

/-!
# Representable total computable functions and Rayo domination

The bounded evaluator is totalized to a primitive-recursive function; decoding
its halting bound is represented by a single object-language relation, and
substitution into `binaryFormula` names every total computable value.
-/

@[expose] public section

namespace SeventhDay

universe u

/-- Totalized bounded code evaluation. -/
def evalnCodeNat (c : Nat.Partrec.Code) (p : ℕ) : ℕ :=
  Option.casesOn (Nat.Partrec.Code.evaln (Nat.unpair p).1 c (Nat.unpair p).2) 0 Nat.succ

theorem evalnCodeNat_primrec (c : Nat.Partrec.Code) : Nat.Primrec (evalnCodeNat c) := by
  have h1 : Primrec (fun p : ℕ => (Nat.unpair p).1) := Primrec.fst.comp Primrec.unpair
  have h2 : Primrec (fun p : ℕ => (Nat.unpair p).2) := Primrec.snd.comp Primrec.unpair
  have harg : Primrec (fun p : ℕ => (((Nat.unpair p).1, c), (Nat.unpair p).2)) :=
    Primrec.pair (Primrec.pair h1 (Primrec.const c)) h2
  have ho : Primrec (fun p : ℕ =>
      Nat.Partrec.Code.evaln (Nat.unpair p).1 c (Nat.unpair p).2) :=
    Nat.Partrec.Code.primrec_evaln.comp harg
  have hcases := Primrec.option_casesOn
    (o := fun p : ℕ => Nat.Partrec.Code.evaln (Nat.unpair p).1 c (Nat.unpair p).2)
    (f := fun _ : ℕ => 0) (g := fun (_ : ℕ) (y : ℕ) => Nat.succ y)
    ho (Primrec.const 0) (Primrec.succ.comp₂ Primrec₂.right)
  have hfun : Primrec (evalnCodeNat c) :=
    hcases.of_eq (fun p => by rfl)
  exact Primrec.nat_iff.mp hfun

/-- Relation asserting that a computation bounded by `k` outputs `out`. -/
def partrecRel (Revaln : RelBuilder) (inp out : Var) : Formula :=
  let out3 : Var := liftVar (liftVar (liftVar out))
  .q (.c (isFiniteOrdAt (.b .z))
    (.q (.c (natPairAt (.b (.s .z)) (liftVar (liftVar inp)) (.b .z))
      (.q (.c
        (.c (.m out3 (.b .z))
          (succAt (.b .z) out3))
        (Revaln (.b (.s .z)) (.b .z)))))))

theorem partrecRel_relWellScoped {Revaln : RelBuilder} (hws : RelWellScoped Revaln) :
    RelWellScoped (partrecRel Revaln) := by
  intro d inp out hi ho
  unfold partrecRel
  dsimp only
  apply q_ws_arith
  apply c_ws_arith
  · exact isFiniteOrdAt_wellScoped (by simp [WellScopedVar, Index.toNat])
  · apply q_ws_arith
    apply c_ws_arith
    · exact natPairAt_relWellScoped2
        (by simp [WellScopedVar, Index.toNat])
        (liftVar_wellScoped (liftVar_wellScoped hi))
        (by simp [WellScopedVar, Index.toNat])
    · apply q_ws_arith
      apply c_ws_arith
      · apply c_ws_arith
        · exact m_ws_arith
            (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped ho)))
            (by simp [WellScopedVar, Index.toNat])
        · exact succAt_wellScoped
            (by simp [WellScopedVar, Index.toNat])
            (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped ho)))
      · exact hws
          (by simp [WellScopedVar, Index.toNat])
          (by simp [WellScopedVar, Index.toNat])


private theorem evalnCodeNat_pair_succ_iff (c : Nat.Partrec.Code) (k n z : ℕ) :
    evalnCodeNat c (Nat.pair k n) = Nat.succ z ↔
      Nat.Partrec.Code.evaln k c n = some z := by
  cases h : Nat.Partrec.Code.evaln k c n with
  | none => simp [evalnCodeNat, Nat.unpair_pair, h]
  | some w => simp [evalnCodeNat, Nat.unpair_pair, h]

private theorem evalVar_bound_zero_p {M : Type u} {d : ℕ} (a y : M) (env : Fin d → M)
    {hv : WellScopedVar (d + 1) (.b .z) = true} :
    EvalVar (.b .z) hv a (pushEnv y env) = y :=
  evalVar_zero_any_arith a y env hv

private theorem eval_isFiniteOrdAt_any {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    {h : WellScoped d (isFiniteOrdAt v) = true}
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (isFiniteOrdAt v) h A env ↔
      ∃ m : ℕ, EvalVar v hv A env = vnNat.{u} m := by
  rw [eval_proof_irrel _ _ _ h]
  exact eval_isFiniteOrdAt_iff hv A env

theorem partrecRel_represents
    {Revaln : RelBuilder} {hws : RelWellScoped Revaln}
    {c : Nat.Partrec.Code}
    (hrep : RelRepresents.{u} Revaln hws (evalnCodeNat c))
    {f : ℕ → ℕ} (hc : c.eval = ↑f) :
    RelRepresents.{u} (partrecRel Revaln) (partrecRel_relWellScoped hws) f := by
  intro d i o hi ho A env n hin
  unfold partrecRel
  dsimp only [Eval]
  constructor
  · rintro ⟨k, hkord, p, hpair, y1, hinner⟩
    rcases hinner with ⟨⟨hout, hsucc⟩, hrel⟩
    -- The step bound `k` is a natural number `m`.
    have hkord' : ∃ m : ℕ, k = vnNat.{u} m := by
      rw [eval_isFiniteOrdAt_any (d := d + 1) (v := .b .z)
        (by simp [WellScopedVar, Index.toNat]) A (pushEnv k env)] at hkord
      simpa only [evalVar_bound_zero_p] using hkord
    rcases hkord' with ⟨m, hkm⟩
    -- The encoded input is `Nat.pair m n`.
    have hpair' : p = vnNat.{u} (Nat.pair m n) := by
      have hk2 : (EvalVar (.b (.s .z)) (d := d + 2) (by simp [WellScopedVar, Index.toNat])
          A (pushEnv p (pushEnv k env))) = vnNat.{u} m := by
        rw [evalVar_one_any_arith]; exact hkm
      have hn2 : (EvalVar (liftVar (liftVar i)) (d := d + 2)
          (liftVar_wellScoped (liftVar_wellScoped hi))
          A (pushEnv p (pushEnv k env))) = vnNat.{u} n := by
        rw [evalVar_liftVar (liftVar_wellScoped hi),
          evalVar_liftVar hi]
        exact hin
      have h := (eval_natPairAt_any (d := d + 2) (a := .b (.s .z))
        (b := liftVar (liftVar i)) (o := .b .z)
        (by simp [WellScopedVar, Index.toNat])
        (liftVar_wellScoped (liftVar_wellScoped hi))
        (by simp [WellScopedVar, Index.toNat])
        A (pushEnv p (pushEnv k env)) m n hk2 hn2).mp hpair
      simpa only [evalVar_bound_zero_p] using h
    -- The output is a finite natural that lies below the successor returned by
    -- the bounded evaluator.
    have hout' : (EvalVar o ho A env) ∈ y1 := by
      dsimp only [Eval] at hout
      rw [evalVar_liftVar (liftVar_wellScoped (liftVar_wellScoped ho)),
        evalVar_liftVar (liftVar_wellScoped ho),
        evalVar_liftVar ho,
        evalVar_bound_zero_p] at hout
      exact hout
    have hsucc' : y1 = (EvalVar o ho A env) ∪ {(EvalVar o ho A env)} := by
      rw [eval_succAt_any (d := d + 3)
        (hw := by simp [WellScopedVar, Index.toNat])
        (hv := liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped ho)))
        (A := A) (env := pushEnv y1 (pushEnv p (pushEnv k env)))] at hsucc
      rw [evalVar_liftVar (liftVar_wellScoped (liftVar_wellScoped ho)),
        evalVar_liftVar (liftVar_wellScoped ho),
        evalVar_liftVar ho,
        evalVar_bound_zero_p] at hsucc
      exact hsucc
    -- The bounded evaluator returns the successor of `out`.
    have hpi : WellScopedVar (d + 3) (.b (.s .z)) = true := by
      simp [WellScopedVar, Index.toNat]
    have hzi : WellScopedVar (d + 3) (.b .z) = true := by
      simp [WellScopedVar, Index.toNat]
    have hp_in : (EvalVar (.b (.s .z)) hpi A (pushEnv y1 (pushEnv p (pushEnv k env)))) =
        vnNat.{u} (Nat.pair m n) := by
      rw [evalVar_one_any_arith]; exact hpair'
    have hrel' : (EvalVar (.b .z) hzi A (pushEnv y1 (pushEnv p (pushEnv k env)))) =
        vnNat.{u} (evalnCodeNat c (Nat.pair m n)) := by
      have h := (hrep (d := d + 3) (i := .b (.s .z)) (o := .b .z)
        hpi hzi A (pushEnv y1 (pushEnv p (pushEnv k env))) (Nat.pair m n) hp_in).mp hrel
      simpa only [evalVar_bound_zero_p] using h
    have hy1val : y1 = vnNat.{u} (evalnCodeNat c (Nat.pair m n)) := by
      simpa only [evalVar_bound_zero_p] using hrel'
    have hy_mem : (EvalVar o ho A env) ∈ vnNat.{u} (evalnCodeNat c (Nat.pair m n)) := by
      rw [← hy1val]; exact hout'
    rcases mem_vnNat_iff.mp hy_mem with ⟨j, hjlt, hjval⟩
    have hq : evalnCodeNat c (Nat.pair m n) = j + 1 := by
      apply vnNat_injective
      rw [vnNat_succ, ← hy1val, hsucc', hjval]
    have hevaln : Nat.Partrec.Code.evaln m c n = some j := by
      rw [← evalnCodeNat_pair_succ_iff c m n j]
      exact hq
    have hjf : j = f n := by
      have hmem : j ∈ c.eval n := Nat.Partrec.Code.evaln_sound hevaln
      rw [hc] at hmem
      simpa using hmem
    rw [hjval, hjf]
  · intro hout
    -- Choose a step bound at which the code evaluates to `f n`.
    have hmem : f n ∈ c.eval n := by
      rw [hc]; simp
    rcases Nat.Partrec.Code.evaln_complete.mp hmem with ⟨k0, hk0⟩
    let k : ZFSet.{u} := vnNat.{u} k0
    let p : ZFSet.{u} := vnNat.{u} (Nat.pair k0 n)
    let y1 : ZFSet.{u} := vnNat.{u} (f n + 1)
    have hpi : WellScopedVar (d + 3) (.b (.s .z)) = true := by
      simp [WellScopedVar, Index.toNat]
    have hzi : WellScopedVar (d + 3) (.b .z) = true := by
      simp [WellScopedVar, Index.toNat]
    refine ⟨k, ?_, p, ?_, y1, ?_⟩
    · rw [eval_isFiniteOrdAt_any (d := d + 1) (v := .b .z)
        (by simp [WellScopedVar, Index.toNat]) A (pushEnv k env)]
      refine ⟨k0, ?_⟩
      rw [evalVar_bound_zero_p]
    · rw [eval_natPairAt_any (d := d + 2) (a := .b (.s .z))
        (b := liftVar (liftVar i)) (o := .b .z)
        (ha := by simp [WellScopedVar, Index.toNat])
        (hb := liftVar_wellScoped (liftVar_wellScoped hi))
        (ho := by simp [WellScopedVar, Index.toNat])
        (A := A) (env := pushEnv p (pushEnv k env)) (m := k0) (n := n)]
      · rw [evalVar_bound_zero_p]
      · rw [evalVar_one_any_arith]
      · rw [evalVar_liftVar (liftVar_wellScoped hi),
          evalVar_liftVar hi]
        exact hin
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · dsimp only [Eval]
        rw [evalVar_liftVar (liftVar_wellScoped (liftVar_wellScoped ho)),
          evalVar_liftVar (liftVar_wellScoped ho),
          evalVar_liftVar ho,
          evalVar_bound_zero_p]
        rw [hout]
        exact mem_vnNat_iff.mpr ⟨f n, Nat.lt_succ_self (f n), rfl⟩
      · rw [eval_succAt_any (d := d + 3)
          (hw := by simp [WellScopedVar, Index.toNat])
          (hv := liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped ho)))
          (A := A) (env := pushEnv y1 (pushEnv p (pushEnv k env)))]
        rw [evalVar_liftVar (liftVar_wellScoped (liftVar_wellScoped ho)),
          evalVar_liftVar (liftVar_wellScoped ho),
          evalVar_liftVar ho,
          evalVar_bound_zero_p]
        dsimp only [y1]
        rw [vnNat_succ, hout]
      · have hp_in : (EvalVar (.b (.s .z)) hpi A (pushEnv y1 (pushEnv p (pushEnv k env)))) =
            vnNat.{u} (Nat.pair k0 n) := by
          rw [evalVar_one_any_arith]
        change ClassEval (Revaln (.b (.s .z)) (.b .z)) (hws hpi hzi) A
          (pushEnv y1 (pushEnv p (pushEnv k env)))
        rw [hrep (d := d + 3) (i := .b (.s .z)) (o := .b .z)
          hpi hzi A (pushEnv y1 (pushEnv p (pushEnv k env))) (Nat.pair k0 n) hp_in]
        rw [evalVar_bound_zero_p]
        have hk0' : evalnCodeNat c (Nat.pair k0 n) = f n + 1 := by
          rw [evalnCodeNat_pair_succ_iff c k0 n (f n)]
          exact hk0
        rw [hk0']

/-! ## Uniform computable representability -/

theorem computable_representable (f : ℕ → ℕ) (hf : Computable f) :
    ∃ R : RelBuilder, ∃ hws : RelWellScoped R, RelRepresents.{u} R hws f := by
  have hpart : Nat.Partrec (f : ℕ →. ℕ) := Partrec.nat_iff.mp (Computable.partrec hf)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hpart
  have hprim : Nat.Primrec (evalnCodeNat c) := evalnCodeNat_primrec c
  obtain ⟨R, hws, hrep⟩ := primrec_representable.{u} (evalnCodeNat c) hprim
  exact ⟨partrecRel R, partrecRel_relWellScoped hws,
    partrecRel_represents (hws := hws) hrep hc⟩

theorem exists_log_budget_bound_m1 (C : ℕ) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → C + 2069 * Nat.log2 L ≤ L := by
  have hpow : ∀ m : ℕ, 17 ≤ m → 2069 * m ≤ 2 ^ (m - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
        have hmpos : 0 < m := by omega
        have hrec : 2069 * (m + 1) = 2069 * m + 2069 := by
          rw [Nat.mul_add, Nat.mul_one]
        rw [hrec]
        calc
          2069 * m + 2069 ≤ 2 ^ (m - 1) + 2 ^ (m - 1) := by
            have hbase : 2069 ≤ 2 ^ (m - 1) := by
              have h16 : 2069 ≤ 2 ^ 16 := by decide
              exact h16.trans (Nat.pow_le_pow_right (by decide) (by omega))
            omega
          _ = 2 ^ (m - 1 + 1) := by
            rw [Nat.pow_succ]
            omega
          _ = 2 ^ (m + 1 - 1) := by
            congr 1
            omega
  let L₀ : ℕ := max (2 * C) (2 ^ 17)
  refine ⟨L₀, ?_, ?_⟩
  · have : 1 ≤ 2 ^ 17 := by decide
    exact this.trans (Nat.le_max_right _ _)
  · intro L hL
    have hLC : 2 * C ≤ L := (Nat.le_max_left _ _).trans hL
    have hpowL : 2 ^ 17 ≤ L := (Nat.le_max_right _ _).trans hL
    have hLne : L ≠ 0 := by omega
    have hlog17 : 17 ≤ Nat.log2 L := (Nat.le_log2 hLne).mpr hpowL
    have hlogpow : 2 ^ Nat.log2 L ≤ L :=
      (Nat.le_log2 (k := Nat.log2 L) hLne).mp le_rfl
    have hbound : 2069 * Nat.log2 L ≤ 2 ^ (Nat.log2 L - 1) := hpow _ hlog17
    have hdouble : 2 * (2069 * Nat.log2 L) ≤ L := by
      calc
        2 * (2069 * Nat.log2 L) ≤ 2 * 2 ^ (Nat.log2 L - 1) :=
          Nat.mul_le_mul_left 2 hbound
        _ = 2 ^ (Nat.log2 L - 1 + 1) := by
          rw [Nat.pow_succ]
          omega
        _ = 2 ^ Nat.log2 L := by
          congr 1
          have : 0 < Nat.log2 L := by omega
          omega
        _ ≤ L := hlogpow
    have hC : C ≤ L / 2 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
      omega
    have hlogbudget : 2069 * Nat.log2 L ≤ L / 2 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
      omega
    have hsum : L / 2 + L / 2 ≤ L := by
      have hmod := Nat.div_add_mod L 2
      omega
    omega

private theorem className_bindStep {φ R : Formula} {k m : ℕ}
    (hφ : ClassName.{u} φ k) (hR : WellScoped 1 R = true)
    (hrel : ∀ a : ZFSet.{u}, ClassEval R hR a
      (pushEnv (vnNat.{u} k) Fin.elim0) ↔ a = vnNat.{u} m) :
    ClassName.{u} (bindStep φ R) m := by
  rcases hφ with ⟨hφws, hφeval⟩
  refine ⟨bindStep_wellScoped hφws hR, ?_⟩
  intro x
  change Eval (fun x y : ZFSet.{u} => x ∈ y) (bindStep φ R)
    (bindStep_wellScoped hφws hR) x Fin.elim0 ↔ x = vnNat.{u} m
  rw [eval_bindStep_iff (fun x y : ZFSet.{u} => x ∈ y) hφws hR x]
  constructor
  · rintro ⟨y, hyφ, hyR⟩
    have hyval : y = vnNat.{u} k := (hφeval y).mp hyφ
    rw [hyval] at hyR
    exact (hrel x).mp hyR
  · intro hx
    exact ⟨vnNat.{u} k, (hφeval (vnNat.{u} k)).mpr rfl, (hrel x).mpr hx⟩

theorem rayoV_eventually_dominates_rel
    {R : RelBuilder} {hws : RelWellScoped R} {f : ℕ → ℕ}
    (hrep : RelRepresents.{u} R hws f) :
    ∃ C : ℕ, ∀ n : ℕ, C ≤ n → f n < RayoV.{u} n := by
  let B : ℕ := 68 + (toDepth1 R).len
  obtain ⟨L₀, _, hbudget⟩ := exists_log_budget_bound_m1 B
  refine ⟨L₀, ?_⟩
  intro L hL
  let φ : Formula := bindStep (binaryFormula L) (toDepth1 R)
  have hname : ClassName.{u} φ (f L) := by
    apply className_bindStep (binaryFormula_ClassName L) (toDepth1_valid hws)
    intro a
    exact eval_toDepth1_iff (hws := hws) hrep L a
  have hlen : φ.len ≤ L := by
    have hlenEq : φ.len = bindPotential (binaryFormula L) + (toDepth1 R).len + 2 :=
      bindStep_len_potential _ _
    have hpot := binaryFormula_potential_le L
    have hbud := hbudget L hL
    dsimp only [B] at hbud
    omega
  exact lt_rayoV_of_name hlen hname

theorem rayoV_eventually_dominates_computable
    {f : ℕ → ℕ} (hf : Computable f) :
    ∃ C : ℕ, ∀ n : ℕ, C ≤ n → f n < RayoV.{u} n := by
  rcases computable_representable.{u} f hf with ⟨R, hws, hrep⟩
  exact rayoV_eventually_dominates_rel (hws := hws) hrep

theorem rayoV_not_computable : ¬ Computable (RayoV.{u}) := by
  intro hR
  obtain ⟨C, hC⟩ := rayoV_eventually_dominates_computable hR
  exact (lt_irrefl _) (hC C le_rfl)

end SeventhDay
