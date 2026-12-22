/-
Copyright (c) 2026 Project SeventhDay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project SeventhDay
-/
module

public import SeventhDay.MirrorBase
public import SeventhDay.MirrorValidator
public import SeventhDay.MirrorSoundness
public import SeventhDay.MirrorBudgets
public import SeventhDay.ClassComputable

/-!
# Mirror-hall jump templates and strict hierarchy

The single level-independent mirror-step formula and the final Hall of Mirrors
theorems.
-/

@[expose] public section

namespace SeventhDay

universe u
/-! ## Mirror-step template and jump semantics -/

theorem jumpEvalWith_toJump_iff (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {d : ℕ} {φ : Formula} (h : WellScoped d φ = true) (a : ZFSet.{u})
    (env : Fin d → ZFSet.{u}) :
    JumpEvalWith trPred (Formula.toJump φ) (toJump_wellScoped h) a env ↔
      Eval (fun x y : ZFSet.{u} => x ∈ y) φ h a env := by
  induction φ generalizing d a env with
  | e u v => rfl
  | m u v => rfl
  | n φ ih =>
      simp only [Formula.toJump, JumpEvalWith, Eval]
      exact not_congr (ih h a env)
  | c φ ψ ihφ ihψ =>
      simp only [WellScoped, Bool.and_eq_true] at h
      simp only [Formula.toJump, JumpEvalWith, Eval]
      exact and_congr (ihφ h.1 a env) (ihψ h.2 a env)
  | q φ ih =>
      simp only [WellScoped] at h
      simp only [Formula.toJump, JumpEvalWith, Eval]
      exact exists_congr (fun y => ih h a (pushEnv y env))

theorem jumpEval_toJump_iff (m : ℕ) {d : ℕ} {φ : Formula}
    (h : WellScoped d φ = true) (a : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    JumpEval m (Formula.toJump φ) (toJump_wellScoped h) a env ↔
      Eval (fun x y : ZFSet.{u} => x ∈ y) φ h a env := by
  cases m with
  | zero => exact jumpEvalWith_toJump_iff _ h a env
  | succ m => exact jumpEvalWith_toJump_iff _ h a env

theorem jumpEval_toJump_any (m : ℕ) {d : ℕ} {φ : Formula}
    (hφ : WellScoped d φ = true)
    {hj : JumpFormula.WellScoped d (Formula.toJump φ) = true}
    (a0 : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    JumpEval m (Formula.toJump φ) hj a0 env ↔
      Eval (fun x y : ZFSet.{u} => x ∈ y) φ hφ a0 env := by
  have heq : hj = toJump_wellScoped hφ := Subsingleton.elim _ _
  rw [heq]
  exact jumpEval_toJump_iff m hφ a0 env
def orJ (φ ψ : JumpFormula) : JumpFormula := .n (.c (.n φ) (.n ψ))

def impJ (φ ψ : JumpFormula) : JumpFormula := .n (.c φ (.n ψ))

def allJ (φ : JumpFormula) : JumpFormula := .n (.q (.n φ))

theorem jump_and_ws {d : ℕ} {φ ψ : JumpFormula}
    (hφ : JumpFormula.WellScoped d φ = true)
    (hψ : JumpFormula.WellScoped d ψ = true) :
    JumpFormula.WellScoped d (.c φ ψ) = true := by
  simp only [JumpFormula.WellScoped, Bool.and_eq_true]
  exact ⟨hφ, hψ⟩

theorem jump_orJ_ws {d : ℕ} {φ ψ : JumpFormula}
    (hφ : JumpFormula.WellScoped d φ = true)
    (hψ : JumpFormula.WellScoped d ψ = true) :
    JumpFormula.WellScoped d (orJ φ ψ) = true := by
  simp only [orJ, JumpFormula.WellScoped, Bool.and_eq_true]
  exact ⟨hφ, hψ⟩

theorem jump_impJ_ws {d : ℕ} {φ ψ : JumpFormula}
    (hφ : JumpFormula.WellScoped d φ = true)
    (hψ : JumpFormula.WellScoped d ψ = true) :
    JumpFormula.WellScoped d (impJ φ ψ) = true := by
  simp only [impJ, JumpFormula.WellScoped, Bool.and_eq_true]
  exact ⟨hφ, hψ⟩

theorem jump_allJ_ws {d : ℕ} {φ : JumpFormula}
    (h : JumpFormula.WellScoped (d + 1) φ = true) :
    JumpFormula.WellScoped d (allJ φ) = true := h

theorem eval_orJ_any {m d : ℕ} {φ ψ : JumpFormula}
    {h : JumpFormula.WellScoped d (orJ φ ψ) = true}
    (a0 : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    JumpEval m (orJ φ ψ) h a0 env ↔
      JumpEval m φ (by
        have hb : JumpFormula.WellScoped d φ = true ∧
            JumpFormula.WellScoped d ψ = true := by
          simpa only [orJ, JumpFormula.WellScoped, Bool.and_eq_true] using h
        exact hb.1) a0 env ∨
      JumpEval m ψ (by
        have hb : JumpFormula.WellScoped d φ = true ∧
            JumpFormula.WellScoped d ψ = true := by
          simpa only [orJ, JumpFormula.WellScoped, Bool.and_eq_true] using h
        exact hb.2) a0 env := by
  cases m <;>
    simp only [JumpEval, orJ, JumpEvalWith]
  all_goals
    constructor
    · intro hn
      apply Classical.byContradiction
      intro hno
      apply hn
      exact ⟨fun hφ => hno (Or.inl hφ), fun hψ => hno (Or.inr hψ)⟩
    · rintro (hφ | hψ) hc
      · exact hc.1 hφ
      · exact hc.2 hψ

theorem eval_impJ_any {m d : ℕ} {φ ψ : JumpFormula}
    {h : JumpFormula.WellScoped d (impJ φ ψ) = true}
    (a0 : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    JumpEval m (impJ φ ψ) h a0 env ↔
      (JumpEval m φ (by
        have hb : JumpFormula.WellScoped d φ = true ∧
            JumpFormula.WellScoped d ψ = true := by
          simpa only [impJ, JumpFormula.WellScoped, Bool.and_eq_true] using h
        exact hb.1) a0 env →
       JumpEval m ψ (by
        have hb : JumpFormula.WellScoped d φ = true ∧
            JumpFormula.WellScoped d ψ = true := by
          simpa only [impJ, JumpFormula.WellScoped, Bool.and_eq_true] using h
        exact hb.2) a0 env) := by
  cases m <;>
    simp only [JumpEval, impJ, JumpEvalWith]
  all_goals
    constructor
    · intro hn hφ
      apply Classical.byContradiction
      intro hψ
      exact hn ⟨hφ, hψ⟩
    · intro himp hc
      exact hc.2 (himp hc.1)

theorem eval_allJ_any {m d : ℕ} {φ : JumpFormula}
    {h : JumpFormula.WellScoped d (allJ φ) = true}
    (a0 : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    JumpEval m (allJ φ) h a0 env ↔
      ∀ y : ZFSet.{u}, JumpEval m φ
        (by simpa only [allJ, JumpFormula.WellScoped] using h) a0 (pushEnv y env) := by
  cases m <;>
    simp only [JumpEval, allJ, JumpEvalWith, not_exists, not_not]

theorem eval_andJ_any {m d : ℕ} {φ ψ : JumpFormula}
    {h : JumpFormula.WellScoped d (.c φ ψ) = true}
    (a0 : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    JumpEval m (.c φ ψ) h a0 env ↔
      JumpEval m φ (by
        have hb : JumpFormula.WellScoped d φ = true ∧
            JumpFormula.WellScoped d ψ = true := by
          simpa only [JumpFormula.WellScoped, Bool.and_eq_true] using h
        exact hb.1) a0 env ∧
      JumpEval m ψ (by
        have hb : JumpFormula.WellScoped d φ = true ∧
            JumpFormula.WellScoped d ψ = true := by
          simpa only [JumpFormula.WellScoped, Bool.and_eq_true] using h
        exact hb.2) a0 env := by
  cases m <;> rfl

theorem eval_qJ_any {m d : ℕ} {φ : JumpFormula}
    {h : JumpFormula.WellScoped d (.q φ) = true}
    (a0 : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    JumpEval m (.q φ) h a0 env ↔
      ∃ y : ZFSet.{u}, JumpEval m φ
        (by simpa only [JumpFormula.WellScoped] using h) a0 (pushEnv y env) := by
  cases m <;> rfl

theorem jumpEval_tr_succ_iff {m d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true)
    {h : JumpFormula.WellScoped d (.tr u v) = true}
    (a0 : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    JumpEval (m + 1) (.tr u v) h a0 env ↔
      ∃ ψ : JumpFormula, ∃ hvalid : validAtLevel m ψ = true,
        EvalVar u hu a0 env = astZF.{u} ψ ∧
        JumpEval m ψ (validAtLevel_wellScoped hvalid) (EvalVar v hv a0 env) Fin.elim0 := by
  dsimp only [JumpEval, JumpEvalWith]
  have hb : WellScopedVar d u = true ∧ WellScopedVar d v = true := by
    simpa only [JumpFormula.WellScoped, Bool.and_eq_true] using h
  apply exists_congr
  intro ψ
  apply exists_congr
  intro hvalid
  constructor
  · rintro ⟨heq, hje⟩
    have hExtU : EvalVar u hb.1 a0 env = EvalVar u hu a0 env :=
      evalVar_irrel_arith hb.1 hu a0 env
    have hExtV : EvalVar v hb.2 a0 env = EvalVar v hv a0 env :=
      evalVar_irrel_arith hb.2 hv a0 env
    rw [hExtU] at heq
    rw [hExtV] at hje
    exact ⟨heq, hje⟩
  · rintro ⟨heq, hje⟩
    have hExtU : EvalVar u hb.1 a0 env = EvalVar u hu a0 env :=
      evalVar_irrel_arith hb.1 hu a0 env
    have hExtV : EvalVar v hb.2 a0 env = EvalVar v hv a0 env :=
      evalVar_irrel_arith hb.2 hv a0 env
    rw [hExtU, hExtV]
    exact ⟨heq, hje⟩
def namedLeBody (nVar kVar : Var) : JumpFormula :=
  .c
    (Formula.toJump (astLenLeAt (.b .z) (liftVar nVar)))
    (.c (.tr (.b .z) (liftVar kVar))
      (allJ (impJ (.tr (.b (.s .z)) (.b .z))
        (.e (.b .z) (liftVar (liftVar kVar))))))

def namedLeAt (nVar kVar : Var) : JumpFormula :=
  .q (namedLeBody nVar kVar)

theorem namedLeAt_wellScoped {d : ℕ} {nVar kVar : Var}
    (hn : WellScopedVar d nVar = true) (hk : WellScopedVar d kVar = true) :
    JumpFormula.WellScoped d (namedLeAt nVar kVar) = true := by
  unfold namedLeAt
  unfold namedLeBody
  apply jump_and_ws
  · exact toJump_wellScoped (astLenLeAt_wellScoped (bound_zero_pair d)
      (liftVar_wellScoped hn))
  apply jump_and_ws
  · simp only [JumpFormula.WellScoped, Bool.and_eq_true]
    exact ⟨bound_zero_pair d, liftVar_wellScoped hk⟩
  apply jump_allJ_ws
  apply jump_impJ_ws
  · simp only [JumpFormula.WellScoped, Bool.and_eq_true]
    exact ⟨bound_one_scoped d, bound_zero_pair (d + 1)⟩
  · simp only [JumpFormula.WellScoped, Bool.and_eq_true]
    exact ⟨bound_zero_pair (d + 1),
      liftVar_wellScoped (liftVar_wellScoped hk)⟩

theorem jumpEval_proof_irrel {m d : ℕ} (φ : JumpFormula)
    (h1 h2 : JumpFormula.WellScoped d φ = true)
    (a0 : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    JumpEval m φ h1 a0 env ↔ JumpEval m φ h2 a0 env := by
  rw [Subsingleton.elim h1 h2]
abbrev mirrorStepTemplateAt (y n : Var) : JumpFormula :=
  .c (Formula.toJump (isFiniteOrdAt y))
    (.q
      (.c (Formula.toJump (isFiniteOrdAt (.b .z)))
        (.c (Formula.toJump (succAt (liftVar y) (.b .z)))
          (.c
            (allJ (impJ
              (Formula.toJump (isFiniteOrdAt (.b .z)))
              (impJ
                (namedLeAt (liftVar (liftVar n)) (.b .z))
                (Formula.toJump (ordLeAt (.b .z) (.b (.s .z)))))))
            (orJ
              (Formula.toJump (zeroAt (.b .z)))
              (namedLeAt (liftVar n) (.b .z)))))))

theorem mirrorStepTemplateAt_wellScoped {d : ℕ} {y n : Var}
    (hy : WellScopedVar d y = true) (hn : WellScopedVar d n = true) :
    JumpFormula.WellScoped d (mirrorStepTemplateAt y n) = true := by
  unfold mirrorStepTemplateAt
  apply jump_and_ws
  · exact toJump_wellScoped (isFiniteOrdAt_wellScoped hy)
  change JumpFormula.WellScoped (d + 1)
    (.c (Formula.toJump (isFiniteOrdAt (.b .z)))
      (.c (Formula.toJump (succAt (liftVar y) (.b .z)))
        (.c
          (allJ (impJ
            (Formula.toJump (isFiniteOrdAt (.b .z)))
            (impJ
              (namedLeAt (liftVar (liftVar n)) (.b .z))
              (Formula.toJump (ordLeAt (.b .z) (.b (.s .z)))))))
          (orJ
            (Formula.toJump (zeroAt (.b .z)))
            (namedLeAt (liftVar n) (.b .z)))))) = true
  apply jump_and_ws
  · exact toJump_wellScoped (isFiniteOrdAt_wellScoped (bound_zero_pair d))
  apply jump_and_ws
  · exact toJump_wellScoped
      (succAt_wellScoped (liftVar_wellScoped hy) (bound_zero_pair d))
  apply jump_and_ws
  · apply jump_allJ_ws
    apply jump_impJ_ws
    · exact toJump_wellScoped
        (isFiniteOrdAt_wellScoped (bound_zero_pair (d + 1)))
    apply jump_impJ_ws
    · exact namedLeAt_wellScoped (liftVar_wellScoped (liftVar_wellScoped hn))
        (bound_zero_pair (d + 1))
    · exact toJump_wellScoped (ordLeAt_wellScoped (bound_zero_pair (d + 1))
        (bound_one_scoped d))
  · apply jump_orJ_ws
    · exact toJump_wellScoped (zeroAt_wellScoped (bound_zero_pair d))
    · exact namedLeAt_wellScoped (liftVar_wellScoped hn) (bound_zero_pair d)

/-- The level-independent mirror-step template, with `n` at bound index zero. -/
abbrev mirrorStepTemplate : JumpFormula := mirrorStepTemplateAt .x (.b .z)

theorem mirrorStepTemplate_wellScoped :
    JumpFormula.WellScoped 1 mirrorStepTemplate = true := by
  unfold mirrorStepTemplate
  exact mirrorStepTemplateAt_wellScoped rfl (bound_zero_pair 0)

/-- Jump-level analogue of `bindStep`, installing a closed nine-character formula. -/
theorem eval_substX_any {M : Type u} (E : M → M → Prop) {d : ℕ} {v : Var}
    {φ : Formula} (hv : WellScopedVar d v = true)
    (hφ : WellScoped 0 φ = true)
    {h : WellScoped d (substX v φ) = true}
    (a : M) (outer : Fin d → M) :
    Eval E (substX v φ) h a outer ↔
      Eval E φ hφ (EvalVar v hv a outer) Fin.elim0 := by
  have hp : h = substX_wellScoped hv hφ := Subsingleton.elim _ _
  rw [hp]
  exact eval_substX_iff E hv hφ a outer
abbrev jumpBindStep (φ : Formula) (R : JumpFormula) : JumpFormula :=
  .q (.c (Formula.toJump (substX (.b .z) φ)) R)

theorem jumpBindStep_wellScoped {φ : Formula} {R : JumpFormula}
    (hφ : WellScoped 0 φ = true) (hR : JumpFormula.WellScoped 1 R = true) :
    JumpFormula.WellScoped 0 (jumpBindStep φ R) = true := by
  unfold jumpBindStep
  change JumpFormula.WellScoped 1
    (.c (Formula.toJump (substX (.b .z) φ)) R) = true
  apply jump_and_ws
  · exact toJump_wellScoped (substX_wellScoped (bound_zero_pair 0) hφ)
  · exact hR

/-- The single level-independent formula simulating one strict mirror-hall step. -/
abbrev mirrorStepFormula (n : ℕ) : JumpFormula :=
  jumpBindStep (binaryFormula n) mirrorStepTemplate

theorem mirrorStepFormula_wellScoped (n : ℕ) :
    JumpFormula.WellScoped 0 (mirrorStepFormula n) = true := by
  unfold mirrorStepFormula
  exact jumpBindStep_wellScoped (binaryFormula_wellScoped n)
    mirrorStepTemplate_wellScoped

private theorem jumpEval_e_succ_iff {m d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true)
    {h : JumpFormula.WellScoped d (.e u v) = true}
    (a0 : ZFSet.{u}) (env : Fin d → ZFSet.{u}) :
    JumpEval (m + 1) (.e u v) h a0 env ↔
      EvalVar u hu a0 env = EvalVar v hv a0 env := by
  dsimp only [JumpEval, JumpEvalWith]
  rw [evalVar_irrel_arith _ hu, evalVar_irrel_arith _ hv]

theorem eval_astLenLeAt_nat_any {d : ℕ} {aVar nVar : Var}
    (ha : WellScopedVar d aVar = true) (hn : WellScopedVar d nVar = true)
    {h : WellScoped d (astLenLeAt aVar nVar) = true}
    (A : ZFSet.{u}) (env : Fin d → ZFSet.{u}) {n0 : ℕ}
    (hnv : EvalVar nVar hn A env = vnNat.{u} n0) :
    Eval (fun x y : ZFSet.{u} => x ∈ y) (astLenLeAt aVar nVar) h A env ↔
      AstLenLeTable.{u} (EvalVar aVar ha A env) n0 := by
  have hp : h = astLenLeAt_wellScoped ha hn := Subsingleton.elim _ _
  rw [hp]
  exact eval_astLenLeAt_nat_iff ha hn A env hnv
private theorem eval_namedLeAt_iff {d : ℕ} {nVar kVar : Var}
    (hn : WellScopedVar d nVar = true) (hk : WellScopedVar d kVar = true)
    (m n0 k0 : ℕ) (A : ZFSet.{u}) (env : Fin d → ZFSet.{u})
    (hnv : EvalVar nVar hn A env = vnNat.{u} n0)
    (hkv : EvalVar kVar hk A env = vnNat.{u} k0) :
    JumpEval (m + 1) (namedLeAt nVar kVar)
        (namedLeAt_wellScoped hn hk) A env ↔
      k0 ∈ MirrorCandidates.{u} m n0 := by
  let hQ : JumpFormula.WellScoped d (.q (namedLeBody nVar kVar)) = true := by
    simpa only [namedLeAt] using namedLeAt_wellScoped hn hk
  unfold namedLeAt
  change JumpEval (m + 1) (.q (namedLeBody nVar kVar)) hQ A env ↔
    k0 ∈ MirrorCandidates.{u} m n0
  rw [eval_qJ_any (m := m + 1) (h := hQ) A env]
  constructor
  · rintro ⟨aVal, hbody⟩
    unfold namedLeBody at hbody
    rcases (eval_andJ_any (m := m + 1) A (pushEnv aVal env)).mp hbody with
      ⟨hLen, hrest⟩
    rcases (eval_andJ_any (m := m + 1) A (pushEnv aVal env)).mp hrest with
      ⟨hTr, hUniq⟩
    have hF0 : EvalVar (.b .z) (bound_zero_pair d) A (pushEnv aVal env) = aVal :=
      evalVar_zero_any_arith A aVal env _
    have hnv1 : EvalVar (liftVar nVar) (liftVar_wellScoped hn) A (pushEnv aVal env) =
        vnNat.{u} n0 := by
      rw [evalVar_liftVar hn A aVal env, hnv]
    rw [jumpEval_toJump_any (m := m + 1)
      (hφ := astLenLeAt_wellScoped (bound_zero_pair d) (liftVar_wellScoped hn))
      A (pushEnv aVal env)] at hLen
    rw [eval_astLenLeAt_nat_any (bound_zero_pair d) (liftVar_wellScoped hn)
      A (pushEnv aVal env) hnv1, hF0] at hLen
    have htrEval := (jumpEval_tr_succ_iff (bound_zero_pair d)
      (liftVar_wellScoped hk) A (pushEnv aVal env)).mp hTr
    rw [hF0, evalVar_liftVar hk A aVal env, hkv] at htrEval
    rw [eval_allJ_any (m := m + 1) A (pushEnv aVal env)] at hUniq
    have hUniqTr : ∀ zVal : ZFSet.{u},
        (∃ ψ : JumpFormula, ∃ hvalid : validAtLevel m ψ = true,
          aVal = astZF.{u} ψ ∧
            JumpEval m ψ (validAtLevel_wellScoped hvalid) zVal Fin.elim0) →
          zVal = vnNat.{u} k0 := by
      intro zVal htr
      have hzImp := hUniq zVal
      rw [eval_impJ_any (m := m + 1) A (pushEnv zVal (pushEnv aVal env))] at hzImp
      let E2 : Fin (d + 2) → ZFSet.{u} := pushEnv zVal (pushEnv aVal env)
      have he := hzImp (by
        apply (jumpEval_tr_succ_iff (bound_one_scoped d)
          (bound_zero_pair (d + 1)) A E2).mpr
        rw [evalVar_one_any_arith A zVal aVal env _,
          evalVar_zero_any_arith A zVal (pushEnv aVal env) _]
        exact htr)
      rw [jumpEval_e_succ_iff (bound_zero_pair (d + 1))
        (liftVar_wellScoped (liftVar_wellScoped hk)) A E2] at he
      rw [evalVar_zero_any_arith,
        evalVar_lift2_any_arith hk _ A aVal zVal env, hkv] at he
      exact he
    rcases astLenLeTable_exists_ast hLen with ⟨φ, hφa, hφlen⟩
    rcases htrEval with ⟨ψ, hvalidψ, hψa, hψk⟩
    have hψφ : ψ = φ := astZF_injective (hψa.symm.trans hφa)
    subst ψ
    refine ⟨φ, hφlen, hvalidψ, ?_⟩
    intro z
    constructor
    · intro hz
      exact hUniqTr z ⟨φ, hvalidψ, hφa, hz⟩
    · intro hz
      subst z
      exact hψk
  · rintro ⟨φ, hφlen, hvalid, htruth⟩
    apply (eval_qJ_any (m := m + 1) (h := hQ) A env).mpr
    refine ⟨astZF.{u} φ, ?_⟩
    have hC : JumpFormula.WellScoped (d + 1) (namedLeBody nVar kVar) = true := by
      change JumpFormula.WellScoped d (.q (namedLeBody nVar kVar)) = true
      exact hQ
    change JumpEval (m + 1) (namedLeBody nVar kVar) hC A
      (pushEnv (astZF.{u} φ) env)
    unfold namedLeBody
    have hC' : JumpFormula.WellScoped (d + 1)
        (.c (Formula.toJump (astLenLeAt (.b .z) (liftVar nVar)))
          (.c (.tr (.b .z) (liftVar kVar))
            (allJ (impJ (.tr (.b (.s .z)) (.b .z))
              (.e (.b .z) (liftVar (liftVar kVar))))))) = true := by
      simpa only [namedLeBody] using hC
    change JumpEval (m + 1)
      (.c (Formula.toJump (astLenLeAt (.b .z) (liftVar nVar)))
        (.c (.tr (.b .z) (liftVar kVar))
          (allJ (impJ (.tr (.b (.s .z)) (.b .z))
            (.e (.b .z) (liftVar (liftVar kVar)))))))
      hC' A (pushEnv (astZF.{u} φ) env)
    rw [eval_andJ_any (m := m + 1) A (pushEnv (astZF.{u} φ) env)]
    constructor
    · apply (jumpEval_toJump_any (m := m + 1)
        (hφ := astLenLeAt_wellScoped (bound_zero_pair d) (liftVar_wellScoped hn))
        A (pushEnv (astZF.{u} φ) env)).mpr
      have hnv1 : EvalVar (liftVar nVar) (liftVar_wellScoped hn) A
          (pushEnv (astZF.{u} φ) env) = vnNat.{u} n0 := by
        rw [evalVar_liftVar hn A (astZF.{u} φ) env, hnv]
      rw [eval_astLenLeAt_nat_any (bound_zero_pair d) (liftVar_wellScoped hn)
        A (pushEnv (astZF.{u} φ) env) hnv1, evalVar_zero_any_arith]
      exact astLenLeTable_complete hφlen
    · rw [eval_andJ_any (m := m + 1) A (pushEnv (astZF.{u} φ) env)]
      constructor
      · rw [jumpEval_tr_succ_iff (bound_zero_pair d) (liftVar_wellScoped hk)
          A (pushEnv (astZF.{u} φ) env)]
        refine ⟨φ, hvalid, rfl, ?_⟩
        rw [evalVar_liftVar hk A (astZF.{u} φ) env, hkv]
        exact (htruth (vnNat.{u} k0)).mpr rfl
      · rw [eval_allJ_any (m := m + 1) A (pushEnv (astZF.{u} φ) env)]
        intro zVal
        rw [eval_impJ_any (m := m + 1) A
          (pushEnv zVal (pushEnv (astZF.{u} φ) env))]
        intro htr
        let E2 : Fin (d + 2) → ZFSet.{u} :=
          pushEnv zVal (pushEnv (astZF.{u} φ) env)
        have htr' := (jumpEval_tr_succ_iff (bound_one_scoped d)
          (bound_zero_pair (d + 1)) A E2).mp htr
        have h1v : EvalVar (.b (.s .z)) (bound_one_scoped d) A E2 = astZF.{u} φ :=
          evalVar_one_any_arith A zVal (astZF.{u} φ) env _
        have h0v : EvalVar (.b .z) (bound_zero_pair (d + 1)) A E2 = zVal :=
          evalVar_zero_any_arith A zVal (pushEnv (astZF.{u} φ) env) _
        rw [h1v, h0v] at htr'
        rcases htr' with ⟨ψ, hvalidψ, hψa, hψz⟩
        have hφψ : φ = ψ := astZF_injective hψa
        subst ψ
        have hzeq : zVal = vnNat.{u} k0 := (htruth zVal).mp hψz
        apply (jumpEval_e_succ_iff (bound_zero_pair (d + 1))
          (liftVar_wellScoped (liftVar_wellScoped hk)) A E2).mpr
        rw [evalVar_zero_any_arith,
          evalVar_lift2_any_arith hk _ A (astZF.{u} φ) zVal env, hkv]
        exact hzeq

private theorem eval_mirrorStepTemplateAt_forward {d : ℕ} {y n : Var}
    (hy : WellScopedVar d y = true) (hn : WellScopedVar d n = true)
    (m n0 : ℕ) (A : ZFSet.{u}) (env : Fin d → ZFSet.{u})
    (hnv : EvalVar n hn A env = vnNat.{u} n0) :
    JumpEval (m + 1) (mirrorStepTemplateAt y n)
        (mirrorStepTemplateAt_wellScoped hy hn) A env →
      EvalVar y hy A env = vnNat.{u} (MirrorHier.{u} m n0) := by
  unfold mirrorStepTemplateAt
  rw [eval_andJ_any (m := m + 1) A env]
  rintro ⟨hyFin, hQ⟩
  have hyFin' : Eval (fun x y : ZFSet.{u} => x ∈ y) (isFiniteOrdAt y)
      (isFiniteOrdAt_wellScoped hy) A env :=
    (jumpEval_toJump_any (m + 1) (isFiniteOrdAt_wellScoped hy) A env).mp hyFin
  rcases (eval_isFiniteOrdAt_any hy A env).mp hyFin' with ⟨y0, hy0⟩
  rcases (eval_qJ_any (m := m + 1) A env).mp hQ with ⟨MVal, hBot⟩
  rcases (eval_andJ_any (m := m + 1) A (pushEnv MVal env)).mp hBot with
    ⟨hMFin, hrest1⟩
  rcases (eval_andJ_any (m := m + 1) A (pushEnv MVal env)).mp hrest1 with
    ⟨hSucc, hrest2⟩
  rcases (eval_andJ_any (m := m + 1) A (pushEnv MVal env)).mp hrest2 with
    ⟨hAll, hLast⟩
  have hMFin' : Eval (fun x y : ZFSet.{u} => x ∈ y) (isFiniteOrdAt (.b .z))
      (isFiniteOrdAt_wellScoped (bound_zero_pair d)) A (pushEnv MVal env) :=
    (jumpEval_toJump_any (m + 1)
      (isFiniteOrdAt_wellScoped (bound_zero_pair d)) A (pushEnv MVal env)).mp hMFin
  rcases (eval_isFiniteOrdAt_any (bound_zero_pair d) A
    (pushEnv MVal env)).mp hMFin' with ⟨m0, hMValEq⟩
  rw [evalVar_zero_any_arith] at hMValEq
  subst MVal
  have hLiftY : EvalVar (liftVar y) (liftVar_wellScoped hy) A
      (pushEnv (vnNat.{u} m0) env) = vnNat.{u} y0 := by
    rw [evalVar_liftVar hy A (vnNat.{u} m0) env]
    exact hy0
  have hMVal : EvalVar (.b .z) (bound_zero_pair d) A
      (pushEnv (vnNat.{u} m0) env) = vnNat.{u} m0 :=
    evalVar_zero_any_arith A (vnNat.{u} m0) env _
  have hSucc' : Eval (fun x y : ZFSet.{u} => x ∈ y)
      (succAt (liftVar y) (.b .z))
      (succAt_wellScoped (liftVar_wellScoped hy) (bound_zero_pair d)) A
      (pushEnv (vnNat.{u} m0) env) :=
    (jumpEval_toJump_any (m + 1)
      (succAt_wellScoped (liftVar_wellScoped hy) (bound_zero_pair d)) A
      (pushEnv (vnNat.{u} m0) env)).mp hSucc
  have hsuccVal := (eval_succAt_any (liftVar_wellScoped hy) (bound_zero_pair d) A
    (pushEnv (vnNat.{u} m0) env)).mp hSucc'
  rw [hLiftY, hMVal, ← vnNat_succ] at hsuccVal
  have hySucc : y0 = m0 + 1 := vnNat_injective hsuccVal
  rw [eval_allJ_any (m := m + 1) A (pushEnv (vnNat.{u} m0) env)] at hAll
  have hAllBound : ∀ k0 : ℕ, k0 ∈ MirrorCandidates.{u} m n0 → k0 ≤ m0 := by
    intro k0 hk0
    let E2 : Fin (d + 2) → ZFSet.{u} :=
      pushEnv (vnNat.{u} k0) (pushEnv (vnNat.{u} m0) env)
    have hkImp := hAll (vnNat.{u} k0)
    rw [eval_impJ_any (m := m + 1) A E2] at hkImp
    have hkFin : JumpEval (m + 1) (Formula.toJump (isFiniteOrdAt (.b .z)))
        (toJump_wellScoped (isFiniteOrdAt_wellScoped
          (bound_zero_pair (d + 1)))) A E2 := by
      apply (jumpEval_toJump_any (m := m + 1)
        (hφ := isFiniteOrdAt_wellScoped (bound_zero_pair (d + 1))) A E2).mpr
      apply (eval_isFiniteOrdAt_any (bound_zero_pair (d + 1)) A E2).mpr
      refine ⟨k0, ?_⟩
      rw [evalVar_zero_any_arith]
    have hkNamed := hkImp hkFin
    rw [eval_impJ_any (m := m + 1) A E2] at hkNamed
    have hnv2 : EvalVar (liftVar (liftVar n))
        (liftVar_wellScoped (liftVar_wellScoped hn)) A E2 = vnNat.{u} n0 := by
      rw [evalVar_lift2_any_arith hn _ A (vnNat.{u} m0) (vnNat.{u} k0) env]
      exact hnv
    have hkv2 : EvalVar (.b .z) (bound_zero_pair (d + 1)) A E2 = vnNat.{u} k0 := by
      rw [evalVar_zero_any_arith]
    have hNamedTrue : JumpEval (m + 1)
        (namedLeAt (liftVar (liftVar n)) (.b .z))
        (namedLeAt_wellScoped (liftVar_wellScoped (liftVar_wellScoped hn))
          (bound_zero_pair (d + 1))) A E2 :=
      (eval_namedLeAt_iff (liftVar_wellScoped (liftVar_wellScoped hn))
        (bound_zero_pair (d + 1)) m n0 k0 A E2 hnv2 hkv2).mpr hk0
    have hkOrd := hkNamed hNamedTrue
    have hkOrd' : Eval (fun x y : ZFSet.{u} => x ∈ y)
        (ordLeAt (.b .z) (.b (.s .z)))
        (ordLeAt_wellScoped (bound_zero_pair (d + 1)) (bound_one_scoped d)) A E2 :=
      (jumpEval_toJump_any (m + 1)
        (ordLeAt_wellScoped (bound_zero_pair (d + 1)) (bound_one_scoped d)) A E2).mp hkOrd
    have hkv : EvalVar (.b .z) (bound_zero_pair (d + 1)) A E2 = vnNat.{u} k0 := by
      rw [evalVar_zero_any_arith]
    have hMv : EvalVar (.b (.s .z)) (bound_one_scoped d) A E2 = vnNat.{u} m0 :=
      evalVar_one_any_arith A (vnNat.{u} k0) (vnNat.{u} m0) env _
    exact (eval_ordLeAt_nat_iff (bound_zero_pair (d + 1)) (bound_one_scoped d)
      A E2 hkv hMv).mp hkOrd'
  have hLast' := (eval_orJ_any (m := m + 1) A (pushEnv (vnNat.{u} m0) env)).mp hLast
  have hMax : m0 = 0 ∨ m0 ∈ MirrorCandidates.{u} m n0 := by
    rcases hLast' with hz | hnamed
    · left
      have hzEval : Eval (fun x y : ZFSet.{u} => x ∈ y) (zeroAt (.b .z))
          (zeroAt_wellScoped (bound_zero_pair d)) A (pushEnv (vnNat.{u} m0) env) :=
        (jumpEval_toJump_any (m + 1)
          (zeroAt_wellScoped (bound_zero_pair d)) A (pushEnv (vnNat.{u} m0) env)).mp hz
      have hzVal := (eval_zeroAt_any (bound_zero_pair d) A
        (pushEnv (vnNat.{u} m0) env)).mp hzEval
      rw [evalVar_zero_any_arith] at hzVal
      apply vnNat_injective
      rw [hzVal, ← vnNat_zero]
    · right
      have hnv1 : EvalVar (liftVar n) (liftVar_wellScoped hn) A
          (pushEnv (vnNat.{u} m0) env) = vnNat.{u} n0 := by
        rw [evalVar_liftVar hn A (vnNat.{u} m0) env]
        exact hnv
      have hkv1 : EvalVar (.b .z) (bound_zero_pair d) A
          (pushEnv (vnNat.{u} m0) env) = vnNat.{u} m0 :=
        evalVar_zero_any_arith A (vnNat.{u} m0) env _
      exact (eval_namedLeAt_iff (liftVar_wellScoped hn) (bound_zero_pair d)
        m n0 m0 A (pushEnv (vnNat.{u} m0) env) hnv1 hkv1).mp hnamed
  have hSup : sSup (insert 0 (MirrorCandidates.{u} m n0)) = m0 := by
    apply le_antisymm
    · apply csSup_le (mirrorSet_nonempty m n0)
      intro a ha
      rcases ha with rfl | haC
      · omega
      · exact hAllBound a haC
    · rcases hMax with h0 | hm
      · rw [h0]
        exact le_csSup (mirrorSet_bddAbove m n0) (Set.mem_insert 0 _)
      · exact le_csSup (mirrorSet_bddAbove m n0) (Set.mem_insert_of_mem 0 hm)
  rw [hy0]
  have hyFinal : y0 = 1 + m0 := by omega
  rw [hyFinal]
  unfold MirrorHier
  rw [hSup]

private theorem eval_mirrorStepTemplateAt_complete {d : ℕ} {y n : Var}
    (hy : WellScopedVar d y = true) (hn : WellScopedVar d n = true)
    (m n0 : ℕ) (A : ZFSet.{u}) (env : Fin d → ZFSet.{u})
    (hnv : EvalVar n hn A env = vnNat.{u} n0)
    (hyVal : EvalVar y hy A env = vnNat.{u} (MirrorHier.{u} m n0)) :
    JumpEval (m + 1) (mirrorStepTemplateAt y n)
      (mirrorStepTemplateAt_wellScoped hy hn) A env := by
  unfold mirrorStepTemplateAt
  rw [eval_andJ_any (m := m + 1) A env]
  constructor
  · apply (jumpEval_toJump_any (m := m + 1)
      (hφ := isFiniteOrdAt_wellScoped hy) A env).mpr
    apply (eval_isFiniteOrdAt_any hy A env).mpr
    exact ⟨MirrorHier.{u} m n0, hyVal⟩
  · let C := MirrorCandidates.{u} m n0
    let S := insert 0 C
    let smax := sSup S
    have hSnon : S.Nonempty := mirrorSet_nonempty m n0
    have hSbd : BddAbove S := mirrorSet_bddAbove m n0
    have hSmaxMem : smax ∈ S := Nat.sSup_mem hSnon hSbd
    have hMaxBound : ∀ a ∈ C, a ≤ smax := fun a ha =>
      le_csSup hSbd (Set.mem_insert_of_mem 0 ha)
    let E1 : Fin (d + 1) → ZFSet.{u} := pushEnv (vnNat.{u} smax) env
    rw [eval_qJ_any (m := m + 1) A env]
    refine ⟨vnNat.{u} smax, ?_⟩
    have hMfin : JumpFormula.WellScoped (d + 1)
        (Formula.toJump (isFiniteOrdAt (.b .z))) = true :=
      toJump_wellScoped (isFiniteOrdAt_wellScoped (bound_zero_pair d))
    have hMsucc : JumpFormula.WellScoped (d + 1)
        (Formula.toJump (succAt (liftVar y) (.b .z))) = true :=
      toJump_wellScoped (succAt_wellScoped (liftVar_wellScoped hy)
        (bound_zero_pair d))
    have hKFin : JumpFormula.WellScoped (d + 2)
        (Formula.toJump (isFiniteOrdAt (.b .z))) = true :=
      toJump_wellScoped (isFiniteOrdAt_wellScoped (bound_zero_pair (d + 1)))
    have hKNamed : JumpFormula.WellScoped (d + 2)
        (namedLeAt (liftVar (liftVar n)) (.b .z)) = true :=
      namedLeAt_wellScoped (liftVar_wellScoped (liftVar_wellScoped hn))
        (bound_zero_pair (d + 1))
    have hKOrd : JumpFormula.WellScoped (d + 2)
        (Formula.toJump (ordLeAt (.b .z) (.b (.s .z)))) = true :=
      toJump_wellScoped (ordLeAt_wellScoped (bound_zero_pair (d + 1))
        (bound_one_scoped d))
    have hMall : JumpFormula.WellScoped (d + 1)
        (allJ (impJ (Formula.toJump (isFiniteOrdAt (.b .z)))
          (impJ (namedLeAt (liftVar (liftVar n)) (.b .z))
            (Formula.toJump (ordLeAt (.b .z) (.b (.s .z))))))) = true :=
      jump_allJ_ws (jump_impJ_ws hKFin (jump_impJ_ws hKNamed hKOrd))
    have hMlast : JumpFormula.WellScoped (d + 1)
        (orJ (Formula.toJump (zeroAt (.b .z)))
          (namedLeAt (liftVar n) (.b .z))) = true :=
      jump_orJ_ws (toJump_wellScoped (zeroAt_wellScoped (bound_zero_pair d)))
        (namedLeAt_wellScoped (liftVar_wellScoped hn) (bound_zero_pair d))
    have hM : JumpFormula.WellScoped (d + 1)
        (.c (Formula.toJump (isFiniteOrdAt (.b .z)))
          (.c (Formula.toJump (succAt (liftVar y) (.b .z)))
            (.c
              (allJ (impJ (Formula.toJump (isFiniteOrdAt (.b .z)))
                (impJ (namedLeAt (liftVar (liftVar n)) (.b .z))
                  (Formula.toJump (ordLeAt (.b .z) (.b (.s .z)))))))
              (orJ (Formula.toJump (zeroAt (.b .z)))
                (namedLeAt (liftVar n) (.b .z)))))) = true :=
      jump_and_ws hMfin (jump_and_ws hMsucc (jump_and_ws hMall hMlast))
    change JumpEval (m + 1)
      (.c (Formula.toJump (isFiniteOrdAt (.b .z)))
        (.c (Formula.toJump (succAt (liftVar y) (.b .z)))
          (.c
            (allJ (impJ (Formula.toJump (isFiniteOrdAt (.b .z)))
              (impJ (namedLeAt (liftVar (liftVar n)) (.b .z))
                (Formula.toJump (ordLeAt (.b .z) (.b (.s .z)))))))
            (orJ (Formula.toJump (zeroAt (.b .z)))
              (namedLeAt (liftVar n) (.b .z)))))) hM A E1
    rw [eval_andJ_any (m := m + 1) A E1]
    constructor
    · apply (jumpEval_toJump_any (m := m + 1)
        (hφ := isFiniteOrdAt_wellScoped (bound_zero_pair d)) A E1).mpr
      apply (eval_isFiniteOrdAt_any (bound_zero_pair d) A E1).mpr
      exact ⟨smax, by rw [evalVar_zero_any_arith]⟩
    · rw [eval_andJ_any (m := m + 1) A E1]
      constructor
      · apply (jumpEval_toJump_any (m := m + 1)
          (hφ := succAt_wellScoped (liftVar_wellScoped hy)
            (bound_zero_pair d)) A E1).mpr
        apply (eval_succAt_any (liftVar_wellScoped hy) (bound_zero_pair d) A E1).mpr
        rw [evalVar_liftVar hy A (vnNat.{u} smax) env, hyVal,
          evalVar_zero_any_arith]
        unfold MirrorHier
        rw [← vnNat_succ]
        congr 1
        dsimp only [smax, S, C]
        omega
      · rw [eval_andJ_any (m := m + 1) A E1]
        constructor
        · rw [eval_allJ_any (m := m + 1) A E1]
          intro kVal
          let E2 : Fin (d + 2) → ZFSet.{u} :=
            pushEnv kVal (pushEnv (vnNat.{u} smax) env)
          rw [eval_impJ_any (m := m + 1) A E2]
          intro hkFinJump
          rw [eval_impJ_any (m := m + 1) A E2]
          intro hkNamedJump
          have hkFinEval : Eval (fun x y : ZFSet.{u} => x ∈ y)
              (isFiniteOrdAt (.b .z))
              (isFiniteOrdAt_wellScoped (bound_zero_pair (d + 1))) A E2 :=
            (jumpEval_toJump_any (m := m + 1)
              (hφ := isFiniteOrdAt_wellScoped (bound_zero_pair (d + 1))) A E2).mp hkFinJump
          rcases (eval_isFiniteOrdAt_any (bound_zero_pair (d + 1)) A E2).mp
            hkFinEval with ⟨k0, hk0⟩
          rw [evalVar_zero_any_arith] at hk0
          have hkv2 : EvalVar (.b .z) (bound_zero_pair (d + 1)) A E2 =
              vnNat.{u} k0 := by
            rw [evalVar_zero_any_arith]
            exact hk0
          have hnv2 : EvalVar (liftVar (liftVar n))
              (liftVar_wellScoped (liftVar_wellScoped hn)) A E2 = vnNat.{u} n0 := by
            rw [evalVar_lift2_any_arith hn _ A (vnNat.{u} smax) kVal env]
            exact hnv
          have hkMem : k0 ∈ C :=
            (eval_namedLeAt_iff (liftVar_wellScoped (liftVar_wellScoped hn))
              (bound_zero_pair (d + 1)) m n0 k0 A E2 hnv2 hkv2).mp hkNamedJump
          have hkLe : k0 ≤ smax := hMaxBound k0 hkMem
          apply (jumpEval_toJump_any (m := m + 1)
            (hφ := ordLeAt_wellScoped (bound_zero_pair (d + 1))
              (bound_one_scoped d)) A E2).mpr
          have hMv : EvalVar (.b (.s .z)) (bound_one_scoped d) A E2 =
              vnNat.{u} smax :=
            evalVar_one_any_arith A kVal (vnNat.{u} smax) env _
          exact (eval_ordLeAt_nat_iff (bound_zero_pair (d + 1))
            (bound_one_scoped d) A E2 hkv2 hMv).mpr hkLe
        · rw [eval_orJ_any (m := m + 1) A E1]
          rcases hSmaxMem with hzero | hmem
          · left
            apply (jumpEval_toJump_any (m := m + 1)
              (hφ := zeroAt_wellScoped (bound_zero_pair d)) A E1).mpr
            apply (eval_zeroAt_any (bound_zero_pair d) A E1).mpr
            rw [evalVar_zero_any_arith]
            rw [show smax = 0 from hzero, vnNat_zero]
          · right
            have hnv1 : EvalVar (liftVar n) (liftVar_wellScoped hn) A E1 =
                vnNat.{u} n0 := by
              rw [evalVar_liftVar hn A (vnNat.{u} smax) env]
              exact hnv
            have hkv1 : EvalVar (.b .z) (bound_zero_pair d) A E1 =
                vnNat.{u} smax := by
              rw [evalVar_zero_any_arith]
            exact (eval_namedLeAt_iff (liftVar_wellScoped hn)
              (bound_zero_pair d) m n0 smax A E1 hnv1 hkv1).mpr hmem

theorem eval_jumpBindStep_iff {L : ℕ} {φ : Formula} {R : JumpFormula}
    (hφ : WellScoped 0 φ = true)
    (hR : JumpFormula.WellScoped 1 R = true)
    {h : JumpFormula.WellScoped 0 (jumpBindStep φ R) = true}
    (a0 : ZFSet.{u}) :
    JumpEval L (jumpBindStep φ R) h a0 Fin.elim0 ↔
      ∃ old : ZFSet.{u}, Eval (fun x y : ZFSet.{u} => x ∈ y) φ hφ old Fin.elim0 ∧
        JumpEval L R hR a0 (pushEnv old Fin.elim0) := by
  have hQ : JumpFormula.WellScoped 0
      (.q (.c (Formula.toJump (substX (.b .z) φ)) R)) = true := by
    simpa only [jumpBindStep] using h
  have hSub : WellScoped 1 (substX (.b .z) φ) = true :=
    substX_wellScoped (bound_zero_pair 0) hφ
  have hBody : JumpFormula.WellScoped 1
      (.c (Formula.toJump (substX (.b .z) φ)) R) = true :=
    jump_and_ws (toJump_wellScoped hSub) hR
  unfold jumpBindStep
  change JumpEval L
    (.q (.c (Formula.toJump (substX (.b .z) φ)) R)) hQ a0 Fin.elim0 ↔ _
  rw [eval_qJ_any (m := L) (h := hQ) a0 Fin.elim0]
  constructor
  · rintro ⟨old, hbody⟩
    have hbody' : JumpEval L
        (.c (Formula.toJump (substX (.b .z) φ)) R) hBody a0
        (pushEnv old Fin.elim0) := hbody
    rw [eval_andJ_any (m := L) a0 (pushEnv old Fin.elim0)] at hbody'
    rcases hbody' with ⟨hpure, hrest⟩
    have hpure2 : Eval (fun x y : ZFSet.{u} => x ∈ y) φ hφ old Fin.elim0 := by
      have hpureEval : Eval (fun x y : ZFSet.{u} => x ∈ y)
          (substX (.b .z) φ) (substX_wellScoped (bound_zero_pair 0) hφ) a0
          (pushEnv old Fin.elim0) :=
        (jumpEval_toJump_any (m := L)
          (hφ := substX_wellScoped (bound_zero_pair 0) hφ) a0
          (pushEnv old Fin.elim0)).mp hpure
      have hh := (eval_substX_any (fun x y : ZFSet.{u} => x ∈ y)
        (bound_zero_pair 0) hφ a0 (pushEnv old Fin.elim0)).mp hpureEval
      rwa [evalVar_zero_any_arith] at hh
    have hrest' : JumpEval L R hR a0 (pushEnv old Fin.elim0) :=
      (jumpEval_proof_irrel R _ hR a0 (pushEnv old Fin.elim0)).mp hrest
    exact ⟨old, hpure2, hrest'⟩
  · rintro ⟨old, hφold, hRold⟩
    refine ⟨old, ?_⟩
    change JumpEval L (.c (Formula.toJump (substX (.b .z) φ)) R) hBody a0
      (pushEnv old Fin.elim0)
    rw [eval_andJ_any (m := L) a0 (pushEnv old Fin.elim0)]
    constructor
    · apply (jumpEval_toJump_any (m := L)
        (hφ := substX_wellScoped (bound_zero_pair 0) hφ)
        a0 (pushEnv old Fin.elim0)).mpr
      apply (eval_substX_any (fun x y : ZFSet.{u} => x ∈ y)
        (bound_zero_pair 0) hφ a0 (pushEnv old Fin.elim0)).mpr
      rwa [evalVar_zero_any_arith]
    · exact (jumpEval_proof_irrel R hR _ a0 (pushEnv old Fin.elim0)).mp hRold

theorem eval_mirrorStepTemplateAt_iff {d : ℕ} {y n : Var}
    (hy : WellScopedVar d y = true) (hn : WellScopedVar d n = true)
    (m n0 : ℕ) (A : ZFSet.{u}) (env : Fin d → ZFSet.{u})
    (hnv : EvalVar n hn A env = vnNat.{u} n0) :
    JumpEval (m + 1) (mirrorStepTemplateAt y n)
        (mirrorStepTemplateAt_wellScoped hy hn) A env ↔
      EvalVar y hy A env = vnNat.{u} (MirrorHier.{u} m n0) :=
  ⟨eval_mirrorStepTemplateAt_forward hy hn m n0 A env hnv,
    eval_mirrorStepTemplateAt_complete hy hn m n0 A env hnv⟩

theorem eval_mirrorStepTemplate_iff (m n : ℕ) (z : ZFSet.{u}) :
    JumpEval (m + 1) mirrorStepTemplate mirrorStepTemplate_wellScoped z
        (pushEnv (vnNat.{u} n) Fin.elim0) ↔
      z = vnNat.{u} (MirrorHier.{u} m n) := by
  have hnv : EvalVar (.b .z) (bound_zero_pair 0) z
      (pushEnv (vnNat.{u} n) Fin.elim0) = vnNat.{u} n :=
    evalVar_zero_any_arith z (vnNat.{u} n) Fin.elim0 _
  have hiff := eval_mirrorStepTemplateAt_iff (d := 1) (y := .x) (n := .b .z)
    rfl (bound_zero_pair 0) m n z (pushEnv (vnNat.{u} n) Fin.elim0) hnv
  have hp := jumpEval_proof_irrel (m := m + 1) (mirrorStepTemplateAt .x (.b .z))
    mirrorStepTemplate_wellScoped
    (mirrorStepTemplateAt_wellScoped (d := 1) (y := .x) (n := .b .z) rfl
      (bound_zero_pair 0))
    z (pushEnv (vnNat.{u} n) Fin.elim0)
  exact hp.trans hiff

theorem mirrorStepFormula_names (m n : ℕ) :
    MirrorName.{u} (m + 1) (mirrorStepFormula n) (MirrorHier.{u} m n) := by
  have hws := mirrorStepFormula_wellScoped n
  have hvalid : validAtLevel (m + 1) (mirrorStepFormula n) = true := by
    unfold validAtLevel
    rw [hws]
    simp only [Bool.true_and]
    have hpos : decide (m + 1 > 0) = true := by simp
    rw [hpos]
    rfl
  refine ⟨hvalid, ?_⟩
  intro z
  have hvalidWS : JumpFormula.WellScoped 0 (mirrorStepFormula n) = true :=
    validAtLevel_wellScoped hvalid
  have hproof := jumpEval_proof_irrel (m := m + 1) (mirrorStepFormula n)
    hvalidWS hws z Fin.elim0
  rw [hproof]
  unfold mirrorStepFormula
  rw [eval_jumpBindStep_iff (L := m + 1) (binaryFormula_wellScoped n)
    mirrorStepTemplate_wellScoped z]
  constructor
  · rintro ⟨old, hold, htemp⟩
    have holdn : old = vnNat.{u} n := (binaryFormula_names n old).mp hold
    subst old
    exact (eval_mirrorStepTemplate_iff m n z).mp htemp
  · intro hz
    exact ⟨vnNat.{u} n, (binaryFormula_names n (vnNat.{u} n)).mpr rfl,
      (eval_mirrorStepTemplate_iff m n z).mpr hz⟩

private def jumpLenTree : JumpFormula → ℕ
  | .e u v => 1 + (encodeVar u).length + (encodeVar v).length
  | .m u v => 1 + (encodeVar u).length + (encodeVar v).length
  | .tr u v => 1 + (encodeVar u).length + (encodeVar v).length
  | .n φ => 1 + jumpLenTree φ
  | .c φ ψ => 1 + jumpLenTree φ + jumpLenTree ψ
  | .q φ => 1 + jumpLenTree φ

private theorem jumpLenTree_eq_len (φ : JumpFormula) :
    jumpLenTree φ = φ.len := by
  induction φ with
  | e u v =>
      simp only [jumpLenTree, JumpFormula.len, JumpFormula.encode, List.length_cons,
        List.length_append]
      omega
  | m u v =>
      simp only [jumpLenTree, JumpFormula.len, JumpFormula.encode, List.length_cons,
        List.length_append]
      omega
  | tr u v =>
      simp only [jumpLenTree, JumpFormula.len, JumpFormula.encode, List.length_cons,
        List.length_append]
      omega
  | n φ ih =>
      simp only [jumpLenTree, JumpFormula.len, JumpFormula.encode, List.length_cons, ih]
      omega
  | c φ ψ ihφ ihψ =>
      simp only [jumpLenTree, JumpFormula.len, JumpFormula.encode, List.length_cons,
        List.length_append, ihφ, ihψ]
      omega
  | q φ ih =>
      simp only [jumpLenTree, JumpFormula.len, JumpFormula.encode, List.length_cons, ih]
      omega

private theorem mirrorStepTemplate_len : mirrorStepTemplate.len = 55120 := by
  rw [← jumpLenTree_eq_len]
  decide

private theorem substX_bz_len_eq_bindPotential (φ : Formula) :
    (substX (.b .z) φ).len = bindPotential φ := by
  have h1 := bindStep_len φ zeroFormula
  have h2 := bindStep_len_potential φ zeroFormula
  omega

private theorem jumpBindStep_len (φ : Formula) (R : JumpFormula) :
    (jumpBindStep φ R).len = (substX (.b .z) φ).len + R.len + 2 := by
  unfold jumpBindStep
  have hto : (JumpFormula.encode (Formula.toJump (substX (.b .z) φ))).length =
      (substX (.b .z) φ).len := toJump_len _
  simp only [JumpFormula.len, JumpFormula.encode, List.length_cons,
    List.length_append]
  rw [hto]
  omega

private theorem mirrorStepFormula_len_eq (n : ℕ) :
    (mirrorStepFormula n).len = bindPotential (binaryFormula n) + 55120 + 2 := by
  unfold mirrorStepFormula
  rw [jumpBindStep_len, substX_bz_len_eq_bindPotential, mirrorStepTemplate_len]

private theorem mirrorStepFormula_len_le (n : ℕ) :
    (mirrorStepFormula n).len ≤ 55188 + 2069 * Nat.log2 n := by
  have h := binaryFormula_potential_le n
  rw [mirrorStepFormula_len_eq]
  omega

private theorem log2_half_add_one_mh {n : ℕ} (hn : 2 ≤ n) :
    Nat.log2 n = Nat.log2 (n / 2) + 1 := by
  rw [Nat.log2_def n]
  simp only [hn, ↓reduceIte]

private theorem log2_mul_4096_le_self_mh {n : ℕ} (hn : 65536 ≤ n) :
    4096 * Nat.log2 n ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hlt : n < 131072
      · have hn0 : n ≠ 0 := by omega
        have hloglt : Nat.log2 n < 17 := by
          rw [Nat.log2_lt hn0]
          have h17 : (2 : ℕ) ^ 17 = 131072 := by decide
          rw [h17]
          omega
        omega
      · have hn2 : 2 ≤ n := by omega
        have hlog := log2_half_add_one_mh hn2
        have hmge : 65536 ≤ n / 2 := by
          rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
          omega
        have hmlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
        have ih' := ih (n / 2) hmlt hmge
        have h2m : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
        rw [hlog]
        omega

private theorem mirrorStepFormula_len_self {n : ℕ} (hn : 10 ^ 9 ≤ n) :
    (mirrorStepFormula n).len ≤ n := by
  have h4096 := log2_mul_4096_le_self_mh (n := n) (by omega)
  have hn0 : n ≠ 0 := by omega
  have hlog29 : 29 ≤ Nat.log2 n := by
    rw [Nat.le_log2 hn0]
    have hpow : (2 : ℕ) ^ 29 = 536870912 := by decide
    rw [hpow]
    omega
  have hle := mirrorStepFormula_len_le n
  have hcoef : 55188 ≤ 2027 * Nat.log2 n := by
    have hmul := Nat.mul_le_mul_left 2027 hlog29
    omega
  omega

theorem mirrorHier_step_strict_lt :
    ∃ C : ℕ, C ≤ 10 ^ 10 ∧
      ∀ m n : ℕ, C ≤ n → MirrorHier.{u} m n < MirrorHier.{u} (m + 1) n := by
  refine ⟨10 ^ 9, by decide, ?_⟩
  intro m n hn
  exact lt_mirrorHier_of_name (mirrorStepFormula_len_self hn)
    (mirrorStepFormula_names m n)

theorem mirrorHier_mono_level :
    ∃ C : ℕ, C ≤ 10 ^ 10 ∧
      ∀ m₁ m₂ n : ℕ, C ≤ n → m₁ ≤ m₂ →
        MirrorHier.{u} m₁ n ≤ MirrorHier.{u} m₂ n := by
  rcases mirrorHier_step_strict_lt.{u} with ⟨C, hC, hlt⟩
  refine ⟨C, hC, ?_⟩
  intro m₁ m₂ n hn hle
  revert m₁
  induction m₂ with
  | zero =>
      intro m₁ hle
      have hm : m₁ = 0 := by omega
      subst m₁
      exact le_refl _
  | succ m₂ ih =>
      intro m₁ hle
      by_cases heq : m₁ = m₂ + 1
      · subst m₁
        exact le_refl _
      · have hle' : m₁ ≤ m₂ := by omega
        exact le_trans (ih m₁ hle') (le_of_lt (hlt m₂ n hn))

theorem mirrorHier_not_computable (m : ℕ) :
    ¬ Computable (MirrorHier.{u} m) := by
  intro hcomp
  rcases rayoV_eventually_dominates_computable.{u} hcomp with ⟨C0, hdom⟩
  rcases mirrorHier_step_strict_lt.{u} with ⟨C1, _, hstep⟩
  rcases mirrorHier_mono_level.{u} with ⟨C2, _, hmono⟩
  let N : ℕ := max C0 (max C1 C2)
  have hC0N : C0 ≤ N := le_max_left _ _
  have hC1N : C1 ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC2N : C2 ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  by_cases hm : m = 0
  · subst m
    have hlt := hdom N hC0N
    rw [mirrorHier_zero_eq_rayoV] at hlt
    exact lt_irrefl _ hlt
  · have hm1 : 1 ≤ m := by omega
    have h01 := hstep 0 N hC1N
    have h1m := hmono 1 m N hC2N hm1
    have hRvLt : RayoV.{u} N < MirrorHier.{u} m N := by
      rw [← mirrorHier_zero_eq_rayoV]
      exact lt_of_lt_of_le h01 h1m
    exact (lt_asymm hRvLt (hdom N hC0N)).elim

theorem rayoV_lt_mirrorHallNumber :
    RayoV.{0} (10 ^ 100) < mirrorHallNumber := by
  rcases mirrorHier_step_strict_lt.{0} with ⟨C, hC, hlt⟩
  have hCpow : C ≤ 10 ^ 100 := by
    have hpow : 10 ^ 10 ≤ 10 ^ 100 :=
      Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 10 ≤ 100)
    omega
  have h := hlt 0 (10 ^ 100) hCpow
  rw [mirrorHier_zero_eq_rayoV] at h
  simpa only [mirrorHallNumber] using h
end SeventhDay
