# Project SeventhDay — Mathematical & Formal Specification (v0.1.1)

**Toolchain:** Lean `v4.37.0` / Mathlib4 `v4.37.0` (`rev b19a33db3379b26e9dd8e640ee93c4f0548fca0a`)  
**License:** Apache-2.0  
**Axiom Policy:** Zero `sorry`, zero `admit`, zero `native_decide`, zero `unsafe`/`partial`/`opaque`/`implemented_by`, zero custom `axiom`, and zero explicit `Classical.choose` calls in project source files. All audited declarations depend only on `{propext, Classical.choice, Quot.sound}`.

---

## 1. Meta-Theoretic Setting and Calibration

Project SeventhDay works inside Lean 4's ambient dependent type theory over Mathlib's `ZFSet.{u} : Type (u + 1)` (the proper class of level-$u$ ZF sets) and `ZFSet.{u} → Prop` (proper classes over `ZFSet.{u}`, giving an impredicative second-order Morse–Kelley semantics).

- All polymorphic definitions (`RayoV.{u}`, `MirrorHier.{u}`, `RayoMK.{u}`, `MKHier.{u}`, `UniverseChainMKDiag.{u}`, `InternalUniverseChainMKDiag.{u}`, `SeventhDayFn.{u}`) carry explicit universe parameters `.{u}`.
- Flagship constants are instantiated at `u = 0`:
  - `mirrorHallNumber : ℕ := MirrorHier.{0} 1 (10 ^ 100)`
  - `seventhDayNumber : ℕ := (SeventhDayFn.{0})^[7] (10 ^ 100)`
- **Calibration ceiling:** Over the same base universe $V = \mathrm{ZFSet}.\{0\}$, `seventhDayNumber` sits strictly above FOST (`RayoV`), FOST truth jumps (`MirrorHier`), full second-order MK (`RayoMK`), every fixed level `m` of `MKHier`, and internally definable set-universe chains (`InternalUniverseChainMKDiag U`), and **strictly below full third-order set theory (`TOST`)** over $V$ (as well as higher Lean universes `ZFSet.{1}`).

---

## 2. Prefix Syntax and Honest Character Cost

All three object languages share the same de Bruijn variable representation (`Var.x` for the unique free variable, `Var.b i` for bound index `i`, `pushEnv y env = Fin.cases y env`):

- `encodeIdx .z = ['z']` (length `1`), `encodeIdx (.s i) = 's' :: encodeIdx i` (length `i.toNat + 1`).
- `encodeVar .x = ['x']` (length `1`), `encodeVar (.b i) = 'b' :: encodeIdx i` (length `i.toNat + 2`).
- **9-character FOST (`ClassSyntax.lean`):** `{x, b, s, z, e, m, n, c, q}` (`alphabet_card = 9`), injective prefix code, `3 ≤ φ.len`.
- **10-character FOST truth jump (`MirrorBase.lean`, `InternalUniverseChain.lean`):** adds `'t'` (`JumpFormula.tr u v`, `jumpAlphabetSet_card = 10`, `jumpEncode_mem_alphabet`), injective prefix code, `3 ≤ φ.len`.
- **12-character two-sorted MK (`MKSyntax.lean`, `InternalUniverseChain.lean`):** adds `'C'` (`MKFormula.mc u c`), `'Q'` (`MKFormula.qc φ`), and `'T'` (`MKFormula.tr u v`, `mkAlphabetSet_card = 12`, `mkEncode_mem_alphabet`), injective prefix code, `3 ≤ φ.len`.

---

## 3. Semantics, Kuratowski ASTs, and Backward-Verified Length Bounds

1. **Proof-guarded evaluation:** `Eval`, `JumpEvalWith`, `MKEvalWith`, and `SecondOrderSetEval` all require explicit `WellScoped` proofs (no out-of-range default elements).
2. **Externally levelled truth jumps:** Truth-jump atoms `tr u v` take Kuratowski syntax trees `astZF φ : ZFSet.{u}` (tags `0..5`) or `mkAstZF φ : ZFSet.{u}` (tags `0..7`) with proved injectivity. Levels are indexed externally by `m : ℕ` (not charged in object-language formula length):
   - At `m = 0`, `tr` is forbidden by `validAtLevel 0` / `mkValidAtLevel 0` (`noTr = true`), yielding `MirrorHier.{u} 0 n = RayoV.{u} n` and `MKHier.{u} 0 n = RayoMK.{u} n`.
   - At `m + 1`, `tr a v` holds iff `a` is the syntax tree of a valid level-`m` closed formula true at `v`.
3. **Backward-verified `AstLenLe` / `MKAstLenLe`:** Inside the object language, formula length bounds are checked via finite tables `A` (addition truncated at `n`, every entry backward-verified to `q = 0`) and `F` (every entry `(u, ℓ)` with `ℓ ≤ n` backward-deconstructed into one of the disjoint syntax tags and child entries in `F`), guaranteeing exact soundness (`ℓ = φ.len`) and rejecting `n = 0`.
4. **Second-order satisfaction tower (`MKMirrorTower*`):** Pure MK defines impredicative classes `W₀` / `W₁` of well-scoped jump ASTs of all lengths and quantifies a single satisfaction class `T : ZFSet.{u} → Prop` covering all $\omega$-indexed jump layers, proving `RayoMK` strictly dominates `fun n => MirrorHier n n` for all $n \ge 10^{10}$.
5. **Second-order set-universe satisfaction (`UniverseChainSatisfaction.lean`, `UniverseSat*`, `UniverseChain*`, `InternalUniverseChain.lean`):**
   - Formalizes `(U, ZFSet.powerset U)` satisfaction `SecondOrderSetEval U`, both ambient `ChainName` (`UniverseChainMKDiag`) and standard internal-domain `InternalChainName` (`vnNat r ∈ U k ∧ ∀ z ∈ U k, SecondOrderSetEval (U k) φ ... ↔ z = vnNat r`, giving `InternalUniverseChainMKDiag`).
   - Uses the 5-character domain guard `guardInU φ := .c (.qc (.mc .x .z)) φ` (`guardInU_len : (guardInU φ).len = φ.len + 5`) to prove `InternalUniverseChainMKDiag U n ≤ UniverseChainMKDiag U (n + 5)` and establish same-budget domination by `RayoMK` (for `GraphDefinableAt 0 U`) and `MKHier (m + 1)` (for `GraphDefinableAt m U`).

---

## 4. TCB Compactness and Concrete Flagship Chain

Every diagonal naming function is defined as `1 + sSup (insert 0 Candidates)` using constructive finiteness (`Set.Finite.biUnion` + `Set.Subsingleton.finite`, zero `Classical.choose`) and ships with its compactness triple:

1. `lt_F_of_name`
2. `F_le_iff`
3. `pred_F_eq_zero_or_mem` (`F n = 1 ∨ ∃ k ∈ Candidates n, F n = k + 1`)

Explicit constant-budget bounds ($C \le 10^{10}$) establish the concrete flagship chain at $10^{100}$ (`concrete_flagship_chain` in `SeventhDay/SeventhDayNumber.lean`):

$$10^{100} < \mathrm{RayoV}.\{0\}(10^{100}) < \mathrm{mirrorHallNumber} < \mathrm{RayoMK}.\{0\}(10^{100}) < \mathrm{MKHier}.\{0\}\ 1\ (10^{100}) < \mathrm{SeventhDayFn}.\{0\}(10^{100}) < \mathrm{seventhDayNumber}.$$
