# Project SeventhDay

[![Lean 4.37.0](https://img.shields.io/badge/Lean-v4.37.0-blue.svg)](https://lean-lang.org/)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25510995.svg)](https://doi.org/10.5281/zenodo.25510995)
[![Open In Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/Phago000/Project-SeventhDay/blob/main/colab/Project_SeventhDay_Independent_Verify.ipynb)

A Lean 4.37.0 / Mathlib4 formalization of proper-class first-order set-theoretic naming (`RayoV`), an externally levelled first-order truth-jump hierarchy (`MirrorHier` / `mirrorHallNumber`), full second-order Morse–Kelley naming (`RayoMK`), an externally levelled second-order MK truth ladder (`MKHier`), definable set-universe-chain domination (`InternalUniverseChainMKDiag`), and the diagonal flagship number `seventhDayNumber` — all with **zero large-cardinal assumptions**.

Every module in the repository compiles with zero `sorry`, zero `native_decide`, zero custom `axiom` declarations, and zero explicit `Classical.choose` calls. Across all 67 Lean files (62 core modules + 5 audit modules, 35,681 lines of Lean), all 1,275 audited `#print axioms` checks depend only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The mathematical specification is in [SPEC.md](SPEC.md).

## Setting and object languages

Rather than restricting quantifiers to a set-sized von Neumann rank $V_\gamma$ (as in [Project KETHER](https://github.com/Phago000/Project-KETHER)), this repository works directly over Mathlib's proper-class type `ZFSet.{u} : Type (u + 1)` and arbitrary classes `ZFSet.{u} → Prop` (impredicative second-order Morse–Kelley semantics over `ZFSet.{u}`).

Three minimal prefix-encoded object languages share the same de Bruijn variable convention (`pushEnv y env = Fin.cases y env`, unary index cost $|b_i| = i + 2$, unit cost per character, minimum formula length $3$):

1. **9-character FOST (`SeventhDay/ClassSyntax.lean`):** `{x, b, s, z, e, m, n, c, q}` (`alphabet_card = 9`) for `=`, `∈`, `¬`, `∧`, `∃` over `ZFSet.{u}`. Yields `RayoV.{u} n`.
2. **10-character FOST truth jump (`SeventhDay/MirrorBase.lean`, `SeventhDay/InternalUniverseChain.lean`):** adds `t` (`tr u v`, `jumpAlphabetSet_card = 10`), evaluated externally by level `m : ℕ` on Kuratowski syntax trees `astZF φ : ZFSet.{u}` (`m = 0` forbids `tr`, so `MirrorHier.{u} 0 n = RayoV.{u} n`). Yields `MirrorHier.{u} m n`.
3. **12-character two-sorted MK (`SeventhDay/MKSyntax.lean`, `SeventhDay/RayoMK.lean`, `SeventhDay/MKTruthBase.lean`, `SeventhDay/InternalUniverseChain.lean`):** adds `C` (`u ∈ X_k`), `Q` (`∃ X : ZFSet.{u} → Prop`), and `T` (`tr u v`, `mkAlphabetSet_card = 12`) over Kuratowski trees `mkAstZF φ : ZFSet.{u}` (`m = 0` forbids `tr`, so `MKHier.{u} 0 n = RayoMK.{u} n`). Yields `RayoMK.{u} n` and `MKHier.{u} m n`.

Each naming function defines a provably finite candidate set $C(n) \subset \mathbb{N}$ via global uniqueness over all `z : ZFSet.{u}` (`∀ z, Eval φ z ↔ z = vnNat k`) and sets $F(n) := 1 + \sup(\{0\} \cup C(n))$, proved tight by a three-theorem compactness triple (`lt_F_of_name`, `F_le_iff`, `pred_F_eq_zero_or_mem`).

## Flagship definitions and main theorems

Instantiating at universe level `u = 0` (`ZFSet.{0} : Type 1`):

- **Hall of Mirrors number (`mirrorHallNumber`):** `MirrorHier.{0} 1 (10 ^ 100)` (`SeventhDay/MirrorBase.lean`).
- **Diagonal MK hierarchy (`SeventhDayFn`):** `SeventhDayFn.{u} n := MKHier.{u} n n` (`SeventhDay/SeventhDayNumber.lean`).
- **SeventhDay number (`seventhDayNumber`):** `(SeventhDayFn.{0})^[7] (10 ^ 100)` (`SeventhDay/SeventhDayNumber.lean`).

**Concrete flagship chain at $10^{100}$ (`concrete_flagship_chain` in `SeventhDay/SeventhDayNumber.lean`):**

$$10^{100} < \mathrm{RayoV}(10^{100}) < \mathrm{mirrorHallNumber} < \mathrm{RayoMK}(10^{100}) < \mathrm{MKHier}\ 1\ (10^{100}) < \mathrm{SeventhDayFn}(10^{100}) < \mathrm{seventhDayNumber}.$$

Every step in this chain is proved directly at the concrete input $10^{100}$ by establishing explicit character-budget thresholds $C \le 10^{10}$ (not merely asymptotic `∃ C` bounds) and proving `∀ x ≥ 10 ^ 10, x < SeventhDayFn.{u} x` so all 7 iterations grow strictly (`seventhDayFn_iter_strict_mono`).

**Hierarchy, uncomputability, and domination theorems:**

- **Proper-class `RayoV` (`ClassComputable.lean`, `RayoClass.lean`):**
  - `rayoV_eventually_dominates_computable`, `rayoV_not_computable`: `RayoV.{u}` eventually dominates every Mathlib `Computable` function $f : \mathbb{N} \to \mathbb{N}$.
  - `lt_rayoV_self` ($C \le 10^6$), `googol_lt_rayoV`.
- **First-order truth-jump ladder (`MirrorHall.lean`):**
  - `mirrorHier_step_strict_lt`: $\exists C \le 10^{10},\ \forall m\ n \ge C,\ \mathrm{MirrorHier}\ m\ n < \mathrm{MirrorHier}\ (m + 1)\ n$.
  - `mirrorHier_mono_level`, `mirrorHier_not_computable`, `rayoV_lt_mirrorHallNumber`.
- **Full second-order MK (`RayoMK.lean`, `MKMirrorDomination.lean`):**
  - `rayoMK_dominates_mirrorDiag`: $\exists C \le 10^{10},\ \forall n \ge C,\ \mathrm{MirrorHier}\ n\ n < \mathrm{RayoMK}\ n$ (via a single second-order satisfaction class over all $\omega$-indexed truth-jump layers).
  - `rayoMK_dominates_mirrorHier`, `mirrorHallNumber_lt_rayoMK`, `rayoMK_not_computable`.
- **MK truth ladder (`MKTruthBase.lean`, `MKTruthLadder.lean`):**
  - `mkHier_zero_eq_rayoMK`, `mkHier_step_strict_lt` ($C \le 10^{10}$), `mkHier_mono_level`, `mkHier_not_computable`, `rayoMK_lt_mkHier_one`.
- **Definable set-universe chains (`UniverseChainSatisfaction.lean`, `UniverseChainDomination.lean`, `InternalUniverseChain.lean`):**
  - Formalizes second-order satisfaction `SecondOrderSetEval U` over `(U, ZFSet.powerset U)` and both the ambient-uniqueness diagonal `UniverseChainMKDiag U n` and the standard internal-domain diagonal `InternalUniverseChainMKDiag U n` (requiring `vnNat r ∈ U k` and uniqueness over `z ∈ U k`, linked to `UniverseChainMKDiag U (n + 5)` via the 5-character domain guard `guardInU φ := .c (.qc (.mc .x .z)) φ`).
  - `rayoMK_dominates_pureMK_internal_universe_chain` (and `rayoMK_dominates_pureMK_universe_chain`): for any `U : ℕ → ZFSet.{u}` whose graph is definable in pure MK (`GraphDefinableAt 0 U`), `RayoMK` eventually strictly dominates `InternalUniverseChainMKDiag U` (and `UniverseChainMKDiag U`).
  - `mkHier_dominates_definable_internal_universe_chain` (and `mkHier_dominates_definable_universe_chain`): for any `U` definable at MK level `m` (`GraphDefinableAt m U`), `MKHier (m + 1)` eventually strictly dominates `InternalUniverseChainMKDiag U` (and `UniverseChainMKDiag U`).
- **Diagonal MK domination (`SeventhDayNumber.lean`):**
  - `seventhDayFn_dominates_mkHier_iter`: for every fixed level $m$, `SeventhDayFn n` eventually strictly dominates $(\mathrm{MKHier}\ m)^{[k]}(n)$ for all $k \le n$.
  - `seventhDayFn_dominates_rayoMK`, `seventhDayFn_dominates_rayoV`, `seventhDayFn_dominates_mirrorHier`, `seventhDayFn_not_computable`.

## Repository layout

| Place | Contents |
| :--- | :--- |
| `SeventhDay/` | 61 core library modules + 5 audit modules (`AuditM1.lean`, `AuditM2a.lean`, `AuditM2b.lean`, `Audit.lean`, `AuditV011.lean`), totaling 35,642 lines |
| `SeventhDay.lean` | Root import file (39 lines) |
| `SPEC.md` | Mathematical specification |
| `colab/` | Standalone Python notebook for clean-VM verification on Google Colab |
| `.github/workflows/` | Lean Action CI workflow |

## Scope, calibration, and assumptions

- **Meta-theoretic setting.** Inside ZFC alone, Tarski's undefinability theorem prevents defining truth over the entire class $V$ as a ZFC set function. Here, `ZFSet.{u}` lives inside Lean 4's ambient dependent type theory (`Type (u + 1)`), so `ZFSet.{u} → Prop` provides a standard impredicative second-order MK interpretation without adding any custom axioms to Lean.
- **Exact mathematical calibration.** Within the same base universe $V = \mathrm{ZFSet}.\{0\}$, `seventhDayNumber` sits strictly above proper-class FOST (`RayoV`), FOST truth jumps (`MirrorHier`), full second-order MK (`RayoMK`), every fixed level $m$ of `MKHier`, and internally definable set-universe chains (`InternalUniverseChainMKDiag U`). It sits **strictly below full third-order set theory (`TOST`)** over the same universe $V = \mathrm{ZFSet}.\{0\}$, and below higher Lean universes such as `RayoV.{1}` over `ZFSet.{1}`.
- **Object-language conventions.** `RayoV` is our 9-character prefix-encoded FOST formalization over `ZFSet.{0}`, rather than a symbol-for-symbol translation of Rayo's 2007 notation. In `MirrorHier m n` and `MKHier m n`, the level index `m : ℕ` is an external parameter (not charged in the object-language formula length), while `SeventhDayFn n := MKHier n n` ties `m = n` explicitly.
- **No large-cardinal assumptions.** Unlike `Project-KETHER`, no theorem takes a large-cardinal hypothesis. Note that Lean's `ZFSet.{0}` itself models ZFC (with universe polymorphism available in `Type u`), and `RayoV.{0}` / `RayoMK.{0}` / `MKHier.{0}` evaluate over `ZFSet.{0}`.
- **Universe-chain scope.** `rayoMK_dominates_pureMK_internal_universe_chain` and `mkHier_dominates_definable_internal_universe_chain` apply to internal set-model sequences `U : ℕ → ZFSet.{u}` inside the same universe `ZFSet.{u}` satisfying `GraphDefinableAt m U`, with threshold `C` depending on the defining formula of `U` (not claimed uniform across arbitrary `U`). The repository does not claim to formalize or dominate external universe towers or informal large numbers such as Large Number Garden Number (LNGN).
- **Axioms and static checks.** Across all 67 `.lean` files, there are zero occurrences of `sorry`, `admit`, `sorryAx`, `axiom`, `opaque`, `native_decide`, `unsafe`, `partial`, `implemented_by`, or `Classical.choose`. All 1,275 `#print axioms` checks across `AuditM1` (538), `AuditM2a` (319), `AuditM2b` (329), `Audit` (61), and `AuditV011` (28) use only `{propext, Classical.choice, Quot.sound}` (271 zero-axiom + 1,004 standard-whitelist).

## Building and verification

Requires Lean `v4.37.0` (pinned in `lean-toolchain` and `lake-manifest.json`):

```bash
git clone https://github.com/Phago000/Project-SeventhDay.git
cd Project-SeventhDay
lake exe cache get
lake build
lake env lean SeventhDay/AuditM1.lean
lake env lean SeventhDay/AuditM2a.lean
lake env lean SeventhDay/AuditM2b.lean
lake env lean SeventhDay/Audit.lean
lake env lean SeventhDay/AuditV011.lean
```

To reproduce the full check on a clean Linux x86_64 VM without installing Lean locally, open [colab/Project_SeventhDay_Independent_Verify.ipynb](colab/Project_SeventhDay_Independent_Verify.ipynb) in Google Colab. The notebook verifies SHA-256 hashes of all 70 audited source/config files, runs the 10-pattern static scan across all 67 `.lean` files, builds the repository with live output, and reproduces all 1,275 cross-platform 0-DIFF `#print axioms` checks.

## License

This project is licensed under the Apache License 2.0. See [LICENSE](LICENSE) for details.
