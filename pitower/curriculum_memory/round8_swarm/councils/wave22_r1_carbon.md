# Post-Wave 22 Strategy Council — Round 1 Memo (Gemini 4 Carbon, Blind)

- **Date:** 2026-12-02
- **Branch & Commit Inspected:** `pitower/round-8-part2` at local `HEAD` `c6fba2c` (pushed Promo 13 commit `01df333` on Draft PR #11; GitHub Actions run `runs/46873197592` left undisturbed; zero `git commit` or `git push` executed).
- **Round 1 Blindness Attestation:** Written independently in blind Round 1 without listing `councils/`, without running unrestricted `git status` across `councils/`, and without searching for or reading `wave22_r1_fable.md`. Earlier council memos `wave21_r2_fable.md` and `wave21_r2_carbon.md` were read by explicit path for continuity.
- **Goal-Distance Statement (`CLAUDE.md` §6.4):** Goal distance to `${}^4\pi \notin \mathbb{Z}$` before and after Wave 22 and Wave 23 is unchanged since Round 2 (`MinimalHypotheses.linIndep_tet3_and_step5_implies_not_int_tet4`). Every Wave 22 promotion candidate (`Promo 14`) and every Wave 23 target below carries `bearing: none` under the owner-authorized Approach 2 + Approach 3 hybrid (`pitower/ADMISSION.md`, `2026-12-01T11:51Z`; wall-clock cap `2026-12-08T04:33:50Z`, discovery cutoff `2026-12-08T00:33:50Z`, ~5.5 days remaining).
- **Disclosure of Checks Run vs. Not Run (`CLAUDE.md` §0, §6.8):**
  - *Read in full:* `CLAUDE.md`, `pitower/ADMISSION.md`, `pitower/formal_lean/PiTower.lean`, `pitower/scripts/fast_staging_check.py`, `wave21_r2_fable.md`, `wave21_r2_carbon.md`, all Wave 22 staging files (`w22_a1_schneider_lang_jet_arithmetic.lean`, `w22_a2_meromorphic_extrapolation.lean`, `w22_a3_schneider_lang_card_bound.lean`, `w22_b1_stammering_and_fibonacci_word.lean`, `w22_b2_mahler_composite_pow_and_ridout_thue.lean`, `w22_b3_three_base_roth_shift_divisibility.lean`), and the relevant `PiTower/Verified/` and Mathlib dependency modules (`HermiteLindemann.lean`, `Round8SchneiderEllipticFoundation.lean`, `Round8WeierstrassDifferentialRing.lean`, `Round8WeierstrassAdditionAndDuplication.lean`, `Round8EllipticValenceAndComplexMultiplication.lean`, `Round8SchneiderTauAndJInvariant.lean`, `Round8MahlerOrderOneAndPaperfolding.lean`, `Round8RidoutTwoSidedCore.lean`, `Round8RidoutFiniteSet.lean`, `Round8RothLemmaMVar.lean`, `Round8RothSlabIndex.lean`, `MultipliableUniformlyOn.lean`, `Log/Summable.lean`, `InfiniteSum/NatInt.lean`).
  - *Run in persistent conversation scratch (`/Users/ali/.t3/userdata/providers/antigravity/ac0a3dfd6dddb20962cecff6ee5fe65e19d3923be20e52c5ab52ff877f7e4c32/antigravity-acp/brain/e517d0da-348b-40d3-9a23-763b736bc028/scratch/`):*
    1. `audit_w22.py` (`sha256[:12]=d8e8db52f101`, `177` L / `6,275` B): static audit of Gate 4 forbidden tokens, exclamation marks, bare `import Mathlib`, docstrings, staging wording, `private` declarations, and short-name collisions across all `185` `Verified/` modules (`8,028` distinct public short names) and all `6` Wave 22 modules.
    2. `check_imports_w22.py` (`sha256[:12]=d3e70ce43c5d`, `57` L / `2,195` B): per-import `lean` compile scan across `w22_a1..w22_b3`.
    3. `build_promo14.py` (`sha256[:12]=6b3a31cb634c`, `361` L / `13,563` B) + `check_promo14_axioms.lean` (`sha256[:12]=c89c9175620a`, `85` L / `7,163` B): compiled all `6` polished Promo 14 `.lean` files to `.olean` via `lean -o` (`rc = 0`, empty stdout/stderr) against symlinked `Verified/` `.olean`s in `scratch/lib14/PiTower/Verified/`, verified `#print axioms` `⊆ {propext, Classical.choice, Quot.sound}` on all `78` public theorems/lemmas (`84` public declarations total), and verified zero short-name collisions across all `191` modules.
    4. `test_math_w23.py` (`sha256[:12]=e0b873a7a04d`, `83` L / `2,779` B): exact `fractions.Fraction` verification of homogeneous Sturmian prefix periodicity `L_0 = q_k + q_{k+1} - 2` across seven continued-fraction families.
    5. `build_w23_pins.py` (`sha256[:12]=f0443cdc4d41`, `797` L / `38,376` B) + `lib14/PiTower/Scratch/W23PinsAndSeeds.lean` (`sha256[:12]=cd651af5e538`, `600` L / `31,313` B) + `check_w23_axioms.lean` (`sha256[:12]=e1ac11afc802`, `18` L / `1,323` B): elaborated all Wave 23 shared definitions and statement pins against the Promo 14 `.olean`s (`rc = 0`), kernel-proved `17` Day-1 seed and O3 lemmas with standard axioms only, and verified zero short-name collisions across all `75` planned Wave 23 declarations against all `8,112` `Verified/` + Promo 14 public short names.
  - *Not run:* `lake build` in `pitower/formal_lean/`, `fast_staging_check.py`, Gates 1–6 (`pytest`, O3 Python self-test, `audit_axioms.lean`, `verify_round_integrity.py`), Linux `lake comparator`, GitHub Actions CI, and external literature searches. Zero `/tmp` directories were left behind and zero files outside `councils/wave22_r1_carbon.md` were edited in the repository.

---

## 1. Wave 22 Audit and Selective Promotion Plan (`Promo 14`)

### 1.1 Summary Verdict

Recommend promoting all Wave 22 staging modules into `PiTower/Verified/` as **Promo 14**, subject to the namespace, staging-wording, dead-import, `private`-drop, and unconditional Schneider-Lang composition edits specified below. Every module is mathematically non-vacuous, free of Gate 4 forbidden tokens, free of bare `import Mathlib`, free of exclamation marks, documented on every public declaration, and relies strictly on `[propext, Classical.choice, Quot.sound]`.

| Wave 22 Staging File | Target `PiTower/Verified/` File & Namespace | Polished Size (`scratch/lib14`) | Scratch `sha256[:12]` | O5 Novelty / Bearing / Gate |
|---|---|---|---|---|
| `w22_a1_schneider_lang_jet_arithmetic.lean` | `Round8SchneiderLangJetArithmetic.lean` (`PiTower.Round8SchneiderLangJetArithmetic`) | `884` L / `47,537` B (`4` thms + `1` def) | `74a43b9a6c9f` | `routine` / `none` / `no` |
| `w22_a2_meromorphic_extrapolation.lean` | `Round8MeromorphicExtrapolation.lean` (`PiTower.Round8MeromorphicExtrapolation`) | `532` L / `28,185` B (`5` thms/lemmas) | `09e54b1c3d8d` | `routine` / `none` / `no` |
| `w22_a3_schneider_lang_card_bound.lean` | `Round8SchneiderLangCardBound.lean` (`PiTower.Round8SchneiderLangCardBound`) | `822` L / `59,211` B (`26` thms + `1` def) | `cb68cc9888c7` | `routine` / `none` / `no` |
| `w22_b1_stammering_and_fibonacci_word.lean` | `Round8StammeringAndFibonacciWord.lean` (`PiTower.Round8StammeringAndFibonacciWord`) | `1,259` L / `66,162` B (`21` thms/lemmas + `3` defs) | `9b42b330215d` | `routine` / `none` / `no` |
| `w22_b2_mahler_composite_pow_and_ridout_thue.lean` | `Round8MahlerCompositePowAndRidoutThue.lean` (`PiTower.Round8MahlerCompositePowAndRidoutThue`) | `705` L / `36,112` B (`13` thms) | `baa10b2427d6` | `routine` / `none` / `no` |
| `w22_b3_three_base_roth_shift_divisibility.lean` | `Round8ThreeBaseRothShiftDivisibility.lean` (`PiTower.Round8ThreeBaseRothShiftDivisibility`) | `368` L / `21,363` B (`9` thms/lemmas + `1` def) | `4ba0ba989bae` | `routine` / `none` / `no` |

**Evidence-class note (`CLAUDE.md` §6.8, §6.9):** All rows remain `routine` (pending dated literature searches and external referee confirmation under §6.9) and earn `Lean kernel` evidence class only after a green GitHub Actions CI run URL is recorded at the Promo 14 commit SHA.

### 1.2 Module-by-Module Audit and Exact Line-Level Polish Edits

#### 1. `w22_a1_schneider_lang_jet_arithmetic.lean` -> `PiTower/Verified/Round8SchneiderLangJetArithmetic.lean`
- **Mathematical & O3 Audit:** `evalScaledVec_exists` (L218) proves common-denominator integer scaling and `NumberField.house` bounds for `Fin (N + 2)` algebraic jet vectors; `schneider_lang_jet_arithmetic` (L428) combines Siegel's lemma over `K` with `Round8JetPowerBounds` (`vecFieldD_deg_and_l1_le`) and the Liouville norm inequality over `[K : ℚ]` embeddings to deliver `SchneiderLangJetArithmetic` with `tauE0 C n M` and `tauE1 C n M t ^ finrank ℚ K`. O3 controls `o3_constant_poly_violates_liouville_alternative` (L849) and `o3_iteratedDeriv_mul_exp` (L861) verify non-constancy necessity and exact `t`-th Leibniz jet evaluation.
- **Imports & `private` Declarations:** `PiTower.Verified.Round8JetPowerBounds` (L19) is essential and transitively supplies the `18` explicit Mathlib imports on L1–18; retaining explicit direct Mathlib imports is standard across `Verified/`. None of the `9` `private` helpers are needed externally because Wave 23 slots consume `schneider_lang_card_bound` in `Round8SchneiderLangCardBound`.
- **Exact Polish Edits:**
  1. L32 / L884: `namespace PiTower.Staging.W22A1SchneiderLangJetArithmetic` / `end ...` -> `namespace PiTower.Round8SchneiderLangJetArithmetic` / `end ...`.
  2. L66 / L231: `section Stage1Gate` / `end Stage1Gate` -> `section ScaledVectorEvaluation` / `end ScaledVectorEvaluation`.
  3. L233 / L424: `section Stage2Helpers` / `end Stage2Helpers` -> `section JetArithmeticHelpers` / `end JetArithmeticHelpers`.

#### 2. `w22_a2_meromorphic_extrapolation.lean` -> `PiTower/Verified/Round8MeromorphicExtrapolation.lean`
- **Mathematical & O3 Audit:** `exists_entire_factorization_at_finset` (L55) factors out exact analytic vanishing orders across any `Finset ℂ` via iterated `dslope`, leaving an entire cofactor nonvanishing at every point of the set. `meromorphic_order_extrapolation_bound` (L140) clears poles of `P(f₀, f₁)` via `Θ ^ (2 * n)` and cancels extraneous zeros of `Θ` at `w r₀` before applying `Round8MultiplicitySchwarz.iteratedDeriv_le_of_multiplicity_on_finset` on radius `R`, yielding the `(3 * w_max / R) ^ (t₀ * (S - 1))` Schwarz decay factor. O3 controls `o3_extrapolation_at_zero_order` (L470) and `o3_theta_factor_needs_exact_order` (L498) verify non-vacuity and why exact order cancellation of `Θ(w r₀) = 0` is required.
- **Imports & `private` Drops:** `PiTower.Verified.Round8MultiplicitySchwarz` (L10) is essential. Drop `private` on `exists_entire_factor_exact_at_point` (L30, which already carries a docstring on L28–29) for **named Wave 23 consumer `W23-A1`** (exact local order-1 factorization of `ellipticTheta` at lattice points). Keep `analyticAt_mvPoly_eval` (L98) `private` (`analyticAt_eval_pair` is already public in `A3`).
- **Exact Polish Edits:**
  1. L21 / L532: `namespace PiTower.Staging.W22A2MeromorphicExtrapolation` / `end ...` -> `namespace PiTower.Round8MeromorphicExtrapolation` / `end ...`.
  2. L30: `private lemma exists_entire_factor_exact_at_point` -> `lemma exists_entire_factor_exact_at_point`.
  3. L54: `/-- Gate: factor out exact vanishing orders of a nonzero entire function on any finite set. -/` -> `/-- Factor out exact vanishing orders of a nonzero entire function on any finite set. -/`.
  4. L139: `/-- Headline: general meromorphic order extrapolation inequality via multiplicity Schwarz bounds. -/` -> `/-- General meromorphic order extrapolation inequality via multiplicity Schwarz bounds. -/`.

#### 3. `w22_a3_schneider_lang_card_bound.lean` -> `PiTower/Verified/Round8SchneiderLangCardBound.lean`
- **Mathematical & O3 Audit:** `schneider_lang_schedule_bound` (L523) proves the asymptotic schedule contradiction at `S ≥ (4 * d + 6) * ρ + 2`, and `schneider_lang_card_bound_of_jet_and_extrapolation` (L727) closes `SchneiderLangCardBound` (`S ≤ (4 * finrank ℚ K + 6) * ρ + 1`) from `A1` and `A2`. All `21` existing theorems (`weierstrassP_nat_mul_mem`, `isAlgebraic_derivWeierstrassP_of_isAlgebraic`, `nat_mul_notMem_lattice_of_isAlgebraic`, `elliptic_torsion_transcendental`, `analyticAt_eval_pair`, `exp_alg_indep`, `5` O3 controls, and conditional implications) are public (`0` `private` declarations), directly supporting **named Wave 23 consumers `W23-A2` and `W23-A3`**.
- **Dead-Import Cleanup:** `check_imports_w22.py` confirmed that `import PiTower.Verified.Round8PolynomialVectorFieldJets` (L4) and its `open PiTower.Round8PolynomialVectorFieldJets (vecFieldD mvL1)` (L25) are unused (`import Mathlib.Analysis.SpecialFunctions.Pow.Real` on L1 is also transitively provided and optionally removable; all remaining `PiTower.Verified.*` imports are essential). Replace L4 and L25 with imports and `open`s of `Round8MeromorphicExtrapolation` and `Round8SchneiderLangJetArithmetic`.
- **Naming Collision Check & Promo 14 Unconditional Composition:**
  - Across all `185` existing `Verified/` modules (`8,028` short names, including `HermiteLindemann.lean`, which uses `transcendental_exp_of_isAlgebraic_ne_zero`), `schneider_lang_card_bound`, `schneider_weierstrassP_transcendental`, `schneider_derivWeierstrassP_transcendental`, `transcendental_of_isAlgebraic_weierstrassP`, `transcendental_of_isAlgebraic_weierstrassP_of_statement`, `schneider_transcendental_of_isAlgebraic_weierstrassP`, and `hermite_lindemann` have **zero** collisions in `Verified/`.
  - Inside `w22_a3` itself, L462 currently names the conditional implication `transcendental_of_isAlgebraic_weierstrassP : (∀ L : PeriodPair, ...) → ∀ L : PeriodPair, ...` (whereas L751 names its derivative counterpart `transcendental_derivWeierstrassP_of_statement`).
  - **Primary Promo 14 Edit (compiled & verified in `scratch/lib14` at `sha256[:12]=cb68cc9888c7`):** Rename L462 to `transcendental_of_isAlgebraic_weierstrassP_of_statement` (matching L751) and append the five unconditional theorems before `end PiTower.Round8SchneiderLangCardBound`:

```lean
/-- Unconditional one-variable Schneider-Lang cardinality bound. -/
theorem schneider_lang_card_bound : SchneiderLangCardBound :=
  schneider_lang_card_bound_of_jet_and_extrapolation
    schneider_lang_jet_arithmetic meromorphic_order_extrapolation_bound

/-- Unconditional Schneider theorem on `℘ u` at a nonzero algebraic point. -/
theorem schneider_weierstrassP_transcendental :
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ →
      ∀ u : ℂ, IsAlgebraic ℚ u → u ≠ 0 → Transcendental ℚ (PeriodPair.weierstrassP L u) :=
  schneider_weierstrassP_transcendental_of_card_bound schneider_lang_card_bound

/-- Unconditional transcendence of `℘' u` at every nonzero algebraic `u` when `g₂`, `g₃` are algebraic. -/
theorem schneider_derivWeierstrassP_transcendental :
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ →
      ∀ u : ℂ, IsAlgebraic ℚ u → u ≠ 0 → Transcendental ℚ (PeriodPair.derivWeierstrassP L u) :=
  transcendental_derivWeierstrassP_of_statement schneider_weierstrassP_transcendental

/-- Unconditional transcendence of any nonzero `u` at which `℘ u` is algebraic (with algebraic `g₂`, `g₃`). -/
theorem transcendental_of_isAlgebraic_weierstrassP :
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ →
      ∀ u : ℂ, u ≠ 0 → IsAlgebraic ℚ (PeriodPair.weierstrassP L u) → Transcendental ℚ u :=
  transcendental_of_isAlgebraic_weierstrassP_of_statement schneider_weierstrassP_transcendental

/-- Unconditional Hermite-Lindemann theorem deduced from the one-variable Schneider-Lang criterion. -/
theorem hermite_lindemann :
    ∀ α : ℂ, α ≠ 0 → IsAlgebraic ℚ α → Transcendental ℚ (Complex.exp α) :=
  hermite_lindemann_of_schneider_lang schneider_lang_card_bound
```
  - *Zero-rename fallback:* If the Coordinator prefers leaving L462 untouched, keep `transcendental_of_isAlgebraic_weierstrassP` at L462 as-is and name the fourth unconditional theorem `schneider_transcendental_of_isAlgebraic_weierstrassP` (also verified collision-free).

#### 4. `w22_b1_stammering_and_fibonacci_word.lean` -> `PiTower/Verified/Round8StammeringAndFibonacciWord.lean`
- **Mathematical & O3 Audit:** Proves `exists_periodic_approximant` (L296), the Adamczewski-Bugeaud stammering criterion `transcendental_of_stammering_digits` (L537) via `ridout_finite_set` on `{p ∈ b.primeFactors}`, `irrational_digitSeries_of_not_eventually_periodic` (L807), `transcendental_stammering_base_series` (L905), `transcendental_dyadic_block_parity_series` (L956), and `transcendental_fibonacci_word_all_bases` (L1229), with non-vacuity and rational-periodicity O3 controls (`o3_fibWord_window`, `o3_fibWord_prefix_eight`, `o3_dyadic_block_parity_stammers`, `o3_stammering_needs_irrational`).
- **Imports & `private` Drops:** `PiTower.Verified.Round8RidoutFiniteSet` (L23) and `Mathlib.Data.List.GetD` (L9) are essential. Drop `private` (adding docstring) on `summable_digitSeries` (L223) for **named Wave 23 consumer `W23-B3`** (general Sturmian digit-series summability and O3 rational-slope series evaluation, verified in `W23PinsAndSeeds.lean`).
- **Exact Polish Edits:**
  1. L28: `This staging module proves:` -> `This module proves:`.
  2. L44 / L1258: `namespace PiTower.Staging.W22B1StammeringAndFibonacciWord` / `end ...` -> `namespace PiTower.Round8StammeringAndFibonacciWord` / `end ...`.
  3. L46: `/- Section 1: Shared Definitions and Copied Seed Lemmas -/` -> `/- Section 1: Digit Series, Fibonacci Words, and Stammering Inequalities -/`.
  4. L221–223: `/- Section 2: Digit Series Helpers and Stage 1 Gate -/\n\nprivate lemma summable_digitSeries` -> `/- Section 2: Digit Series Tail Bounds and Periodic Approximants -/\n\n/-- Summability of a bounded base-`b` digit series for `2 ≤ b`. -/\nlemma summable_digitSeries`.
  5. L419: remove `Stage 2 — `; L732: remove `Stage 3 — `; L902: remove `Stage 4 — `.

#### 5. `w22_b2_mahler_composite_pow_and_ridout_thue.lean` -> `PiTower/Verified/Round8MahlerCompositePowAndRidoutThue.lean`
- **Mathematical & O3 Audit:** Proves `reduce_smooth_denom_frac` (L51), `mahler_coprime_rational_pow` (L126), `mahler_rat_pow` (L342) for every `θ : ℚ` with `1 < θ` and `θ.den ≠ 1`, `mahler_four_thirds_pow` (L371), `dickson_pillai_condition_eventually` (L380), `two_pow_mul_fract_three_halves_pow` (L443), `mahler_waring_three_halves_threshold` (L472), and `smooth_denom_thue_inequality_finite` (L595), plus `5` O3 controls (`L660–703`). All four `PiTower.Verified.*` imports (L15–18) are essential; no `private` drops needed.
- **Exact Polish Edits:**
  1. L37 / L705: `namespace PiTower.Staging.W22B2MahlerCompositePowAndRidoutThue` / `end ...` -> `namespace PiTower.Round8MahlerCompositePowAndRidoutThue` / `end ...`.
  2. L47: `/- ## Section 1: Gate - Smooth-Denominator Fraction Reduction -/` -> `/- ## Section 1: Smooth-Denominator Fraction Reduction -/`.

#### 6. `w22_b3_three_base_roth_shift_divisibility.lean` -> `PiTower/Verified/Round8ThreeBaseRothShiftDivisibility.lean`
- **Mathematical & O3 Audit:** Proves `rothShift_intShiftOne_sub` (L50), `rothShift_three_base_divisibility` (L92), `abs_rothShift_one_center_le` (L178), `rothShift_three_base_eq_zero_criterion` (L275), `three_centre_auxiliary_of_slab_index` (L323), and `2` O3 controls (`o3_three_base_div_requires_coprime`, `o3_catalan_shift_eval`).
  - *Hypothesis-strength audit note:* In `rothShift_three_base_divisibility` (L96, `let _ := hab` at L108) and `rothShift_three_base_eq_zero_criterion` (L279), `hab : Nat.Coprime a b` is unused by the proof (`rothShift_two_sided_divisibility` needs no coprimality between `a` and `b`, and combining `W₁ * (a^A * b^B) = W₂ * g^G` uses only `hag` and `hbg`), and `_hBc : 1 ≤ B_c` in `abs_rothShift_one_center_le` (L180/L189) is needed only for `1 ≤ 16 * B_c` (which already holds only when `1 ≤ B_c`, though L189 bound `B_c` via `abs_coeff_intShiftOne_le`). Keeping symmetric pairwise coprimality `(hab, hag, hbg)` is natural and matches `W23-B1` (`ridout_three_term_core`, which swaps `(x, g) ↔ (y, a)` by `x ≤ y ∨ y ≤ x` symmetry, using all three coprimality hypotheses).
- **Imports & `private` Drops:** All five `PiTower.Verified.*` imports (L11–15) are essential. Drop `private` (adding docstrings) on `degreeOf_intShiftOne_le` (L67) and `abs_coeff_intShiftOne_le` (L78) for **named Wave 23 consumer `W23-B1`** (bounding `(intShiftOne P).support` exponents in `ridout_three_term_ordered`).
- **Exact Polish Edits:**
  1. L32 / L366: `namespace PiTower.Staging.W22B3ThreeBaseRothShiftDivisibility` / `end ...` -> `namespace PiTower.Round8ThreeBaseRothShiftDivisibility` / `end ...`.
  2. L67: `private lemma degreeOf_intShiftOne_le` -> `/-- Coordinate degree of `intShiftOne P` is bounded by `r h` whenever `P.degreeOf h ≤ r h`. -/\nlemma degreeOf_intShiftOne_le`.
  3. L78: `private lemma abs_coeff_intShiftOne_le` -> `/-- Coefficient magnitude bound for `intShiftOne P` in terms of `(4 * B_c) ^ ∑ h, r h`. -/\nlemma abs_coeff_intShiftOne_le`.

### 1.3 `PiTower.lean` Append Block for Promo 14

```lean
import PiTower.Verified.Round8MahlerCompositePowAndRidoutThue
import PiTower.Verified.Round8MeromorphicExtrapolation
import PiTower.Verified.Round8SchneiderLangCardBound
import PiTower.Verified.Round8SchneiderLangJetArithmetic
import PiTower.Verified.Round8StammeringAndFibonacciWord
import PiTower.Verified.Round8ThreeBaseRothShiftDivisibility
```

---

## 2. Wave 23 Design (Track A and Track B)

### 2.1 Worker Roster, Parallel Decoupling, and Size Caps

All six Wave 23 slots run in parallel on Day 1 directly atop `PiTower/Verified/` + Promo 14, honoring the required worker allocation (`3 gemini-pro-orchestrator-neon`, `2 gemini-pro-orchestrator-argon`, `1 gemini-4-hydrogen`; zero `gemini-4-carbon`, zero `claude-fable-5-2`):

| Slot | Staging File | Worker Model | Mode | Line / Byte Cap | Intra-Wave Dependency |
|---|---|---|---|---|---|
| **W23-A1** | `wave23/w23_a1_weierstrass_zeta_and_legendre.lean` | `gemini-pro-orchestrator-neon` | Approach 2 | `980` L / `68,000` B | None (`Verified/` + Promo 14; proves `ZetaQuasiPeriodPackage`) |
| **W23-A2** | `wave23/w23_a2_schneider_quasi_periods_and_zeta.lean` | `gemini-pro-orchestrator-neon` | Approach 2 | `900` L / `62,000` B | None (`ZetaQuasiPeriodPackage` `Prop` parameter; composed unconditionally at Promo 15) |
| **W23-A3** | `wave23/w23_a3_schneider_elliptic_exponential.lean` | `gemini-pro-orchestrator-argon` | Approach 2 | `700` L / `50,000` B | None (`100%` unconditional on Day 1 via Promo 14 `schneider_lang_card_bound`) |
| **W23-B1** | `wave23/w23_b1_ridout_three_term_and_s_units.lean` | `gemini-pro-orchestrator-neon` | Approach 2 | `1,150` L / `80,000` B | None (`100%` unconditional on Day 1 via Promo 14 `W22-B3` + `Round8RothLemmaMVar`) |
| **W23-B2** | `wave23/w23_b2_mahler_poly_growth_and_fermat.lean` | `gemini-pro-orchestrator-argon` | Approach 3 | `1,200` L / `90,000` B | None (`100%` unconditional on Day 1 via `Round8MahlerOrderOneAndPaperfolding`) |
| **W23-B3** | `wave23/w23_b3_sturmian_word_transcendence.lean` | `gemini-4-hydrogen` | Approach 2/3 | `650` L / `45,000` B | None (`100%` unconditional on Day 1 via Promo 14 `Round8StammeringAndFibonacciWord`) |

All shared definitions, statement pins, and `17` Day-1 seed/O3 theorems below were compiled and axiom-checked in `/Users/ali/.t3/userdata/providers/antigravity/ac0a3dfd6dddb20962cecff6ee5fe65e19d3923be20e52c5ab52ff877f7e4c32/antigravity-acp/brain/e517d0da-348b-40d3-9a23-763b736bc028/scratch/lib14/PiTower/Scratch/W23PinsAndSeeds.lean` (`sha256[:12]=cd651af5e538`), with zero short-name collisions across all `75` planned Wave 23 declarations and all `8,112` `Verified/` + Promo 14 declarations.

---

### 2.2 Track A — Weierstrass `ζ`, Legendre's Relation, Quasi-Periods, Second Kind, and Elliptic-Exponential Transcendence

#### Slot `W23-A1`: Weierstrass `ζ`-Function, Simple Lattice Zeros of `ellipticTheta`, and Legendre's Relation Without Contour Integrals
- **File:** `pitower/curriculum_memory/round8_swarm/wave23/w23_a1_weierstrass_zeta_and_legendre.lean`
- **Seat & Cap:** `gemini-pro-orchestrator-neon` (`≤ 980` lines, `≤ 68,000` bytes).
- **Zero-Contour-Integral Mechanism:**
  1. *Simple Lattice Zeros of `ellipticTheta` via Two-Sided Infinite Products:* Define `thetaProdPos τ w := ∏' n : ℕ, (1 + q^(2n+1) exp(2πiw))`, `thetaProdNeg τ w := ∏' n : ℕ, (1 + q^(2n+1) exp(-2πiw))`, and `thetaProd τ w := thetaProdPos τ w * thetaProdNeg τ w` (`q = exp(π i τ)`, `‖q‖ < 1`). In `W23PinsAndSeeds.lean`, we already kernel-proved:
     - `tprod_one_add_eq_zero_mul` (head-tail peeling via `tprod_eq_zero_mul'` + `multipliable_one_add_of_summable`),
     - `tprod_one_add_eq_zero_iff` (`∏' n, (1 + u n) = 0 ↔ ∃ n, 1 + u n = 0` in `16` lines via `Complex.cexp_tsum_eq_tprod` + `Multipliable.prod_mul_tprod_nat_mul' (f := fun m : ℕ => 1 + u m) (k := n₀ + 1)` — **important worker hint:** pass `(f := ...)` and `(k := ...)` explicitly to `Multipliable.prod_mul_tprod_nat_mul'` to avoid `whnf` higher-order unification timeouts), and
     - `differentiable_tprod_one_add_of_ball_bound` (`Differentiable ℂ` via `Summable.hasProdLocallyUniformlyOn_nat_one_add` on `Metric.ball 0 R` + `TendstoLocallyUniformlyOn.differentiableOn`).
     Shifting `w ↦ w + τ` peels `n = 0` from `thetaProdPos` and `thetaProdNeg`: `(1 + q exp(2πiw)) * thetaProdPos τ (w + τ) = thetaProdPos τ w` and `thetaProdNeg τ (w + τ) = (1 + q⁻¹ exp(-2πiw)) * thetaProdNeg τ w = q⁻¹ exp(-2πiw) (1 + q exp(2πiw)) * thetaProdNeg τ w`, giving `thetaProd τ (w + τ) = exp(-πi(τ + 2w)) * thetaProd τ w` without triple-product combinatorics. At `w₀ = (1 + τ)/2`, only the `n = 0` factor `1 + q exp(-2πiw)` of `thetaProdNeg` vanishes, and its derivative at `w₀` is `2πi ≠ 0`, so `deriv (thetaProd τ) w₀ ≠ 0` by `HasDerivAt.mul` without differentiating an infinite product. Dividing `ellipticTheta L` by `Θ_prod L z := thetaProd τ ((1 + τ)/2 + z / L.ω₁)` (`dslope` ratio near `L.lattice`) gives a `Λ`-periodic entire function, hence constant `c ≠ 0` by `IsZLattice.isCompact_range_of_periodic` + `Differentiable.apply_eq_apply_of_bounded` (`exists_ellipticTheta_ne_zero L`). This proves `ellipticTheta_eq_zero_iff_mem_lattice` and `deriv_ellipticTheta_ne_zero_of_mem_lattice`.
  2. *Closed-Form `weierstrassZeta`, Legendre's Relation, and Order-2 `ellipticZetaPsi`:* Using `ellipticTheta_neg` (proved in `W23PinsAndSeeds.lean`: `Θ(-z) = -exp(2πiz/ω₁) * Θ(z)`), `Z_1(z) := deriv Θ z / Θ z + πi/ω₁` is odd off `L.lattice`, satisfies `Z_1(z + ω₁) = Z_1(z)` and `Z_1(z + ω₂) = Z_1(z) - 2πik/ω₁` (`k = if 0 < (ω₂/ω₁).im then 1 else -1`), and has simple poles of residue `1` at `L.lattice`. Hence `-deriv Z_1 z - ℘_L(z)` extends across `L.lattice` (`dslope Θ l₀`) to a `Λ`-periodic entire function, equal to the constant `-zetaConst L` evaluated at `ω₁ / 2`. Setting `weierstrassZeta L z := if z ∈ L.lattice then 0 else Z_1 z - zetaConst L * z`, `weierstrassEta1 L := 2 * weierstrassZeta L (L.ω₁ / 2) = -zetaConst L * L.ω₁`, and `weierstrassEta2 L := 2 * weierstrassZeta L (L.ω₂ / 2) = -2πik/ω₁ - zetaConst L * L.ω₂` yields **Legendre's relation** `weierstrassEta1 L * L.ω₂ - weierstrassEta2 L * L.ω₁ = ± 2πi` by `field_simp; ring`. Finally, `ellipticZetaPsi L z := Θ z * deriv Θ z + (πi/ω₁ - zetaConst L * z) * Θ z ^ 2` is entire without piecewise branches (`differentiable_ellipticZetaPsi` proved in `W23PinsAndSeeds.lean`) and has order-2 growth via `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` on unit spheres `Metric.sphere z 1`.
- **Staged Execution Order:**
  - *Stage 1 Gate:* `ellipticTheta_eq_zero_iff_mem_lattice` and `deriv_ellipticTheta_ne_zero_of_mem_lattice`.
  - *Stage 2:* `hasDerivAt_weierstrassZeta`, `weierstrassZeta_neg`, `weierstrassZeta_sub_inv_tendsto_zero`, `weierstrassZeta_add_omega1`, `weierstrassZeta_add_omega2`, and `legendre_relation`.
  - *Stage 3:* `ellipticZetaPsi_growth` and `weierstrassZeta_package : ZetaQuasiPeriodPackage weierstrassZeta weierstrassEta1 weierstrassEta2`.
  - *Stage 4 (O3 Controls):* `o3_weierstrassZeta_not_periodic` (`η₁` and `η₂` cannot both vanish) and `o3_legendre_det_ne_zero`.
- **Fallback:** If bounding `deriv Θ` on `Metric.sphere z 1` runs long, differentiate `jacobiTheta₂_term` directly on fundamental parallelogram `P` (`IsCompact P` bounds `‖deriv Θ z₀‖ ≤ M'`, and `deriv Θ (z₀ + m ω₁ + n ω₂)` picks up only an affine factor `O(‖z‖) * ‖ellipticThetaMultiplier L n z₀‖`, giving order-2 growth with zero Cauchy integrals).

#### Slot `W23-A2`: Weierstrass `ζ` Addition/Duplication and Schneider's Theorems on Quasi-Periods and Elliptic Integrals of the Second Kind
- **File:** `pitower/curriculum_memory/round8_swarm/wave23/w23_a2_schneider_quasi_periods_and_zeta.lean`
- **Seat & Cap:** `gemini-pro-orchestrator-neon` (`≤ 900` lines, `≤ 62,000` bytes).
- **Decoupled Interface Contract (verbatim from `W23PinsAndSeeds.lean`):**

```lean
def ZetaQuasiPeriodPackage (ζ : PeriodPair → ℂ → ℂ) (η₁ η₂ : PeriodPair → ℂ) : Prop :=
  ∀ L : PeriodPair,
    (∀ z ∉ L.lattice, HasDerivAt (ζ L) (-PeriodPair.weierstrassP L z) z) ∧
    (∀ z : ℂ, ζ L (-z) = -ζ L z) ∧
    Tendsto (fun z : ℂ => ζ L z - 1 / z) (𝓝[≠] (0 : ℂ)) (𝓝 0) ∧
    (∀ z ∉ L.lattice, ζ L (z + L.ω₁) = ζ L z + η₁ L) ∧
    (∀ z ∉ L.lattice, ζ L (z + L.ω₂) = ζ L z + η₂ L) ∧
    η₁ L = 2 * ζ L (L.ω₁ / 2) ∧
    η₂ L = 2 * ζ L (L.ω₂ / 2) ∧
    η₁ L * L.ω₂ - η₂ L * L.ω₁ =
      (if 0 < (L.ω₂ / L.ω₁).im then 2 * Real.pi * Complex.I else -2 * Real.pi * Complex.I) ∧
    ∃ Ψ_ζ : ℂ → ℂ, Differentiable ℂ Ψ_ζ ∧
      (∀ z ∉ L.lattice, Ψ_ζ z = ellipticTheta L z ^ 2 * ζ L z) ∧
      ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ z : ℂ, ‖Ψ_ζ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ 2)
```
- **Mathematical Mechanism & Pinned Statements:**
  1. *Stage 1 Gate (`zeta_add_of_package` & `zeta_two_mul_of_package`):* Differentiate `F(z) := ζ L (z + w) - ζ L z - ζ L w - ((℘'(z) - ℘'(w)) / (℘(z) - ℘(w))) / 2` on the connected complement `U` (`1 < Module.rank ℝ ℂ`); `deriv F z = 0` by `weierstrassP_add` + `L.derivWeierstrassP_sq`, and as `z → 0` in `𝓝[≠] 0` the `-1/z` pole of `-ζ L z` cancels the `+1/z` pole of `-((℘'(z) - ℘'(w)) / (℘(z) - ℘(w))) / 2`, proving `F = 0`. Sending `z → w` in `𝓝[≠] w` gives `ζ L (2 * w) = 2 * ζ L w + (6 * ℘(w)^2 - g₂ / 2) / (2 * ℘'(w))` and inductive field membership `zeta_nat_mul_mem_of_package`.
  2. *Stage 2 (`weierstrassP_zeta_linear_alg_indep_of_package`):* By `exists_quasi_period_shift_ne_zero` (proved in `W23PinsAndSeeds.lean`), `(α, β) ≠ (0, 0)` and `η₁ ω₂ - η₂ ω₁ ≠ 0` force `α ω₁ + β η₁ ≠ 0 ∨ α ω₂ + β η₂ ≠ 0`, so shifting `z₀ + n * ω_j` drives `‖α z + β ζ_L z‖ → ∞` at fixed `℘_L(z₀)`, giving algebraic independence of `(℘_L(z), α z + β ζ_L(z))` over `ℂ`.
  3. *Stage 3 (`schneider_quasi_period_linear_form_of_package` & `schneider_second_kind_transcendental_of_package`):* Apply Promo 14 `schneider_lang_card_bound` (`N = 4, ρ = 2`, `Fin 6`: `(℘_L z, α z + β ζ_L z, ℘'_L z, g₂ / 2, α, β)`, `Q = (X 2, X 4 - X 5 * X 0, 6 * X 0 ^ 2 - X 3, 0, 0, 0)`, `Θ_SL = (ellipticTheta L)^2`, `Ψ₀ = ellipticPsi L`, `Ψ₁ = α * Θ^2 * z + β * Ψ_ζ`).
     - For **any** `(m, n) ∈ ℤ × ℤ` with `m ≠ 0 ∨ n ≠ 0`, reduce by `2`-divisibility induction on `m.natAbs + n.natAbs` to `(m', n')` not both even: then `ω' := m' ω₁ + n' ω₂ ∈ L.lattice` has `ω' / 2 ∉ L.lattice`, `℘'(ω'/2) = 0`, `℘(ω'/2)` algebraic over `ℚ`, `2 * ζ_L(ω'/2) = m' η₁ + n' η₂`, and evaluating at `w_r = ((2 * r + 1 : ℕ) : ℂ) * (ω' / 2)` puts `f 1 (w_r) = ((2 * r + 1 : ℂ) / 2) * (α * ω' + β * η(ω')) ∈ K` (**zero `SL(2, ℤ)` basis-change boilerplate**). Deduce `schneider_eta1_transcendental_of_package` (`α = 0, β = 1`) and `schneider_eta1_div_omega1_transcendental_of_package` (`α = -η₁/ω₁, β = 1`).
     - For non-torsion `u` (`∀ m ≥ 1, (m : ℂ) * u ∉ L.lattice`) with `IsAlgebraic ℚ (℘_L u)`, evaluate at `w_r = (r + 1) * u` via `weierstrassP_nat_mul_mem` + `zeta_nat_mul_mem_of_package` to obtain `Transcendental ℚ (α * u + β * ζ L u)`.
  4. *Stage 4 (O3 Controls):* `o3_zeta_linear_dep_at_zero_coeffs` and `o3_second_kind_needs_non_torsion_or_nonzero_coeffs`.
- **Fallback:** State `schneider_quasi_period_linear_form_of_package` for `L.ω₁, η₁ L` first, then extend to general `(m, n) ≠ (0, 0)` in Section 4 if under `780` lines.

#### Slot `W23-A3`: Unconditional Schneider Elliptic-Exponential Theorem on `(exp(γ z), ℘_L(z))` and Universal `π / ω` Transcendence
- **File:** `pitower/curriculum_memory/round8_swarm/wave23/w23_a3_schneider_elliptic_exponential.lean`
- **Seat & Cap:** `gemini-pro-orchestrator-argon` (`≤ 700` lines, `≤ 50,000` bytes).
- **Mathematical Mechanism & Pinned Statements (`100%` unconditional on Day 1):**
  1. *Stage 1 Gate (`exp_weierstrassP_alg_indep`):* By `exists_period_mul_re_ne_zero` (proved in `W23PinsAndSeeds.lean`), for `γ ≠ 0` at least one of `γ * L.ω₁`, `γ * L.ω₂` has nonzero real part; choosing `ω_± ∈ {± L.ω₁, ± L.ω₂}` with `0 < (γ * ω_±).re` gives `‖exp(γ * (z₀ + n * ω_±))‖ → ∞` while `℘_L(z₀ + n * ω_±) = ℘_L(z₀)`, proving `(exp(γ z), ℘_L(z))` algebraically independent over `ℂ`.
  2. *Stage 2 (`schneider_exp_mul_period_transcendental` & `transcendental_pi_div_period`):* Apply Promo 14 `schneider_lang_card_bound` at `N = 3, ρ = 2` (`Fin 5`: `(exp(γ z), ℘_L z, ℘'_L z, g₂ / 2, γ)`, `Q = (X 4 * X 0, X 2, 6 * X 1 ^ 2 - X 3, 0, 0)`, `Θ_SL = (ellipticTheta L)^2`, `Ψ₀ = (ellipticTheta L)^2 * exp(γ z)` bounded by `exp(‖γ‖ * ‖z‖) ≤ exp(‖γ‖^2 + ‖z‖^2)`, `Ψ₁ = ellipticPsi L`). For any `ω = m ω₁ + n ω₂ ∈ L.lattice` with `ω ≠ 0`, factor `ω = 2^t * ω'` with `ω' ∈ L.lattice` and `ω' / 2 ∉ L.lattice`: if `exp(γ * ω)` were algebraic over `ℚ`, then `exp(γ * ω' / 2)` would satisfy `X ^ (2 ^ (t + 1)) - C (exp(γ * ω)) = 0` (hence algebraic over `ℚ`), and evaluating at `w_r = ((2 * r + 1 : ℕ) : ℂ) * (ω' / 2)` contradicts `schneider_lang_card_bound`. Immediately deduce `transcendental_pi_div_period` (`∀ L, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → ∀ ω ∈ L.lattice, ω ≠ 0 → Transcendental ℚ ((Real.pi : ℂ) / ω)`) via `transcendental_pi_div_period_of_exp_mul_period` (proved in `W23PinsAndSeeds.lean` using `exp(π i) = -1`).
  3. *Stage 3 (`schneider_exp_and_weierstrassP_not_both_algebraic`):* For **every** `u ∉ L.lattice` and nonzero algebraic `γ`, `exp(γ * u)` and `℘_L(u)` cannot both be algebraic over `ℚ`: if `∃ m ≥ 1, (m : ℂ) * u ∈ L.lattice` (torsion `u`), then `ω := (m : ℂ) * u ∈ L.lattice \ {0}` and `exp(γ * ω) = (exp(γ * u)) ^ m` would be algebraic, contradicting Stage 2; if `∀ m ≥ 1, (m : ℂ) * u ∉ L.lattice` (non-torsion `u`), evaluating the `Fin 5` system at `w_r = (r + 1) * u` contradicts `schneider_lang_card_bound`.
  4. *Stage 4 (O3 Controls):* `o3_exp_zero_mul_period_algebraic` (proved in `W23PinsAndSeeds.lean`) and `o3_exp_pi_mul_I_isAlgebraic`.
- **Fallback:** Prove `schneider_exp_mul_period_transcendental` and `transcendental_pi_div_period` for `L.ω₁` first if the `2^t` halving lemma exceeds `60` lines, then add arbitrary `ω ∈ L.lattice \ {0}`.

---

### 2.3 Track B — Three-Term Ridout & `S`-Units, Order-1 Mahler Poly-Growth & Fermat Sum, and General Sturmian Transcendence

#### Slot `W23-B1`: Three-Term Ridout Core (`μ_x + μ_y + μ_z < 1`), Mahler-Parry Finite-Set `S`-Unit Equation, and Polya-Mahler Greatest Prime Factor Growth
- **File:** `pitower/curriculum_memory/round8_swarm/wave23/w23_b1_ridout_three_term_and_s_units.lean`
- **Seat & Cap:** `gemini-pro-orchestrator-neon` (`≤ 1,150` lines, `≤ 80,000` bytes).
- **Careful Binning & Parameter Choreography (verified algebraically):**
  1. *Symmetry Reduction (`ridout_three_term_ordered` -> `ridout_three_term_core`):* Since `x + y = z` and `Nat.Coprime x z ↔ Nat.Coprime y z`, every solution satisfies `x ≤ y` (so `(z : ℝ) / 2 ≤ y ≤ z`) or `y ≤ x` (swap `(x, g, μ_x) ↔ (y, a, μ_y)`). Prove `ridout_three_term_ordered` under `x ≤ y`, then wrap `ridout_three_term_core` as a `20`-line `Set.Finite.union`.
  2. *Degenerate-Base & Binning Choreography under `1 ≤ x ≤ y`, `x + y = z` (`2 ≤ z`):*
     - Let `δ := 1 - (μ_x + μ_y + μ_z) > 0`. Set `N_bin := max 2 (Nat.ceil (8 / δ) + 1)` and `η_bin := 1 / (N_bin : ℝ)` (`0 < η_bin < δ / 8`). Partition `1 ≤ x ≤ z` into the `N_bin` intervals `(z : ℝ) ^ ((q : ℝ) * η_bin) ≤ (x : ℝ) ≤ (z : ℝ) ^ (((q : ℝ) + 1) * η_bin)` (`q ∈ Fin N_bin`, `θ₀ := q * η_bin`).
     - **Bin `q = 0` (`1 ≤ x ≤ z ^ η_bin`):** Here `|1 - (y : ℝ) / (z : ℝ)| = (x : ℝ) / (z : ℝ) ≤ (z : ℝ) ^ (-(1 - η_bin)) < (z : ℝ) ^ (-(1 - 2 * η_bin))` (for `z ≥ 2`), with `μ_y + μ_z ≤ 1 - δ < 1 - 2 * η_bin`. Apply `Round8RidoutTwoSidedCore.ridout_two_sided_core` at `α = 1` directly (`20` lines; works even when `g = 1` or `f = 0`).
     - **Bins `1 ≤ q < N_bin` (`η_bin ≤ θ₀ ≤ 1 - η_bin`):** Handle `a = 1` (`z / 2 ≤ y = u_y ≤ c * z ^ μ_y` with `μ_y < 1`), `b = 1` (`z = u_z ≤ c * z ^ μ_z` with `μ_z < 1`), and `g = 1` (`z ^ θ₀ ≤ x = u_x ≤ c * x ^ μ_x` with `θ₀ > 0, μ_x < 1`) as `10`-line bounded-`z` cases, leaving `2 ≤ a, 2 ≤ b, 2 ≤ g`.
     - **Three-Base Vanishing & `roth_lemma_m_var` Contradiction:** Mirror `Round8RidoutTwoSidedCore` on `n_vars = m + 2 = 2 * M` rapidly growing solutions `(x_h, y_h, z_h)` in the fixed bin `θ₀` using `three_centre_auxiliary_of_slab_index` and `rothShift_three_base_eq_zero_criterion` (Promo 14 `Round8ThreeBaseRothShiftDivisibility`). Because `MvPolynomial.map (Int.castRingHom ℝ) (intShiftOne P) = rothShift P (fun _ => 1)` and `RothIndexGE P (fun _ => 1) r (M * (1 - ε))`, **every** `s ∈ (intShiftOne P).support` satisfies `M * (1 - ε) ≤ ∑ h, (s h : ℝ) / (r h : ℝ)`. Note also `0 ≤ 1 - θ₀ - η_bin` for all `q < N_bin` (equal to `0` at `q = N_bin - 1`, where `E = 1` still suffices). The `z_0 ^ r_0` lower-bound exponent of `a^A * b^B * g^G` is `[(1 - μ_y) + (1 - μ_z) + θ₀ * (1 - μ_x)] * M * (1 - ε) - O(η_roth)`, while the upper-bound exponent of `(∏ z_h ^ r_h) * E` is `[2 - (1 - θ₀ - η_bin)] * M + O(ε * M + η_roth + 1) = (1 + θ₀ + η_bin) * M + ...`; their leading difference per `M` is `(2 - μ_y - μ_z + θ₀ - θ₀ * μ_x) - (1 + θ₀ + η_bin) = 1 - μ_y - μ_z - θ₀ * μ_x - η_bin ≥ δ - η_bin > 7 * δ / 8 > 0`, forcing `(rothShift P (y / z)).coeff i = 0` for all `∑ i_h / r_h < η_roth` and contradicting `roth_lemma_m_var`.
  3. *Stage 3 (`s_unit_three_term_finite` & `eventually_exists_prime_gt_dvd_pow_sub_pow`):* For `S : Finset ℕ` with `∀ p ∈ S, Nat.Prime p` (**prime elements are essential so disjoint subsets produce pairwise coprime rounded bases**), partition prime divisors of coprime `x + y = z` into pairwise disjoint `S_x, S_y, S_z ⊆ S` (`≤ (2 ^ S.card)^3` triples) and round each via `Round8RidoutFiniteSet.exists_base_rounding_of_finset_prod_pow` with remainder exponents `< 1 / 4` (`3 / 4 < 1`). Deduce Polya-Mahler greatest prime factor growth `eventually_exists_prime_gt_dvd_pow_sub_pow` (`∀ a b M, 1 ≤ b → b < a → Nat.Coprime a b → ∀ᶠ n in atTop, ∃ p, Nat.Prime p ∧ M < p ∧ p ∣ (a ^ n - b ^ n)`) by applying `s_unit_three_term_finite` to `S = (Finset.range (M + 1)).filter Nat.Prime ∪ a.primeFactors ∪ b.primeFactors` on `b^n + (a^n - b^n) = a^n`.
  4. *Stage 4 (O3 Controls):* `o3_s_unit_needs_coprime` and `o3_three_term_mu_sum_eq_one_infinite` (both kernel-proved in `W23PinsAndSeeds.lean`).
- **Fallback:** If `eventually_exists_prime_gt_dvd_pow_sub_pow` pushes past `1,100` lines, stop cleanly after `ridout_three_term_core` + `s_unit_three_term_finite` + the two proved O3 controls.

#### Slot `W23-B2`: Order-One Mahler Polynomial-Growth Theorem, Additive Dichotomy, and Fermat Reciprocal Sum Transcendence
- **File:** `pitower/curriculum_memory/round8_swarm/wave23/w23_b2_mahler_poly_growth_and_fermat.lean`
- **Seat & Cap:** `gemini-pro-orchestrator-argon` (`≤ 1,200` lines, `≤ 90,000` bytes).
- **Mathematical Mechanism & Exact `fermatCoeff` Formula (`W23PinsAndSeeds.lean`):**
  1. *Critical Coefficient Check:* In `∑_{k ≥ 0} X^{2^k} / (1 + X^{2^k}) = ∑_{k ≥ 0} ∑_{m ≥ 1} (-1)^{m-1} X^{m * 2^k}`, writing `n = 2^v * u` (`u` odd) yields `v` even-`m` terms (`-1` each) and one odd-`m` term (`+1` at `k = v`), so the `n`-th coefficient is **`1 - v_2(n)`** (`fermatCoeff 0 = 0, 1 ↦ 1, 2 ↦ 0, 3 ↦ 1, 4 ↦ -1, 8 ↦ -2` — unbounded logarithmic growth `|fermatCoeff n| ≤ n + 1`, which is why polynomial-growth Mahler is genuinely needed). Use the fuel-bounded definition verified in `W23PinsAndSeeds.lean`:

```lean
def val2Aux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | k + 1, n + 1 => if (n + 1) % 2 = 0 then 1 + val2Aux k ((n + 1) / 2) else 0

def fermatCoeff (n : ℕ) : ℤ :=
  if n = 0 then 0 else 1 - (val2Aux n n : ℤ)

noncomputable def fermatPS (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.mk fun n => (fermatCoeff n : R)
```
  2. *Stage 1 Gate (`mahler_order_one_poly_growth_transcendental`):* Generalize `Round8MahlerOrderOneAndPaperfolding` from bounded coefficients `|F_n| ≤ M` to polynomial growth `|F_n| ≤ M * (n + 1) ^ r` (`(n + 1) ^ r * r₀ ^ n` is summable for `0 < r₀ < 1` via iterated geometric series / ratio bound `(n + 1) ^ r ≤ C_r * ((1 + r₀)/(2 * r₀)) ^ n`; the algebraic `Section 1` and `NumberField.house` orbit `Section 3` are unchanged). Deduce `mahler_additive_algebraic_imp_rational` (`F(X^d) = F(X) + C(X)` has `A = 1`, so `aeval (α ^ d^k) 1 = 1 ≠ 0` holds unconditionally, and algebraicity of `F(α)` forces `F(X) ∈ ℚ(X)` via univariate partial-fraction / Euclidean gcd reduction).
  3. *Stage 2 (`fermatPS_func_eq` & `fermatPS_transcendental_over_poly`):* Prove `(1 + X) * (fermatPS R).expand 2 _ = (1 + X) * fermatPS R - X` (`fermatCoeff (2k + 1) = 1` and `fermatCoeff (2k) - fermatCoeff k = -v_2(k) - (1 - v_2(k)) = -1`), and prove `fermatPS ℚ` transcendental over `ℚ[X]` (adapting `paperfoldPS_transcendental_core`: `(1 + X) q(X) p(X^2) = ((1 + X) p(X) - X q(X)) q(X^2)` forces `q.natDegree ≤ 1, p.natDegree ≤ 1`, ruled out by `fermatCoeff 0..4` in `5` lines of `linarith`).
  4. *Stage 3 (`transcendental_fermat_series` & `transcendental_sum_inv_fermat`):* Apply Stage 1 at `d = 2, A = 1 + X, B = 1 + X, C = -X, M = 1, r = 1` (`‖α‖ < 1 ⇒ α ^ 2^k ≠ -1`), then telescope `F(1/2) - F((1/2)^{2^K}) = ∑_{k < K} 1 / (2 ^ 2 ^ k + 1)` as `K → ∞` (`F((1/2)^{2^K}) → 0`) to prove `Transcendental ℚ (∑' k : ℕ, (1 : ℝ) / ((2 : ℝ) ^ (2 ^ k) + 1))`.
  5. *Stage 4 (O3 Controls):* `o3_order_one_mahler_needs_orbit_condition` (witnessed by `F = (1 - 2 * X) * thueMorseSignPS ℤ` at `α = 1 / 2`, where `A = (1 - X) * (1 - 2 * X)` vanishes at `k = 0` and the series evaluates to `0`) plus `o3_fermatCoeff_small_values` (`by decide` in `W23PinsAndSeeds.lean`).
- **Fallback:** If `mahler_additive_algebraic_imp_rational` (`ℚ(X)` vs `ℚ[X]` algebraicity-to-rationality lift for general `C`) exceeds `180` lines, state it as `mahler_additive_algebraic_imp_algebraic_ps` (non-transcendence over `ℚ[X]`) while keeping `mahler_order_one_poly_growth_transcendental`, `transcendental_fermat_series`, `transcendental_sum_inv_fermat`, and both O3 controls unconditional.

#### Slot `W23-B3`: General Sturmian Characteristic Word Transcendence Across All Bases via `ContFract`-Free Minimal-Error Denominator Doubling
- **File:** `pitower/curriculum_memory/round8_swarm/wave23/w23_b3_sturmian_word_transcendence.lean`
- **Seat & Cap:** `gemini-4-hydrogen` (`≤ 650` lines, `≤ 45,000` bytes).
- **Shared Definitions & Proved Seeds (verbatim from `W23PinsAndSeeds.lean`):**
  - `sturmianWord θ n := Nat.floor (((n + 2 : ℕ) : ℝ) * θ) - Nat.floor (((n + 1 : ℕ) : ℝ) * θ)`, `nearestInt x := Int.floor (x + 1 / 2)`, `signedErr x := x - (nearestInt x : ℝ)`, `intDist x := |signedErr x|`.
  - Already kernel-proved in `W23PinsAndSeeds.lean` (copy directly into Section 1): `sturmianWord_lt_two`, `sum_sturmianWord_range`, `intDist_le_abs_sub_int`, `intDist_eq_min_fract`, and `o3_sturmian_half_periodic_and_rational`.
- **Mathematical Mechanism (Zero `Mathlib.Algebra.ContinuedFractions` Dependency):**
  1. *Stage 1 Gate (`bestDenomSeq_doubling` & `sturmianWord_period_of_best_denom`):* By Dirichlet pigeonhole on `N + 1` fractional parts `Int.fract (j * θ)` in `[0, 1)`, for every `ε > 0` there is `q ≥ 1` with `intDist (q * θ) < ε` (and `0 < intDist (q * θ)` for `Irrational θ`). Define `bestDenomSeq θ 0 := 1`, `bestDenomSeq θ (k + 1) := Nat.find (exists_pos_intDist_lt θ (intDist (bestDenomSeq θ k * θ)))`.
     - *Doubling (`2 * q_k ≤ q_{k+2}`):* By `intDist_le_abs_sub_int`, `r₁ = q_{k+1} - q_k < q_{k+1}` forces `signedErr (q_k θ)` and `signedErr (q_{k+1} θ)` to have opposite signs; `r₂ = q_{k+2} - q_{k+1} < q_{k+2}` forces `signedErr (q_{k+1} θ)` and `signedErr (q_{k+2} θ)` to have opposite signs; hence `signedErr (q_k θ)` and `signedErr (q_{k+2} θ)` have the **same** sign, so `|signedErr (q_{k+2} θ) - signedErr (q_k θ)| < |signedErr (q_k θ)|`, forcing `q_k ≤ q_{k+2} - q_k`, i.e., `2 * q_k ≤ q_{k+2}`.
     - *Prefix periodicity (`i + 2 < q_{k+1} → sturmianWord θ (i + q_k) = sturmianWord θ i`):* For every `1 ≤ m < q_{k+1}`, `|e_k| ≤ intDist (m * θ) = min (Int.fract (m * θ)) (1 - Int.fract (m * θ))` gives `0 ≤ Int.fract (m * θ) + e_k ≤ 1`, with `< 1` strict by `Irrational θ` (`(m + q_k) * θ ∉ ℤ`). Thus `⌊(m + q_k) * θ⌋ = ⌊m * θ⌋ + nearestInt (q_k * θ)` at both `m = i + 1` and `m = i + 2`, cancelling `nearestInt (q_k * θ)` in `sturmianWord θ`.
  2. *Stage 2 (`not_eventually_periodic_sturmianWord`):* If `sturmianWord θ` were eventually `p`-periodic (`p ≥ 1`) from `n₀`, `sum_sturmianWord_range` gives `⌊(n₀ + m * p + 1) * θ⌋ = ⌊(n₀ + 1) * θ⌋ + m * S_block`, forcing `θ = S_block / p ∈ ℚ` as `m → ∞`, contradicting `Irrational θ`.
  3. *Stage 3 (`transcendental_sturmian_word_all_bases`):* Since `2 * q_k ≤ q_{k+2}`, `3 * q_{k+1} < 4 * q_k` and `3 * q_{k+2} < 4 * q_{k+1}` cannot both hold (`18 * q_k ≤ 9 * q_{k+2} < 16 * q_k`). Choosing `j ∈ {k, k + 1}` with `4 * q_j ≤ 3 * q_{j+1}` and `24 ≤ q_k` gives stammering window `(u, v, L) = (0, q_j, q_j + q_{j+1} - 2)` satisfying `(2 + 1 / 5) * q_j ≤ L`. Apply Promo 14 `transcendental_of_stammering_digits` + `irrational_digitSeries_of_not_eventually_periodic` to conclude `∀ b : ℕ, 2 ≤ b → ∀ θ : ℝ, 0 < θ → θ < 1 → Irrational θ → Transcendental ℚ (digitSeries b (sturmianWord θ))` (plus real shift-free corollary for any `θ : ℝ` via `Int.fract θ` if desired).
  4. *Stage 4 (O3 Controls):* `o3_sturmian_half_periodic_and_rational` (proved in `W23PinsAndSeeds.lean`) and `o3_sturmian_golden_matches_fibWord_prefix`.
- **Fallback:** Keep `0 < θ < 1` as the primary domain without adding an arbitrary-`ℝ` wrapper if near `550` lines.

---

## 3. Heavyweight Escalation Vote

**Heavyweight escalation: NO**

### Rationale and Post-Wave-23 Escalation Triggers
1. **Zero Active Deadlock:** Wave 22 finished with `pitower/contracts/deadlock_log.jsonl` at `0` bytes and all six worker modules (`3 Orch-Neon`, `2 Orch-Argon`, `1 Hydrogen`) passing `fast_staging_check.py --json` cleanly on the first sweep.
2. **Quota Reservation & Decomposition:** `gemini-4-carbon` execution remains strictly off-limits before `2026-12-05T06:31:56Z`. Every potential friction point in Wave 23 has been pre-decomposed and verified in `W23PinsAndSeeds.lean`: `W23-A1` avoids contour integrals and infinite-product differentiation altogether (`tprod_one_add_eq_zero_iff`, `differentiable_tprod_one_add_of_ball_bound`, `ellipticTheta_neg`, and `differentiable_ellipticZetaPsi` already proved), `W23-A2` and `W23-A3` avoid `SL(2, ℤ)` change-of-basis algebra via `2`-divisibility parity halving, `W23-B1` routes bin `q = 0` directly through `ridout_two_sided_core`, `W23-B2` pins the exact fuel-bounded `1 - v_2(n)` Fermat generating coefficients, and `W23-B3` eliminates `ContinuedFractions` via `nearestInt` / `intDist` sign alternation.
3. **Post-Wave-23 Escalation Triggers:** Escalate to a single `claude-fable-5-2` execution worker (never `gemini-4-carbon` prior to `2026-12-05T06:31:56Z`) in Wave 24 **only** if `pitower/contracts/deadlock_log.jsonl` records a genuine `≥ 2`-strategy or `≥ 30`-minute stall (`CLAUDE.md` §3.3) on either (a) the infinite-product / `dslope` constant-ratio step in `W23-A1` or (b) the `m + 2`-variable `[θ₀, θ₀ + η_bin]` exponent assembly in `W23-B1`, or if Wave 24 attacks multi-variable Baker linear forms in logarithms / multivariate Schneider-Lang where algebraic subgroup multiplicity estimates genuinely exceed `Orch-Neon` single-file decomposition.
