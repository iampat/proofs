# Post-Wave 23 Strategy Council — Round 1 Blind Memo (Member 2: Gemini 4 Carbon)

## 0. Goal Distance, Mode, and Governance Disclosure

- **Goal distance to `${}^4\pi \notin \mathbb{Z}$` before and after Wave 23 / Promo 15:** Unchanged since Round 2. The weakest named open statement with a kernel-checked implication to `${}^4\pi \notin \mathbb{Z}$` remains Schanuel's conjecture at `(i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi)` together with `ℚ`-linear independence of `1, \pi, {}^2\pi, {}^3\pi` (and its Round 8 subspace-predimension reformulation). Distance to the cousin targets (`t_2 \notin \mathbb{Q}`, `\pi^\pi \notin \mathbb{Q}`, `2^{2^{\sqrt{2}}} \notin \mathbb{Q}`) is likewise unchanged.
- **Bearing and authorization:** Every Promo 15 module and every proposed Wave 24 slot carries `bearing: none` toward `${}^4\pi \notin \mathbb{Z}$`. They are standalone Lean 4 transcendental and Diophantine number theory pillars authorized under the owner's written Hybrid Mode (`Approach 2 + Approach 3`) directive in `pitower/ADMISSION.md` (`2026-12-01T11:51Z`), claiming zero goal-distance movement.
- **Heavyweight escalation:** `NO`. Wave 23 completed cleanly with `pitower/contracts/deadlock_log.jsonl` empty (`0` bytes), no subgoal is stalled, and `gemini-4-carbon` has `18%` quota remaining through `2026-12-08T06:04:35Z` reserved for Strategy Council rounds and the end-of-round `Case for stopping`. All six Wave 24 slots below decompose cleanly within the regular worker pool (`3 gemini-pro-orchestrator-neon`, `2 gemini-pro-orchestrator-argon`, `1 gemini-4-hydrogen`).

---

## 1. Promo 15 Audit and Ready-to-Promote Candidate Set

### 1.1 Audit Findings Across Wave 23 Staging (`HEAD` `146f0bf`)

All six Wave 23 staging files are mathematically sound, clean-room, free of exclamation marks, free of Gate 4 forbidden tokens, free of intra-wave imports, and free of public short-name collisions across the existing `PiTower/Verified/` corpus. Following the Council 22 PascalCase staging-stem convention, no module stem requires renaming. Our line-by-line audit identified six concrete surgical cleanups and compositions, all applied and kernel-verified in our persistent scratch candidate set:

1. **`w23_a1_weierstrass_zeta_and_legendre.lean` → `Round8WeierstrassZetaAndLegendre.lean`:**
   - **Naming / convention trap fixed:** Staging exported `def nome (τ : ℂ) : ℂ := Complex.exp (Real.pi * Complex.I * τ)`. In modular-form formalizations `nome` frequently denotes `q = exp(2 * π * i * τ)`, whereas `exp(π * i * τ)` is Jacobi's half-nome. Renamed `nome` → `jacobiNome` (`norm_jacobiNome_lt_one`) to keep mathematical terminology exact and prevent future modular short-name collisions.
   - **Visibility for Wave 24:** Dropped `private` on `ellipticTheta_ne_zero_of_notMem_lattice`, `deriv_ellipticTheta_zero_ne_zero`, and `weierstrassEta1_eq` (`weierstrassEta1 L = -zetaConst L * L.ω₁`), exposing the exact constant-term bridge needed downstream.
   - **Soundness & attribution:** Proves `ellipticTheta_simple_lattice_zeros` via Jacobi's infinite product and Liouville compactness (`IsZLattice.isCompact_range_of_periodic`), constructs `weierstrassZeta`, `weierstrassEta1`, `weierstrassEta2`, and `ellipticZetaPsi` without contour integration, and proves `legendre_relation`, `legendre_det_ne_zero`, `ellipticZetaPsi_growth`, and `o3_weierstrassZeta_not_continuousAt_zero`. Novelty: `first formalization` (`LLM-audited` per §6.9, literature check `2026-12-02`; Mathlib `v4.36.0` has `PeriodPair.weierstrassP` in `Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass` but no Weierstrass `ζ`, quasi-periods `η₁, η₂`, or Legendre relation).

2. **`w23_a2_schneider_quasi_periods_and_zeta.lean` → `Round8SchneiderQuasiPeriodsAndZeta.lean` (composed with `W23-A1`):**
   - **Composition with `Round8WeierstrassZetaAndLegendre`:** Imported `Round8WeierstrassZetaAndLegendre` (and `Round8SchneiderLatticePeriods`), proved `zetaQuasiPeriodPackage_weierstrassZeta : ZetaQuasiPeriodPackage weierstrassZeta weierstrassEta1 weierstrassEta2`, and instantiated unconditional theorems `weierstrassZeta_add`, `weierstrassZeta_two_mul`, `weierstrassZeta_add_int_comb`, `weierstrassZeta_half_period`, `weierstrassP_zeta_linear_alg_indep`, `schneider_quasi_period_linear_form`, and `schneider_second_kind_transcendental`.
   - **Quasi-period corollaries & non-vacuity:** Added `transcendental_weierstrassEta1`, `transcendental_weierstrassEta2`, `exists_periodPair_transcendental_quasi_periods`, and `transcendental_weierstrassZeta_of_nonTorsion`.
   - **O3 upgrade on actual `weierstrassZeta` / `weierstrassEta1`:** Staging's sole O3 control (`o3_quasi_period_linear_form_needs_nonzero_coeffs`) only checked `0 * x + 0 * y = 0` without mentioning `PeriodPair` or `weierstrassZeta`. Added three substantive hypothesis-necessity controls on actual elliptic data:
     - `o3_quasi_period_linear_form_needs_algebraic_g2` (on `squarePeriodPair`, `g₃ = 0` is algebraic while `1 * ω₁ + 0 * η₁ = 1` is algebraic because `g₂` is transcendental),
     - `o3_quasi_period_linear_form_needs_algebraic_coeffs` (`(-weierstrassEta1 L) * L.ω₁ + L.ω₁ * weierstrassEta1 L = 0` with `L.ω₁ ≠ 0`),
     - `o3_second_kind_needs_isAlgebraic_weierstrassP` (refutes `schneider_second_kind_transcendental` when `IsAlgebraic ℚ (PeriodPair.weierstrassP L u)` is omitted, using a lattice `L` with algebraic `g₂, g₃` and transcendental periods at the non-torsion point `u = 1`).
   - **Attribution:** Schneider (1937, *Math. Ann.* 113, Satz I–II). Novelty: `first formalization` (`LLM-audited`).

3. **`w23_a3_schneider_elliptic_exponential.lean` → `Round8SchneiderEllipticExponential.lean`:**
   - **Scaffolding cleanup:** Marked the three Stage-1 conditional pass-through wrappers (`schneider_exp_weierstrassP_of_alg_indep`, `transcendental_exp_mul_lattice_point_of_statement`, `transcendental_pi_div_lattice_point_of_statement`) `private` so `Verified/` exports the unconditional theorems (`schneider_exp_weierstrassP_transcendental`, `exp_and_weierstrassP_not_both_algebraic`, `transcendental_exp_mul_lattice_point`, `transcendental_pi_div_lattice_point`, `schneider_weierstrassP_mul_transcendental`, `transcendental_weierstrassP_mul_half_omega1`), the reusable algebraic-independence combinator `alg_indep_of_unbounded_on_fibres`, the two explicit cardinality bounds, two non-vacuity existence witnesses, and four O3 controls.
   - **Attribution:** Schneider (1937, *Math. Ann.* 113, Satz II & III-CM). Novelty: `first formalization` (`LLM-audited`).

4. **`w23_b1_ridout_three_term_core.lean` → `Round8RidoutThreeTermCore.lean`:**
   - **Dead wrapper removed:** Deleted `three_term_exponent_margin` (`internal_refs = 0`; the bin proof `ridout_three_term_bin_finite` proves `1 < Δ` directly with `δ = σ / 4, ε' = σ / 8`).
   - **Unused-binder strengthening:** Staging's `ridout_three_term_ordered` carried an unused `Nat.Coprime a b` hypothesis masked by `let _ := hab` on line `1292` (because `rothShift_two_sided_divisibility` uses `IsCoprime y z` from `x + y = z` and `Nat.Coprime x y`, needing only `Nat.Coprime a g` and `Nat.Coprime b g`, whereas the unordered `ridout_three_term_core` genuinely uses all three coprimality hypotheses across the `x ≤ y` and `y ≤ x` branches). Dropped `Nat.Coprime a b` and `let _ := hab` from `ridout_three_term_ordered`, making it strictly stronger, and dropped the unused `hμx0` and `hμz0` parameters (and `let _ :=` masks) from `rothIndexGE_three_term_of_one_center` while retaining `hμy0 : 0 ≤ μy` (used in `1 - μy ≤ 1`).
   - **Attribution:** Ridout (1957, *Mathematika* 4) / Mahler (1933, *Math. Ann.* 107) three-base archimedean core. Novelty: `first formalization` (`LLM-audited`).

5. **`w23_b2_mahler_poly_growth_and_fermat.lean` → `Round8MahlerPolyGrowthAndFermat.lean`:**
   - **Dead tautology removed:** Deleted `o3_poly_growth_statement_implies_bounded_statement` (`internal_refs = 0`, pure specialization at `r = 0`), retaining all four substantive O3 controls (`o3_fermatCoeff_values`, `o3_additive_mahler_has_rational_solution`, `o3_sum_inv_fermat_bracket`, `o3_order_one_mahler_needs_orbit_condition`).
   - **Visibility for downstream Mahler work:** Dropped `private` on the 13 `EvalPS` / power-series evaluation and cancellation lemmas (`EvalPS`, `evalPS_C`, `evalPS_X`, `evalPS_add`, `evalPS_mul`, `evalPS_pow`, `evalPS_sum`, `summable_poly_mul_geom`, `evalPS_map_F`, `evalPS_map_expand`, `evalPS_map_coe_poly`, `coe_poly_expand`, `ps_mul_left_cancel`), which `w23_b2` had duplicated from `Round8MahlerOrderOneAndPaperfolding` because they were `private` there; verified zero short-name collisions across all modules.
   - **Attribution:** Mahler (1929, *Math. Ann.* 101), Nishioka (*Mahler Functions and Transcendence*, Lecture Notes in Math. 1631, 1996) for the additive algebraic-implies-rational dichotomy, and Golomb (1963) / Schwarz (1967) / Duverney (2001) for transcendence of `∑_{k=0}^∞ 1 / (2^{2^k} + 1)` via Mahler's method. Novelty: `first formalization` (`LLM-audited`).

6. **`w23_b3_sturmian_word_transcendence.lean` → `Round8SturmianWordTranscendence.lean`:**
   - **Unused-binder cleanups:** Dropped the unused `(hθ : Irrational θ)` hypothesis (and `let _ := hθ` at line `90`) from `exists_pos_intDist_lt` so Dirichlet's pigeonhole approximation holds unconditionally for every `θ : ℝ`; replaced `let _ := hθ0` + `by positivity` in `sturmianWord_lt_two` with explicit `mul_nonneg (Nat.cast_nonneg _) hθ0`; dropped the unused `θ < 1 →` hypothesis from `exists_bestDenomSeq_doubling_and_period`.
   - **Attribution:** Ferenczi–Mauduit (1997, *J. Number Theory* 67, 146–161) and Adamczewski–Bugeaud (2007, *Ann. of Math.* 165) for transcendence of Sturmian expansions in all bases `b ≥ 2` via Ridout stammering, proved here via greedy best-approximation denominators without continued-fraction prerequisites. Novelty: `first formalization` (`LLM-audited`).

### 1.2 Ready-to-Promote Scratch Candidate Table

Persistent scratch root:
`/Users/ali/.t3/userdata/providers/antigravity/ac0a3dfd6dddb20962cecff6ee5fe65e19d3923be20e52c5ab52ff877f7e4c32/antigravity-acp/brain/66cf7a08-60da-4065-9c63-e12e494825b1/scratch/promo15/src/PiTower/Verified/`

| Target `PiTower/Verified/` Module | Scratch SHA-256 (`12`) | Lines / Bytes | Public Thms / Defs | Bangs / Gate 4 / `let _` | Axioms (`#print axioms`) | Bearing |
|---|---|---|---|---|---|---|
| `Round8WeierstrassZetaAndLegendre.lean` | `9713995fb8c3` | `1,217` L / `61,695` B | `42` / `12` | `0` / `0` / `0` | `{propext, Classical.choice, Quot.sound}` | `none` |
| `Round8SchneiderQuasiPeriodsAndZeta.lean` | `50f0ac4f4689` | `978` L / `58,757` B | `21` / `1` | `0` / `0` / `0` | `{propext, Classical.choice, Quot.sound}` | `none` |
| `Round8SchneiderEllipticExponential.lean` | `bd0a36eac099` | `840` L / `48,691` B | `19` / `0` | `0` / `0` / `0` | `{propext, Classical.choice, Quot.sound}` | `none` |
| `Round8RidoutThreeTermCore.lean` | `d51ababe26af` | `1,435` L / `85,435` B | `5` / `0` | `0` / `0` / `0` | `{propext, Classical.choice, Quot.sound}` | `none` |
| `Round8MahlerPolyGrowthAndFermat.lean` | `bf727f64c48c` | `1,148` L / `93,345` B | `26` / `3` | `0` / `0` / `0` | `{propext, Classical.choice, Quot.sound}` | `none` |
| `Round8SturmianWordTranscendence.lean` | `a7cf21fbf69f` | `562` L / `30,217` B | `15` / `5` | `0` / `0` / `0` | `{propext, Classical.choice, Quot.sound}` | `none` |

All six modules compiled cleanly with `-DwarningAsError=true` to `.olean` in `.../scratch/promo15/build/PiTower/Verified/`, `PrintAxiomsPromo15.lean` exited `0` across all `128` public theorems/lemmas, and public short-name collision scanning across all `191 + 6 = 197` modules returned `0` collisions.

---

## 2. Wave 24 Six-Slot Frontier Plan (`3 Track A / 3 Track B`, Zero Intra-Wave Imports)

### 2.1 Strategic Rationale & 60-Second Falsification Notes

With `~5.4` days (`~130` hours) before discovery cutoff `2026-12-08T00:33:50Z`, Wave 24 should simultaneously **close two classical multi-theorem programs** unlocked by Promo 15 and **open a 3-wave runway to Chudnovsky's 1976 algebraic independence theorem** (`AlgebraicIndependent ℚ` of `π` and `Γ(1/4)`, hence unconditional `Transcendental ℚ (Real.Gamma (1 / 4))` and `Transcendental ℚ (Real.Gamma (1 / 3))` — leveraging `SylvesterResultantAndGelfond.gelfond_criterion` and `Round8BrownawellWaldschmidtGeneralPair`'s `Rep` machinery already in `Verified/`):

- **Track A (`3 × gemini-pro-orchestrator-neon`):**
  1. **`W24-A1` — Schneider 1937 Theorem III (Two-Curve Isogeny Dichotomy & Period Ratios):** Generalizes `cm_of_weierstrassP_alg_dep` to two distinct lattices `(℘_{L₁}(z), ℘_{L₂}(β * z))`, proves transcendence of `l₂ / l₁` for every pair of non-isogenous elliptic curves with algebraic invariants (evaluating at odd half-periods `(2 * r + 1) * (L₁.ω₁ / 2)` where `β = L₂.ω₁ / L₁.ω₁` maps directly to `(2 * r + 1) * (L₂.ω₁ / 2)`, needing zero addition-law algebra), proves two-curve elliptic Gel'fond–Schneider, and proves unconditionally via `Irrational (Real.sqrt 3)` that `squarePeriodPair` (`j = 1728`) and `hexagonalPeriodPair` (`j = 0`) are non-isogenous.
  2. **`W24-A2` — CM Quasi-Periods, Lemniscate & Equianharmonic Beta-Gamma Period Identities, Schneider 1941 Beta Transcendence, and Chudnovsky's Reduction:** Proves `weierstrassZeta` homothety in ~25 lines via `H'(z) = 0` on `(L.lattice)ᶜ` + oddness (avoiding `ellipticTheta` unfolding), evaluates `η₁(squarePeriodPair) = π` and `η₁(hexagonalPeriodPair) = 2 * π / √3` from CM symmetry + Legendre's relation, relates the real periods of `g₂ = 4, g₃ = 0` (`ϖ = Γ(1/4)^2 / (2 * √(2 * π))`) and `g₂ = 0, g₃ = 1` (`ω₁ = Γ(1/3)^3 / (2 * π)`, free of radical prefactors) to `Complex.betaIntegral` via the single-step substitutions `s(t) = ℘(t)^{-2}` and `s(t) = (4 * ℘(t)^3)^{-1}` on compact subintervals `[ε, ω₁/2 - δ] ⊂ (0, ω₁/2)` + `betaIntegral_convergent`, deduces transcendence of `ϖ`, `π / ϖ`, `Γ(1/4)^2 / √π`, and `Γ(1/3)^3 / π`, and proves Chudnovsky's formal reduction (`AlgebraicIndependent ℚ` of `(L.ω₁, η₁(L))` implies `AlgebraicIndependent ℚ` of `(π, Γ(1/4))` and `(π, Γ(1/3))`).
  3. **`W24-A3` — Chudnovsky 1976 Stage 1 (Trivariate `(z, ℘_L(z), ζ_L(z))` Algebraic Independence, Exact 2D Half-Period Grid Zero-Multiplicity Bound, and Sharp Pole-Clearing):** Note from 60-second exponent check: bivariate `P(℘_L(z), ζ_L(z))` at half-periods `ω₁/2 + m ω₁ + n ω₂` on a CM curve only sees `η₁` (`trdeg = 1`), so `S^2 M ≪ L_x` collides with `2 L_x ≪ M log E`; Chudnovsky's `trdeg ≥ 2` proof crucially uses **trivariate** `P(z, ℘_L(z), ζ_L(z))` where `z` has growth order `0` (`(1 + ‖z‖)^{Dz}`) while multiplying the Siegel unknowns to `Dz * Dx * Dy`. `W24-A3` proves trivariate algebraic independence over `ℂ` via the invertible `2 × 2` Legendre determinant shear, proves an **exact, slope-free 2D grid multiplicity bound** (`m, n ≤ Dz + Dy` and `t ≤ 2 * Dx` via 2D Lagrange interpolation + `weierstrassP_second_deriv_half_omega1_ne_zero`), and proves the sharp order-2 pole-clearing estimate separating `(1 + ‖z‖)^{Dz}` from `exp(C₂ * (2 * Dx + 2 * Dy) * ‖z‖^2)`.

- **Track B (`2 × gemini-pro-orchestrator-argon`, `1 × gemini-4-hydrogen`):**
  - *60-second pruning note on Baum–Sweet / Order-2 Mahler:* We tested both 1D Ridout stammering on Baum–Sweet (fails because zero blocks `[2 · 4^k, 3 · 4^k)` only give ratio `3/2 < 2`; Cobham's conjecture requires the Subspace Theorem) and linear-form Order-2 Mahler elimination `P₀ + P₁ F(z) + P₂ F(z^d)` (only gives vanishing order `3 L` vs house `H^{(d+1)[K:ℚ] L}`, failing when `‖α‖` is close to `1` unless paired with multivariate Nishioka Wronskians). We therefore defer Order-2 Mahler to an `Orch-Neon` Wronskian stage if desired later, and assign three completely airtight, zero-boilerplate pillars to `Orch-Argon` and `Hydrogen`:
  4. **`W24-B1` (`Orch-Argon` #1) — Mahler 1933 `S`-Unit Equation, Weighted Pillai Equation (`u * a^x = v * b^y + c`), Størmer's Consecutive-Smooth Finiteness (`1 + n = n + 1`), and Pólya–Mahler Greatest Prime Factor `P(a^n - b^n) → ∞`:** Directly consumes `Round8RidoutThreeTermCore.ridout_three_term_core` + `Round8RidoutFiniteSet.exists_base_rounding_of_finset_prod_pow` (`μ_x = μ_y = μ_z = 1/4 < 1/3`) and incorporates the saved controls in `ProvedB2.lean`. Notice that Pillai's equation needs **no** coprimality hypothesis on `(a, b)` once reduced by `d = gcd(v b^y, u a^x) ∣ c`, and Størmer's smooth-`n(n+1)` theorem drops out in 5 lines from `(1, n, n + 1)` in `mahler_sunit_equation_finite`.
  5. **`W24-B2` (`Orch-Argon` #2) — Adachi / Murty–Saradha / Baker Periodic Reciprocal Series, Dirichlet `L(1, χ)`, and Rational Digamma Differences:** Consumes `Round8BakerGeneralCorollaries.baker_linear_form_transcendental` (which requires zero `ℚ`-linear-independence pre-check on the logarithms). Grouping into period-`q` blocks `periodicRecipBlock q f k` gives `O(1/k^2)` absolute convergence when `∑_{r<q} f(r) = 0`, and for `1 ≤ j ≤ q - 1` and `x ∈ [0, 1]`, `Re(1 - ζ_q^j x) ≥ 1 - cos(2πj/q) > 0` stays strictly inside `Complex.slitPlane`, avoiding Abel-limit / branch-cut friction completely. Yields the `0`-or-transcendental dichotomy, transcendence of all non-vanishing algebraic zero-mean `L(1, χ)` series, unconditional transcendence of every rational digamma difference `∑_k (1/(q k + b) - 1/(q k + a))` (`1 ≤ b < a ≤ q`), and a non-trivial vanishing-sum O3 witness `f = (1, -3, 1, 1)` (`S(f) = log 2 - log 2 = 0`).
  6. **`W24-B3` (`Hydrogen` #1) — Erdős–Straus / Duverney / Roth Rapidly Convergent Reciprocal & Divisible-Engel Series and Sylvester's Sequence Boundary:** Consumes `Round8RothTheorem.roth_not_liouvilleWith` on series where **both** Mahler (`W23-B2`, which relies on `d = 2` rational telescoping) and Ridout (`Round8RidoutFiniteSet`, which requires fixed finite prime support) fail — proving transcendence for all super-cubic series `b_k^{3 + δ} ≤ b_{k+1}` (including `∑_{k=0}^∞ 1 / (2^{4^k} + 1)`) via the pre-proved 15-line inductive bound `(∏_{j ≤ k} b_j)^{θ - 1} ≤ b_{k+1}`, alongside divisible-Engel series `b_k ∣ b_{k+1}, b_k^{2 + δ} ≤ b_{k+1}`, and **Sylvester's sequence** (`s_{k+1} = s_k^2 - s_k + 1`, `∏_{j<k} s_j = s_k - 1`, `∑_{k=0}^∞ 1 / s_k = 1`) as the exact Roth-exponent-2 rational boundary witness.

### 2.2 Roster, Caps, and Import Matrix (Zero Intra-Wave Imports)

| Slot | Worker Model | Staging File (`wave24/`) | Cap (Lines / Bytes) | Allowed `PiTower.Verified.*` Imports Only |
|---|---|---|---|---|
| `W24-A1` | `gemini-pro-orchestrator-neon` | `w24_a1_schneider_isogeny_and_period_ratios.lean` | `≤ 950` L / `≤ 58` KB | `Round8SchneiderLangCardBound`, `Round8EllipticValenceAndComplexMultiplication`, `Round8SchneiderLatticePeriods`, `Round8SchneiderEllipticExponential`, `Round8SchneiderEllipticFoundation`, `Round8WeierstrassDifferentialRing` |
| `W24-A2` | `gemini-pro-orchestrator-neon` | `w24_a2_cm_beta_gamma_and_lemniscate.lean` | `≤ 1,250` L / `≤ 75` KB | `Round8WeierstrassZetaAndLegendre`, `Round8SchneiderQuasiPeriodsAndZeta`, `Round8SchneiderEllipticExponential`, `Round8EllipticValenceAndComplexMultiplication`, `Round8SchneiderLatticePeriods`, `Round8SchneiderPeriodTheorem`, `Round8SchneiderEllipticFoundation`, `Round8WeierstrassDifferentialRing`, `PiTranscendental` |
| `W24-A3` | `gemini-pro-orchestrator-neon` | `w24_a3_weierstrass_zeta_trivariate_and_zero_bound.lean` | `≤ 1,100` L / `≤ 68` KB | `Round8WeierstrassZetaAndLegendre`, `Round8SchneiderQuasiPeriodsAndZeta`, `Round8SchneiderEllipticFoundation`, `Round8WeierstrassDifferentialRing`, `Round8EllipticValenceAndComplexMultiplication` |
| `W24-B1` | `gemini-pro-orchestrator-argon` | `w24_b1_sunit_pillai_and_greatest_prime_factor.lean` | `≤ 800` L / `≤ 50` KB | `Round8RidoutThreeTermCore`, `Round8RidoutFiniteSet` |
| `W24-B2` | `gemini-pro-orchestrator-argon` | `w24_b2_baker_periodic_series_and_dirichlet_l1.lean` | `≤ 850` L / `≤ 52` KB | `Round8BakerGeneralCorollaries` |
| `W24-B3` | `gemini-4-hydrogen` | `w24_b3_roth_reciprocal_series_and_sylvester.lean` | `≤ 650` L / `≤ 40` KB | `Round8RothTheorem`, `Round8ExpRatIrrationalityExponent` |

### 2.3 Kernel-Verified Wave 24 Definitions, Statement Pins, and Pre-Proved Seeds

All definitions, `Prop` statement pins, and pre-proved seed/control theorems below were elaborated and compiled with `-DwarningAsError=true` (`rc = 0`, zero exclamation marks, zero warnings) in `/Users/ali/.t3/userdata/providers/antigravity/ac0a3dfd6dddb20962cecff6ee5fe65e19d3923be20e52c5ab52ff877f7e4c32/antigravity-acp/brain/66cf7a08-60da-4065-9c63-e12e494825b1/scratch/promo15/src/Wave24Pins.lean` (`sha12 = 45189b7891a0`, `321` L / `17,080` B). Note: avoid `Fin` matrix notation containing bangs in all worker files; use `fun i : Fin 2 => if i = 0 then ... else ...`.

#### Slot `W24-A1` (`w24_a1_schneider_isogeny_and_period_ratios.lean`)
```lean
/-- Complex multiplication / isogeny relation from `L₁` into `L₂`: a nonzero scalar maps `L₁.lattice` into `L₂.lattice`. -/
def IsLatticeIsogenous (L₁ L₂ : PeriodPair) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ l ∈ L₁.lattice, c * l ∈ L₂.lattice

theorem isogeny_of_weierstrassP_pair_alg_dep :
    ∀ (L₁ L₂ : PeriodPair) (β : ℂ), β ≠ 0 →
      ∀ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 →
        (∀ z : ℂ, z ∉ L₁.lattice → β * z ∉ L₂.lattice →
          MvPolynomial.eval (fun j : Fin 2 =>
            if j = 0 then PeriodPair.weierstrassP L₁ z else PeriodPair.weierstrassP L₂ (β * z)) P = 0) →
        ∃ m : ℕ, 1 ≤ m ∧ ∀ l ∈ L₁.lattice, (m : ℂ) * β * l ∈ L₂.lattice

theorem schneider_period_ratio_transcendental :
    ∀ (L₁ L₂ : PeriodPair),
      IsAlgebraic ℚ L₁.g₂ → IsAlgebraic ℚ L₁.g₃ →
      IsAlgebraic ℚ L₂.g₂ → IsAlgebraic ℚ L₂.g₃ →
      ¬ IsLatticeIsogenous L₁ L₂ →
      ∀ l₁ ∈ L₁.lattice, l₁ ≠ 0 → ∀ l₂ ∈ L₂.lattice, l₂ ≠ 0 →
        Transcendental ℚ (l₂ / l₁)

theorem schneider_two_curve_weierstrassP_transcendental :
    ∀ (L₁ L₂ : PeriodPair),
      IsAlgebraic ℚ L₁.g₂ → IsAlgebraic ℚ L₁.g₃ →
      IsAlgebraic ℚ L₂.g₂ → IsAlgebraic ℚ L₂.g₃ →
      ∀ β : ℂ, IsAlgebraic ℚ β →
        (¬ ∃ m : ℕ, 1 ≤ m ∧ ∀ l ∈ L₁.lattice, (m : ℂ) * β * l ∈ L₂.lattice) →
        ∀ u : ℂ, u ∉ L₁.lattice →
          (∀ k : ℕ, 1 ≤ k → (k : ℂ) * (β * u) ∉ L₂.lattice) →
          IsAlgebraic ℚ (PeriodPair.weierstrassP L₁ u) →
          Transcendental ℚ (PeriodPair.weierstrassP L₂ (β * u))

theorem not_isogenous_square_hexagonal :
    ¬ IsLatticeIsogenous squarePeriodPair hexagonalPeriodPair

-- Pre-proved O3 control seed (compiled in Wave24Pins.lean):
theorem o3_period_ratio_needs_not_isogenous (L : PeriodPair) :
    let L' := periodPairHomothety L 2 two_ne_zero
    IsLatticeIsogenous L L' ∧ IsAlgebraic ℚ (L'.ω₁ / L.ω₁)
```

#### Slot `W24-A2` (`w24_a2_cm_beta_gamma_and_lemniscate.lean`)
```lean
/-- Gauss's lemniscate constant `ϖ = 2 * ∫_0^1 (1 - x^4)^(-1/2) dx`. -/
noncomputable def lemniscateConst : ℝ :=
  2 * ∫ x in (0 : ℝ)..1, 1 / Real.sqrt (1 - x ^ 4)

theorem periodPairHomothety_weierstrassZeta :
    ∀ (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) (z : ℂ),
      weierstrassZeta (periodPairHomothety L c hc) (c * z) = weierstrassZeta L z / c

theorem cm_quasi_periods_square_and_hexagonal :
    weierstrassEta1 squarePeriodPair = (Real.pi : ℂ) ∧
    weierstrassEta2 squarePeriodPair = -(Real.pi : ℂ) * Complex.I ∧
    weierstrassEta1 hexagonalPeriodPair = 2 * (Real.pi : ℂ) / ((Real.sqrt 3 : ℝ) : ℂ)

theorem lemniscate_and_equianharmonic_period_formulas :
    lemniscateConst = Real.Gamma (1 / 4) ^ 2 / (2 * Real.sqrt (2 * Real.pi)) ∧
    (∃ L_lem : PeriodPair, L_lem.g₂ = 4 ∧ L_lem.g₃ = 0 ∧ L_lem.ω₁ = (lemniscateConst : ℂ) ∧
      L_lem.ω₁ * weierstrassEta1 L_lem = (Real.pi : ℂ)) ∧
    (∃ L_eq : PeriodPair, L_eq.g₂ = 0 ∧ L_eq.g₃ = 1 ∧
      L_eq.ω₁ = ((Real.Gamma (1 / 3) ^ 3 / (2 * Real.pi) : ℝ) : ℂ) ∧
      L_eq.ω₁ * weierstrassEta1 L_eq = 2 * (Real.pi : ℂ) / ((Real.sqrt 3 : ℝ) : ℂ))

theorem schneider_lemniscate_and_beta_gamma_transcendental :
    Transcendental ℚ lemniscateConst ∧
    Transcendental ℚ (Real.pi / lemniscateConst) ∧
    Transcendental ℚ (Real.Gamma (1 / 4) ^ 2 / Real.sqrt Real.pi) ∧
    Transcendental ℚ (Real.Gamma (1 / 3) ^ 3 / Real.pi)

theorem chudnovsky_cm_quasi_period_reduction :
    (∀ L : PeriodPair, L.g₂ = 4 → L.g₃ = 0 →
      AlgebraicIndependent ℚ (fun i : Fin 2 => if i = 0 then L.ω₁ else weierstrassEta1 L) →
      AlgebraicIndependent ℚ (fun i : Fin 2 => if i = 0 then Real.pi else Real.Gamma (1 / 4))) ∧
    (∀ L : PeriodPair, L.g₂ = 0 → L.g₃ = 1 →
      AlgebraicIndependent ℚ (fun i : Fin 2 => if i = 0 then L.ω₁ else weierstrassEta1 L) →
      AlgebraicIndependent ℚ (fun i : Fin 2 => if i = 0 then Real.pi else Real.Gamma (1 / 3)))
```

#### Slot `W24-A3` (`w24_a3_weierstrass_zeta_trivariate_and_zero_bound.lean`)
```lean
theorem z_weierstrassP_zeta_alg_indep :
    ∀ (L : PeriodPair) (P : MvPolynomial (Fin 3) ℂ), P ≠ 0 →
      ∃ z : ℂ, z ∉ L.lattice ∧
        MvPolynomial.eval (fun j : Fin 3 =>
          if j = 0 then z else if j = 1 then PeriodPair.weierstrassP L z else weierstrassZeta L z) P ≠ 0

theorem exists_half_period_grid_iteratedDeriv_ne_zero :
    ∀ (L : PeriodPair) (Dz Dx Dy : ℕ) (P : MvPolynomial (Fin 3) ℂ),
      P ≠ 0 → P.degreeOf 0 ≤ Dz → P.degreeOf 1 ≤ Dx → P.degreeOf 2 ≤ Dy →
      ∃ m ≤ Dz + Dy, ∃ n ≤ Dz + Dy, ∃ t ≤ 2 * Dx,
        iteratedDeriv t (fun z : ℂ =>
          MvPolynomial.eval (fun j : Fin 3 =>
            if j = 0 then z else if j = 1 then PeriodPair.weierstrassP L z else weierstrassZeta L z) P)
          (L.ω₁ / 2 + (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) ≠ 0

theorem trivariate_zeta_pole_clearing :
    ∀ (L : PeriodPair), ∃ C₁ C₂ : ℝ, 1 ≤ C₁ ∧ 0 < C₂ ∧
      ∀ (Dz Dx Dy : ℕ) (P : MvPolynomial (Fin 3) ℂ),
        P.degreeOf 0 ≤ Dz → P.degreeOf 1 ≤ Dx → P.degreeOf 2 ≤ Dy →
        ∃ Φ : ℂ → ℂ, Differentiable ℂ Φ ∧
          (∀ z : ℂ, z ∉ L.lattice →
            Φ z = PiTower.Round8SchneiderEllipticFoundation.ellipticTheta L z ^ (2 * Dx + 2 * Dy) *
              MvPolynomial.eval (fun j : Fin 3 =>
                if j = 0 then z else if j = 1 then PeriodPair.weierstrassP L z else weierstrassZeta L z) P) ∧
          (∀ z : ℂ, ‖Φ z‖ ≤ (∑ a ∈ P.support, ‖P.coeff a‖) * (1 + ‖z‖) ^ Dz *
            C₁ ^ (2 * Dx + 2 * Dy) * Real.exp (C₂ * ((2 * Dx + 2 * Dy : ℕ) : ℝ) * ‖z‖ ^ 2))
```

#### Slot `W24-B1` (`w24_b1_sunit_pillai_and_greatest_prime_factor.lean`)
```lean
theorem mahler_sunit_equation_finite :
    ∀ S : Finset ℕ,
      {t : ℕ × ℕ × ℕ | 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1 ∧
        ∀ p : ℕ, p.Prime → p ∣ t.1 * t.2.1 * t.2.2 → p ∈ S}.Finite

theorem pillai_equation_finite :
    ∀ (a b u v c : ℕ), 2 ≤ a → 2 ≤ b → 1 ≤ u → 1 ≤ v → 1 ≤ c →
      {p : ℕ × ℕ | u * a ^ p.1 = v * b ^ p.2 + c}.Finite

theorem stormer_smooth_consecutive_finite :
    ∀ S : Finset ℕ,
      {n : ℕ | 1 ≤ n ∧ ∀ p : ℕ, p.Prime → p ∣ n * (n + 1) → p ∈ S}.Finite

theorem polya_mahler_greatest_prime_factor_tendsto :
    ∀ (a b : ℕ), 1 ≤ b → b < a →
      Tendsto (fun n : ℕ => (a ^ n - b ^ n).primeFactors.sup id) atTop atTop

-- Pre-proved O3 controls (from ProvedB2.lean + Wave24Pins.lean):
-- o3_sunit_equation_needs_coprime, o3_pillai_needs_c_ne_zero, o3_pillai_needs_base_ge_two
```

#### Slot `W24-B2` (`w24_b2_baker_periodic_series_and_dirichlet_l1.lean`)
```lean
noncomputable def periodicRecipBlock (q : ℕ) (f : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ r ∈ Finset.range q, f r / ((q * k + r + 1 : ℕ) : ℂ)

theorem periodic_series_eq_cyclotomic_logs :
    ∀ (q : ℕ), 2 ≤ q → ∀ f : ℕ → ℂ,
      (∀ n : ℕ, f (n + q) = f n) →
      (∑ r ∈ Finset.range q, f r = 0) →
      Summable (fun k : ℕ => ‖periodicRecipBlock q f k‖) ∧
        let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))
        (∑' k : ℕ, periodicRecipBlock q f k) =
          -(1 / (q : ℂ)) * ∑ j ∈ Finset.Ico 1 q,
            (∑ r ∈ Finset.range q, f r * (ζ ^ j)⁻¹ ^ (r + 1)) * Complex.log (1 - ζ ^ j)

theorem baker_periodic_series_zero_or_transcendental :
    ∀ (q : ℕ), 2 ≤ q → ∀ f : ℕ → ℂ,
      (∀ n : ℕ, f (n + q) = f n) →
      (∑ r ∈ Finset.range q, f r = 0) →
      (∀ r < q, IsAlgebraic ℚ (f r)) →
      (∑' k : ℕ, periodicRecipBlock q f k) = 0 ∨
        Transcendental ℚ (∑' k : ℕ, periodicRecipBlock q f k)

theorem transcendental_digamma_rational_diff :
    ∀ (q a b : ℕ), 1 ≤ b → b < a → a ≤ q →
      Transcendental ℚ (∑' k : ℕ, (1 / ((q * k + b : ℕ) : ℝ) - 1 / ((q * k + a : ℕ) : ℝ)))

-- Pre-proved O3 seed (compiled in Wave24Pins.lean): o3_seed_period_four_vanishing_block
-- proving the nonzero 4-periodic zero-mean sequence `f = (1, -3, 1, 1)` gives exact sum `0`.
```

#### Slot `W24-B3` (`w24_b3_roth_reciprocal_series_and_sylvester.lean`)
```lean
def sylvesterSeq : ℕ → ℕ
  | 0 => 2
  | k + 1 => sylvesterSeq k ^ 2 - sylvesterSeq k + 1

theorem transcendental_rapid_reciprocal_series :
    ∀ (b : ℕ → ℕ) (c : ℕ → ℕ) (M : ℕ) (δ : ℝ),
      2 ≤ b 0 → 0 < δ → 1 ≤ M →
      (∀ k : ℕ, 1 ≤ c k ∧ c k ≤ M) →
      (∀ k : ℕ, (b k : ℝ) ^ (3 + δ) ≤ (b (k + 1) : ℝ)) →
      Transcendental ℚ (∑' k : ℕ, (c k : ℝ) / (b k : ℝ))

theorem transcendental_divisible_engel_series :
    ∀ (b : ℕ → ℕ) (c : ℕ → ℕ) (M : ℕ) (δ : ℝ),
      2 ≤ b 0 → 0 < δ → 1 ≤ M →
      (∀ k : ℕ, b k ∣ b (k + 1)) →
      (∀ k : ℕ, 1 ≤ c k ∧ c k ≤ M) →
      (∀ k : ℕ, (b k : ℝ) ^ (2 + δ) ≤ (b (k + 1) : ℝ)) →
      Transcendental ℚ (∑' k : ℕ, (c k : ℝ) / (b k : ℝ))

theorem transcendental_sum_inv_two_pow_four_pow_add_one :
    Transcendental ℚ (∑' k : ℕ, (1 : ℝ) / (2 ^ 4 ^ k + 1))

theorem o3_sylvester_reciprocal_sum_eq_one :
    (∑' k : ℕ, (1 : ℝ) / (sylvesterSeq k : ℝ)) = 1

-- Pre-proved seeds (compiled in Wave24Pins.lean):
-- sylvesterSeq_ge_two_and_prod, rapid_denom_prod_rpow_le
```

---

## 3. Evidence-Bound Verification Disclosure (`CLAUDE.md` §6.8)

- **Files read:** `CLAUDE.md`, `pitower/ADMISSION.md`, `pitower/purposes_round8.md`, `pitower/formal_lean/PiTower.lean`, `pitower/formal_lean/.lake/lean_env.json`, `pitower/scripts/audit_axioms.lean`, all six Wave 23 staging files (`pitower/curriculum_memory/round8_swarm/wave23/w23_*.lean`), the saved seed `ProvedB2.lean`, selected `PiTower/Verified/` dependencies (`Round8ThreeBaseRothShiftDivisibility`, `Round8MahlerOrderOneAndPaperfolding`, `Round8SchneiderLangCardBound`, `Round8SchneiderLatticePeriods`, `Round8EllipticValenceAndComplexMultiplication`, `Round8MahlerCompositePowAndRidoutThue`, `Round8SchneiderEllipticFoundation`, `Round8SchneiderTauAndJInvariant`, `NesterenkoModular`, `Round8BesselFunctionAlgIndep`, `Round8SiegelBesselLinearIndependence`, `Round8StammeringAndFibonacciWord`, `Round8MahlerInvarianceAndLeveque`, `Round8ThueEquationFiniteness`, `Round8RidoutFiniteSet`, `Round8MahlerFredholm`, `EisensteinQSeries`, `RamanujanDarbouxUniqueness`, `RamanujanHomogeneousInvariantPrimes`, `Round8MahlerClassification`, `Round8BrownawellWaldschmidtGeneralPair`, `SylvesterResultantAndGelfond`, `Round8BakerGeneralN`, `Round8BakerGeneralCorollaries`, `Round8ThueMorseMahler`, `Round8ChampernowneTranscendence`), and Mathlib's `Beta.lean` / `BohrMollerup.lean`.
- **Checks actually run and passed:**
  - Read-only `git rev-parse` (`HEAD = 146f0bf` on `pitower/round-8-part2`), `deadlock_log.jsonl` size check (`0` bytes), Gate 4 forbidden-token regex scan (`0` matches), exclamation-mark byte scan (`0` bangs), `let _` unused-binder scan, and public short-name collision scan across all `191` `Verified/` modules plus all `6` Promo 15 modules (`0` collisions).
  - Plain `lean -R ... -DwarningAsError=true -o ...` compilation to `.olean` against the prebuilt `9123491` `LEAN_PATH` inside persistent scratch (`.../scratch/promo15/`) for all `6` Promo 15 modules (`rc = 0` on all `6`), `#print axioms` verification (`PrintAxiomsPromo15.lean`, `rc = 0`, all `128` public theorems/lemmas use only `{propext, Classical.choice, Quot.sound}`), and kernel elaboration + seed compilation of `Wave24Pins.lean` (`rc = 0`).
- **Checks NOT run:** Did not run `lake build` or `audit_axioms.lean` in `pitower/formal_lean/`, did not run Python Gates 1, 2, or 6, did not list `councils/`, and did not open or search for `wave23_r1_fable.md`.
