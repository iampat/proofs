# Post-Wave 12 Strategy Council — Round 1 Memo (Gemini 4 Carbon)

**Date:** 2026-12-01 | **Author:** Gemini 4 Carbon | **Counterpart:** Claude Fable 5.2
**Context:** Round 8 Hybrid Extension (`pitower/ADMISSION.md`, Approach 2 frontier attacks + Approach 3 library pillars)
**Current `Verified/` Distance (`CLAUDE.md` §6.4):** Unchanged since Round 2 (`MinimalHypotheses.linIndep_tet3_and_step5_implies_not_int_tet4`). None of the promotions in Waves 1–11 moved the certified implication to `${}^4\pi \notin \mathbb{Z}` or settled a Track B cousin.

---

## 1. Wave 12 Audit and Selective `Verified/` Promotion Verdict

Wave 12 produced 21,061 lines of Lean across five files by repeating proof templates rather than factoring shared combinators. Indiscriminate 100% promotion (as done in Waves 10 and 11) must stop here.

| File | Lines | Verdict | Ruthless Justification |
|---|---:|---|---|
| `w12_a1` (`bivar_ga_gm_12_11_and_ga2_gm_11_10_engines`) | 2,926 | **PROMOTE** | Genuine structural step from pure `G_m^q` (`Round8BivarSiegelGmGeneral`) to coupled `G_a x G_m^{12}` (`sigma=9, E=55`) and `G_a^2 x G_m^{10}` with derivative jets (`sigma=15, E=91`) over `Z[X][Y]`. Closes the Chow-free `trdeg >= 3` grid-shrinking line permanently. |
| `w12_a2` (`effective_exp_pi_measure_and_trdeg3`) | 4,510 | **PROMOTE** | Proves the unconditional zero-threshold measure `HasPolyTranscendenceMeasureGenExp (exp pi) 1 2 2` via 2D Gaussian period points `r + s i` (`delta=1`) and zero-`e`/zero-`pi` `3 <= trdeg_Q` self-power theorems. Genuinely distinct complex lattice mechanism, despite heavy Mahler-induction boilerplate. |
| `w12_a3` (`general_log_rat_and_quad_gs_measures`) | 7,099 | **KEEP IN STAGING / ARCHIVE** | Textbook horizontal parameter drift (`exp omega = m in Z -> r in Q`; `2^(sqrt 2) -> a^(sqrt D)`). Introduces zero new transcendence ideas, clones `Round8EffectiveTwoSqrt2MeasureAndTrdegThree`, and adds 440 KB of kernel-replay drag for zero distance movement. |
| `w12_b1` (`s2_algebraic_superliouville_and_u2_exclusions`) | 5,077 | **REJECT MONOLITH; EXTRACT PART 1 ONLY** | Lines 70–390 (`height3_superRoot_ne_mult_dep_rat_pow`, `u2_ne_two_pow_rat`, `height234_algebraic_cliff_two`, 320 lines) give a clean structural contrast on `u_N` vs `t_N` and merit promotion ONLY if extracted standalone. Lines 391–5,010 (4,620 lines) clone `W11-B1` (`D=1 -> D>=1`) on `s_2`, which is already proved transcendental. |
| `w12_b2` (`effective_diophantine_gaps_and_cf_bounds`) | 1,449 | **KEEP IN STAGING / ARCHIVE** | Pure MVT Lipschitz wrappers (`abs_sub_ge_of_hasDerivAt_ge`), integer-power rewrites of `W11-B1`, and `GenContFract.of` re-exports of Wave 9 bounds. Zero new approximation exponents or structural separation. |

---

## 2. Approach 2 Proposals for Wave 13 (High-Risk, Non-Treadmill Attacks)

**Explicitly Banned in Wave 13:** Any `log r` / `a^(sqrt D)` / algebraic-parameter measure variants, MVT / Lipschitz / `GenContFract` wrappers, shrinking `19 -> 18` exponentials in `trdeg >= 3`, fixed-degree `D` re-runs on `s_N`, and repackaging existing `trdeg >= 2, 3` corollaries.

### A2-1 (Track A/B Group Geometry): Five Exponentials Codimension `2 -> 4` Zero-Stabilizer Closure via `(P^1)^4` Multilinear `degBox` Filtration
- **(i) Target:** Discharge `GaGm3ZeroEstimateOnScaleStatement` from `GaGm3RankOneStabilizerClosure.eq_zero_onScale_of_zero_stabilizer_irreducible`, proving `FrozenRound5.T_R5_five_exponentials` and `pi_three_value_of_fiveExponentials` (one of `pi^pi, pi^(pi^2), pi^(pi^3)` is transcendental).
- **(ii) Why non-treadmill:** `GaGm3MultiHomogeneousChowAndElimination` stalled at codimension 2 because naive Sylvester `Res_{X_0}(Q, d_W Q)` projects to `G_m^3` and squares `D_0 = N^{18}` (`N^{50} > N^{40}`). On `(P^1)^4`, `dim degBox(L_0, L_1, L_2, L_3) = prod (L_i + 1)` is linear in `L_0` (`H_0^2 = 0`), so 4-step multihomogeneous Hilbert-difference bounds scale as `24 D_0 D_1^3 = 24 N^{39} < N^{40} = T S^2`. Closing this settles Waldschmidt (1988) unconditionally in Lean 4 (while respecting Lock 1: it narrows pure-`pi` transcendence to 3 values without alone breaking defect-1 models).
- **(iii) Failure risk:** ~70%. Controlling positive-dimensional primary components of `(Q, d_W Q)` in `MvPolynomial (Fin 4) C` without squaring `D_0` requires either Chardin-Nesterenko unmixed Hilbert bounds or fraction-field `C(X_0)` subresultant linearity.
- **(iv) Kill-test / O3 control:** `<60s` exact-`Q` Python degree/Hilbert-difference test on random zero-stabilizer `Q` at `(d_0, d_1) = (3, 2)` checking `O(d_0 d_1^3)` vs `O(d_0^2 d_1^2)` scaling; O3 witness `o3_jet_order_necessary` (`X_3^2 - 1` at `gamma = i, tau = pi`).

### A2-2 (Track B/A Ideal Elimination): Measure-Free `A^2` Complete-Intersection Criterion (`9 x 8`) & Alternating-Liouville Barrier
- **(i) Target:** (a) Formalize in Lean the `W12-B3` Alternating-Liouville Single-Polynomial Barrier (`exists` algebraically independent `alpha, beta` and `P_m in Z[X,Y] \ {0}` with `deg_X, deg_Y >= 1`, `bivarSize <= C m^sigma`, `|P_m(alpha,beta)| <= exp(-c m^5)` at `sigma = 1`), and (b) prove that dense-scale `Q[X,Y]`-coprime pairs `(F_m, G_m)` with `E > 4 sigma` immediately refute `AlgebraicIndependent Q (alpha, beta)` via single-scale `res_Y` + `SylvesterResultantAndGelfond.gelfond_criterion` (zero base measure), then test discriminant-stripped `res_Y(Q_m, partial_Y Q_m)` curve perturbation on `V_C(Q_m)` (`Q_m = gcd_s P_{m,s}`) to close measure-free `9 x 8` (`4*17 = 68 < 72`) `trdeg >= 3` on `t_2` and `s_2`.
- **(ii) Why non-treadmill:** Waves 10–12 needed a univariate polynomial measure on the base anchor, locking out `s_2` (`(log H)^3` only), `u_2`, and `t_2`. In `Q[X,Y]`, height-1 primes are principal, making `(F_m, G_m)` coprimality vs shared `Q_m` the exact gateway to Philippon-Chudnovsky independence without `P^n` Chow schemes.
- **(iii) Failure risk:** ~15% on the formal barrier + coprime-pair criterion; ~65% on closing ramified `Q_m` perturbation without 2-var Chow forms.
- **(iv) Kill-test / O3 control:** `<60s` Python test on near-ramified `Q_m(X,Y)` at alternating-Liouville `(alpha, beta)` checking root-proximity exponent against Tijdeman's `9 x 8` bound; O3 control: collapse at rational exponent `theta = 2`.

### A2-3 (Track B + A Direct Crux): Unified 4-Target Kirby Relative-Predimension Distance Movement & `s = 0` Taylor-Scale Decoy Test
- **(i) Target:** (a) Move the `Verified/` distance metric (`CLAUDE.md` §6.4) across all four targets: prove that a single 1D Kirby relative-predimension step `delta(V_2 / V_1) >= 0` (zero Schanuel assumption on `V_1`) unconditionally implies `t_2 notin Q`, `pi^pi notin Q`, and `2^(2^(sqrt 2)) notin Q` (discharging `dim_Q(V_2/V_1) = 1` unconditionally via `Irrational pi` and Gel'fond-Schneider on `r^(r^r)` and `2^(sqrt 2)`), alongside `H_min` for `^4 pi notin Z`, with exponential-field countermodels proving `R_Round2 -> R'_Kirby` and `R'_Kirby -/-> R_Round2`. (b) High-risk analytic probe: test whether coupling `s = 0` rooted-tree factorial Taylor integrality of `f_h(s)` (`exp'(0) = 1`) with `f_h(i pi) = -1` (`forall h >= 1`) yields a well-posed analytic-rigidity hypothesis false under isotropic rescaling `E_(alpha)(z) = exp(alpha z)` (`alpha = pi / t_N ne 1`).
- **(ii) Why non-treadmill:** Directly remedies Round 8's zero `Verified/` distance movement since Wave 1 while confronting the `E_(alpha)` holomorphic decoy (`purposes_round8.md` §3 A2) where pure exponential-field algebra is blind.
- **(iii) Failure risk:** ~15% on the 4-target `Verified/`-ready strict reduction + countermodels; ~85% on finding an `E_(alpha)`-breaking analytic refinement escaping Lock-4 Jensen loss.
- **(iv) Kill-test / O3 control:** Candidate refinements must pass `round8_archive.py` (`E_alpha_base4`), fail at `^4 2 = 65536` and `^4 3`, and carry a non-implication countermodel (`CLAUDE.md` §1.4).

---

## 3. Approach 3 Proposals for Wave 13 (Non-Redundant Lean 4 Library Pillars)

We explicitly **reject** the `W12-B3` Part 3 `10^{26}` Farey / `4.96 x 10^{25}` degree-floor push as numerical inflation (`10^{12} -> 10^{19} -> 10^{26}`) and select three foundational pillars absent from both Mathlib `v4.36.0` and `PiTower/Verified/`:

1. **A3-1 — Exact Sharp Irrationality Measure `mu(e^(a/b)) = 2` (`W12-B3` Part 2):** Prove `|exp(1/k) - p/q| >= c_k / (q^2 log(q+2))` (`k >= 1, q >= 2`) and `not LiouvilleWith mu (exp r)` for all `mu > 2` and nonzero `r : Q` via the exact Hermite-Padé 3-term recurrence `X_{n+2} = -2(2n+3)b X_{n+1} + a^2 X_n` (`det = (-1)^(n+1) 2 a^(2n+1)`) and Case 1/Case 2 gcd-2 split. First sharp `mu = 2` theorem for a transcendental constant in the repo (prior measures only gave `mu > 3.57` or general `A=2` with `C >> 2`).
2. **A3-2 — Full Multi-Argument Lindemann-Weierstrass Theorem on `C`:** Mathlib `v4.36.0` provides only `Lindemann.AnalyticalPart`, and `PiTower/Verified/HermiteLindemann.lean` proved only single-argument `exp alpha`. Prove full `Q_bar`-linear independence of `exp o alpha` for pairwise distinct algebraic `alpha_1..alpha_n` and its equivalence with `AlgebraicIndependent Q (exp o beta)` for `Q`-independent algebraic `beta_1..beta_m`, yielding unconditional `trdeg >= m` for arbitrary `m`.
3. **A3-3 — Mahler's `A`–`S`–`T`–`U` Classification & `U`-Number Algebraic Independence:** Define Mahler's exponents `w_n(xi), w(xi)` and disjoint classes `A, S, T, U`; prove bivariate-resultant invariance of `U`-numbers under algebraic equivalence; certify `{e, pi, log 2, 2^(sqrt 2), e^pi}` are non-`U` (`S union T`) from Round 8 measures; deduce `AlgebraicIndependent Q (xi, lambda)` for every `xi` in that set and every Liouville/`U`-number `lambda`.

---

## 4. Concrete Wave 13 Steering Protocol and Round 2 Council Criteria

### 6-Worker Slot Allocation (Balanced 3 Approach 2 / 3 Approach 3; 50/50 Track A / Track B)

| Slot | Worker Model | Mode & Track | Assigned Target | Hard Line Budget |
|---|---|---|---|---:|
| `W13-A1` | `Orch-Neon` #1 | Approach 2 (Track A/B) | `A2-1`: `G_a x G_m^3` `(P^1)^4` multilinear `degBox` filtration (`24 D_0 D_1^3 < T S^2`) | `<= 900` lines |
| `W13-B1` | `Orch-Neon` #2 | Approach 2 (Track B/A) | `A2-2`: Alternating-Liouville barrier + coprime-pair `res_Y` + `9 x 8` `V(Q_m)` test | `<= 900` lines |
| `W13-B2` | `Hydrogen` #1 | Approach 2 (Track B/A) | `A2-3`: 4-target Kirby relative-predimension distance move + `s=0`/`i pi` `E_(alpha)` probe | `<= 850` lines |
| `W13-A2` | `Hydrogen` #2 | Approach 3 (Track A) | `A3-2`: Full multi-argument Lindemann-Weierstrass (`Q_bar`-linIndep `<->` `trdeg = m`) | `<= 900` lines |
| `W13-A3` | `Orch-Argon` #1 | Approach 3 (Track A) | `A3-1`: Sharp `mu(e^(a/b)) = 2` & `1/(q^2 log q)` bound from pre-verified `W12-B3` blueprint | `<= 550` lines |
| `W13-B3` | `Orch-Argon` #2 | Approach 3 (Track B/A) | `A3-3`: Mahler `A`–`S`–`T`–`U` classification, `U`-invariance & Liouville independence | `<= 750` lines |

### Anti-Drift Guardrails & Round 2 Debate Criteria with Fable
- **Model-profile fit (`CLAUDE.md` §6.12):** `Orch-Argon` receives only self-contained algebraic/calculus blueprints (`A3-1`, `A3-3`), never open-ended crux invention. `Orch-Neon` and `Hydrogen` take the commutative-algebra, ideal-elimination, and model-theoretic crux tracks.
- **Anti-bloat gate:** Hard cap of `<= 950` lines target (`1,200` absolute ceiling) per `.lean` file; automatic rejection from `Verified/` if a worker copy-pastes >50 lines of `Verified/` proof code instead of importing/parameterizing existing lemmas.
- **10-minute falsification pivot:** If an Approach 2 `<60s` Python kill-test fails (`W13-A1`, `W13-B1`, `W13-B2`), the worker formalizes the exact minimal obstruction/counterexample theorem (`<= 500` lines) rather than drifting into banned horizontal variants.
- **Round 2 Alignment Questions for Fable:** (1) Confirm Wave 12 promotion cut (`w12_a1`, `w12_a2`, and standalone 320-line Part 1 of `w12_b1` only; reject `w12_a3`, `w12_b1` Part 2, `w12_b2` from `Verified/`). (2) Choose `(P^1)^4` `degBox` Hilbert-difference vs `C(X_0)` subresultant elimination for `W13-A1`, and pit any competing Fable non-Lock-1 crux idea against `A2-2`/`A2-3`. (3) Confirm replacing the `10^{26}` Farey push with `mu(e^(a/b))=2`, full Lindemann-Weierstrass, and Mahler `A`–`S`–`T`–`U` (or Baker linear forms in logarithms if Fable demonstrates `<900`-line feasibility).
