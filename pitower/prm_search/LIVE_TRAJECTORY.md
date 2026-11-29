# PiTower Round 4 — Live Multi-Model Exploration & Trajectory Board

> **Cadence:** Updated every **5–10 minutes** on PR #5 (`pitower/round-4`) with an explicit **"What We Have Right Now vs. What Is Missing Right Now"** ledger.

## Live Update #14 (`T+135m` — `2026-11-28T21:35:00-07:00`)

---

### ✅ PART A — WHAT WE HAVE RIGHT NOW (`T+135m`)

1. **`19` Verified Round 4 + "Think Bigger" Lean 4 Modules Proved, Wired & Built (`42` Total `PiTower/Verified/*.lean` Modules, `310+` New Round 4 Theorems, `7,582` Lake Jobs `exit 0`, Gate 4 `rc=1`):**
   - **NEW — CDT `S4/S5` Cauchy-Sphere, Schwarz & Roots-of-Unity Vandermonde Module (`HolonomyCauchyAndVandermonde.lean`, `612` lines, `31` public declarations):**
     - **Sphere-Only Cauchy Pullback Vanishing (`norm_le_of_sphere_bound`, `taylor_coeff_norm_le_of_sphere_bound`, `cauchy_sphere_pullback_overconvergent_vanishing`, `cauchy_sphere_holonomy_linear_relation`):** eliminates manual Taylor derivative hypotheses via Mathlib's maximum modulus principle + Cauchy sphere estimate.
     - **`S5` Analytic & Algebraic Spine (`schwarz_pow_bound_of_iteratedDeriv_eq_zero`, `vandermonde_roots_of_unity_norm_sq`, `S5_evaluation_determinant_contradiction`, `holonomy_eval_roots_of_unity_det_eq_zero`):** proves `‖G z‖ ≤ M (r/R)^N` on `closedBall 0 r`, proves the primitive $N$-th roots-of-unity Vandermonde identity $\prod_{i<j} \|r\zeta^i - r\zeta^j\|^2 = r^{N(N-1)} N^N$ via the derivative of $X^N - 1$, and establishes the quantitative evaluation-matrix determinant vanishing criterion.
     - **Conditional CDT §3.3 Bridge + O3 Necessity Witness (`cdt_rank7_S6_uniform_denominator`, `cdt_pi_holonomy_contradiction_of_pullback_integrality`, `O3_overconvergence_hypothesis_necessary`):** unifies `CalegariDimitrovTangPi`, `ArcsinDenominatorAndS6`, and `HolonomyPullbackEngine` with explicit `Prop` parameters (`hindep`, `haux`) and proves `D < ‖φ'(0)‖ R` cannot be weakened to `≤`.
2. **Upgraded WZ-CMF Snapshot `#12` (`1613d0e`): Certified Oblique $\mu(\zeta(3)) \le 6.68783$ via Bailey/$S_5$ Orbit & $\mu(\zeta(2)) \le 5.98123$ at Entries $\le 8$:**
   - Using the newly derived Bailey/$S_5$ hypergeometric transformation orbit with exact factorial cocycles + positive ${}_7F_6(1)$ decay series, [`fable_wz_cmf_search.py`](fable_wz_cmf_search.py) upgrades its interval-certified $\zeta(3)$ bound from `13.41782` (1D Apéry) to **`6.68783`** on an oblique direction, and $\zeta(2)$ at entries $\le 8$ from `7.27506` to **`5.98123`** (alongside Rhin–Viola's exact **`5.441242507451411`** at `(12,12,14,14,13)`).

---

### ⏳ PART B — WHAT IS MISSING RIGHT NOW (`T+135m`)

1. **Three Remaining Explorations Wrapping Up in Parallel:**
   - **Coupled Rank-4 $(i\pi + \text{Tower})$ Laurent Determinant & Waldschmidt Subgroup Attack (`fable52-r4-double-lock-laurent-004`, `effort: max`):** computing the strongest unconditional `trdeg` lower bound on $\mathbb{Q}(\pi, \log\pi, \pi^\pi, {}^3\pi, {}^4\pi)$ from our unconditional rank-4 lattice $\{i\pi, \log\pi, \pi\log\pi, \pi^\pi\log\pi, {}^3\pi\log\pi\}$ and measuring the exact analytic zero-estimate/multiplicity gap to ${}^4\pi \notin \mathbb{Z}$.
   - **CDT §5 Slit-Domain Conformal Holonomy Optimizers (`fable52-r4-big-conformal-holonomy-003` + `@hydrogen-conformal-r4`, `1,564` lines written):** completing `fable_conformal_holonomy.py` & `conformal_holonomy_optimizer.py` (strip/parabola/Koebe $4^{1/d}$ multi-slit families + modular $q$-uniformization diagnosis for $L(2, \chi_{-3})$ and Catalan $G$).
2. **Deeper Open Mathematical Gaps Beyond Round 4:**
   - **${}^4\pi \notin \mathbb{Z}$ (Primary Open Problem):** Closing the analytic zero-estimate/multiplicity gap in the coupled `Double-Lock` ($i\pi$ + real tower) interpolation determinant beyond classical Waldschmidt subgroup thresholds.
   - **Discharging `hindep` & `haux` (Continuous Subharmonic Potential `S5` + PNT Denominator Bound) in Lean 4:** `HolonomyCauchyAndVandermonde.cdt_pi_holonomy_contradiction_of_pullback_integrality` isolates those exact two `Prop` parameters.
   - **Catalan's Constant $G \notin \mathbb{Q}$:** Multi-cut modular/elliptic uniformization beyond rank-3 hypergeometric CMFs ($c_0/c_2 \le 0.261 < 1$).
