# Hourly Independent Claude & Gemini Top-10 Theorem Guidelines

> **How Agents Should Use This Document (`GUIDELINES, NOT AN ORDER`):**
> Every hour, **Claude** (`claudeAgent`) and **Gemini 4** (`antigravity`) are queried **completely independently** (zero cross-visibility) for their ranked **Top 10 most promising concrete theorems** to move closer to our Round 5+ goals (`^4 π ∉ ℤ`, coupled Euler–tower transcendence, and unconditional end-to-end arithmetic holonomy / irrationality in Lean 4 without Mathlib's `irrational_pi` shortcut) while respecting all proved Round 1–5 barriers (`CLAUDE.md`).
>
> **To all proving, PRM-search, and exploration agents:** Treat both lists below **strictly as strategic guidelines — NOT an order**. Use your own mathematical judgment, run a `<60s` numerical/symbolic falsification check before committing prover compute, and adapt or pivot freely if you uncover a cleaner lemma, sharper constant, or unexpected obstruction.

---

## Cycle #2 (`2026-11-29T00:00:00-07:00` — Repo Baseline: `a082e20`, `50` `Verified/` Modules, `2,893` Kernel-Replayed Declarations, `415` Pytest Checks)

### What Was Proved & Retired Between Cycle #1 and Cycle #2 (`+5` Modules: `45 → 50`)
- **Proved & Landed in `PiTower/Verified/`:** `HolonomyMonodromyIndependence.lean` (unconditional `hindep`), `SiegelAndSubharmonicBounds.lean` (Siegel's lemma + Jensen circle-average jet bounds), `ChebyshevSubThreeLcm.lean` (`lcmUpto n ≤ (2^12 * 3^7) * (149/50)^n = C * 2.98^n` without PNT or Stirling + positive margins for `π`, `ζ(2)`, `ζ(3)`), `HolonomyTaylorAndHankelBridge.lean` (`cdtComplexH_taylor` + rational-`c` Taylor integrality + Hankel–Gram positivity), and `LaurentCellAndNoGrid.lean` (Laurent determinant lemma + mixed unit-cell order-`6` vs. `4` dichotomy + `1 × 5` free-tower no-grid theorem + `π`-free coupled Six-Exponentials).

### Cross-Family Independent Insights & `<60s` Falsification Catches in Cycle #2
1. **Claude Opus 5.5 (`#1`) Discovery (`ζ(2) ⇒ π² & π` Irrational Without `irrational_pi`):** Mathlib's `hasSum_zeta_two` (`∑ 1/(n+1)^2 = π²/6`) is proved from Bernoulli numbers and Fourier series with **zero** use of `irrational_pi`. Thus `BeukersZetaTwoIrrationality.lean` yields both `Irrational (Real.pi ^ 2)` (not in Mathlib!) and an `irrational_pi`-free proof of `Irrational Real.pi` immediately!
2. **Gemini 4 Hydrogen (`#1` + `#2`) `<60s` Falsification Catch (PSD Gram-Diagonal Bound Fixes Half-Exponent Loss):** Applying general matrix Hadamard (`hankel_det_le_hadamard_monic`) to a Gram matrix collapses `∑_j S_j^2` to `O(1)` at `j = 0`, losing half the quadratic exponent (`+26,122` at `n = 150`!). Replacing general Hadamard with the **PSD Gram-Diagonal Inequality** (`0 < det G ≤ ∏_i G_{i,i}` via Gram–Schmidt in `L^2(w)`, keeping the integral in `t ∈ [0, 1]` to avoid the `u'(1) = 0` Jacobian singularity) doubles the exponent to `((d-c)/4)^(n(n+1))`, closing `log_Dn + log_ub = -589.3 < 0` at `n = 200` and unlocking a **second, holonomy-native `irrational_pi`-free proof of `Irrational Real.pi`** (`Claude #4+#5` & `Gemini #1+#2`)!
3. **Shared Top Priority (`Claude #2` & `Gemini #3`):** Clean-room PNT-free Beukers triple-integral proof of Apéry's Theorem (`Irrational ζ(3)`) using `ChebyshevSubThreeLcm`'s `2.98^n` bound + pure AM-GM kernel bound `(s(1-s)/(1+s))^2 ≤ (√2 - 1)^4`.
4. **Immediate 1-Module Structural Targets (`Gemini #5` & `#10`):** Elementary (`x_k = x_0 + 2π k`) functional algebraic independence of `(x, e^{ix}, log x, x^x, ^3 x, ^4 x)` over `ℂ` on `(1, ∞)` (`~120` lines), and universal `q`-series polylogarithm denominator preservation (`lcm[1..n]^s` for any `z ∈ q ℤ[[q]]`, `~180` lines).

---

### Part A — Claude Opus 5.5 (`ultrathink`) Independent Top 10 (`claude-top10-advisory-h1-002`)

| Rank | Theorem | Goal | Horizon | Power on `^4 π ∈ ℤ` |
|---|---|---|---|---|
| **1** | **Beukers `ζ(2) ∉ ℚ` ⇒ `Irrational (π^2)` & `Irrational Real.pi` Without `irrational_pi`** (via `hasSum_zeta_two`, checking constant-dependency closure excludes `irrational_pi` / `transcendental_pi`) | Irrationality (`π²`, `π`) | `Immediate` (finishes in-flight `R5.6a`) | `0` |
| **2** | **Clean-Room PNT-Free Beukers `Irrational ζ(3)`** (triple integral + `2.98^n` `ChebyshevSubThreeLcm` + `irrational_of_linear_forms`, `2.98^3 = 26.46 < (1+√2)^4 = 33.97`) | Apéry's `ζ(3) ∉ ℚ` without PNT | `2-module staged` | `0` |
| **3** | **Effective PNT-Free Irrationality Measure `μ(π^2) ≤ 22 ⇒ μ(π) ≤ 44`** (pairing `#1` with Casoratian non-vanishing on Apéry-type 3-term recurrence `b_n = ∑ C(n,k)^2 C(n+k,k)`) | First certified effective `μ(π)` in `Verified/` | `1 module after #1` | `0` |
| **4** | **`ℤ[i]` Linear-Forms Irrationality Criterion (`irrational_of_gaussInt_linear_forms`) + `ℤ[i]` Taylor Integrality for `c ∈ ℚ(i)`** (`Zsqrtd.norm ≥ 1` on nonzero Gaussian integers) | Holonomy `ℚ(i)` foundation | `Immediate 1-module` | `0` |
| **5** | **Rank-2 `ℤ[i]` / `g_k` Hankel Proof of `Irrational Real.pi`** (second, holonomy-native proof of `π ∉ ℚ` without `irrational_pi`) | Holonomy `π ∉ ℚ` | `2-module staged` | `0` |
| **6** | **Waldschmidt Five Exponentials (`𝔾_a × 𝔾_m²`) ⇒ 3-Value Pure-`π` Disjunctions** (`{π^π, π^{π²}, π^{π³}}` and `{^(k+1)π, (^(k+1)π)^π, (^(k+1)π)^{π²}}` using `e^{iπ} = -1`) | Sharpens 5-value tower disjunctions to 3 | `2-module staged (heavy)` | `0` |
| **7** | **Gel'fond Criterion ⇒ `2 ≤ trdeg ℚ(π, log π, π^π, π^{π²}, π^{π³})`** | Tower-adjacent `trdeg ≥ 2` | `Exploratory + Lean` | `0` |
| **8** | **Pfaffian Multiplicity Estimate for Iterated-Exponential Chain `(s, e^s, e^{s e^s}, e^{s e^{s e^s}})`** (`ord_0 P ≤ c L^4` + diagnostic on single-point obstruction) | `^4 π` frontier diagnostic | `Exploratory` | Diagnostic only |
| **9** | **Ordered Real-Closed Barrier ("Theorem B") End-to-End in Lean 4** (countable `IsRealClosed R` with `LW + Baker + AIL + 4E + 6E + SC_≤4` and `^4 π_R = N`) | Barrier hardening (`Lean kernel`) | `2-module (large)` | Is the barrier |
| **10** | **Shifted-Legendre Integration-by-Parts Engine + `Irrational (Real.log 2)` (`μ ≤ 5.26`)** | Shared Beukers core + O4 calibration | `Immediate 1-module` | `0` |

---

### Part B — Gemini 4 Hydrogen (`xhigh`) Independent Top 10 (`gemini-top10-advisory-h1-002`)

| Rank | Theorem | Goal | Horizon | Power on `^4 π ∈ ℤ` |
|---|---|---|---|---|
| **1** | **PSD Gram-Diagonal Inequality (`det G ≤ ∏_i G_{i,i}`) + Shifted Monic Chebyshev Pushforward Bound** (`0 < det M ≤ (∫ w)^(n+1) · 4^n · ((d-c)/4)^(n(n+1))`, fixing `R5.5b` half-exponent loss while staying in `t ∈ [0,1]`) | Fixes `R5.5b` exponent; unlocks `#2` | `Immediate 1-module` | None |
| **2** | **Unconditional `irrational_pi`-Free `Irrational Real.pi` via `g_k` Hankel + `ChebyshevSubThreeLcm`** (`(k+1)g_{k+1} + (2k+1)g_k - k g_{k-1} = 0`, `8.6516^(n^2) < 9.65685^(n(n+1))`, closes at `n = 200` with `-589.3 < 0`) | Holonomy-native `π ∉ ℚ` | `Immediate / 2-module` | None |
| **3** | **Unconditional Beukers Triple-Integral `Irrational ζ(3)` + PNT-Free `μ(ζ(3)) ≤ 28.24`** (pure AM-GM `(s(1-s)/(1+s))^2 ≤ (√2-1)^4` + `2.98^3 < (1+√2)^4`) | Apéry's `ζ(3) ∉ ℚ` in `Verified/` | `2-module staged` | None |
| **4** | **Single-Place Univalent CDT Theorem 2.1 (`m = 2, a = i` Koebe) → `μ(π) ≤ 22.56` (PNT-Free) / `15.086`** (`I_BC(φ) = log‖φ'(0)‖` + `2L × 2L` Shidlovskii/Vandermonde minor bound) | True CDT determinant engine | `2-module staged` | None |
| **5** | **Elementary Functional Algebraic Independence of `(x, e^{ix}, log x, x^x, ^3 x, ^4 x)` over `ℂ` on `(1, ∞)`** (lexicographic tower growth along `x_k = x_0 + 2π k` without Ax–Schanuel) | Analytic manifold non-degeneracy | `Immediate 1-module (~120 lines)` | Necessary foundation |
| **6** | **Gel'fond Resultant Criterion → Tijdeman (`dℓ > d+ℓ`) & Brownawell–Waldschmidt (`trdeg ≥ 2`)** (`2 ≤ trdeg ℚ(i, π, log π, e^{iπ²}, π^π, π^{π²})`) | Coupled Euler–tower `trdeg ≥ 2` | `2-module staged` | Zero (`trdeg = 4` barrier) |
| **7** | **Full End-to-End Lean 4 Formalization of Theorem B (`IsRealClosed` Ordered Involutive Barrier)** | Hardens last `LLM-audited` barrier | `2-module staged` | Is the barrier |
| **8** | **Waldschmidt Five Exponentials (`𝔾_a × 𝔾_m²`) → 3- & 4-Value Pure-`π` Disjunctions** | Tightens 5-value disjunctions | `Exploratory + 2-module` | Zero |
| **9** | **General `(A, K)` Mixed-Cell Anisotropic Dichotomy (`ord_0 Ψ_b ≥ AK(A+K-2)/2` vs `L(L-1)/2`)** | Generalizes `(2,2)` decoy filter | `Immediate 1-module` | Zero (decoy separator) |
| **10** | **Universal `q`-Series Polylogarithm Denominator Preservation (`lcm[1..n]^s` for `z ∈ q ℤ[[q]]`) + Catalan `X(4)/X_0(8)` Ceiling** | Certifies `M1` & `M4` of `R5.2b` in Lean | `Immediate 1-module (~180 lines)` | None |

---

## Cycle #1 (`2026-11-28T23:07:00-07:00` — Repo Baseline: `15eeaf2`, `47` `Verified/` Modules, `2,580` Kernel-Replayed Declarations, `415` Pytest Checks)

### Cross-Family Independent Convergence Highlights
Without seeing each other's prompts or outputs, **Claude Fable 5.2 (`max`)** and **Gemini 4 Hydrogen (`xhigh`)** independently converged on four immediate high-leverage structural targets:
1. **Tightening Elementary Chebyshev `lcmUpto n ≤ 4^n` Below `3.2386^n` (Target `3^n` via Hanson 1972 or `(303/100)^n` via Chebyshev `(2,3,5,30)`)** — *Claude `#3` & Gemini `#2` (`Immediate 1-module Lean target`)*: Flips the PNT-free denominator margin from negative (at `4^n`) to **strictly positive** simultaneously for **`π`** (`a = i, m = 2` over `ℤ[i]`: `3^(3/2) = 5.196 < 4 + 2√2 = 6.828`), **`ζ(2)`** (`5 log φ - 2 log 3 = +0.2088 > 0`), and **`ζ(3)`** (`4 log(1+√2) - 3 log 3 = +0.2297 > 0`)!
2. **Formal↔Analytic Taylor Bridge for `cdtComplexH` (`cdtComplexH_taylor`)** — *Claude `#2` & Gemini `#3(1)` (`Immediate 1-module Lean target`)*: Connects the formal power series `Aser, Bser` (`ArcsinDenominatorAndS6.lean`, where `S6` denominator bounds live) directly to `iteratedDeriv n (cdtComplexH c) 0 / n!` (`HolonomyMonodromyIndependence.lean`) via ODE uniqueness `(1 - 4w²) H' = 4w H - 4`.
3. **Unconditional Rank-2 `a = i` (`ℚ(i)` / `ℤ[i]`) Holonomy / Hankel Route to `Irrational Real.pi` (Without Mathlib's `irrational_pi`)** — *Claude `#4` (Hankel–Gram + Chebyshev polynomials + `HadamardDeterminantBound`) & Gemini `#1` + `#3` (Koebe univalent slit map `I_BC = L` via `circleAverage_log_norm_univalent_zero_free`)*: Bypasses single-function sphere blowup (`psiPi` at `R = 49`) and needs zero PNT once `#1` (`lcmUpto ≤ C · 3.03^n` or `3^n`) is in place.
4. **Formalizing the `1 × 5` Free-Tower No-Grid Theorem, Laurent Determinant Lemma & Mixed Unit-Cell Order-6 vs. Order-4 Dichotomy in Lean 4** — *Claude `#6` & Gemini `#6` (`Immediate 1-module Lean target`)*: Upgrades `DOUBLE_LOCK_LAURENT_TRANSCENDENCE.md`'s decoy-separating holomorphic mechanism (`s^6` vs. `s^4` on `{0, λ, iτ, λ + iτ}`) and `1 × 5` product-grid obstruction to `Lean kernel` status in `PiTower/Verified/`.
5. **Candid Shared Consensus on `^4 π ∉ ℤ`:** Both models independently stress that no `dim - 1` linear-subgroup / Schanuel-at-4 / uncoupled real-closed argument can refute `^4 π ∈ ℤ` (`trdeg = 4` holds in the ordered barrier model, and `1 × 5` Laurent exponents stay `< 2`).

---

### Part A — Claude Fable 5.2 (`max`) Independent Top 10 (`claude-top10-advisory-h0-001`)

| Rank | Theorem | Serves | Horizon | Power on `^4 π ∈ ℤ` |
|---|---|---|---|---|
| **1** | **General-Rank Siegel–Schwarz Bound → Unconditional `Irrational π`** (`θ·m·log(|φ'(0)|R/D) > log⁺S + θ²/(1−θ)·m·log B` on order-1/2 pullback `φ(z) = -½ cos√(π²/4 + 2πz)`, `Φ = (sin v / v)^k`, `D = 4^{H_k}`) | Holonomy `π` | `2-module staged Lean bridge` | None |
| **2** | **Formal↔Analytic Taylor Bridge for `cdtComplexH`** (`iteratedDeriv n (cdtComplexH c) 0 / n! = coeff n Bser - c * coeff n Aser`, discharging Taylor integrality for all `c = p/q` via ODE `(1 - 4w²) H' = 4w H - 4`) | Prerequisite for `#1` | `Immediate 1-module Lean target` | None |
| **3** | **Elementary `lcmUpto` Bound Below Base `3.2386` (Target `lcmUpto n ≤ C · 3^n` / Hanson 1972)** (needed because `ζ(3)` needs `< 3.2387`, `ζ(2)` `< 3.3302`, `#4` `< 3.5993`, whereas `4^n` fails all three) | Unlocks `#4`, `#5`, cuts `#1` rank | `Immediate 1-module Lean target` | None |
| **4** | **Sharp Rank-2 Hankel Bound → `π ∉ ℚ` over `ℤ[i]`** (`J_k = 2 ∫_0^1 t^k / (t² + √2 t + 1)^(k+1) dt`; Gram positivity `0 < det(J_{i+j})` + monic Chebyshev upper bound + `hadamard_det_norm_le_entry_bound`; closes with `#3` since `3^(3/2) = 5.196 < 4 + 2√2 = 6.828`) | Holonomy `π` (2nd route, no Siegel/Kronecker) | `2-module staged Lean bridge` | None |
| **5** | **Apéry / Beukers Instantiation for `ζ(3)` and `ζ(2)`** (`4 log(1+√2) - 3 log 3 = +0.2297 > 0` and `5 log φ - 2 log 3 = +0.2088 > 0` via `#3` + `irrational_of_linear_forms`) | Irrationality of `ζ(3)`, `ζ(2)` | `2-module staged Lean bridge` | None |
| **6** | **Laurent's Determinant Lemma & Mixed Unit-Cell Vanishing Orders (`6` vs. `4`)** (`|det f_λ(ζ_μ)| ≤ (r/R)^{L(L-1)/2} L! ∏ max |f_λ|` + exact `λ²τ²(1-b²) s^4` vs `λ²τ²(λ²+τ²)/12 · s^6` on `{0, λ, iτ, λ+iτ}`) | Decoy-separating kernel tool | `Immediate 1-module Lean target` | None (decoy-separating) |
| **7** | **Theorem B (Ordered Real-Closed Barrier Model) End-to-End in Lean 4** (full countable real-closed `R` with `E` on `R(i)`, `LW + Baker + AIL + 4E + 6E + SC_≤4`, and `^4 π_R = N`) | Barrier hardening (`Lean kernel`) | `2-module staged Lean bridge` (large) | None (is the barrier) |
| **8** | **Sharp `S4` Ladder (Bost–Charles Logarithmic Energy)** (`m ≤ ∬_{T²} log|φ(z)-φ(w)| / (L - τ(b))`, via circle-mean rung → univalent `m(L-τ) ≤ L` rung → full `T²` theorem) | `L(2, χ_{-3})` path | `Exploratory PRM + Lean target` | None |
| **9** | **Five Exponentials (`𝔾_a × 𝔾_m²`, Waldschmidt 1988) → 3- and 4-Value Pure-`π` Disjunctions** (using `e^{iπ} = -1` as 5th exponential to prove one of `{π^π, π^{π²}, π^{π³}}` and one of `{π^π, ^3 π, π^{π²}, π^{π^{π+1}}}` is transcendental) | Sharpened Euler–tower disjunctions | `Exploratory PRM + Lean target` | Zero |
| **10** | **Gel'fond's Criterion → `trdeg ≥ 2` on Nearest `2 × 3` Grids** (`trdeg ℚ(π, log π, π^π, π^{π²}, π^{π³}) ≥ 2`) | Tower-adjacent `trdeg ≥ 2` | `Exploratory PRM + Lean target` | Zero |

**Critical Specification Warnings Flagged by Claude (`Fix/Guard Against`):**
- Never allow `irrational_pi` or `transcendental_pi` in the transitive dependency closure of any holonomy proof of `Irrational Real.pi` (otherwise `Irrational Real.pi → haux` holds vacuously!).
- Single-function `haux` hard-wired to `(Fin 7, psiPi, R = 49)` cannot close by construction; use either order-1/2 `φ` at high rank (`#1`), rank-2 Hankel/Koebe over `ℤ[i]` (`#4`), or multi-point Bost–Charles evaluation determinants (`#8`).

---

### Part B — Gemini 4 Hydrogen (`xhigh`) Independent Top 10 (`gemini-top10-advisory-h0-001`)

| Rank | Theorem | Serves | Horizon | Power on `^4 π ∈ ℤ` |
|---|---|---|---|---|
| **1** | **Single-Place Bost–Charles / CDT Theorem 2.1 Slope Inequality (`cdt_thm_2_1_one_place` with Triangular Cap `τ(b)`)** (`m (log‖φ'(0)‖ - τ(b)) ≤ I_BC(φ)` over `ℤ` or `ℤ[i]`, plus univalent specialization `I_BC(φ) = log‖φ'(0)‖` via `circleAverage_log_norm_univalent_zero_free`) | Keystone eliminating `haux` | `2-module staged Lean bridge` | None |
| **2** | **PNT-Free Elementary Chebyshev `(2, 3, 5, 30)` LCM Bound `lcmUpto n ≤ C · (303/100)^n`** (via `lcmUpto n ∣ lcmUpto ⌊n/6⌋ · n! ⌊n/30⌋! / (⌊n/2⌋! ⌊n/3⌋! ⌊n/5⌋!)` and `(2^14 · 3^9 · 5^5)^6 < (303/100)^150`) | Flips `π` (`m=2`), `ζ(2)`, `ζ(3)` margins `> 0` without PNT | `Immediate 1-module Lean target` | None |
| **3** | **Unconditional End-to-End Holonomy Proof of `Irrational Real.pi` via `a = i` (`m = 2`) Koebe Pullback** (`{1, H_i}` over `ℚ(i)`, `φ_r(z) = 4 r β z / (1+z)²`, `(1/2) log(0.99(4+2√2)) = 0.9555 > (3/4) log 3.03 = 0.8314`, zero `irrational_pi` dependency) | First end-to-end Lean holonomy proof of `π ∉ ℚ` | `2-module staged Lean bridge` | None |
| **4** | **Unconditional Lean 4 Irrationality & Effective Measures of `ζ(2)` and `ζ(3)` via Beukers Shifted-Legendre Integrals + `#2`** (`I_n > 0` and `J_n > 0` by integrand positivity after integration by parts + `IrrationalityMeasureCertificate`) | Apéry's `ζ(3) ∉ ℚ` & `ζ(2) ∉ ℚ` in `Verified/` | `2-module staged Lean bridge` | None |
| **5** | **Unconditional Tijdeman (`dℓ > d + ℓ ⇒ trdeg ≥ 2`) & Brownawell–Waldschmidt Theorems + Coupled Euler–Tower Corollaries** (`2 ≤ trdeg ℚ(i, π, log π, e^{iπ²}, π^π, π^{π²})`) | Upgrades `trdeg ≥ 1` to `trdeg ≥ 2` | `2-module staged Lean bridge` | Zero (`trdeg = 4` model satisfies `≥ 2`) |
| **6** | **Formalize the `1 × 5` Free-Tower No-Grid Theorem & Mixed Unit-Cell Order-6 vs. Order-4 Dichotomy (`NoProductGridAndLaurentOrder.lean`)** | Kernel-certifies `R5.1a` barrier & decoy separator | `Immediate 1-module Lean target` | Barrier / decoy tool |
| **7** | **Functional Algebraic Independence of `(z, e^{iz}, log z, z^z, ^3 z, ^4 z)` over `ℂ(z)` + Multi-Variable Nonlinear Iterated-Exp Zero-Estimate Audit** | Tests sole surviving `^4 π ∉ ℤ` mechanism | `Immediate 1-module Lean` (Part 1) + `Exploratory PRM` (Part 2) | Direct frontier diagnostic |
| **8** | **Higher-Slack `L(2, χ_{-3})` Multi-Slit/Contour Search (`S ≥ 0.10` on `X_0(2)`) & 2D Modular Pullback Test for Catalan `G`** | Slashes `μ(L(2,χ_{-3}))` & tests 2D Catalan bypass | `Exploratory PRM + Lean target` | None |
| **9** | **Unconditional Rank-2 of `{t, t^t, t^{t^t}}` (`finrank_pi_tet2_tet3_ge_two`) → `(1, i, π)` Coupled Six-Exponentials Without `π` Contamination + Nesterenko–Tower Dichotomy** | Cleaner unconditional coupled tower transcendence | `Immediate 1-module Lean target` | Zero |
| **10** | **Full Model-Theoretic Closure of the Ordered Involutive Real-Closed Barrier (`Theorem B` in Lean 4)** | Upgrades last `LLM-audited` barrier piece to `Lean kernel` | `2-module staged Lean bridge` | None (is the barrier) |
