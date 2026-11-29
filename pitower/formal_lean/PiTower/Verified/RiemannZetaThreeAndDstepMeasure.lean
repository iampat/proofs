import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import PiTower.Verified.BeukersZetaThreeIrrationality
import PiTower.Verified.BeukersZetaTwoIrrationality
import PiTower.Verified.IrrationalityMeasureCertificate

/-!
# Canonical `riemannZeta` & `LiouvilleWith` Bridges + Universal `d`-Step Effective Measure Engine
(`PiTower.Verified.RiemannZetaThreeAndDstepMeasure`)

Wave-5B module (`R5.7f`) providing two unconditional, PNT-free, `irrational_pi`-free additions to
`PiTower/Verified/`:

1. **Part 1 — Mathlib Canonical `riemannZeta 3`, `riemannZeta 2` & `¬ LiouvilleWith` Bridges:**
   - Identifies Mathlib's `riemannZeta (k : ℂ)` (`k > 1`) with `((∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ k : ℝ) : ℂ)`
     via `zeta_eq_tsum_one_div_nat_add_one_cpow` and `Complex.ofReal_tsum`.
   - Specializes to `riemannZeta_three_eq_zetaThree`, `apery_irrational_re_riemannZeta_three`,
     `apery_riemannZeta_three_ne_rat : ∀ q : ℚ, riemannZeta 3 ≠ (q : ℂ)`, and the analogous
     `riemannZeta 2` results (`riemannZeta_two_eq_zetaTwo`, `beukers_riemannZeta_two_ne_rat`),
     verified free of `irrational_pi`, `transcendental_pi`, `hasSum_zeta_two`, and PNT.
   - Proves general bridges from bounded-denominator approximation bounds (`∃ B, ∀ a b, ...`) and
     effective lower bounds (`c * b ^ (-μ) ≤ |θ - a / b|`) to Mathlib's `¬ LiouvilleWith p θ` and
     `¬ Liouville θ`, plus squaring transfer `liouvilleWith_sq_of_mul_two` / `not_liouvilleWith_of_sq`.
   - Deduces unconditional PNT-free Mathlib-vocabulary bounds:
     * `not_liouvilleWith_zetaThree_283_div_10` (`¬ LiouvilleWith (283 / 10) zetaThree`),
     * `not_liouvilleWith_zetaThree` (`¬ LiouvilleWith 29 zetaThree`),
     * `not_liouvilleWith_re_riemannZeta_three` (`¬ LiouvilleWith 29 (riemannZeta 3).re`),
     * `not_liouvilleWith_zetaTwo` (`¬ LiouvilleWith 22 zetaTwo`),
     * `not_liouvilleWith_re_riemannZeta_two` (`¬ LiouvilleWith 22 (riemannZeta 2).re`),
     * `not_liouvilleWith_pi_sq` (`¬ LiouvilleWith 22 (Real.pi ^ 2)`),
     * `not_liouvilleWith_pi` (`¬ LiouvilleWith 44 Real.pi`) and `not_liouville_pi`,
     all with zero transitive dependency on `irrational_pi`, `transcendental_pi`, or PNT.
2. **Part 2 — Universal `d`-Step Recurrence Non-Collinearity & Windowed Effective Measure Engine:**
   - `linear_recurrence_zero_tail`: any `(d + 1)`-term homogeneous linear recurrence over an
     integral domain with nonzero leading coefficient (`c t (Fin.last d) ≠ 0` for `t ≥ n₀`) that
     vanishes on a length-`d` window `{n, ..., n + d - 1}` (`n ≥ n₀`) vanishes identically for all
     `m ≥ n`.
   - `dstep_noncollinear_det_ne_zero_from` & `dstep_noncollinear_det_ne_zero`: if `p, q : ℕ → ℤ`
     satisfy a common `(d + 1)`-term linear recurrence over `ℝ` (with specializations over `ℤ` and
     `ℚ`) with `c t (Fin.last d) ≠ 0`, and `q m * θ - p m ≠ 0` infinitely often while
     `|q m * θ - p m| → 0`, then for EVERY `n ≥ n₀`, the length-`d` window `{n, ..., n + d - 1}`
     contains `i < j < d` with `p (n + i) * q (n + j) - q (n + i) * p (n + j) ≠ 0`.
     Automatically forces `2 ≤ d` (`dstep_order_ge_two`).
   - `dstep_irrationality_measure_bound_from`, `dstep_irrationality_measure_le`, and
     `dstep_not_liouvilleWith`: selects a non-collinear pair inside each window `{n, ..., n + d - 1}`
     and dispatches into `IrrationalityMeasureCertificate`, proving `μ(θ) ≤ 1 + σ / τ` and
     `¬ LiouvilleWith μ θ` (for all `μ > 1 + σ / τ`) with ZERO `2 × 2` Casoratian or sign-alternation
     proof and ZERO loss in the asymptotic exponent `1 + σ / τ` (only a fixed prefactor `exp (σ d)`).
3. **Part 3 — O3 Hypothesis-Necessity & Non-Vacuity Witnesses:**
   - `stutteringPellP` / `stutteringPellQ` (`d = 3`, 4-term integer recurrence for `1 + √2`):
     * `o3_order3_consecutive_det_can_vanish`: consecutive `2 × 2` determinants vanish at EVERY
       even step `2 k` (infinitely often), yet every length-`3` window has a nonzero `2 × 2` minor.
     * `stutteringPell_satisfies_dstep_bridge` & `stutteringPell_not_liouvilleWith`: full
       end-to-end non-vacuity check deriving `¬ LiouvilleWith (5 / 2) (1 + √2)` via `d = 3`.
   - `o3_leading_coeff_zero_breaks_zero_tail` & `o3_leading_coeff_zero_breaks_noncollinearity`:
     dropping `c t (Fin.last d) ≠ 0` at a single index `t = 0` allows a nonzero tail and breaks
     window non-collinearity at `n = 0`.
   - `o3_hlim_necessary_for_noncollinearity` & `o3_hne_necessary_for_noncollinearity`.
   - `o3_rational_liouvilleWith_dichotomy`: every `q : ℚ` satisfies `LiouvilleWith 1 (q : ℝ)` yet
     fails `LiouvilleWith p (q : ℝ)` for every `p > 1` and fails `Liouville (q : ℝ)`.
   - `o3_denom_bound_eq_exponent_does_not_exclude_liouvilleWith`: `θ = 0, p = 1` shows the strict
     inequality `q < p` in `not_liouvilleWith_of_denom_bound_lt` cannot be weakened to `q ≤ p`.

## O5 Novelty & Literature Check (`2026-11-29`)
- **Novelty tag:** `first formalization` (for the universal `d`-step recurrence non-collinearity
  window engine `dstep_noncollinear_det_ne_zero` / `dstep_not_liouvilleWith` and the Mathlib
  canonical `riemannZeta 3` irrationality & `¬ LiouvilleWith 29` / `¬ LiouvilleWith 44 Real.pi`
  bridges without `irrational_pi` or PNT; `routine` for auxiliary `LiouvilleWith` algebraic bridges).
- **Evidence class:** `Lean kernel`
- **External / Human Gate:** `no`
-/

namespace PiTower.RiemannZetaThreeAndDstepMeasure

open Filter Real Finset

/-! ## Section 1: Mathlib Canonical `riemannZeta 3` & `riemannZeta 2` Bridges -/

/-- For every natural number `k > 1`, Mathlib's `riemannZeta (k : ℂ)` equals the complex cast of
the real series `∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ k`. -/
theorem riemannZeta_nat_eq_ofReal_tsum {k : ℕ} (hk : 1 < k) :
    riemannZeta (k : ℂ) = ((∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ k : ℝ) : ℂ) := by
  have hre : 1 < ((k : ℂ)).re := by
    simpa [Complex.natCast_re] using (Nat.one_lt_cast (α := ℝ)).mpr hk
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre, Complex.ofReal_tsum]
  refine tsum_congr fun m => ?_
  rw [Complex.cpow_natCast]
  push_cast
  rfl

/-- The real part of `riemannZeta (k : ℂ)` (`k > 1`) is `∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ k`. -/
theorem riemannZeta_nat_re_eq_tsum {k : ℕ} (hk : 1 < k) :
    (riemannZeta (k : ℂ)).re = ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ k := by
  rw [riemannZeta_nat_eq_ofReal_tsum hk, Complex.ofReal_re]

/-- The imaginary part of `riemannZeta (k : ℂ)` (`k > 1`) vanishes. -/
theorem riemannZeta_nat_im_eq_zero {k : ℕ} (hk : 1 < k) :
    (riemannZeta (k : ℂ)).im = 0 := by
  rw [riemannZeta_nat_eq_ofReal_tsum hk, Complex.ofReal_im]

/-- Canonical identification `riemannZeta 3 = ((zetaThree : ℝ) : ℂ)`. -/
theorem riemannZeta_three_eq_zetaThree :
    riemannZeta 3 = ((PiTower.BeukersZetaThreeIrrationality.zetaThree : ℝ) : ℂ) := by
  have h := riemannZeta_nat_eq_ofReal_tsum (k := 3) (by norm_num)
  simpa [PiTower.BeukersZetaThreeIrrationality.zetaThree] using h

/-- Real-part identification `(riemannZeta 3).re = zetaThree`. -/
theorem re_riemannZeta_three_eq_zetaThree :
    (riemannZeta 3).re = PiTower.BeukersZetaThreeIrrationality.zetaThree := by
  rw [riemannZeta_three_eq_zetaThree, Complex.ofReal_re]

/-- Imaginary-part identification `(riemannZeta 3).im = 0`. -/
theorem im_riemannZeta_three : (riemannZeta 3).im = 0 := by
  rw [riemannZeta_three_eq_zetaThree, Complex.ofReal_im]

/-- **Apéry's Theorem on Mathlib's Canonical `riemannZeta 3` (Real Part):**
`(riemannZeta 3).re` is irrational, proved unconditionally without PNT, `irrational_pi`,
`transcendental_pi`, or `hasSum_zeta_two`. -/
theorem apery_irrational_re_riemannZeta_three : Irrational (riemannZeta 3).re := by
  rw [re_riemannZeta_three_eq_zetaThree]
  exact PiTower.BeukersZetaThreeIrrationality.beukers_irrational_zeta_three

/-- **Apéry's Theorem on Mathlib's Canonical `riemannZeta 3` (Complex Form):**
For every rational `q : ℚ`, `riemannZeta 3 ≠ (q : ℂ)`. -/
theorem apery_riemannZeta_three_ne_rat : ∀ q : ℚ, riemannZeta 3 ≠ (q : ℂ) := by
  intro q hq
  have hre : (riemannZeta 3).re = (q : ℝ) := by
    have := congrArg Complex.re hq
    simpa [Complex.ratCast_re] using this
  exact apery_irrational_re_riemannZeta_three ⟨q, hre.symm⟩

/-- Equivalent set-membership form: `riemannZeta 3 ∉ Set.range ((↑) : ℚ → ℂ)`. -/
theorem apery_riemannZeta_three_not_mem_rat_range :
    riemannZeta 3 ∉ Set.range ((↑) : ℚ → ℂ) := by
  rintro ⟨q, hq⟩
  exact apery_riemannZeta_three_ne_rat q hq.symm

/-- Canonical identification `riemannZeta 2 = ((zetaTwo : ℝ) : ℂ)`. -/
theorem riemannZeta_two_eq_zetaTwo :
    riemannZeta 2 = ((PiTower.BeukersZetaTwoIrrationality.zetaTwo : ℝ) : ℂ) := by
  have h := riemannZeta_nat_eq_ofReal_tsum (k := 2) (by norm_num)
  simpa [PiTower.BeukersZetaTwoIrrationality.zetaTwo] using h

/-- Real-part identification `(riemannZeta 2).re = zetaTwo`. -/
theorem re_riemannZeta_two_eq_zetaTwo :
    (riemannZeta 2).re = PiTower.BeukersZetaTwoIrrationality.zetaTwo := by
  rw [riemannZeta_two_eq_zetaTwo, Complex.ofReal_re]

/-- Imaginary-part identification `(riemannZeta 2).im = 0`. -/
theorem im_riemannZeta_two : (riemannZeta 2).im = 0 := by
  rw [riemannZeta_two_eq_zetaTwo, Complex.ofReal_im]

/-- **Beukers's Theorem on Mathlib's Canonical `riemannZeta 2` (Real Part):**
`(riemannZeta 2).re` is irrational, proved unconditionally without PNT, `irrational_pi`,
`transcendental_pi`, or `hasSum_zeta_two`. -/
theorem beukers_irrational_re_riemannZeta_two : Irrational (riemannZeta 2).re := by
  rw [re_riemannZeta_two_eq_zetaTwo]
  exact PiTower.BeukersZetaTwoIrrationality.beukers_irrational_zeta_two

/-- **Beukers's Theorem on Mathlib's Canonical `riemannZeta 2` (Complex Form):**
For every rational `q : ℚ`, `riemannZeta 2 ≠ (q : ℂ)`. -/
theorem beukers_riemannZeta_two_ne_rat : ∀ q : ℚ, riemannZeta 2 ≠ (q : ℂ) := by
  intro q hq
  have hre : (riemannZeta 2).re = (q : ℝ) := by
    have := congrArg Complex.re hq
    simpa [Complex.ratCast_re] using this
  exact beukers_irrational_re_riemannZeta_two ⟨q, hre.symm⟩

/-- Equivalent set-membership form: `riemannZeta 2 ∉ Set.range ((↑) : ℚ → ℂ)`. -/
theorem beukers_riemannZeta_two_not_mem_rat_range :
    riemannZeta 2 ∉ Set.range ((↑) : ℚ → ℂ) := by
  rintro ⟨q, hq⟩
  exact beukers_riemannZeta_two_ne_rat q hq.symm

/-! ## Section 2: General `¬ LiouvilleWith` / `¬ Liouville` Bridges & Concrete Measures -/

/-- **General Denominator-Bound to `¬ LiouvilleWith` Bridge (Strict Exponent Gap):**
If denominators of approximations `|θ - a / b| < b ^ (-q)` (`θ ≠ a / b`) are bounded for some
`q < p`, then `¬ LiouvilleWith p θ`. The strict inequality `q < p` absorbs the arbitrary constant
`C` in Mathlib's `LiouvilleWith` (and is necessary; see
`o3_denom_bound_eq_exponent_does_not_exclude_liouvilleWith`). -/
theorem not_liouvilleWith_of_denom_bound_lt {θ q p : ℝ} (hqp : q < p)
    (hbound : ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b → θ ≠ (a : ℝ) / (b : ℝ) →
      |θ - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-q) → (b : ℝ) ≤ B) :
    ¬ LiouvilleWith p θ := by
  intro hL
  obtain ⟨B, hB⟩ := hbound
  have hfreq := hL.frequently_lt_rpow_neg hqp
  have hev : ∀ᶠ b : ℕ in atTop, 0 < b ∧ B < (b : ℝ) := by
    refine eventually_atTop.mpr ⟨⌊max B 0⌋₊ + 1, fun b hb => ?_⟩
    have hbpos : 0 < b := by omega
    have hBlt : B < (b : ℝ) := by
      have h1 : max B 0 < ((⌊max B 0⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast
        exact Nat.lt_floor_add_one (max B 0)
      have h2 : ((⌊max B 0⌋₊ + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      linarith [le_max_left B 0]
    exact ⟨hbpos, hBlt⟩
  obtain ⟨b, ⟨hbpos, hBlt⟩, a, hne, hlt⟩ := (hev.and_frequently hfreq).exists
  have hle : (b : ℝ) ≤ B := hB a b hbpos hne hlt
  linarith

/-- Same bridge when the denominator bound does not require `θ ≠ a / b` (matching
`IrrationalityMeasureCertificate.cmf_irrationality_measure_le`). -/
theorem not_liouvilleWith_of_denom_bound {θ q p : ℝ} (hqp : q < p)
    (hbound : ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |θ - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-q) → (b : ℝ) ≤ B) :
    ¬ LiouvilleWith p θ :=
  not_liouvilleWith_of_denom_bound_lt hqp
    (let ⟨B, hB⟩ := hbound; ⟨B, fun a b hb _ hlt => hB a b hb hlt⟩)

/-- **Forall-`ε` Irrationality Measure to `¬ LiouvilleWith` Bridge:**
If for every `ε > 0` the denominators of `|θ - a / b| < b ^ (-(μ + ε))` are bounded, then
`¬ LiouvilleWith p θ` for every `p > μ`. -/
theorem not_liouvilleWith_of_forall_pos {θ μ p : ℝ} (hμp : μ < p)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |θ - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-(μ + ε)) → (b : ℝ) ≤ B) :
    ¬ LiouvilleWith p θ := by
  have hε : 0 < (p - μ) / 2 := by linarith
  have hqp : μ + (p - μ) / 2 < p := by linarith
  exact not_liouvilleWith_of_denom_bound hqp (hbound ((p - μ) / 2) hε)

/-- Any `¬ LiouvilleWith p θ` immediately rules out `Liouville θ`. -/
theorem not_liouville_of_not_liouvilleWith {θ p : ℝ} (h : ¬ LiouvilleWith p θ) :
    ¬ Liouville θ :=
  fun hL => h (hL.liouvilleWith p)

/-- **Effective Lower Bound to `¬ LiouvilleWith` Bridge:**
If `c * b ^ (-μ) ≤ |θ - a / b|` holds for all `b ≥ B₀` (`c > 0`, `θ ≠ a / b`), then
`¬ LiouvilleWith p θ` for every `p > μ`. -/
theorem not_liouvilleWith_of_lower_bound {θ μ p c B₀ : ℝ} (hμp : μ < p) (hc : 0 < c)
    (hlow : ∀ (a : ℤ) (b : ℕ), 0 < b → B₀ ≤ (b : ℝ) → θ ≠ (a : ℝ) / (b : ℝ) →
      c * (b : ℝ) ^ (-μ) ≤ |θ - (a : ℝ) / (b : ℝ)|) :
    ¬ LiouvilleWith p θ := by
  intro hL
  rcases hL.exists_pos with ⟨C, hCpos, hfreq⟩
  have hpow : Tendsto (fun b : ℕ => (b : ℝ) ^ (p - μ)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hμp)).comp tendsto_natCast_atTop_atTop
  have hev_ratio : ∀ᶠ b : ℕ in atTop, C / c < (b : ℝ) ^ (p - μ) :=
    hpow.eventually (eventually_gt_atTop (C / c))
  have hev_big : ∀ᶠ b : ℕ in atTop, B₀ ≤ (b : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B₀)
  obtain ⟨b, ⟨hbig, hratio⟩, hb1, a, hne, hlt⟩ :=
    ((hev_big.and hev_ratio).and_frequently hfreq).exists
  have hbpos : 0 < b := lt_of_lt_of_le Nat.zero_lt_one hb1
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hbpos
  have hlb := hlow a b hbpos hbig hne
  have hC_lt : C < c * (b : ℝ) ^ (p - μ) := by
    have := (div_lt_iff₀ hc).mp hratio
    linarith [mul_comm ((b : ℝ) ^ (p - μ)) c]
  have hbp : (0 : ℝ) < (b : ℝ) ^ p := Real.rpow_pos_of_pos hbR p
  have hdiv_lt : C / (b : ℝ) ^ p < c * (b : ℝ) ^ (-μ) := by
    rw [div_lt_iff₀ hbp]
    have hexp : (b : ℝ) ^ (-μ) * (b : ℝ) ^ p = (b : ℝ) ^ (p - μ) := by
      rw [← Real.rpow_add hbR]
      congr 1
      ring
    calc C < c * (b : ℝ) ^ (p - μ) := hC_lt
      _ = c * ((b : ℝ) ^ (-μ) * (b : ℝ) ^ p) := by rw [hexp]
      _ = c * (b : ℝ) ^ (-μ) * (b : ℝ) ^ p := by ring
  linarith

/-- Direct bridge from `IrrationalityMeasureCertificate` hypotheses to `¬ LiouvilleWith p θ` for
every `p > 1 + σ / τ`. -/
theorem cmf_not_liouvilleWith (θ : ℝ) (P : ℕ → Matrix (Fin 2) (Fin 2) ℤ)
    (σ τ C_q C_r p : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) (hCq : 1 ≤ C_q) (hCr : 0 < C_r)
    (hdet : ∀ n, (P n).det ≠ 0)
    (hden : ∀ n (i : Fin 2), |(P n i 1 : ℝ)| ≤ C_q * Real.exp (σ * n))
    (hrem : ∀ n (i : Fin 2), |(P n i 1 : ℝ) * θ - (P n i 0 : ℝ)| ≤ C_r * Real.exp (-τ * n))
    (hp : 1 + σ / τ < p) :
    ¬ LiouvilleWith p θ :=
  not_liouvilleWith_of_forall_pos hp fun ε hε =>
    PiTower.IrrationalityMeasureCertificate.cmf_irrationality_measure_le
      θ P σ τ C_q C_r hσ hτ hCq hCr hdet hden hrem ε hε

/-- **Squaring Transfer for `LiouvilleWith`:**
If `0 < p` and `x ≠ 0`, then `LiouvilleWith (2 * p) x → LiouvilleWith p (x ^ 2)`. -/
theorem liouvilleWith_sq_of_mul_two {p x : ℝ} (hp : 0 < p) (hx : x ≠ 0)
    (h : LiouvilleWith (2 * p) x) :
    LiouvilleWith p (x ^ 2) := by
  rcases h.exists_pos with ⟨C, hCpos, hfreq⟩
  have h2p : 0 < 2 * p := by linarith
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 * p)) atTop atTop :=
    (tendsto_rpow_atTop h2p).comp tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun n : ℕ => C / (n : ℝ) ^ (2 * p)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hpow
  have hδ : 0 < min 1 |x| := lt_min zero_lt_one (abs_pos.mpr hx)
  have hev : ∀ᶠ n : ℕ in atTop, C / (n : ℝ) ^ (2 * p) < min 1 |x| :=
    hdiv.eventually (gt_mem_nhds hδ)
  have hsq_tendsto : Tendsto (fun n : ℕ => n ^ 2) atTop atTop := by
    refine tendsto_atTop.mpr fun N => eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    exact le_trans hn (Nat.le_self_pow (by norm_num) n)
  refine ⟨C * (2 * |x| + 1), hsq_tendsto.frequently ((hev.and_frequently hfreq).mono ?_)⟩
  rintro n ⟨hsmall, hn1, m, hne, hlt⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hlt1 : |x - (m : ℝ) / (n : ℝ)| < 1 := lt_trans hlt (lt_of_lt_of_le hsmall (min_le_left _ _))
  have hltx : |x - (m : ℝ) / (n : ℝ)| < |x| := lt_trans hlt (lt_of_lt_of_le hsmall (min_le_right _ _))
  have hsum_ne : x + (m : ℝ) / (n : ℝ) ≠ 0 := by
    intro h0
    have hm_eq : (m : ℝ) / (n : ℝ) = -x := by linarith
    rw [hm_eq, sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hltx
    linarith [abs_pos.mpr hx]
  have hsq_eq : ((m ^ 2 : ℤ) : ℝ) / ((n ^ 2 : ℕ) : ℝ) = ((m : ℝ) / (n : ℝ)) ^ 2 := by
    push_cast
    rw [div_pow]
  refine ⟨m ^ 2, ?_, ?_⟩
  · rw [hsq_eq]
    intro hEq
    have hdiff : (x - (m : ℝ) / (n : ℝ)) * (x + (m : ℝ) / (n : ℝ)) = 0 := by
      have : x ^ 2 - ((m : ℝ) / (n : ℝ)) ^ 2 = 0 := sub_eq_zero.mpr hEq
      linarith
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact hne (sub_eq_zero.mp h1)
    · exact hsum_ne h2
  · rw [hsq_eq]
    have hfactor : x ^ 2 - ((m : ℝ) / (n : ℝ)) ^ 2 =
        (x - (m : ℝ) / (n : ℝ)) * (x + (m : ℝ) / (n : ℝ)) := by ring
    have hsum_le : |x + (m : ℝ) / (n : ℝ)| ≤ 2 * |x| + 1 := by
      have hdecomp : x + (m : ℝ) / (n : ℝ) = 2 * x - (x - (m : ℝ) / (n : ℝ)) := by ring
      rw [hdecomp]
      calc |2 * x - (x - (m : ℝ) / (n : ℝ))|
          ≤ |2 * x| + |x - (m : ℝ) / (n : ℝ)| := abs_sub _ _
        _ = 2 * |x| + |x - (m : ℝ) / (n : ℝ)| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * |x| + 1 := by linarith
    have hpow_eq : ((n ^ 2 : ℕ) : ℝ) ^ p = (n : ℝ) ^ (2 * p) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le]
      norm_num
    rw [hfactor, abs_mul, hpow_eq]
    have hpos_sum : 0 < 2 * |x| + 1 := by positivity
    calc |x - (m : ℝ) / (n : ℝ)| * |x + (m : ℝ) / (n : ℝ)|
        ≤ |x - (m : ℝ) / (n : ℝ)| * (2 * |x| + 1) :=
          mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
      _ < (C / (n : ℝ) ^ (2 * p)) * (2 * |x| + 1) :=
          mul_lt_mul_of_pos_right hlt hpos_sum
      _ = C * (2 * |x| + 1) / (n : ℝ) ^ (2 * p) := by ring

/-- Contrapositive squaring transfer: `¬ LiouvilleWith p (x ^ 2) → ¬ LiouvilleWith (2 * p) x`. -/
theorem not_liouvilleWith_of_sq {p x : ℝ} (hp : 0 < p) (hx : x ≠ 0)
    (h : ¬ LiouvilleWith p (x ^ 2)) :
    ¬ LiouvilleWith (2 * p) x :=
  fun hL => h (liouvilleWith_sq_of_mul_two hp hx hL)

/-! ### Concrete Unconditional PNT-Free `¬ LiouvilleWith` & `¬ Liouville` Bounds -/

/-- General PNT-free `¬ LiouvilleWith p zetaThree` for every `p > 1 + σ / τ` (`≈ 28.2351`). -/
theorem not_liouvilleWith_zetaThree_of_gt {p : ℝ}
    (hp : 1 + PiTower.BeukersZetaThreeIrrationality.beukersZeta3Sigma /
      PiTower.BeukersZetaThreeIrrationality.beukersZeta3Tau < p) :
    ¬ LiouvilleWith p PiTower.BeukersZetaThreeIrrationality.zetaThree :=
  not_liouvilleWith_of_forall_pos hp
    PiTower.BeukersZetaThreeIrrationality.beukers_zeta_three_irrationality_measure_le

/-- Sharp concrete PNT-free bound `¬ LiouvilleWith (283 / 10) zetaThree` (`28.3`). -/
theorem not_liouvilleWith_zetaThree_283_div_10 :
    ¬ LiouvilleWith (283 / 10) PiTower.BeukersZetaThreeIrrationality.zetaThree :=
  not_liouvilleWith_zetaThree_of_gt
    PiTower.BeukersZetaThreeIrrationality.beukers_zeta_three_exponent_lt_283_div_10

/-- Concrete PNT-free integer-exponent bound `¬ LiouvilleWith 29 zetaThree`. -/
theorem not_liouvilleWith_zetaThree :
    ¬ LiouvilleWith 29 PiTower.BeukersZetaThreeIrrationality.zetaThree :=
  not_liouvilleWith_zetaThree_of_gt
    (lt_trans PiTower.BeukersZetaThreeIrrationality.beukers_zeta_three_exponent_lt_283_div_10
      (by norm_num))

/-- `zetaThree` is not a Liouville number (PNT-free, `irrational_pi`-free). -/
theorem not_liouville_zetaThree :
    ¬ Liouville PiTower.BeukersZetaThreeIrrationality.zetaThree :=
  not_liouville_of_not_liouvilleWith not_liouvilleWith_zetaThree

/-- Mathlib canonical `riemannZeta 3`: `¬ LiouvilleWith (283 / 10) (riemannZeta 3).re`. -/
theorem not_liouvilleWith_re_riemannZeta_three_283_div_10 :
    ¬ LiouvilleWith (283 / 10) (riemannZeta 3).re := by
  rw [re_riemannZeta_three_eq_zetaThree]
  exact not_liouvilleWith_zetaThree_283_div_10

/-- Mathlib canonical `riemannZeta 3`: `¬ LiouvilleWith 29 (riemannZeta 3).re`. -/
theorem not_liouvilleWith_re_riemannZeta_three :
    ¬ LiouvilleWith 29 (riemannZeta 3).re := by
  rw [re_riemannZeta_three_eq_zetaThree]
  exact not_liouvilleWith_zetaThree

/-- Mathlib canonical `riemannZeta 3`: `¬ Liouville (riemannZeta 3).re`. -/
theorem not_liouville_re_riemannZeta_three :
    ¬ Liouville (riemannZeta 3).re :=
  not_liouville_of_not_liouvilleWith not_liouvilleWith_re_riemannZeta_three

/-- General PNT-free `¬ LiouvilleWith p zetaTwo` for every `p > 1 + σ / τ` (`≈ 21.6555`). -/
theorem not_liouvilleWith_zetaTwo_of_gt {p : ℝ}
    (hp : 1 + PiTower.BeukersZetaTwoIrrationality.beukersSigma /
      PiTower.BeukersZetaTwoIrrationality.beukersTau < p) :
    ¬ LiouvilleWith p PiTower.BeukersZetaTwoIrrationality.zetaTwo :=
  not_liouvilleWith_of_forall_pos hp
    PiTower.BeukersZetaTwoIrrationality.beukers_zeta_two_irrationality_measure_le

/-- Concrete PNT-free bound `¬ LiouvilleWith 22 zetaTwo`. -/
theorem not_liouvilleWith_zetaTwo :
    ¬ LiouvilleWith 22 PiTower.BeukersZetaTwoIrrationality.zetaTwo :=
  not_liouvilleWith_zetaTwo_of_gt
    PiTower.BeukersZetaTwoIrrationality.beukers_zeta_two_exponent_lt_22

/-- `zetaTwo` is not a Liouville number (PNT-free, `irrational_pi`-free). -/
theorem not_liouville_zetaTwo :
    ¬ Liouville PiTower.BeukersZetaTwoIrrationality.zetaTwo :=
  not_liouville_of_not_liouvilleWith not_liouvilleWith_zetaTwo

/-- Mathlib canonical `riemannZeta 2`: `¬ LiouvilleWith 22 (riemannZeta 2).re`. -/
theorem not_liouvilleWith_re_riemannZeta_two :
    ¬ LiouvilleWith 22 (riemannZeta 2).re := by
  rw [re_riemannZeta_two_eq_zetaTwo]
  exact not_liouvilleWith_zetaTwo

/-- Mathlib canonical `riemannZeta 2`: `¬ Liouville (riemannZeta 2).re`. -/
theorem not_liouville_re_riemannZeta_two :
    ¬ Liouville (riemannZeta 2).re :=
  not_liouville_of_not_liouvilleWith not_liouvilleWith_re_riemannZeta_two

/-- **PNT-Free, `irrational_pi`-Free `¬ LiouvilleWith 22 (Real.pi ^ 2)`:**
Follows immediately from `not_liouvilleWith_zetaTwo`, `zetaTwo_eq_pi_sq_div_six`, and
Mathlib's rational-scaling invariance `LiouvilleWith.rat_mul_iff`. -/
theorem not_liouvilleWith_pi_sq : ¬ LiouvilleWith 22 (Real.pi ^ 2) := by
  have heq : Real.pi ^ 2 = ((6 : ℚ) : ℝ) * PiTower.BeukersZetaTwoIrrationality.zetaTwo := by
    rw [PiTower.BeukersZetaTwoIrrationality.zetaTwo_eq_pi_sq_div_six]
    push_cast
    ring
  rw [heq, LiouvilleWith.rat_mul_iff (by norm_num : (6 : ℚ) ≠ 0)]
  exact not_liouvilleWith_zetaTwo

/-- `Real.pi ^ 2` is not a Liouville number (PNT-free, `irrational_pi`-free). -/
theorem not_liouville_pi_sq : ¬ Liouville (Real.pi ^ 2) :=
  not_liouville_of_not_liouvilleWith not_liouvilleWith_pi_sq

/-- **PNT-Free, `irrational_pi`-Free `¬ LiouvilleWith 44 Real.pi`:**
Derived from `not_liouvilleWith_pi_sq` via `not_liouvilleWith_of_sq` with zero dependency on
Mathlib's `irrational_pi` or `transcendental_pi`. -/
theorem not_liouvilleWith_pi : ¬ LiouvilleWith 44 Real.pi := by
  have h := not_liouvilleWith_of_sq (p := 22) (by norm_num) Real.pi_ne_zero not_liouvilleWith_pi_sq
  norm_num at h
  exact h

/-- `Real.pi` is not a Liouville number (PNT-free, `irrational_pi`-free, `transcendental_pi`-free). -/
theorem not_liouville_pi : ¬ Liouville Real.pi :=
  not_liouville_of_not_liouvilleWith not_liouvilleWith_pi

/-! ## Section 3: Universal `d`-Step Recurrence Non-Collinearity Engine -/

/-- **Homogeneous Linear Recurrence Zero-Tail Uniqueness (Integral Domain):**
If `x : ℕ → R` satisfies a `(d + 1)`-term linear recurrence for all `t ≥ n₀` with nonzero leading
coefficient `c t (Fin.last d) ≠ 0`, and `x` vanishes on the length-`d` window `{n, ..., n + d - 1}`
for some `n ≥ n₀`, then `x m = 0` for all `m ≥ n`. -/
theorem linear_recurrence_zero_tail {R : Type*} [CommRing R] [IsDomain R]
    {d n₀ : ℕ} {c : ℕ → Fin (d + 1) → R} {x : ℕ → R}
    (hc_lead : ∀ t ≥ n₀, c t (Fin.last d) ≠ 0)
    (hrec : ∀ t ≥ n₀, ∑ j : Fin (d + 1), c t j * x (t + j) = 0)
    {n : ℕ} (hn : n₀ ≤ n)
    (hinit : ∀ k : Fin d, x (n + k) = 0) :
    ∀ m ≥ n, x m = 0 := by
  have hshift : ∀ k : ℕ, x (n + k) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hkd : k < d
      · exact hinit ⟨k, hkd⟩
      · have hle : d ≤ k := Nat.le_of_not_lt hkd
        set t : ℕ := n + (k - d) with ht_def
        have htn₀ : n₀ ≤ t := le_trans hn (Nat.le_add_right n (k - d))
        have hsum := hrec t htn₀
        rw [Fin.sum_univ_castSucc] at hsum
        have hprefix : ∑ j : Fin d, c t j.castSucc * x (t + (j.castSucc : ℕ)) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hidx : t + (j.castSucc : ℕ) = n + ((k - d) + j.val) := by
            simp only [ht_def, Fin.val_castSucc]
            omega
          have hlt : (k - d) + j.val < k := by omega
          rw [hidx, ih _ hlt, mul_zero]
        rw [hprefix, zero_add, Fin.val_last] at hsum
        have hlast := (mul_eq_zero.mp hsum).resolve_left (hc_lead t htn₀)
        have htd : t + d = n + k := by
          simp only [ht_def]
          omega
        rwa [htd] at hlast
  intro m hm
  have heq : n + (m - n) = m := Nat.add_sub_of_le hm
  rw [← heq]
  exact hshift (m - n)

/-- **Collinear-Tail Obstruction:**
A sequence of integer pairs `(p m, q m)` whose linear forms `q m * θ - p m` are nonzero infinitely
often and converge to `0` cannot satisfy a nontrivial collinearity relation `u * q m - v * p m = 0`
(`(u, v) ≠ (0, 0)`) for all `m ≥ n`. -/
theorem collinear_tail_contradicts_linear_forms {θ : ℝ} {p q : ℕ → ℤ}
    (hne : ∀ N : ℕ, ∃ m ≥ N, (q m : ℝ) * θ - (p m : ℝ) ≠ 0)
    (hlim : Tendsto (fun m => |(q m : ℝ) * θ - (p m : ℝ)|) atTop (nhds 0))
    {n : ℕ} {u v : ℤ} (huv : u ≠ 0 ∨ v ≠ 0)
    (hcol : ∀ m ≥ n, u * q m - v * p m = 0) :
    False := by
  by_cases hv : v = 0
  · have hu : u ≠ 0 := huv.resolve_right (not_not.mpr hv)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
    obtain ⟨m, hm, hrm⟩ := hne (max n N₀)
    have hmn : n ≤ m := le_trans (le_max_left n N₀) hm
    have hmN : N₀ ≤ m := le_trans (le_max_right n N₀) hm
    have hcol_m := hcol m hmn
    rw [hv, zero_mul, sub_zero] at hcol_m
    have hqm : q m = 0 := (mul_eq_zero.mp hcol_m).resolve_left hu
    have hpm : p m ≠ 0 := by
      intro hp0
      apply hrm
      simp [hqm, hp0]
    have h1 : (1 : ℝ) ≤ |(p m : ℝ)| :=
      PiTower.IrrationalityMeasureCertificate.one_le_abs_intCast hpm
    have hlt := hN₀ m hmN
    simp only [hqm, Int.cast_zero, zero_mul, zero_sub, abs_neg] at hlt
    linarith
  · have hirr : Irrational θ :=
      PiTower.IrrationalityMeasureCertificate.irrational_of_linear_forms θ p q hne hlim
    have hlin_ne : (v : ℝ) * θ - (u : ℝ) ≠ 0 := by
      intro h0
      refine hirr ⟨(u : ℚ) / (v : ℚ), ?_⟩
      have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv
      push_cast
      rw [div_eq_iff hvR]
      linarith
    have hv_abs_pos : (0 : ℝ) < |(v : ℝ)| := abs_pos.mpr (by exact_mod_cast hv)
    have hlin_abs_pos : (0 : ℝ) < |(v : ℝ) * θ - (u : ℝ)| := abs_pos.mpr hlin_ne
    set δ : ℝ := |(v : ℝ) * θ - (u : ℝ)| / |(v : ℝ)|
    have hδ : 0 < δ := div_pos hlin_abs_pos hv_abs_pos
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hδ))
    obtain ⟨m, hm, hrm⟩ := hne (max n N₀)
    have hmn : n ≤ m := le_trans (le_max_left n N₀) hm
    have hmN : N₀ ≤ m := le_trans (le_max_right n N₀) hm
    have hcol_m := hcol m hmn
    have hqm : q m ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero, zero_sub, neg_eq_zero] at hcol_m
      have hp0 : p m = 0 := (mul_eq_zero.mp hcol_m).resolve_left hv
      apply hrm
      simp [hq0, hp0]
    have hq1 : (1 : ℝ) ≤ |(q m : ℝ)| :=
      PiTower.IrrationalityMeasureCertificate.one_le_abs_intCast hqm
    have hcolR : (u : ℝ) * (q m : ℝ) - (v : ℝ) * (p m : ℝ) = 0 := by exact_mod_cast hcol_m
    have hid : (v : ℝ) * ((q m : ℝ) * θ - (p m : ℝ)) =
        (q m : ℝ) * ((v : ℝ) * θ - (u : ℝ)) := by linarith
    have habs : |(v : ℝ)| * |(q m : ℝ) * θ - (p m : ℝ)| =
        |(q m : ℝ)| * |(v : ℝ) * θ - (u : ℝ)| := by
      rw [← abs_mul, ← abs_mul, hid]
    have hge_mul : |(v : ℝ) * θ - (u : ℝ)| ≤ |(v : ℝ)| * |(q m : ℝ) * θ - (p m : ℝ)| := by
      rw [habs]
      calc |(v : ℝ) * θ - (u : ℝ)|
          = 1 * |(v : ℝ) * θ - (u : ℝ)| := (one_mul _).symm
        _ ≤ |(q m : ℝ)| * |(v : ℝ) * θ - (u : ℝ)| :=
            mul_le_mul_of_nonneg_right hq1 hlin_abs_pos.le
    have hge : δ ≤ |(q m : ℝ) * θ - (p m : ℝ)| := by
      rw [div_le_iff₀ hv_abs_pos]
      linarith
    have hlt := hN₀ m hmN
    linarith

/-- **Universal `d`-Step Recurrence Non-Collinearity Theorem (Starting From `n₀`, Real Coefficients):**
If integer sequences `p, q : ℕ → ℤ` satisfy a common `(d + 1)`-term linear recurrence for `t ≥ n₀`
with `c t (Fin.last d) ≠ 0`, and `q m * θ - p m ≠ 0` infinitely often while
`|q m * θ - p m| → 0`, then for EVERY `n ≥ n₀` the length-`d` window `{n, ..., n + d - 1}`
contains indices `i < j` with `p (n + i) * q (n + j) - q (n + i) * p (n + j) ≠ 0`. -/
theorem dstep_noncollinear_det_ne_zero_from {d n₀ : ℕ} (θ : ℝ) (p q : ℕ → ℤ)
    (c : ℕ → Fin (d + 1) → ℝ)
    (hc_lead : ∀ t ≥ n₀, c t (Fin.last d) ≠ 0)
    (hp : ∀ t ≥ n₀, ∑ j : Fin (d + 1), c t j * (p (t + j) : ℝ) = 0)
    (hq : ∀ t ≥ n₀, ∑ j : Fin (d + 1), c t j * (q (t + j) : ℝ) = 0)
    (hne : ∀ N : ℕ, ∃ m ≥ N, (q m : ℝ) * θ - (p m : ℝ) ≠ 0)
    (hlim : Tendsto (fun m => |(q m : ℝ) * θ - (p m : ℝ)|) atTop (nhds 0))
    {n : ℕ} (hn : n₀ ≤ n) :
    ∃ i j : Fin d, i < j ∧ p (n + i) * q (n + j) - q (n + i) * p (n + j) ≠ 0 := by
  by_contra hcontra
  push Not at hcontra
  have hall : ∀ i j : Fin d, p (n + i) * q (n + j) - q (n + i) * p (n + j) = 0 := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hcontra i j hij
    · ring
    · have h := hcontra j i hji
      linarith
  by_cases hzero : ∀ k : Fin d, p (n + k) = 0 ∧ q (n + k) = 0
  · have hp_zero : ∀ m ≥ n, (p m : ℝ) = 0 :=
      linear_recurrence_zero_tail hc_lead hp hn fun k => by simp [(hzero k).1]
    have hq_zero : ∀ m ≥ n, (q m : ℝ) = 0 :=
      linear_recurrence_zero_tail hc_lead hq hn fun k => by simp [(hzero k).2]
    obtain ⟨m, hm, hrm⟩ := hne n
    apply hrm
    rw [hq_zero m hm, hp_zero m hm]
    ring
  · push Not at hzero
    obtain ⟨k₀, hk₀⟩ := hzero
    have huv : p (n + k₀) ≠ 0 ∨ q (n + k₀) ≠ 0 := by
      by_cases hp0 : p (n + k₀) = 0
      · exact Or.inr (hk₀ hp0)
      · exact Or.inl hp0
    set u : ℤ := p (n + k₀)
    set v : ℤ := q (n + k₀)
    let w : ℕ → ℝ := fun m => (u : ℝ) * (q m : ℝ) - (v : ℝ) * (p m : ℝ)
    have hw_rec : ∀ t ≥ n₀, ∑ j : Fin (d + 1), c t j * w (t + j) = 0 := by
      intro t ht
      have hexp : ∑ j : Fin (d + 1), c t j * w (t + j) =
          (u : ℝ) * (∑ j : Fin (d + 1), c t j * (q (t + j) : ℝ)) -
            (v : ℝ) * (∑ j : Fin (d + 1), c t j * (p (t + j) : ℝ)) := by
        simp only [w, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hexp, hq t ht, hp t ht]
      ring
    have hw_init : ∀ k : Fin d, w (n + k) = 0 := by
      intro k
      have hk := hall k₀ k
      have hkR : ((u * q (n + k) - v * p (n + k) : ℤ) : ℝ) = 0 := by exact_mod_cast hk
      simpa [w] using hkR
    have hw_tail : ∀ m ≥ n, w m = 0 := linear_recurrence_zero_tail hc_lead hw_rec hn hw_init
    have hcol : ∀ m ≥ n, u * q m - v * p m = 0 := by
      intro m hm
      have hmR : ((u * q m - v * p m : ℤ) : ℝ) = 0 := by
        simpa [w] using hw_tail m hm
      exact_mod_cast hmR
    exact collinear_tail_contradicts_linear_forms hne hlim huv hcol

/-- **Universal `d`-Step Recurrence Non-Collinearity Theorem (`n₀ = 0`, Real Coefficients).** -/
theorem dstep_noncollinear_det_ne_zero {d : ℕ} (θ : ℝ) (p q : ℕ → ℤ)
    (c : ℕ → Fin (d + 1) → ℝ)
    (hc_lead : ∀ n, c n (Fin.last d) ≠ 0)
    (hp : ∀ n, ∑ j : Fin (d + 1), c n j * (p (n + j) : ℝ) = 0)
    (hq : ∀ n, ∑ j : Fin (d + 1), c n j * (q (n + j) : ℝ) = 0)
    (hne : ∀ N : ℕ, ∃ m ≥ N, (q m : ℝ) * θ - (p m : ℝ) ≠ 0)
    (hlim : Tendsto (fun m => |(q m : ℝ) * θ - (p m : ℝ)|) atTop (nhds 0))
    (n : ℕ) :
    ∃ i j : Fin d, i < j ∧ p (n + i) * q (n + j) - q (n + i) * p (n + j) ≠ 0 :=
  dstep_noncollinear_det_ne_zero_from (n₀ := 0) θ p q c (fun t _ => hc_lead t)
    (fun t _ => hp t) (fun t _ => hq t) hne hlim (Nat.zero_le n)

/-- Specialization of `dstep_noncollinear_det_ne_zero` to integer recurrence coefficients `ℤ`. -/
theorem dstep_noncollinear_det_ne_zero_int {d : ℕ} (θ : ℝ) (p q : ℕ → ℤ)
    (c : ℕ → Fin (d + 1) → ℤ)
    (hc_lead : ∀ n, c n (Fin.last d) ≠ 0)
    (hp : ∀ n, ∑ j : Fin (d + 1), c n j * p (n + j) = 0)
    (hq : ∀ n, ∑ j : Fin (d + 1), c n j * q (n + j) = 0)
    (hne : ∀ N : ℕ, ∃ m ≥ N, (q m : ℝ) * θ - (p m : ℝ) ≠ 0)
    (hlim : Tendsto (fun m => |(q m : ℝ) * θ - (p m : ℝ)|) atTop (nhds 0))
    (n : ℕ) :
    ∃ i j : Fin d, i < j ∧ p (n + i) * q (n + j) - q (n + i) * p (n + j) ≠ 0 := by
  refine dstep_noncollinear_det_ne_zero θ p q (fun t j => (c t j : ℝ))
    (fun t => by exact_mod_cast hc_lead t) (fun t => ?_) (fun t => ?_) hne hlim n
  · have h : ((∑ j : Fin (d + 1), c t j * p (t + j) : ℤ) : ℝ) = 0 := by exact_mod_cast hp t
    simpa using h
  · have h : ((∑ j : Fin (d + 1), c t j * q (t + j) : ℤ) : ℝ) = 0 := by exact_mod_cast hq t
    simpa using h

/-- Specialization of `dstep_noncollinear_det_ne_zero` to rational recurrence coefficients `ℚ`. -/
theorem dstep_noncollinear_det_ne_zero_rat {d : ℕ} (θ : ℝ) (p q : ℕ → ℤ)
    (c : ℕ → Fin (d + 1) → ℚ)
    (hc_lead : ∀ n, c n (Fin.last d) ≠ 0)
    (hp : ∀ n, ∑ j : Fin (d + 1), c n j * (p (n + j) : ℚ) = 0)
    (hq : ∀ n, ∑ j : Fin (d + 1), c n j * (q (n + j) : ℚ) = 0)
    (hne : ∀ N : ℕ, ∃ m ≥ N, (q m : ℝ) * θ - (p m : ℝ) ≠ 0)
    (hlim : Tendsto (fun m => |(q m : ℝ) * θ - (p m : ℝ)|) atTop (nhds 0))
    (n : ℕ) :
    ∃ i j : Fin d, i < j ∧ p (n + i) * q (n + j) - q (n + i) * p (n + j) ≠ 0 := by
  refine dstep_noncollinear_det_ne_zero θ p q (fun t j => (c t j : ℝ))
    (fun t => by exact_mod_cast hc_lead t) (fun t => ?_) (fun t => ?_) hne hlim n
  · have h : ((∑ j : Fin (d + 1), c t j * (p (t + j) : ℚ) : ℚ) : ℝ) = 0 := by
      exact_mod_cast hp t
    simpa using h
  · have h : ((∑ j : Fin (d + 1), c t j * (q (t + j) : ℚ) : ℚ) : ℝ) = 0 := by
      exact_mod_cast hq t
    simpa using h

/-- **Automatic Recurrence Order Lower Bound (`2 ≤ d`):**
No 1-term (`d = 0`) or 2-term (`d = 1`) linear recurrence with nonzero leading coefficient can
generate nonzero integer linear forms `q m * θ - p m → 0`. -/
theorem dstep_order_ge_two {d n₀ : ℕ} (θ : ℝ) (p q : ℕ → ℤ)
    (c : ℕ → Fin (d + 1) → ℝ)
    (hc_lead : ∀ t ≥ n₀, c t (Fin.last d) ≠ 0)
    (hp : ∀ t ≥ n₀, ∑ j : Fin (d + 1), c t j * (p (t + j) : ℝ) = 0)
    (hq : ∀ t ≥ n₀, ∑ j : Fin (d + 1), c t j * (q (t + j) : ℝ) = 0)
    (hne : ∀ N : ℕ, ∃ m ≥ N, (q m : ℝ) * θ - (p m : ℝ) ≠ 0)
    (hlim : Tendsto (fun m => |(q m : ℝ) * θ - (p m : ℝ)|) atTop (nhds 0)) :
    2 ≤ d := by
  obtain ⟨i, j, hij, _⟩ := dstep_noncollinear_det_ne_zero_from θ p q c hc_lead hp hq hne hlim
    (le_refl n₀)
  have hi : i.val < j.val := hij
  have hj : j.val < d := j.isLt
  omega

/-! ## Section 4: Windowed `d`-Step Effective Irrationality Measure Engine -/

/-- Helper: exponential decay from `n₀` onward forces `|q m * θ - p m| → 0`. -/
theorem tendsto_linear_form_zero_of_exp_decay {θ : ℝ} {p q : ℕ → ℤ} {n₀ : ℕ} {τ C_r : ℝ}
    (hτ : 0 < τ)
    (hrem : ∀ m ≥ n₀, |(q m : ℝ) * θ - (p m : ℝ)| ≤ C_r * Real.exp (-τ * m)) :
    Tendsto (fun m => |(q m : ℝ) * θ - (p m : ℝ)|) atTop (nhds 0) := by
  have h1 : Tendsto (fun m : ℕ => τ * (m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hτ
  have h2 : Tendsto (fun m : ℕ => Real.exp (-τ * m)) atTop (nhds 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    simpa [Function.comp_def, neg_mul] using this
  have h3 : Tendsto (fun m : ℕ => C_r * Real.exp (-τ * m)) atTop (nhds 0) := by
    simpa using h2.const_mul C_r
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h3
  exact eventually_atTop.mpr ⟨n₀, hrem⟩

/-- **Windowed `d`-Step Cocycle Extraction Lemma:**
Given any `(d + 1)`-term linear recurrence (`t ≥ n₀`) with exponential growth `C_q e^{σ m}` and
exponential decay `C_r e^{-τ m}` (with nonzero remainders infinitely often), there exists a
nonsingular `2 × 2` integer matrix sequence `P : ℕ → Matrix (Fin 2) (Fin 2) ℤ` satisfying every
hypothesis of `IrrationalityMeasureCertificate.cmf_irrationality_measure_bound` with the EXACT
SAME exponents `σ, τ` and shifted prefactor `C_q * exp (σ * (n₀ + d))`. -/
theorem dstep_exists_nonsingular_matrix_sequence {d n₀ : ℕ} (θ : ℝ) (p q : ℕ → ℤ)
    (c : ℕ → Fin (d + 1) → ℝ) (σ τ C_q C_r : ℝ)
    (hσ : 0 < σ) (hτ : 0 < τ) (hCq : 1 ≤ C_q) (hCr : 0 < C_r)
    (hc_lead : ∀ t ≥ n₀, c t (Fin.last d) ≠ 0)
    (hp : ∀ t ≥ n₀, ∑ j : Fin (d + 1), c t j * (p (t + j) : ℝ) = 0)
    (hq : ∀ t ≥ n₀, ∑ j : Fin (d + 1), c t j * (q (t + j) : ℝ) = 0)
    (hne : ∀ N : ℕ, ∃ m ≥ N, (q m : ℝ) * θ - (p m : ℝ) ≠ 0)
    (hden : ∀ m ≥ n₀, |(q m : ℝ)| ≤ C_q * Real.exp (σ * m))
    (hrem : ∀ m ≥ n₀, |(q m : ℝ) * θ - (p m : ℝ)| ≤ C_r * Real.exp (-τ * m)) :
    ∃ P : ℕ → Matrix (Fin 2) (Fin 2) ℤ,
      (∀ k, (P k).det ≠ 0) ∧
      (∀ k (r : Fin 2), |(P k r 1 : ℝ)| ≤
        (C_q * Real.exp (σ * ((n₀ + d : ℕ) : ℝ))) * Real.exp (σ * k)) ∧
      (∀ k (r : Fin 2), |(P k r 1 : ℝ) * θ - (P k r 0 : ℝ)| ≤
        C_r * Real.exp (-τ * k)) := by
  have hlim := tendsto_linear_form_zero_of_exp_decay hτ hrem
  have hex : ∀ k : ℕ, ∃ ij : Fin d × Fin d,
      p (n₀ + k + ij.1) * q (n₀ + k + ij.2) - q (n₀ + k + ij.1) * p (n₀ + k + ij.2) ≠ 0 := by
    intro k
    obtain ⟨i, j, _, hdet⟩ := dstep_noncollinear_det_ne_zero_from θ p q c hc_lead hp hq hne hlim
      (Nat.le_add_right n₀ k)
    exact ⟨(i, j), hdet⟩
  choose ij hij using hex
  let P : ℕ → Matrix (Fin 2) (Fin 2) ℤ := fun k =>
    !![p (n₀ + k + (ij k).1), q (n₀ + k + (ij k).1);
       p (n₀ + k + (ij k).2), q (n₀ + k + (ij k).2)]
  refine ⟨P, ?_, ?_, ?_⟩
  · intro k
    have hdet : (P k).det =
        p (n₀ + k + (ij k).1) * q (n₀ + k + (ij k).2) -
          q (n₀ + k + (ij k).1) * p (n₀ + k + (ij k).2) := by
      simp [P, Matrix.det_fin_two]
    rw [hdet]
    exact hij k
  · intro k r
    have hstep : ∀ s : Fin d,
        |(q (n₀ + k + s) : ℝ)| ≤
          (C_q * Real.exp (σ * ((n₀ + d : ℕ) : ℝ))) * Real.exp (σ * k) := by
      intro s
      have hm_ge : n₀ ≤ n₀ + k + s := by omega
      have h0 := hden (n₀ + k + s) hm_ge
      have hle_nat : n₀ + k + (s : ℕ) ≤ (n₀ + d) + k := by
        have hs : (s : ℕ) < d := s.isLt
        omega
      have hle_real : ((n₀ + k + (s : ℕ) : ℕ) : ℝ) ≤ ((n₀ + d : ℕ) : ℝ) + (k : ℝ) := by
        exact_mod_cast hle_nat
      have hexp : Real.exp (σ * ((n₀ + k + (s : ℕ) : ℕ) : ℝ)) ≤
          Real.exp (σ * ((n₀ + d : ℕ) : ℝ)) * Real.exp (σ * (k : ℝ)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      calc |(q (n₀ + k + s) : ℝ)|
          ≤ C_q * Real.exp (σ * ((n₀ + k + (s : ℕ) : ℕ) : ℝ)) := h0
        _ ≤ C_q * (Real.exp (σ * ((n₀ + d : ℕ) : ℝ)) * Real.exp (σ * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp (by linarith)
        _ = (C_q * Real.exp (σ * ((n₀ + d : ℕ) : ℝ))) * Real.exp (σ * (k : ℝ)) := by ring
    fin_cases r
    · simpa [P] using hstep (ij k).1
    · simpa [P] using hstep (ij k).2
  · intro k r
    have hstep : ∀ s : Fin d,
        |(q (n₀ + k + s) : ℝ) * θ - (p (n₀ + k + s) : ℝ)| ≤ C_r * Real.exp (-τ * k) := by
      intro s
      have hm_ge : n₀ ≤ n₀ + k + s := by omega
      have h0 := hrem (n₀ + k + s) hm_ge
      have hk_le : (k : ℝ) ≤ ((n₀ + k + (s : ℕ) : ℕ) : ℝ) := by
        exact_mod_cast (show k ≤ n₀ + k + (s : ℕ) by omega)
      have hexp : Real.exp (-τ * ((n₀ + k + (s : ℕ) : ℕ) : ℝ)) ≤ Real.exp (-τ * (k : ℝ)) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      exact h0.trans (mul_le_mul_of_nonneg_left hexp hCr.le)
    fin_cases r
    · simpa [P] using hstep (ij k).1
    · simpa [P] using hstep (ij k).2

/-- **Quantitative Windowed `d`-Step Effective Irrationality Measure Lower Bound (From `n₀`):**
Under a `(d + 1)`-term linear recurrence (`c_d ≠ 0` for `t ≥ n₀`), exponential growth
`|q m| ≤ C_q e^{σ m}`, and exponential decay `|q m * θ - p m| ≤ C_r e^{-τ m}` (`r_m ≠ 0` i.o.),
every rational `a / b` with `1 ≤ 2 C_r b` satisfies
`|θ - a / b| ≥ c * b ^ (-(1 + σ / τ))` with explicit constant
`c = 1 / (2 * C_q * exp (σ * (n₀ + d + 1)) * (2 C_r) ^ (σ / τ))`. -/
theorem dstep_irrationality_measure_bound_from {d n₀ : ℕ} (θ : ℝ) (p q : ℕ → ℤ)
    (c : ℕ → Fin (d + 1) → ℝ) (σ τ C_q C_r : ℝ)
    (hσ : 0 < σ) (hτ : 0 < τ) (hCq : 1 ≤ C_q) (hCr : 0 < C_r)
    (hc_lead : ∀ t ≥ n₀, c t (Fin.last d) ≠ 0)
    (hp : ∀ t ≥ n₀, ∑ j : Fin (d + 1), c t j * (p (t + j) : ℝ) = 0)
    (hq : ∀ t ≥ n₀, ∑ j : Fin (d + 1), c t j * (q (t + j) : ℝ) = 0)
    (hne : ∀ N : ℕ, ∃ m ≥ N, (q m : ℝ) * θ - (p m : ℝ) ≠ 0)
    (hden : ∀ m ≥ n₀, |(q m : ℝ)| ≤ C_q * Real.exp (σ * m))
    (hrem : ∀ m ≥ n₀, |(q m : ℝ) * θ - (p m : ℝ)| ≤ C_r * Real.exp (-τ * m))
    (a : ℤ) (b : ℕ) (hb : 0 < b) (hbig : 1 ≤ 2 * C_r * b) :
    (1 / (2 * (C_q * Real.exp (σ * ((n₀ + d : ℕ) : ℝ))) * Real.exp σ *
        (2 * C_r) ^ (σ / τ))) * (b : ℝ) ^ (-(1 + σ / τ))
      ≤ |θ - (a : ℝ) / (b : ℝ)| := by
  obtain ⟨P, hdet, hPden, hPrem⟩ :=
    dstep_exists_nonsingular_matrix_sequence θ p q c σ τ C_q C_r hσ hτ hCq hCr
      hc_lead hp hq hne hden hrem
  have hCq' : 1 ≤ C_q * Real.exp (σ * ((n₀ + d : ℕ) : ℝ)) := by
    have hexp1 : 1 ≤ Real.exp (σ * ((n₀ + d : ℕ) : ℝ)) := Real.one_le_exp (by positivity)
    nlinarith
  exact PiTower.IrrationalityMeasureCertificate.cmf_irrationality_measure_bound
    θ P σ τ (C_q * Real.exp (σ * ((n₀ + d : ℕ) : ℝ))) C_r
    hσ hτ hCq' hCr hdet hPden hPrem a b hb hbig

/-- **Windowed `d`-Step Effective Irrationality Measure Theorem (`μ(θ) ≤ 1 + σ / τ`, From `n₀`):**
Zero `2 × 2` Casoratian or sign-alternation proof required; zero loss in the exponent `1 + σ / τ`. -/
theorem dstep_irrationality_measure_le_from {d n₀ : ℕ} (θ : ℝ) (p q : ℕ → ℤ)
    (c : ℕ → Fin (d + 1) → ℝ) (σ τ C_q C_r : ℝ)
    (hσ : 0 < σ) (hτ : 0 < τ) (hCq : 1 ≤ C_q) (hCr : 0 < C_r)
    (hc_lead : ∀ t ≥ n₀, c t (Fin.last d) ≠ 0)
    (hp : ∀ t ≥ n₀, ∑ j : Fin (d + 1), c t j * (p (t + j) : ℝ) = 0)
    (hq : ∀ t ≥ n₀, ∑ j : Fin (d + 1), c t j * (q (t + j) : ℝ) = 0)
    (hne : ∀ N : ℕ, ∃ m ≥ N, (q m : ℝ) * θ - (p m : ℝ) ≠ 0)
    (hden : ∀ m ≥ n₀, |(q m : ℝ)| ≤ C_q * Real.exp (σ * m))
    (hrem : ∀ m ≥ n₀, |(q m : ℝ) * θ - (p m : ℝ)| ≤ C_r * Real.exp (-τ * m))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |θ - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-(1 + σ / τ + ε)) → (b : ℝ) ≤ B := by
  obtain ⟨P, hdet, hPden, hPrem⟩ :=
    dstep_exists_nonsingular_matrix_sequence θ p q c σ τ C_q C_r hσ hτ hCq hCr
      hc_lead hp hq hne hden hrem
  have hCq' : 1 ≤ C_q * Real.exp (σ * ((n₀ + d : ℕ) : ℝ)) := by
    have hexp1 : 1 ≤ Real.exp (σ * ((n₀ + d : ℕ) : ℝ)) := Real.one_le_exp (by positivity)
    nlinarith
  exact PiTower.IrrationalityMeasureCertificate.cmf_irrationality_measure_le
    θ P σ τ (C_q * Real.exp (σ * ((n₀ + d : ℕ) : ℝ))) C_r
    hσ hτ hCq' hCr hdet hPden hPrem ε hε

/-- **Windowed `d`-Step Effective Irrationality Measure Theorem (`n₀ = 0`).** -/
theorem dstep_irrationality_measure_le {d : ℕ} (θ : ℝ) (p q : ℕ → ℤ)
    (c : ℕ → Fin (d + 1) → ℝ) (σ τ C_q C_r : ℝ)
    (hσ : 0 < σ) (hτ : 0 < τ) (hCq : 1 ≤ C_q) (hCr : 0 < C_r)
    (hc_lead : ∀ n, c n (Fin.last d) ≠ 0)
    (hp : ∀ n, ∑ j : Fin (d + 1), c n j * (p (n + j) : ℝ) = 0)
    (hq : ∀ n, ∑ j : Fin (d + 1), c n j * (q (n + j) : ℝ) = 0)
    (hne : ∀ N : ℕ, ∃ m ≥ N, (q m : ℝ) * θ - (p m : ℝ) ≠ 0)
    (hden : ∀ n, |(q n : ℝ)| ≤ C_q * Real.exp (σ * n))
    (hrem : ∀ n, |(q n : ℝ) * θ - (p n : ℝ)| ≤ C_r * Real.exp (-τ * n))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |θ - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-(1 + σ / τ + ε)) → (b : ℝ) ≤ B :=
  dstep_irrationality_measure_le_from (n₀ := 0) θ p q c σ τ C_q C_r hσ hτ hCq hCr
    (fun t _ => hc_lead t) (fun t _ => hp t) (fun t _ => hq t) hne
    (fun m _ => hden m) (fun m _ => hrem m) ε hε

/-- **Windowed `d`-Step `¬ LiouvilleWith` Engine (From `n₀`):**
For every `μ > 1 + σ / τ`, proves `¬ LiouvilleWith μ θ` directly from any `(d + 1)`-term linear
recurrence with `c_d ≠ 0`. -/
theorem dstep_not_liouvilleWith_from {d n₀ : ℕ} (θ : ℝ) (p q : ℕ → ℤ)
    (c : ℕ → Fin (d + 1) → ℝ) (σ τ C_q C_r μ : ℝ)
    (hσ : 0 < σ) (hτ : 0 < τ) (hCq : 1 ≤ C_q) (hCr : 0 < C_r)
    (hc_lead : ∀ t ≥ n₀, c t (Fin.last d) ≠ 0)
    (hp : ∀ t ≥ n₀, ∑ j : Fin (d + 1), c t j * (p (t + j) : ℝ) = 0)
    (hq : ∀ t ≥ n₀, ∑ j : Fin (d + 1), c t j * (q (t + j) : ℝ) = 0)
    (hne : ∀ N : ℕ, ∃ m ≥ N, (q m : ℝ) * θ - (p m : ℝ) ≠ 0)
    (hden : ∀ m ≥ n₀, |(q m : ℝ)| ≤ C_q * Real.exp (σ * m))
    (hrem : ∀ m ≥ n₀, |(q m : ℝ) * θ - (p m : ℝ)| ≤ C_r * Real.exp (-τ * m))
    (hμ : 1 + σ / τ < μ) :
    ¬ LiouvilleWith μ θ :=
  not_liouvilleWith_of_forall_pos hμ fun ε hε =>
    dstep_irrationality_measure_le_from θ p q c σ τ C_q C_r hσ hτ hCq hCr
      hc_lead hp hq hne hden hrem ε hε

/-- **Windowed `d`-Step `¬ LiouvilleWith` Engine (`n₀ = 0`).** -/
theorem dstep_not_liouvilleWith {d : ℕ} (θ : ℝ) (p q : ℕ → ℤ)
    (c : ℕ → Fin (d + 1) → ℝ) (σ τ C_q C_r μ : ℝ)
    (hσ : 0 < σ) (hτ : 0 < τ) (hCq : 1 ≤ C_q) (hCr : 0 < C_r)
    (hc_lead : ∀ n, c n (Fin.last d) ≠ 0)
    (hp : ∀ n, ∑ j : Fin (d + 1), c n j * (p (n + j) : ℝ) = 0)
    (hq : ∀ n, ∑ j : Fin (d + 1), c n j * (q (n + j) : ℝ) = 0)
    (hne : ∀ N : ℕ, ∃ m ≥ N, (q m : ℝ) * θ - (p m : ℝ) ≠ 0)
    (hden : ∀ n, |(q n : ℝ)| ≤ C_q * Real.exp (σ * n))
    (hrem : ∀ n, |(q n : ℝ) * θ - (p n : ℝ)| ≤ C_r * Real.exp (-τ * n))
    (hμ : 1 + σ / τ < μ) :
    ¬ LiouvilleWith μ θ :=
  dstep_not_liouvilleWith_from (n₀ := 0) θ p q c σ τ C_q C_r μ hσ hτ hCq hCr
    (fun t _ => hc_lead t) (fun t _ => hp t) (fun t _ => hq t) hne
    (fun m _ => hden m) (fun m _ => hrem m) hμ

/-- Integer-coefficient specialization of `dstep_not_liouvilleWith`. -/
theorem dstep_not_liouvilleWith_int {d : ℕ} (θ : ℝ) (p q : ℕ → ℤ)
    (c : ℕ → Fin (d + 1) → ℤ) (σ τ C_q C_r μ : ℝ)
    (hσ : 0 < σ) (hτ : 0 < τ) (hCq : 1 ≤ C_q) (hCr : 0 < C_r)
    (hc_lead : ∀ n, c n (Fin.last d) ≠ 0)
    (hp : ∀ n, ∑ j : Fin (d + 1), c n j * p (n + j) = 0)
    (hq : ∀ n, ∑ j : Fin (d + 1), c n j * q (n + j) = 0)
    (hne : ∀ N : ℕ, ∃ m ≥ N, (q m : ℝ) * θ - (p m : ℝ) ≠ 0)
    (hden : ∀ n, |(q n : ℝ)| ≤ C_q * Real.exp (σ * n))
    (hrem : ∀ n, |(q n : ℝ) * θ - (p n : ℝ)| ≤ C_r * Real.exp (-τ * n))
    (hμ : 1 + σ / τ < μ) :
    ¬ LiouvilleWith μ θ := by
  refine dstep_not_liouvilleWith θ p q (fun t j => (c t j : ℝ)) σ τ C_q C_r μ
    hσ hτ hCq hCr (fun t => by exact_mod_cast hc_lead t) (fun t => ?_) (fun t => ?_)
    hne hden hrem hμ
  · have h : ((∑ j : Fin (d + 1), c t j * p (t + j) : ℤ) : ℝ) = 0 := by exact_mod_cast hp t
    simpa using h
  · have h : ((∑ j : Fin (d + 1), c t j * q (t + j) : ℤ) : ℝ) = 0 := by exact_mod_cast hq t
    simpa using h

/-- Rational-coefficient specialization of `dstep_not_liouvilleWith`. -/
theorem dstep_not_liouvilleWith_rat {d : ℕ} (θ : ℝ) (p q : ℕ → ℤ)
    (c : ℕ → Fin (d + 1) → ℚ) (σ τ C_q C_r μ : ℝ)
    (hσ : 0 < σ) (hτ : 0 < τ) (hCq : 1 ≤ C_q) (hCr : 0 < C_r)
    (hc_lead : ∀ n, c n (Fin.last d) ≠ 0)
    (hp : ∀ n, ∑ j : Fin (d + 1), c n j * (p (n + j) : ℚ) = 0)
    (hq : ∀ n, ∑ j : Fin (d + 1), c n j * (q (n + j) : ℚ) = 0)
    (hne : ∀ N : ℕ, ∃ m ≥ N, (q m : ℝ) * θ - (p m : ℝ) ≠ 0)
    (hden : ∀ n, |(q n : ℝ)| ≤ C_q * Real.exp (σ * n))
    (hrem : ∀ n, |(q n : ℝ) * θ - (p n : ℝ)| ≤ C_r * Real.exp (-τ * n))
    (hμ : 1 + σ / τ < μ) :
    ¬ LiouvilleWith μ θ := by
  refine dstep_not_liouvilleWith θ p q (fun t j => (c t j : ℝ)) σ τ C_q C_r μ
    hσ hτ hCq hCr (fun t => by exact_mod_cast hc_lead t) (fun t => ?_) (fun t => ?_)
    hne hden hrem hμ
  · have h : ((∑ j : Fin (d + 1), c t j * (p (t + j) : ℚ) : ℚ) : ℝ) = 0 := by
      exact_mod_cast hp t
    simpa using h
  · have h : ((∑ j : Fin (d + 1), c t j * (q (t + j) : ℚ) : ℚ) : ℝ) = 0 := by
      exact_mod_cast hq t
    simpa using h

/-- Integer-coefficient specialization of `dstep_irrationality_measure_le`. -/
theorem dstep_irrationality_measure_le_int {d : ℕ} (θ : ℝ) (p q : ℕ → ℤ)
    (c : ℕ → Fin (d + 1) → ℤ) (σ τ C_q C_r : ℝ)
    (hσ : 0 < σ) (hτ : 0 < τ) (hCq : 1 ≤ C_q) (hCr : 0 < C_r)
    (hc_lead : ∀ n, c n (Fin.last d) ≠ 0)
    (hp : ∀ n, ∑ j : Fin (d + 1), c n j * p (n + j) = 0)
    (hq : ∀ n, ∑ j : Fin (d + 1), c n j * q (n + j) = 0)
    (hne : ∀ N : ℕ, ∃ m ≥ N, (q m : ℝ) * θ - (p m : ℝ) ≠ 0)
    (hden : ∀ n, |(q n : ℝ)| ≤ C_q * Real.exp (σ * n))
    (hrem : ∀ n, |(q n : ℝ) * θ - (p n : ℝ)| ≤ C_r * Real.exp (-τ * n))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |θ - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-(1 + σ / τ + ε)) → (b : ℝ) ≤ B := by
  refine dstep_irrationality_measure_le θ p q (fun t j => (c t j : ℝ)) σ τ C_q C_r
    hσ hτ hCq hCr (fun t => by exact_mod_cast hc_lead t) (fun t => ?_) (fun t => ?_)
    hne hden hrem ε hε
  · have h : ((∑ j : Fin (d + 1), c t j * p (t + j) : ℤ) : ℝ) = 0 := by exact_mod_cast hp t
    simpa using h
  · have h : ((∑ j : Fin (d + 1), c t j * q (t + j) : ℤ) : ℝ) = 0 := by exact_mod_cast hq t
    simpa using h

/-- Rational-coefficient specialization of `dstep_irrationality_measure_le`. -/
theorem dstep_irrationality_measure_le_rat {d : ℕ} (θ : ℝ) (p q : ℕ → ℤ)
    (c : ℕ → Fin (d + 1) → ℚ) (σ τ C_q C_r : ℝ)
    (hσ : 0 < σ) (hτ : 0 < τ) (hCq : 1 ≤ C_q) (hCr : 0 < C_r)
    (hc_lead : ∀ n, c n (Fin.last d) ≠ 0)
    (hp : ∀ n, ∑ j : Fin (d + 1), c n j * (p (n + j) : ℚ) = 0)
    (hq : ∀ n, ∑ j : Fin (d + 1), c n j * (q (n + j) : ℚ) = 0)
    (hne : ∀ N : ℕ, ∃ m ≥ N, (q m : ℝ) * θ - (p m : ℝ) ≠ 0)
    (hden : ∀ n, |(q n : ℝ)| ≤ C_q * Real.exp (σ * n))
    (hrem : ∀ n, |(q n : ℝ) * θ - (p n : ℝ)| ≤ C_r * Real.exp (-τ * n))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |θ - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-(1 + σ / τ + ε)) → (b : ℝ) ≤ B := by
  refine dstep_irrationality_measure_le θ p q (fun t j => (c t j : ℝ)) σ τ C_q C_r
    hσ hτ hCq hCr (fun t => by exact_mod_cast hc_lead t) (fun t => ?_) (fun t => ?_)
    hne hden hrem ε hε
  · have h : ((∑ j : Fin (d + 1), c t j * (p (t + j) : ℚ) : ℚ) : ℝ) = 0 := by
      exact_mod_cast hp t
    simpa using h
  · have h : ((∑ j : Fin (d + 1), c t j * (q (t + j) : ℚ) : ℚ) : ℝ) = 0 := by
      exact_mod_cast hq t
    simpa using h

/-- Integer-coefficient specialization of `dstep_not_liouvilleWith_from` (supports recurrences
whose leading coefficient only becomes nonzero for `t ≥ n₀`). -/
theorem dstep_not_liouvilleWith_from_int {d n₀ : ℕ} (θ : ℝ) (p q : ℕ → ℤ)
    (c : ℕ → Fin (d + 1) → ℤ) (σ τ C_q C_r μ : ℝ)
    (hσ : 0 < σ) (hτ : 0 < τ) (hCq : 1 ≤ C_q) (hCr : 0 < C_r)
    (hc_lead : ∀ t ≥ n₀, c t (Fin.last d) ≠ 0)
    (hp : ∀ t ≥ n₀, ∑ j : Fin (d + 1), c t j * p (t + j) = 0)
    (hq : ∀ t ≥ n₀, ∑ j : Fin (d + 1), c t j * q (t + j) = 0)
    (hne : ∀ N : ℕ, ∃ m ≥ N, (q m : ℝ) * θ - (p m : ℝ) ≠ 0)
    (hden : ∀ m ≥ n₀, |(q m : ℝ)| ≤ C_q * Real.exp (σ * m))
    (hrem : ∀ m ≥ n₀, |(q m : ℝ) * θ - (p m : ℝ)| ≤ C_r * Real.exp (-τ * m))
    (hμ : 1 + σ / τ < μ) :
    ¬ LiouvilleWith μ θ := by
  refine dstep_not_liouvilleWith_from θ p q (fun t j => (c t j : ℝ)) σ τ C_q C_r μ
    hσ hτ hCq hCr (fun t ht => by exact_mod_cast hc_lead t ht) (fun t ht => ?_) (fun t ht => ?_)
    hne hden hrem hμ
  · have h : ((∑ j : Fin (d + 1), c t j * p (t + j) : ℤ) : ℝ) = 0 := by exact_mod_cast hp t ht
    simpa using h
  · have h : ((∑ j : Fin (d + 1), c t j * q (t + j) : ℤ) : ℝ) = 0 := by exact_mod_cast hq t ht
    simpa using h

/-- Rational-coefficient specialization of `dstep_not_liouvilleWith_from`. -/
theorem dstep_not_liouvilleWith_from_rat {d n₀ : ℕ} (θ : ℝ) (p q : ℕ → ℤ)
    (c : ℕ → Fin (d + 1) → ℚ) (σ τ C_q C_r μ : ℝ)
    (hσ : 0 < σ) (hτ : 0 < τ) (hCq : 1 ≤ C_q) (hCr : 0 < C_r)
    (hc_lead : ∀ t ≥ n₀, c t (Fin.last d) ≠ 0)
    (hp : ∀ t ≥ n₀, ∑ j : Fin (d + 1), c t j * (p (t + j) : ℚ) = 0)
    (hq : ∀ t ≥ n₀, ∑ j : Fin (d + 1), c t j * (q (t + j) : ℚ) = 0)
    (hne : ∀ N : ℕ, ∃ m ≥ N, (q m : ℝ) * θ - (p m : ℝ) ≠ 0)
    (hden : ∀ m ≥ n₀, |(q m : ℝ)| ≤ C_q * Real.exp (σ * m))
    (hrem : ∀ m ≥ n₀, |(q m : ℝ) * θ - (p m : ℝ)| ≤ C_r * Real.exp (-τ * m))
    (hμ : 1 + σ / τ < μ) :
    ¬ LiouvilleWith μ θ := by
  refine dstep_not_liouvilleWith_from θ p q (fun t j => (c t j : ℝ)) σ τ C_q C_r μ
    hσ hτ hCq hCr (fun t ht => by exact_mod_cast hc_lead t ht) (fun t ht => ?_) (fun t ht => ?_)
    hne hden hrem hμ
  · have h : ((∑ j : Fin (d + 1), c t j * (p (t + j) : ℚ) : ℚ) : ℝ) = 0 := by
      exact_mod_cast hp t ht
    simpa using h
  · have h : ((∑ j : Fin (d + 1), c t j * (q (t + j) : ℚ) : ℚ) : ℝ) = 0 := by
      exact_mod_cast hq t ht
    simpa using h

/-- Non-Liouville corollary of the `d`-step windowed engine: any `θ` admitting exponentially
growing and decaying linear forms from a `(d + 1)`-term linear recurrence (`c_d ≠ 0`) satisfies
`¬ Liouville θ`. -/
theorem dstep_not_liouville {d n₀ : ℕ} (θ : ℝ) (p q : ℕ → ℤ)
    (c : ℕ → Fin (d + 1) → ℝ) (σ τ C_q C_r : ℝ)
    (hσ : 0 < σ) (hτ : 0 < τ) (hCq : 1 ≤ C_q) (hCr : 0 < C_r)
    (hc_lead : ∀ t ≥ n₀, c t (Fin.last d) ≠ 0)
    (hp : ∀ t ≥ n₀, ∑ j : Fin (d + 1), c t j * (p (t + j) : ℝ) = 0)
    (hq : ∀ t ≥ n₀, ∑ j : Fin (d + 1), c t j * (q (t + j) : ℝ) = 0)
    (hne : ∀ N : ℕ, ∃ m ≥ N, (q m : ℝ) * θ - (p m : ℝ) ≠ 0)
    (hden : ∀ m ≥ n₀, |(q m : ℝ)| ≤ C_q * Real.exp (σ * m))
    (hrem : ∀ m ≥ n₀, |(q m : ℝ) * θ - (p m : ℝ)| ≤ C_r * Real.exp (-τ * m)) :
    ¬ Liouville θ :=
  not_liouville_of_not_liouvilleWith
    (dstep_not_liouvilleWith_from θ p q c σ τ C_q C_r (2 + σ / τ) hσ hτ hCq hCr
      hc_lead hp hq hne hden hrem (by linarith))

/-- Interval-enclosure wrapper for `dstep_not_liouvilleWith_from`: certified bounds `σ ≤ σ_hi` and
`0 < τ_lo ≤ τ` directly yield `¬ LiouvilleWith μ θ` for any `1 + σ_hi / τ_lo < μ`. -/
theorem dstep_not_liouvilleWith_interval {d n₀ : ℕ} (θ : ℝ) (p q : ℕ → ℤ)
    (c : ℕ → Fin (d + 1) → ℝ) (σ τ C_q C_r σ_hi τ_lo μ : ℝ)
    (hσ : 0 < σ) (hτ : 0 < τ) (hCq : 1 ≤ C_q) (hCr : 0 < C_r)
    (hσhi : σ ≤ σ_hi) (hτlo0 : 0 < τ_lo) (hτlo : τ_lo ≤ τ)
    (hc_lead : ∀ t ≥ n₀, c t (Fin.last d) ≠ 0)
    (hp : ∀ t ≥ n₀, ∑ j : Fin (d + 1), c t j * (p (t + j) : ℝ) = 0)
    (hq : ∀ t ≥ n₀, ∑ j : Fin (d + 1), c t j * (q (t + j) : ℝ) = 0)
    (hne : ∀ N : ℕ, ∃ m ≥ N, (q m : ℝ) * θ - (p m : ℝ) ≠ 0)
    (hden : ∀ m ≥ n₀, |(q m : ℝ)| ≤ C_q * Real.exp (σ * m))
    (hrem : ∀ m ≥ n₀, |(q m : ℝ) * θ - (p m : ℝ)| ≤ C_r * Real.exp (-τ * m))
    (hμ : 1 + σ_hi / τ_lo < μ) :
    ¬ LiouvilleWith μ θ := by
  have hexp := PiTower.IrrationalityMeasureCertificate.exponent_le_of_interval
    σ τ σ_hi τ_lo hσ.le hσhi hτlo0 hτlo
  exact dstep_not_liouvilleWith_from θ p q c σ τ C_q C_r μ hσ hτ hCq hCr
    hc_lead hp hq hne hden hrem (lt_of_le_of_lt hexp hμ)

/-! ## Section 5: O3 Hypothesis-Necessity & End-to-End Non-Vacuity Witnesses -/

/-! ### 5.1 Order-3 Window Necessity & End-to-End Non-Vacuity (`stutteringPell`) -/

/-- Pell numerator sequence `u_p k = pellChain k 0 0` for `1 + √2`. -/
def pellNum (k : ℕ) : ℤ := PiTower.IrrationalityMeasureCertificate.pellChain k 0 0

/-- Pell denominator sequence `u_q k = pellChain k 0 1` for `1 + √2`. -/
def pellDen (k : ℕ) : ℤ := PiTower.IrrationalityMeasureCertificate.pellChain k 0 1

theorem pellNum_rec (k : ℕ) : pellNum (k + 2) = 2 * pellNum (k + 1) + pellNum k := by
  unfold pellNum
  have h1 := PiTower.IrrationalityMeasureCertificate.pellChain_succ_apply (k + 1) 0
  have h0 := PiTower.IrrationalityMeasureCertificate.pellChain_succ_apply k 0
  rw [h1.1, h0.2]

theorem pellDen_rec (k : ℕ) : pellDen (k + 2) = 2 * pellDen (k + 1) + pellDen k := by
  unfold pellDen
  have h1 := PiTower.IrrationalityMeasureCertificate.pellChain_succ_apply (k + 1) 1
  have h0 := PiTower.IrrationalityMeasureCertificate.pellChain_succ_apply k 1
  rw [h1.1, h0.2]

/-- Stuttering Pell numerator sequence `vp m = pellNum (m / 2)`: repeats every direction twice,
so consecutive `2 × 2` determinants vanish at every even index `2 k`. -/
def stutteringPellP (m : ℕ) : ℤ := pellNum (m / 2)

/-- Stuttering Pell denominator sequence `vq m = pellDen (m / 2)`. -/
def stutteringPellQ (m : ℕ) : ℤ := pellDen (m / 2)

/-- Explicit 4-term (`d = 3`) integer recurrence coefficients for `stutteringPellP` and
`stutteringPellQ` with constant unit leading coefficient `c n (Fin.last 3) = 1 ≠ 0`. -/
def stutteringPellCoeff (n : ℕ) : Fin 4 → ℤ :=
  if n % 2 = 0 then ![0, 0, -1, 1] else ![-1, -2, 0, 1]

theorem stutteringPellCoeff_lead (n : ℕ) : stutteringPellCoeff n (Fin.last 3) ≠ 0 := by
  unfold stutteringPellCoeff
  split_ifs <;> decide

theorem stutteringPellP_rec (n : ℕ) :
    ∑ j : Fin 4, stutteringPellCoeff n j * stutteringPellP (n + j) = 0 := by
  unfold stutteringPellCoeff stutteringPellP
  rw [Fin.sum_univ_four]
  have h3val : ((3 : Fin 4) : ℕ) = 3 := rfl
  split_ifs with h
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero,
      Fin.val_one, Fin.val_two, h3val, zero_mul, zero_add, neg_mul, one_mul]
    have hdiv : (n + 2) / 2 = (n + 3) / 2 := by omega
    rw [hdiv]
    ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero,
      Fin.val_one, Fin.val_two, h3val, zero_mul, add_zero, neg_mul, one_mul]
    have h1 : (n + 1) / 2 = n / 2 + 1 := by omega
    have h3 : (n + 3) / 2 = n / 2 + 2 := by omega
    rw [h1, h3, pellNum_rec (n / 2)]
    ring

theorem stutteringPellQ_rec (n : ℕ) :
    ∑ j : Fin 4, stutteringPellCoeff n j * stutteringPellQ (n + j) = 0 := by
  unfold stutteringPellCoeff stutteringPellQ
  rw [Fin.sum_univ_four]
  have h3val : ((3 : Fin 4) : ℕ) = 3 := rfl
  split_ifs with h
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero,
      Fin.val_one, Fin.val_two, h3val, zero_mul, zero_add, neg_mul, one_mul]
    have hdiv : (n + 2) / 2 = (n + 3) / 2 := by omega
    rw [hdiv]
    ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero,
      Fin.val_one, Fin.val_two, h3val, zero_mul, add_zero, neg_mul, one_mul]
    have h1 : (n + 1) / 2 = n / 2 + 1 := by omega
    have h3 : (n + 3) / 2 = n / 2 + 2 := by omega
    rw [h1, h3, pellDen_rec (n / 2)]
    ring

theorem stutteringPell_rem_eq (m : ℕ) :
    (stutteringPellQ m : ℝ) * (1 + √2) - (stutteringPellP m : ℝ) = -(1 - √2) ^ (m / 2) :=
  (PiTower.IrrationalityMeasureCertificate.pellChain_rem (m / 2)).1

theorem stutteringPell_rem_ne_zero (m : ℕ) :
    (stutteringPellQ m : ℝ) * (1 + √2) - (stutteringPellP m : ℝ) ≠ 0 := by
  rw [stutteringPell_rem_eq]
  have h1 : 1 < √2 := PiTower.BeukersZetaThreeIrrationality.one_lt_sqrt_two
  exact neg_ne_zero.mpr (pow_ne_zero _ (by linarith))

theorem stutteringPell_den_bound (m : ℕ) :
    |(stutteringPellQ m : ℝ)| ≤ 1 * Real.exp ((Real.log 3 / 2) * m) := by
  rw [one_mul]
  have habsZ := PiTower.IrrationalityMeasureCertificate.pellChain_abs_le (m / 2) 0 1
  have habsR : |(stutteringPellQ m : ℝ)| ≤ (3 : ℝ) ^ (m / 2) := by
    unfold stutteringPellQ pellDen
    have h : ((|PiTower.IrrationalityMeasureCertificate.pellChain (m / 2) 0 1| : ℤ) : ℝ) ≤
        ((3 ^ (m / 2) : ℤ) : ℝ) := Int.cast_le.mpr habsZ
    simpa [Int.cast_abs] using h
  have h3_eq : (3 : ℝ) ^ (m / 2) = Real.exp (Real.log 3 * ((m / 2 : ℕ) : ℝ)) := by
    rw [PiTower.IrrationalityMeasureCertificate.exp_log_mul 3 (by norm_num)]
  have hdiv_le : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) / 2 := by
    have hnat : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
    have hR : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
    linarith
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  calc |(stutteringPellQ m : ℝ)|
      ≤ (3 : ℝ) ^ (m / 2) := habsR
    _ = Real.exp (Real.log 3 * ((m / 2 : ℕ) : ℝ)) := h3_eq
    _ ≤ Real.exp ((Real.log 3 / 2) * (m : ℝ)) := by
        apply Real.exp_le_exp.mpr
        nlinarith

theorem stutteringPell_rem_bound (m : ℕ) :
    |(stutteringPellQ m : ℝ) * (1 + √2) - (stutteringPellP m : ℝ)| ≤
      (1 + √2) * Real.exp (-(Real.log (1 + √2) / 2) * m) := by
  have hθ : (1 : ℝ) < 1 + √2 := PiTower.IrrationalityMeasureCertificate.one_lt_one_add_sqrt_two
  have hθ0 : (0 : ℝ) < 1 + √2 := zero_lt_one.trans hθ
  have hlogθ : 0 < Real.log (1 + √2) := Real.log_pos hθ
  rw [stutteringPell_rem_eq, abs_neg, abs_pow,
    PiTower.IrrationalityMeasureCertificate.abs_one_sub_sqrt_two,
    ← PiTower.IrrationalityMeasureCertificate.exp_neg_log_mul (1 + √2) hθ0 (m / 2)]
  have hdiv_ge : (m : ℝ) / 2 - 1 ≤ ((m / 2 : ℕ) : ℝ) := by
    have hnat : m ≤ 2 * (m / 2) + 1 := by omega
    have hR : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have hrewrite : (1 + √2) * Real.exp (-(Real.log (1 + √2) / 2) * (m : ℝ)) =
      Real.exp (Real.log (1 + √2) + -(Real.log (1 + √2) / 2) * (m : ℝ)) := by
    rw [Real.exp_add, Real.exp_log hθ0]
  rw [hrewrite]
  apply Real.exp_le_exp.mpr
  nlinarith

theorem stutteringPell_even_consecutive_det_eq_zero (k : ℕ) :
    stutteringPellP (2 * k) * stutteringPellQ (2 * k + 1) -
      stutteringPellQ (2 * k) * stutteringPellP (2 * k + 1) = 0 := by
  unfold stutteringPellP stutteringPellQ
  have h0 : 2 * k / 2 = k := by omega
  have h1 : (2 * k + 1) / 2 = k := by omega
  rw [h0, h1]
  ring

/-- **O3 Order-3 Window Necessity Witness:**
The 4-term (`d = 3`) integer recurrence `stutteringPell` satisfies `c n (Fin.last 3) ≠ 0` for all
`n`, has nonzero remainders tending to `0`, and has vanishing consecutive `2 × 2` determinants
infinitely often (at every even index `2 k`), while EVERY length-`3` window `{n, n + 1, n + 2}`
has a nonzero `2 × 2` determinant. -/
theorem o3_order3_consecutive_det_can_vanish :
    (∀ n, stutteringPellCoeff n (Fin.last 3) ≠ 0) ∧
    (∀ n, ∑ j : Fin 4, stutteringPellCoeff n j * stutteringPellP (n + j) = 0) ∧
    (∀ n, ∑ j : Fin 4, stutteringPellCoeff n j * stutteringPellQ (n + j) = 0) ∧
    (∀ N, ∃ m ≥ N, (stutteringPellQ m : ℝ) * (1 + √2) - (stutteringPellP m : ℝ) ≠ 0) ∧
    Tendsto (fun m => |(stutteringPellQ m : ℝ) * (1 + √2) - (stutteringPellP m : ℝ)|)
      atTop (nhds 0) ∧
    (∀ N, ∃ n ≥ N, stutteringPellP n * stutteringPellQ (n + 1) -
      stutteringPellQ n * stutteringPellP (n + 1) = 0) ∧
    (∀ n, ∃ i j : Fin 3, i < j ∧
      stutteringPellP (n + i) * stutteringPellQ (n + j) -
        stutteringPellQ (n + i) * stutteringPellP (n + j) ≠ 0) := by
  have hτ : 0 < Real.log (1 + √2) / 2 := by
    have := Real.log_pos PiTower.IrrationalityMeasureCertificate.one_lt_one_add_sqrt_two
    linarith
  have hlim : Tendsto (fun m => |(stutteringPellQ m : ℝ) * (1 + √2) - (stutteringPellP m : ℝ)|)
      atTop (nhds 0) :=
    tendsto_linear_form_zero_of_exp_decay (n₀ := 0) hτ (fun m _ => stutteringPell_rem_bound m)
  have hne : ∀ N, ∃ m ≥ N, (stutteringPellQ m : ℝ) * (1 + √2) - (stutteringPellP m : ℝ) ≠ 0 :=
    fun N => ⟨N, le_rfl, stutteringPell_rem_ne_zero N⟩
  refine ⟨stutteringPellCoeff_lead, stutteringPellP_rec, stutteringPellQ_rec, hne, hlim, ?_, ?_⟩
  · intro N
    exact ⟨2 * N, by omega, stutteringPell_even_consecutive_det_eq_zero N⟩
  · intro n
    exact dstep_noncollinear_det_ne_zero_int (1 + √2) stutteringPellP stutteringPellQ
      stutteringPellCoeff stutteringPellCoeff_lead stutteringPellP_rec stutteringPellQ_rec
      hne hlim n

/-- **End-to-End Non-Vacuity of the `d = 3` Windowed Engine (`¬ LiouvilleWith (5 / 2) (1 + √2)`):**
Applies `dstep_not_liouvilleWith_int` directly to the order-3 `stutteringPell` recurrence even
though half of all consecutive `2 × 2` determinants vanish! -/
theorem stutteringPell_not_liouvilleWith : ¬ LiouvilleWith (5 / 2) (1 + √2) := by
  have hσ : 0 < Real.log 3 / 2 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    linarith
  have hθ : (1 : ℝ) < 1 + √2 := PiTower.IrrationalityMeasureCertificate.one_lt_one_add_sqrt_two
  have hτ : 0 < Real.log (1 + √2) / 2 := by
    have := Real.log_pos hθ
    linarith
  have hμ : 1 + (Real.log 3 / 2) / (Real.log (1 + √2) / 2) < 5 / 2 := by
    have hlog_pos : 0 < Real.log (1 + √2) := Real.log_pos hθ
    have hratio : (Real.log 3 / 2) / (Real.log (1 + √2) / 2) =
        Real.log 3 / Real.log (1 + √2) := by field_simp
    rw [hratio]
    have h2log : 2 * Real.log 3 < 3 * Real.log (1 + √2) := by
      have h9_lt : (3 : ℝ) ^ (2 : ℕ) < (1 + √2) ^ (3 : ℕ) := by
        have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hgt : (7 : ℝ) / 5 < √2 := PiTower.ChebyshevSubThreeLcm.seven_div_five_lt_sqrt_two
        have hexp : (1 + √2) ^ (3 : ℕ) = 7 + 5 * √2 := by
          linear_combination (3 + √2) * hs2
        linarith
      have hlog_lt := Real.log_lt_log (by positivity) h9_lt
      rw [Real.log_pow, Real.log_pow] at hlog_lt
      norm_num at hlog_lt
      exact hlog_lt
    have hdiv : Real.log 3 / Real.log (1 + √2) < 3 / 2 := by
      rw [div_lt_iff₀ hlog_pos]
      linarith
    linarith
  exact dstep_not_liouvilleWith_int (1 + √2) stutteringPellP stutteringPellQ stutteringPellCoeff
    (Real.log 3 / 2) (Real.log (1 + √2) / 2) 1 (1 + √2) (5 / 2)
    hσ hτ le_rfl (zero_lt_one.trans hθ)
    stutteringPellCoeff_lead stutteringPellP_rec stutteringPellQ_rec
    (fun N => ⟨N, le_rfl, stutteringPell_rem_ne_zero N⟩)
    stutteringPell_den_bound stutteringPell_rem_bound hμ

/-! ### 5.2 Leading-Coefficient `c_d ≠ 0` Necessity Witnesses -/

/-- **O3 Leading-Coefficient Necessity Witness (Zero-Tail Failure at a Single Zero Step):**
For any `d ≥ 1` and `n₀ : ℕ`, dropping `c t (Fin.last d) ≠ 0` at the single index `t = n₀` permits
a sequence satisfying the `(d + 1)`-term recurrence everywhere with `x (n₀ + k) = 0` for all
`k : Fin d`, yet `x m = 1 ≠ 0` for all `m ≥ n₀ + d`. -/
theorem o3_leading_coeff_zero_breaks_zero_tail (d : ℕ) (hd : 1 ≤ d) (n₀ : ℕ) :
    ∃ (c : ℕ → Fin (d + 1) → ℤ) (x : ℕ → ℤ),
      (∀ t, t ≠ n₀ → c t (Fin.last d) ≠ 0) ∧
      (∀ t, ∑ j : Fin (d + 1), c t j * x (t + j) = 0) ∧
      (∀ k : Fin d, x (n₀ + k) = 0) ∧
      (∀ m ≥ n₀ + d, x m = 1) := by
  let prevIdx : Fin (d + 1) := ⟨d - 1, by omega⟩
  let c : ℕ → Fin (d + 1) → ℤ := fun t j =>
    if t = n₀ then 0
    else if j = Fin.last d then 1
    else if j = prevIdx then -1
    else 0
  let x : ℕ → ℤ := fun m => if m < n₀ + d then 0 else 1
  refine ⟨c, x, ?_, ?_, ?_, ?_⟩
  · intro t ht
    simp [c, ht]
  · intro t
    by_cases ht : t = n₀
    · simp [c, ht]
    · by_cases hlt : t < n₀
      · refine Finset.sum_eq_zero fun j _ => ?_
        have hmj : t + (j : ℕ) < n₀ + d := by
          have := j.isLt
          omega
        simp [x, hmj]
      · have hgt : n₀ < t := by omega
        have hprev_ne : prevIdx ≠ Fin.last d := by
          intro heq
          have hval := congrArg Fin.val heq
          simp only [prevIdx, Fin.val_last] at hval
          omega
        have hsum : ∑ j : Fin (d + 1), c t j * x (t + j) =
            c t (Fin.last d) * x (t + d) + c t prevIdx * x (t + (d - 1)) := by
          rw [Finset.sum_eq_add (Fin.last d) prevIdx hprev_ne.symm]
          · simp [prevIdx]
          · intro j _ ⟨hne1, hne2⟩
            simp [c, ht, hne1, hne2]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        rw [hsum]
        have h1 : ¬ (t + d < n₀ + d) := by omega
        have h2 : ¬ (t + (d - 1) < n₀ + d) := by omega
        simp [c, ht, hprev_ne, x, h1, h2]
  · intro k
    have hk : n₀ + (k : ℕ) < n₀ + d := by
      have := k.isLt
      omega
    simp [x, hk]
  · intro m hm
    have hm' : ¬ (m < n₀ + d) := by omega
    simp [x, hm']

/-- Shifted Pell sequence with a single prepended `(0, 0)` at `m = 0`: breaks `d = 2`
non-collinearity at `n = 0` when `c 0 (Fin.last 2) = 0`. -/
def zeroPrependedPellP : ℕ → ℤ
  | 0 => 0
  | m + 1 => pellNum m

/-- Shifted Pell denominator sequence with a single prepended `0` at `m = 0`. -/
def zeroPrependedPellQ : ℕ → ℤ
  | 0 => 0
  | m + 1 => pellDen m

/-- 3-term recurrence coefficients vanishing at `t = 0` only (`c t (Fin.last 2) = 1` for all `t ≥ 1`). -/
def zeroAtOriginCoeff (t : ℕ) : Fin 3 → ℤ :=
  if t = 0 then ![0, 0, 0] else ![-1, -2, 1]

/-- **O3 Leading-Coefficient Necessity Witness (Direct Failure of `dstep_noncollinear_det_ne_zero`):**
Dropping `c t (Fin.last 2) ≠ 0` at the single index `t = 0` satisfies the 3-term recurrence at every
`t : ℕ`, has `c t (Fin.last 2) ≠ 0` for all `t ≥ 1`, has `q m * (1 + √2) - p m ≠ 0` infinitely
often and tending to `0`, yet the length-`2` window `{0, 1}` is collinear (`det = 0`). -/
theorem o3_leading_coeff_zero_breaks_noncollinearity :
    (∀ t ≥ 1, zeroAtOriginCoeff t (Fin.last 2) ≠ 0) ∧
    (∀ t, ∑ j : Fin 3, zeroAtOriginCoeff t j * zeroPrependedPellP (t + j) = 0) ∧
    (∀ t, ∑ j : Fin 3, zeroAtOriginCoeff t j * zeroPrependedPellQ (t + j) = 0) ∧
    (∀ N, ∃ m ≥ N, (zeroPrependedPellQ m : ℝ) * (1 + √2) - (zeroPrependedPellP m : ℝ) ≠ 0) ∧
    Tendsto (fun m => |(zeroPrependedPellQ m : ℝ) * (1 + √2) - (zeroPrependedPellP m : ℝ)|)
      atTop (nhds 0) ∧
    (∀ i j : Fin 2, i < j →
      zeroPrependedPellP (0 + i) * zeroPrependedPellQ (0 + j) -
        zeroPrependedPellQ (0 + i) * zeroPrependedPellP (0 + j) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have ht0 : t ≠ 0 := by omega
    simp [zeroAtOriginCoeff, ht0]
  · intro t
    rcases t with _ | t
    · simp [zeroAtOriginCoeff, Fin.sum_univ_three]
    · simp only [zeroAtOriginCoeff, Nat.succ_ne_zero, ↓reduceIte, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zeroPrependedPellP]
      rw [show t + 1 + 1 = t + 2 by omega, pellNum_rec t]
      ring
  · intro t
    rcases t with _ | t
    · simp [zeroAtOriginCoeff, Fin.sum_univ_three]
    · simp only [zeroAtOriginCoeff, Nat.succ_ne_zero, ↓reduceIte, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zeroPrependedPellQ]
      rw [show t + 1 + 1 = t + 2 by omega, pellDen_rec t]
      ring
  · intro N
    refine ⟨N + 1, by omega, ?_⟩
    simp only [zeroPrependedPellP, zeroPrependedPellQ, pellNum, pellDen]
    rw [(PiTower.IrrationalityMeasureCertificate.pellChain_rem N).1]
    have h1 : 1 < √2 := PiTower.BeukersZetaThreeIrrationality.one_lt_sqrt_two
    exact neg_ne_zero.mpr (pow_ne_zero _ (by linarith))
  · have hθ : (1 : ℝ) < 1 + √2 := PiTower.IrrationalityMeasureCertificate.one_lt_one_add_sqrt_two
    have hθ0 : (0 : ℝ) < 1 + √2 := zero_lt_one.trans hθ
    have hτ : 0 < Real.log (1 + √2) := Real.log_pos hθ
    refine tendsto_linear_form_zero_of_exp_decay (n₀ := 1) hτ (C_r := 1 + √2) fun m hm => ?_
    rcases m with _ | k
    · omega
    · simp only [zeroPrependedPellP, zeroPrependedPellQ, pellNum, pellDen]
      rw [(PiTower.IrrationalityMeasureCertificate.pellChain_rem k).1, abs_neg, abs_pow,
        PiTower.IrrationalityMeasureCertificate.abs_one_sub_sqrt_two,
        ← PiTower.IrrationalityMeasureCertificate.exp_neg_log_mul (1 + √2) hθ0 k]
      have hrewrite : (1 + √2) * Real.exp (-Real.log (1 + √2) * ((k + 1 : ℕ) : ℝ)) =
          Real.exp (-Real.log (1 + √2) * (k : ℝ)) := by
        rw [show -Real.log (1 + √2) * ((k + 1 : ℕ) : ℝ) =
            -Real.log (1 + √2) + -Real.log (1 + √2) * (k : ℝ) by push_cast; ring,
          Real.exp_add, Real.exp_neg, Real.exp_log hθ0]
        field_simp [hθ0.ne']
      rw [hrewrite]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [zeroPrependedPellP, zeroPrependedPellQ]

/-! ### 5.3 `hlim` & `hne` Necessity Witnesses for `dstep_noncollinear_det_ne_zero` -/

/-- **O3 `hlim` Necessity Witness:**
Dropping `|q m * θ - p m| → 0` allows constant nonzero sequences `(p m, q m) = (0, 1)` satisfying
the 3-term recurrence `x_{n+2} - x_{n+1} = 0` (`c_2 = 1 ≠ 0`) with `q m * (1 + √2) - p m ≠ 0` for
every `m`, yet all `2 × 2` determinants vanish identically. -/
theorem o3_hlim_necessary_for_noncollinearity :
    let c : ℕ → Fin 3 → ℤ := fun _ => ![0, -1, 1]
    let p : ℕ → ℤ := fun _ => 0
    let q : ℕ → ℤ := fun _ => 1
    (∀ n, c n (Fin.last 2) ≠ 0) ∧
    (∀ n, ∑ j : Fin 3, c n j * p (n + j) = 0) ∧
    (∀ n, ∑ j : Fin 3, c n j * q (n + j) = 0) ∧
    (∀ N, ∃ m ≥ N, (q m : ℝ) * (1 + √2) - (p m : ℝ) ≠ 0) ∧
    (∀ n (i j : Fin 2), p (n + i) * q (n + j) - q (n + i) * p (n + j) = 0) := by
  refine ⟨fun _ => by simp, fun _ => by simp,
    fun _ => by simp [Fin.sum_univ_three], ?_, fun _ _ _ => by ring⟩
  intro N
  refine ⟨N, le_rfl, ?_⟩
  have h1 : (0 : ℝ) < 1 + √2 := by
    have := PiTower.IrrationalityMeasureCertificate.one_lt_one_add_sqrt_two
    linarith
  simpa using h1.ne'

/-- **O3 `hne` Necessity Witness:**
Dropping `q m * θ - p m ≠ 0` infinitely often allows `(p m, q m) = (0, 0)` satisfying `x_{n+2} = 0`
(`c_2 = 1 ≠ 0`) with `|q m * θ - p m| = 0 → 0`, yet all `2 × 2` determinants vanish identically. -/
theorem o3_hne_necessary_for_noncollinearity (θ : ℝ) :
    let c : ℕ → Fin 3 → ℤ := fun _ => ![0, 0, 1]
    let p : ℕ → ℤ := fun _ => 0
    let q : ℕ → ℤ := fun _ => 0
    (∀ n, c n (Fin.last 2) ≠ 0) ∧
    (∀ n, ∑ j : Fin 3, c n j * p (n + j) = 0) ∧
    (∀ n, ∑ j : Fin 3, c n j * q (n + j) = 0) ∧
    Tendsto (fun m => |(q m : ℝ) * θ - (p m : ℝ)|) atTop (nhds 0) ∧
    (∀ n (i j : Fin 2), p (n + i) * q (n + j) - q (n + i) * p (n + j) = 0) := by
  refine ⟨fun _ => by simp, fun _ => by simp,
    fun _ => by simp, ?_, fun _ _ _ => by ring⟩
  simp

/-! ### 5.4 Rational `LiouvilleWith` Phase-Transition & Strict-Exponent-Gap Witnesses -/

/-- **O3 Rational `LiouvilleWith` Dichotomy Witness:**
With Mathlib's exact `x ≠ m / n` guard in `LiouvilleWith`, every rational `q : ℚ` satisfies:
1. `LiouvilleWith 1 (q : ℝ)` (the `p = 1` threshold holds universally via `liouvilleWith_one`),
2. `∀ p : ℝ, 1 < p → ¬ LiouvilleWith p (q : ℝ)` (sharp phase transition at `p = 1`),
3. `¬ Liouville (q : ℝ)`. -/
theorem o3_rational_liouvilleWith_dichotomy (q : ℚ) :
    LiouvilleWith 1 (q : ℝ) ∧
    (∀ p : ℝ, 1 < p → ¬ LiouvilleWith p (q : ℝ)) ∧
    ¬ Liouville (q : ℝ) := by
  refine ⟨liouvilleWith_one (q : ℝ), ?_, ?_⟩
  · intro p hp hL
    exact (hL.irrational hp) ⟨q, rfl⟩
  · intro hL
    exact hL.irrational ⟨q, rfl⟩

/-- **O3 Strict-Inequality Necessity Witness for `not_liouvilleWith_of_denom_bound_lt`:**
At `θ = 0` and `p = 1`, NO rational `a / b ≠ 0` (`b > 0`) satisfies `|0 - a / b| < b ^ (-1)`
(so the unit-constant denominator bound holds vacuously with `B = 0`), YET `LiouvilleWith 1 0`
HOLDS (with constant `C = 2`), proving that strict `q < p` in `not_liouvilleWith_of_denom_bound_lt`
cannot be weakened to `q ≤ p`. -/
theorem o3_denom_bound_eq_exponent_does_not_exclude_liouvilleWith :
    (∀ (a : ℤ) (b : ℕ), 0 < b → (0 : ℝ) ≠ (a : ℝ) / (b : ℝ) →
      |(0 : ℝ) - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-(1 : ℝ)) → (b : ℝ) ≤ 0) ∧
    LiouvilleWith 1 (0 : ℝ) := by
  refine ⟨?_, liouvilleWith_one 0⟩
  intro a b hb hne hlt
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have ha : a ≠ 0 := by
    intro ha0
    apply hne
    simp [ha0]
  have ha1 : (1 : ℝ) ≤ |(a : ℝ)| :=
    PiTower.IrrationalityMeasureCertificate.one_le_abs_intCast ha
  rw [zero_sub, abs_neg, abs_div, abs_of_pos hbR, Real.rpow_neg_one, ← one_div] at hlt
  have hge : 1 / (b : ℝ) ≤ |(a : ℝ)| / (b : ℝ) := div_le_div_of_nonneg_right ha1 hbR.le
  linarith

end PiTower.RiemannZetaThreeAndDstepMeasure
