import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import PiTower.Verified.BeukersZetaTwoIrrationality
import PiTower.Verified.BeukersZetaThreeIrrationality

/-!
# Quadratic Irrationality-Measure Transfer (`μ(π) < 43.4 < 44`) & Shifted-Legendre `Irrational (Real.log 2)` (`μ(log 2) < 5.3`)
(`PiTower.Verified.EffectivePiAndLogTwoMeasures`)

Clean-room, 100% unconditional, Prime-Number-Theorem-free, and `irrational_pi`-free Lean 4
formalization of two complementary effective Diophantine approximation results in `PiTower`:

1. **Part 1 — General Linear-Scale & Quadratic-Root Irrationality Measure Transfers & First
   Unconditional PNT-Free / `irrational_pi`-Free Effective Irrationality Measure for `Real.pi`:**
   - `irrationality_measure_of_div_nat`: transfers an effective irrationality measure bound from
     `θ / k` (`k : ℕ`, `0 < k`) to `θ` at the same asymptotic exponent `μ + ε`.
   - `irrationality_measure_of_sq_measure` & `irrationality_measure_of_sq_measure_le`: proves that
     if `0 < θ` and `θ ^ 2` has effective irrationality measure `μ`, then for every `ε > 0`, `θ`
     has effective irrationality measure `2 * μ + ε` (via the identity
     `θ ^ 2 - (a / b) ^ 2 = (θ - a / b) * (θ + a / b)` and `|θ + a / b| < 2 * θ + 1 ≤ b ^ ε`).
   - Combining `BeukersZetaTwoIrrationality.beukers_zeta_two_irrationality_measure_le` with
     `zetaTwo = Real.pi ^ 2 / 6` (`hasSum_zeta_two`) yields:
     * `beukers_zeta_two_exponent_lt_217_div_10` (`1 + beukersSigma / beukersTau < 21.7`),
     * `beukers_pi_sq_irrationality_measure_le` and `beukers_pi_sq_irrationality_measure_lt_217_div_10`,
     * `beukers_pi_irrationality_measure_le` (`μ(π) ≤ 2 * (1 + beukersSigma / beukersTau)`),
     * `beukers_pi_irrationality_measure_lt_434_div_10` (`μ(π) ≤ 43.4`), and
     * `beukers_pi_irrationality_measure_lt_44` (`μ(π) ≤ 44`),
     with **zero** transitive dependency on `irrational_pi`, `transcendental_pi`, or the Prime
     Number Theorem.

2. **Part 2 — Unconditional PNT-Free Irrationality of `Real.log 2` & Effective Measure
   `μ(log 2) < 53 / 10` (`≈ 5.2555`) via Shifted-Legendre 1D Integrals:**
   - `logTwoIntegral n := ∫ x in (0 : ℝ)..1, (x * (1 - x)) ^ n / (1 + x) ^ (n + 1)`.
   - Single-square kernel identity on `[0, 1]`:
     `((√2 - 1) ^ 2) * (1 + x) - x * (1 - x) = (x - (√2 - 1)) ^ 2 ≥ 0`, giving
     `0 < logTwoIntegral n ≤ Real.log 2 * ((√2 - 1) ^ 2) ^ n` and
     `logTwoIntegral (n + 1) ≤ (√2 - 1) ^ 2 * logTwoIntegral n < logTwoIntegral n`.
   - `n`-fold 1D integration by parts (`logTwoIntegral_eq_shiftedLegendre`, specializing
     `BeukersZetaThreeIrrationality.integral_shiftedLegendre_div_affine` at `b = 1, a = 1`):
     `∫ x in (0 : ℝ)..1, P_n(x) / (1 + x) = logTwoIntegral n`.
   - Exact monomial evaluation
     `∫ x in (0 : ℝ)..1, x ^ k / (1 + x) = (-1) ^ k * (Real.log 2 - ∑_{m < k} (-1) ^ m / (m + 1))`
     and `lcmUpto n` denominator clearing (exponent `1`, not `2`!), producing computable integer
     sequences `logTwoDenom n = lcmUpto n * delannoyCentral n` and `logTwoNumer n` satisfying
     `(logTwoDenom n : ℝ) * Real.log 2 - (logTwoNumer n : ℝ) = (lcmUpto n : ℝ) * logTwoIntegral n`.
   - Since `(149 / 50) * (√2 - 1) ^ 2 < 1` (`2.98 * 0.17157 ≈ 0.5113 < 1`), the linear forms
     are strictly positive and decay geometrically to `0`, proving
     `beukers_irrational_log_two : Irrational (Real.log 2)`.
   - Monotonicity Wronskian non-vanishing `(logTwoMatrix n).det ≠ 0` (`D_n < D_{n+1}` and
     `I_{n+1} < I_n`, zero three-term recurrence needed!) discharges
     `IrrationalityMeasureCertificate.cmf_irrationality_measure_le` to prove
     `beukers_log_two_irrationality_measure_lt_53_div_10` (`μ(log 2) < 5.3`).

3. **Part 3 — O3 Concrete Evaluations, Rational Enclosure of `Real.log 2` & Necessity Witnesses:**
   - Exact values at `n = 0, 1, 2` (`logTwoIntegral 1 = 3 * log 2 - 2`,
     `logTwoIntegral 2 = 13 * log 2 - 9`) and the resulting certified rational enclosure
     `9 / 13 < Real.log 2 < 43 / 62` (`0.692307... < log 2 < 0.693548...`).
   - Kernel sharpness at `x = √2 - 1 ∈ (0, 1)` (`O3_log2_kernel_sharp_at_silver`).
   - Rationality of every finite alternating harmonic partial sum
     (`O3_partial_sum_logTwo_not_irrational`).
   - Sign-necessity witness `O3_sq_transfer_sign_necessity` showing why `0 < θ` cannot be
     dropped in `irrationality_measure_of_sq_measure`.
-/

namespace PiTower.EffectivePiAndLogTwoMeasures

open Finset Filter MeasureTheory
open scoped Polynomial
open PiTower.BeukersZetaTwoIrrationality
open PiTower.BeukersZetaThreeIrrationality

/-! ## Section 1: General Linear-Scale & Quadratic-Root Irrationality Measure Transfers -/

/-- **General Positive-Natural Scaling Transfer for Irrationality Measures:**
If `θ / k` (`k : ℕ`, `0 < k`) has irrationality measure bounded by `μ > 0`, then for every
`ε > 0`, `θ` has irrationality measure bounded by `μ + ε`. -/
theorem irrationality_measure_of_div_nat
    (θ μ : ℝ) (k : ℕ) (hk : 0 < k) (_hμ : 0 < μ)
    (hdiv : ∃ B₀ : ℝ, ∀ (A : ℤ) (Q : ℕ), 0 < Q →
      |θ / (k : ℝ) - (A : ℝ) / (Q : ℝ)| < (Q : ℝ) ^ (-μ) → (Q : ℝ) ≤ B₀)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |θ - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-(μ + ε)) → (b : ℝ) ≤ B := by
  obtain ⟨B₀, hB₀⟩ := hdiv
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨max ((k : ℝ) ^ ((μ + 1) / ε)) (B₀ / (k : ℝ)), fun a b hb hlt => ?_⟩
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  by_cases hsmall : (b : ℝ) ≤ (k : ℝ) ^ ((μ + 1) / ε)
  · exact le_max_of_le_left hsmall
  · push Not at hsmall
    have hk_pow_lt : (k : ℝ) ^ (μ + 1) < (b : ℝ) ^ ε := by
      have h1 := Real.rpow_lt_rpow (by positivity) hsmall hε
      rw [← Real.rpow_mul hkR.le, div_mul_cancel₀ _ hε.ne'] at h1
      exact h1
    have hkb_pos : (0 : ℝ) < ((k * b : ℕ) : ℝ) := by positivity
    have hk_mu_le : (k : ℝ) ^ μ ≤ (k : ℝ) ^ (μ + 1) / (k : ℝ) := by
      rw [Real.rpow_add hkR, Real.rpow_one, mul_div_cancel_right₀ _ hkR.ne']
    have hdenom_lt : (k : ℝ) ^ μ * (b : ℝ) ^ μ < (k : ℝ) * (b : ℝ) ^ (μ + ε) := by
      have h1 : (k : ℝ) ^ μ < (b : ℝ) ^ ε / (k : ℝ) :=
        lt_of_le_of_lt hk_mu_le (div_lt_div_of_pos_right hk_pow_lt hkR)
      have h2 : (k : ℝ) ^ μ * (k : ℝ) < (b : ℝ) ^ ε := (lt_div_iff₀ hkR).mp h1
      have h3 : (k : ℝ) ^ μ * (b : ℝ) ^ μ < (b : ℝ) ^ ε * (b : ℝ) ^ μ := by
        have hk_le : (k : ℝ) ^ μ ≤ (k : ℝ) ^ μ * (k : ℝ) :=
          le_mul_of_one_le_right (by positivity) hk1
        exact mul_lt_mul_of_pos_right (lt_of_le_of_lt hk_le h2) (Real.rpow_pos_of_pos hbR μ)
      calc (k : ℝ) ^ μ * (b : ℝ) ^ μ
          < (b : ℝ) ^ ε * (b : ℝ) ^ μ := h3
        _ = (b : ℝ) ^ (μ + ε) := by rw [← Real.rpow_add hbR, add_comm]
        _ ≤ (k : ℝ) * (b : ℝ) ^ (μ + ε) :=
            le_mul_of_one_le_left (by positivity) hk1
    have hinv_lt : (b : ℝ) ^ (-(μ + ε)) / (k : ℝ) < ((k * b : ℕ) : ℝ) ^ (-μ) := by
      rw [Real.rpow_neg hkb_pos.le, Real.rpow_neg hbR.le]
      have hcast : ((k * b : ℕ) : ℝ) ^ μ = (k : ℝ) ^ μ * (b : ℝ) ^ μ := by
        push_cast
        exact Real.mul_rpow hkR.le hbR.le
      rw [hcast, div_eq_mul_inv, ← mul_inv, mul_comm ((b : ℝ) ^ (μ + ε)) (k : ℝ)]
      exact inv_strictAnti₀ (by positivity) hdenom_lt
    have hdiv_approx : |θ / (k : ℝ) - (a : ℝ) / ((k * b : ℕ) : ℝ)| <
        ((k * b : ℕ) : ℝ) ^ (-μ) := by
      have heq : θ / (k : ℝ) - (a : ℝ) / ((k * b : ℕ) : ℝ) =
          (θ - (a : ℝ) / (b : ℝ)) / (k : ℝ) := by
        push_cast
        field_simp [hkR.ne', hbR.ne']
      rw [heq, abs_div, abs_of_pos hkR]
      exact (div_lt_div_of_pos_right hlt hkR).trans hinv_lt
    have hkb_le : ((k * b : ℕ) : ℝ) ≤ B₀ := hB₀ a (k * b) (Nat.mul_pos hk hb) hdiv_approx
    push_cast at hkb_le
    exact le_max_of_le_right ((le_div_iff₀ hkR).mpr (by linarith))

/-- **General Quadratic-Root Irrationality Measure Transfer (`μ(θ) ≤ 2 * μ(θ^2)`):**
If `0 < θ` and `θ ^ 2` has effective irrationality measure `μ > 0`, then for every `ε > 0`,
`θ` has effective irrationality measure bounded by `2 * μ + ε`. -/
theorem irrationality_measure_of_sq_measure
    (θ μ : ℝ) (hθ : 0 < θ) (hμ : 0 < μ)
    (hsq : ∃ B₀ : ℝ, ∀ (A : ℤ) (Q : ℕ), 0 < Q →
      |θ ^ 2 - (A : ℝ) / (Q : ℝ)| < (Q : ℝ) ^ (-μ) → (Q : ℝ) ≤ B₀)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |θ - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-(2 * μ + ε)) → (b : ℝ) ≤ B := by
  obtain ⟨B₀, hB₀⟩ := hsq
  have h2θ1 : 0 < 2 * θ + 1 := by linarith
  refine ⟨max ((2 * θ + 1) ^ (1 / ε)) B₀, fun a b hb hlt => ?_⟩
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  by_cases hsmall : (b : ℝ) ≤ (2 * θ + 1) ^ (1 / ε)
  · exact le_max_of_le_left hsmall
  · push Not at hsmall
    have h2θ1_lt : 2 * θ + 1 < (b : ℝ) ^ ε := by
      have h1 := Real.rpow_lt_rpow (by positivity) hsmall hε
      rw [← Real.rpow_mul h2θ1.le, one_div_mul_cancel hε.ne', Real.rpow_one] at h1
      exact h1
    have hexp_neg : -(2 * μ + ε) ≤ 0 := by linarith
    have hrpow_le_one : (b : ℝ) ^ (-(2 * μ + ε)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hb1 hexp_neg
    have hdiff_lt_one : |θ - (a : ℝ) / (b : ℝ)| < 1 := lt_of_lt_of_le hlt hrpow_le_one
    have hsum_le : |θ + (a : ℝ) / (b : ℝ)| ≤ (b : ℝ) ^ ε := by
      have htri : |θ + (a : ℝ) / (b : ℝ)| ≤ |2 * θ| + |θ - (a : ℝ) / (b : ℝ)| := by
        have heq : θ + (a : ℝ) / (b : ℝ) = 2 * θ - (θ - (a : ℝ) / (b : ℝ)) := by ring
        rw [heq]
        exact abs_sub (2 * θ) (θ - (a : ℝ) / (b : ℝ))
      rw [abs_of_pos (by linarith : 0 < 2 * θ)] at htri
      linarith
    have hb_eps_pos : (0 : ℝ) < (b : ℝ) ^ ε := Real.rpow_pos_of_pos hbR ε
    have hsq_diff : θ ^ 2 - ((a ^ 2 : ℤ) : ℝ) / ((b ^ 2 : ℕ) : ℝ) =
        (θ - (a : ℝ) / (b : ℝ)) * (θ + (a : ℝ) / (b : ℝ)) := by
      push_cast
      rw [ ← div_pow]
      ring
    have hsq_lt : |θ ^ 2 - ((a ^ 2 : ℤ) : ℝ) / ((b ^ 2 : ℕ) : ℝ)| <
        ((b ^ 2 : ℕ) : ℝ) ^ (-μ) := by
      rw [hsq_diff, abs_mul]
      have hmul1 : |θ - (a : ℝ) / (b : ℝ)| * |θ + (a : ℝ) / (b : ℝ)| ≤
          |θ - (a : ℝ) / (b : ℝ)| * (b : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
      have hmul2 : |θ - (a : ℝ) / (b : ℝ)| * (b : ℝ) ^ ε <
          (b : ℝ) ^ (-(2 * μ + ε)) * (b : ℝ) ^ ε :=
        mul_lt_mul_of_pos_right hlt hb_eps_pos
      have hexp_combine : (b : ℝ) ^ (-(2 * μ + ε)) * (b : ℝ) ^ ε =
          ((b ^ 2 : ℕ) : ℝ) ^ (-μ) := by
        rw [← Real.rpow_add hbR]
        have hcast : ((b ^ 2 : ℕ) : ℝ) = (b : ℝ) ^ (2 : ℝ) := by
          push_cast
          exact (Real.rpow_two (b : ℝ)).symm
        rw [hcast, ← Real.rpow_mul hbR.le]
        congr 1
        ring
      rw [← hexp_combine]
      exact lt_of_le_of_lt hmul1 hmul2
    have hb2_le : ((b ^ 2 : ℕ) : ℝ) ≤ B₀ :=
      hB₀ (a ^ 2) (b ^ 2) (pow_pos hb 2) hsq_lt
    push_cast at hb2_le
    have hb_le_b2 : (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
    exact le_max_of_le_right (hb_le_b2.trans hb2_le)

/-- **`ε`-Family Form of Quadratic-Root Irrationality Measure Transfer:**
If `0 < θ`, `0 < μ₀`, and for every `ε > 0`, `θ ^ 2` has irrationality measure bounded by
`μ₀ + ε`, then for every `ε > 0`, `θ` has irrationality measure bounded by `2 * μ₀ + ε`. -/
theorem irrationality_measure_of_sq_measure_le
    (θ μ₀ : ℝ) (hθ : 0 < θ) (hμ₀ : 0 < μ₀)
    (hsq : ∀ ε : ℝ, 0 < ε →
      ∃ B₀ : ℝ, ∀ (A : ℤ) (Q : ℕ), 0 < Q →
        |θ ^ 2 - (A : ℝ) / (Q : ℝ)| < (Q : ℝ) ^ (-(μ₀ + ε)) → (Q : ℝ) ≤ B₀)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |θ - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-(2 * μ₀ + ε)) → (b : ℝ) ≤ B := by
  have hε4 : 0 < ε / 4 := by linarith
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨B, hB⟩ := irrationality_measure_of_sq_measure θ (μ₀ + ε / 4) hθ (by linarith)
    (hsq (ε / 4) hε4) (ε / 2) hε2
  refine ⟨B, fun a b hb hlt => hB a b hb ?_⟩
  have heq : -(2 * (μ₀ + ε / 4) + ε / 2) = -(2 * μ₀ + ε) := by ring
  rwa [heq]

/-! ## Section 2: Unconditional PNT-Free / `irrational_pi`-Free Effective Measure for `Real.pi` -/

/-- Sharpened certified upper bound `1 + beukersSigma / beukersTau < 217 / 10` (`21.6715 < 21.7`)
for the PNT-free Beukers `ζ(2)` irrationality measure exponent. -/
theorem beukers_zeta_two_exponent_lt_217_div_10 :
    1 + beukersSigma / beukersTau < (217 : ℝ) / 10 := by
  obtain ⟨hl1, hl2⟩ := PiTower.IrrationalityMeasureCertificate.log_goldenRatio_mem
  have hφ : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
  rw [hφ] at hl1 hl2
  have hlog := log_149_div_50_lt
  have hσ_le : beukersSigma ≤ 45901 / 10000 := by
    unfold beukersSigma
    linarith
  have hτ_ge : 22205 / 100000 ≤ beukersTau := by
    unfold beukersTau
    linarith
  have hmon := PiTower.IrrationalityMeasureCertificate.exponent_le_of_interval
    beukersSigma beukersTau (45901 / 10000) (22205 / 100000)
    beukersSigma_pos.le hσ_le (by norm_num) hτ_ge
  linarith [show (1 : ℝ) + (45901 / 10000) / (22205 / 100000) < 217 / 10 by norm_num]

/-- **Unconditional PNT-Free Effective Irrationality Measure for `Real.pi ^ 2`:**
For every `ε > 0`, `μ(π²) ≤ 1 + beukersSigma / beukersTau + ε`, proved from
`beukers_zeta_two_irrationality_measure_le` and `zetaTwo = π² / 6` with zero dependency on
`irrational_pi` or `transcendental_pi`. -/
theorem beukers_pi_sq_irrationality_measure_le (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |Real.pi ^ 2 - (a : ℝ) / (b : ℝ)| <
        (b : ℝ) ^ (-(1 + beukersSigma / beukersTau + ε)) →
        (b : ℝ) ≤ B := by
  have hε2 : 0 < ε / 2 := by linarith
  have hμ : 0 < 1 + beukersSigma / beukersTau + ε / 2 := by
    have : 0 < beukersSigma / beukersTau := div_pos beukersSigma_pos beukersTau_pos
    linarith
  have hdiv : ∃ B₀ : ℝ, ∀ (A : ℤ) (Q : ℕ), 0 < Q →
      |Real.pi ^ 2 / (6 : ℝ) - (A : ℝ) / (Q : ℝ)| <
        (Q : ℝ) ^ (-(1 + beukersSigma / beukersTau + ε / 2)) →
        (Q : ℝ) ≤ B₀ := by
    obtain ⟨B₀, hB₀⟩ := beukers_zeta_two_irrationality_measure_le (ε / 2) hε2
    refine ⟨B₀, fun A Q hQ hlt => hB₀ A Q hQ ?_⟩
    rwa [zetaTwo_eq_pi_sq_div_six]
  obtain ⟨B, hB⟩ := irrationality_measure_of_div_nat (Real.pi ^ 2)
    (1 + beukersSigma / beukersTau + ε / 2) 6 (by decide) hμ hdiv (ε / 2) hε2
  refine ⟨B, fun a b hb hlt => hB a b hb ?_⟩
  have heq : -(1 + beukersSigma / beukersTau + ε / 2 + ε / 2) =
      -(1 + beukersSigma / beukersTau + ε) := by ring
  rwa [heq]

/-- Sharpened numerical measure bound `μ(π²) ≤ 217 / 10 = 21.7`. -/
theorem beukers_pi_sq_irrationality_measure_lt_217_div_10 :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |Real.pi ^ 2 - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-((217 : ℝ) / 10)) → (b : ℝ) ≤ B := by
  set ε : ℝ := (217 : ℝ) / 10 - (1 + beukersSigma / beukersTau)
  have hε : 0 < ε := by
    simp only [ε]
    linarith [beukers_zeta_two_exponent_lt_217_div_10]
  obtain ⟨B, hB⟩ := beukers_pi_sq_irrationality_measure_le ε hε
  refine ⟨B, fun a b hb hlt => hB a b hb ?_⟩
  have heq : -(1 + beukersSigma / beukersTau + ε) = -((217 : ℝ) / 10) := by
    simp only [ε]; ring
  rwa [heq]

/-- **Unconditional PNT-Free / `irrational_pi`-Free Effective Irrationality Measure for `Real.pi`:**
For every `ε > 0`, `μ(π) ≤ 2 * (1 + beukersSigma / beukersTau) + ε`, transferred from
`beukers_pi_sq_irrationality_measure_le` via `irrationality_measure_of_sq_measure_le`. -/
theorem beukers_pi_irrationality_measure_le (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |Real.pi - (a : ℝ) / (b : ℝ)| <
        (b : ℝ) ^ (-(2 * (1 + beukersSigma / beukersTau) + ε)) →
        (b : ℝ) ≤ B := by
  have hμ₀ : 0 < 1 + beukersSigma / beukersTau := by
    have : 0 < beukersSigma / beukersTau := div_pos beukersSigma_pos beukersTau_pos
    linarith
  exact irrationality_measure_of_sq_measure_le Real.pi (1 + beukersSigma / beukersTau)
    Real.pi_pos hμ₀ beukers_pi_sq_irrationality_measure_le ε hε

/-- Certified numerical bound `2 * (1 + beukersSigma / beukersTau) < 434 / 10` (`43.343 < 43.4`). -/
theorem beukers_pi_exponent_lt_434_div_10 :
    2 * (1 + beukersSigma / beukersTau) < (434 : ℝ) / 10 := by
  linarith [beukers_zeta_two_exponent_lt_217_div_10]

/-- **Sharpened Unconditional PNT-Free Effective Irrationality Measure for `Real.pi` (`μ(π) ≤ 43.4`):**
Every rational `a / b` (`b > 0`) satisfying `|Real.pi - a / b| < b ^ (-43.4)` has bounded
denominator `b ≤ B`, proved with zero dependency on `irrational_pi` or `transcendental_pi`. -/
theorem beukers_pi_irrationality_measure_lt_434_div_10 :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |Real.pi - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-((434 : ℝ) / 10)) → (b : ℝ) ≤ B := by
  set ε : ℝ := (434 : ℝ) / 10 - 2 * (1 + beukersSigma / beukersTau)
  have hε : 0 < ε := by
    simp only [ε]
    linarith [beukers_pi_exponent_lt_434_div_10]
  obtain ⟨B, hB⟩ := beukers_pi_irrationality_measure_le ε hε
  refine ⟨B, fun a b hb hlt => hB a b hb ?_⟩
  have heq : -(2 * (1 + beukersSigma / beukersTau) + ε) = -((434 : ℝ) / 10) := by
    simp only [ε]; ring
  rwa [heq]

/-- **Concrete Unconditional PNT-Free Effective Irrationality Measure for `Real.pi` (`μ(π) ≤ 44`):**
Every rational `a / b` (`b > 0`) satisfying `|Real.pi - a / b| < b ^ (-44)` has bounded
denominator `b ≤ B`, proved with zero dependency on `irrational_pi` or `transcendental_pi`. -/
theorem beukers_pi_irrationality_measure_lt_44 :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |Real.pi - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-(44 : ℝ)) → (b : ℝ) ≤ B := by
  set ε : ℝ := (44 : ℝ) - 2 * (1 + beukersSigma / beukersTau)
  have hε : 0 < ε := by
    simp only [ε]
    linarith [beukers_pi_exponent_lt_434_div_10]
  obtain ⟨B, hB⟩ := beukers_pi_irrationality_measure_le ε hε
  refine ⟨B, fun a b hb hlt => hB a b hb ?_⟩
  have heq : -(2 * (1 + beukersSigma / beukersTau) + ε) = -(44 : ℝ) := by
    simp only [ε]; ring
  rwa [heq]

/-! ## Section 3: Single-Square Kernel Bound & Shifted-Legendre 1D Integral for `Real.log 2` -/

/-- **Exact Single-Square Kernel Identity for `Real.log 2`:**
For every `x : ℝ`, `((√2 - 1) ^ 2) * (1 + x) - x * (1 - x) = (x - (√2 - 1)) ^ 2`. -/
theorem log2_kernel_sos_identity (x : ℝ) :
    ((Real.sqrt 2 - 1) ^ (2 : ℕ)) * (1 + x) - x * (1 - x) =
      (x - (Real.sqrt 2 - 1)) ^ 2 := by
  rw [silverInv_sq]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [h2]
  ring

/-- **Division-Free Numerator Kernel Bound (`x * (1 - x) ≤ (√2 - 1)^2 * (1 + x)`):**
Holds for every `x : ℝ` with equality at `x = √2 - 1 ∈ (0, 1)`. -/
theorem log2_kernel_numerator_bound (x : ℝ) :
    x * (1 - x) ≤ ((Real.sqrt 2 - 1) ^ (2 : ℕ)) * (1 + x) := by
  have hsos := log2_kernel_sos_identity x
  have hsq : 0 ≤ (x - (Real.sqrt 2 - 1)) ^ 2 := sq_nonneg _
  linarith

/-- **Pointwise 1D Beukers Kernel Bound on `[0, 1]`:**
`(x * (1 - x)) ^ n / (1 + x) ^ (n + 1) ≤ (((√2 - 1) ^ 2) ^ n) * (1 / (1 + x))`. -/
theorem log2_kernel_ratio_bound (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (x * (1 - x)) ^ n / (1 + x) ^ (n + 1) ≤
      (((Real.sqrt 2 - 1) ^ (2 : ℕ)) ^ n) * (1 / (1 + x)) := by
  have hden : 0 < 1 + x := by linarith
  have hnum : 0 ≤ x * (1 - x) := mul_nonneg hx0 (sub_nonneg.mpr hx1)
  have hbase : x * (1 - x) / (1 + x) ≤ (Real.sqrt 2 - 1) ^ (2 : ℕ) :=
    (div_le_iff₀ hden).mpr (log2_kernel_numerator_bound x)
  have hpow : (x * (1 - x) / (1 + x)) ^ n ≤ (((Real.sqrt 2 - 1) ^ (2 : ℕ)) ^ n) :=
    pow_le_pow_left₀ (div_nonneg hnum hden.le) hbase n
  have heq : (x * (1 - x)) ^ n / (1 + x) ^ (n + 1) =
      (x * (1 - x) / (1 + x)) ^ n * (1 / (1 + x)) := by
    rw [div_pow, pow_succ, mul_one_div, div_div]
  rw [heq]
  exact mul_le_mul_of_nonneg_right hpow (by positivity)

/-- The `n`-th 1D Beukers shifted-Legendre integral for `Real.log 2`:
`I_n = ∫ x in 0..1, (x * (1 - x))^n / (1 + x)^(n + 1)`. -/
noncomputable def logTwoIntegral (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (x * (1 - x)) ^ n / (1 + x) ^ (n + 1)

/-- Continuity of `x ↦ x ^ k / (1 + x)` on `[0, 1]`. -/
theorem continuousOn_pow_div_one_add (k : ℕ) :
    ContinuousOn (fun x : ℝ => x ^ k / (1 + x)) (Set.uIcc 0 1) := by
  refine ContinuousOn.div (continuousOn_id.pow k) (continuousOn_const.add continuousOn_id)
    fun x hx => ?_
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  have hden : 0 < 1 + x := by linarith [hx.1]
  exact hden.ne'

/-- Continuity of the `logTwoIntegral` integrand on `[0, 1]` (zero boundary singularity!). -/
theorem continuousOn_logTwoIntegrand (n : ℕ) :
    ContinuousOn (fun x : ℝ => (x * (1 - x)) ^ n / (1 + x) ^ (n + 1)) (Set.uIcc 0 1) := by
  refine ContinuousOn.div
    ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).pow n)
    ((continuousOn_const.add continuousOn_id).pow (n + 1)) fun x hx => ?_
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  have hden : 0 < 1 + x := by linarith [hx.1]
  exact pow_ne_zero (n + 1) hden.ne'

/-- Interval integrability of the `logTwoIntegral` integrand on `0..1`. -/
theorem intervalIntegrable_logTwoIntegrand (n : ℕ) :
    IntervalIntegrable (fun x : ℝ => (x * (1 - x)) ^ n / (1 + x) ^ (n + 1)) volume 0 1 :=
  (continuousOn_logTwoIntegrand n).intervalIntegrable

/-- Elementary FTC evaluation `∫ x in 0..1, 1 / (1 + x) = Real.log 2`. -/
theorem integral_one_div_one_add :
    ∫ x in (0 : ℝ)..1, 1 / (1 + x) = Real.log 2 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hpos : 0 < 1 + x := by linarith [hx.1]
    have hlin : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    convert hlin.log hpos.ne' using 1
  have hint : IntervalIntegrable (fun x : ℝ => 1 / (1 + x)) volume 0 1 := by
    simpa using intervalIntegrable_logTwoIntegrand 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

/-- Base evaluation `logTwoIntegral 0 = Real.log 2`. -/
theorem logTwoIntegral_zero : logTwoIntegral 0 = Real.log 2 := by
  unfold logTwoIntegral
  simpa using integral_one_div_one_add

/-- Explicit positive lower bound `(1 / 4) * (3 / 32)^n ≤ logTwoIntegral n` obtained by
restricting to `[1/4, 3/4] ⊆ [0, 1]`. -/
theorem logTwoIntegral_ge_explicit (n : ℕ) :
    (1 / 4 : ℝ) * (3 / 32 : ℝ) ^ n ≤ logTwoIntegral n := by
  unfold logTwoIntegral
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  let midIoc : Set ℝ := Set.Ioc (1 / 4 : ℝ) (3 / 4)
  have hsub : midIoc ⊆ Set.Ioc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hint_on : IntegrableOn (fun x : ℝ => (x * (1 - x)) ^ n / (1 + x) ^ (n + 1))
      (Set.Ioc (0 : ℝ) 1) :=
    (intervalIntegrable_logTwoIntegrand n).1
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)]
      (fun x : ℝ => (x * (1 - x)) ^ n / (1 + x) ^ (n + 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have h0 : 0 ≤ x := hx.1.le
    have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have h2 : 0 < 1 + x := by linarith [hx.1]
    exact div_nonneg (pow_nonneg (mul_nonneg h0 h1) n) (pow_nonneg h2.le (n + 1))
  have hmono1 : ∫ x in midIoc, (x * (1 - x)) ^ n / (1 + x) ^ (n + 1) ≤
      ∫ x in Set.Ioc (0 : ℝ) 1, (x * (1 - x)) ^ n / (1 + x) ^ (n + 1) :=
    setIntegral_mono_set hint_on hnonneg (Eventually.of_forall hsub)
  have hconst_int : IntegrableOn (fun _ : ℝ => (1 / 2 : ℝ) * (3 / 32 : ℝ) ^ n) midIoc := by
    refine integrableOn_const ?_
    simp only [midIoc, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hmono2 : ∫ _x in midIoc, (1 / 2 : ℝ) * (3 / 32 : ℝ) ^ n ≤
      ∫ x in midIoc, (x * (1 - x)) ^ n / (1 + x) ^ (n + 1) := by
    refine setIntegral_mono_on hconst_int (hint_on.mono_set hsub) measurableSet_Ioc fun x hx => ?_
    rcases hx with ⟨hx0, hx1⟩
    have hnum : (3 / 16 : ℝ) ≤ x * (1 - x) := by nlinarith
    have hden_pos : 0 < 1 + x := by linarith
    have hden_le : 1 + x ≤ 2 := by linarith
    have hpow_num : (3 / 16 : ℝ) ^ n ≤ (x * (1 - x)) ^ n :=
      pow_le_pow_left₀ (by norm_num) hnum n
    have hpow_den : (1 + x) ^ (n + 1) ≤ (2 : ℝ) ^ (n + 1) :=
      pow_le_pow_left₀ hden_pos.le hden_le (n + 1)
    rw [le_div_iff₀ (pow_pos hden_pos (n + 1))]
    calc (1 / 2 : ℝ) * (3 / 32 : ℝ) ^ n * (1 + x) ^ (n + 1)
        ≤ (1 / 2 : ℝ) * (3 / 32 : ℝ) ^ n * (2 : ℝ) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left hpow_den (by positivity)
      _ = (3 / 16 : ℝ) ^ n := by
          rw [pow_succ (2 : ℝ) n]
          have : (1 / 2 : ℝ) * (3 / 32 : ℝ) ^ n * ((2 : ℝ) ^ n * 2) =
              ((3 / 32 : ℝ) * 2) ^ n := by
            rw [mul_pow]
            ring
          rw [this]
          norm_num
      _ ≤ (x * (1 - x)) ^ n := hpow_num
  have hconst_eval : ∫ _x in midIoc, (1 / 2 : ℝ) * (3 / 32 : ℝ) ^ n =
      (1 / 4 : ℝ) * (3 / 32 : ℝ) ^ n := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    simp only [midIoc, Real.volume_Ioc]
    norm_num
    ring
  linarith

/-- **Strict Positivity of `logTwoIntegral n`:** `0 < logTwoIntegral n`. -/
theorem logTwoIntegral_pos (n : ℕ) : 0 < logTwoIntegral n := by
  have h := logTwoIntegral_ge_explicit n
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) * (3 / 32 : ℝ) ^ n := by positivity
  linarith

/-- **Exponential Upper Bound on `logTwoIntegral n`:**
`logTwoIntegral n ≤ Real.log 2 * (((√2 - 1) ^ 2) ^ n)`. -/
theorem logTwoIntegral_le_silverInv_sq_pow (n : ℕ) :
    logTwoIntegral n ≤ Real.log 2 * (((Real.sqrt 2 - 1) ^ (2 : ℕ)) ^ n) := by
  unfold logTwoIntegral
  rw [mul_comm (Real.log 2), ← integral_one_div_one_add, ← intervalIntegral.integral_const_mul]
  have hint0 : IntervalIntegrable
      (fun x : ℝ => (((Real.sqrt 2 - 1) ^ (2 : ℕ)) ^ n) * (1 / (1 + x))) volume 0 1 := by
    have h0 : IntervalIntegrable (fun x : ℝ => 1 / (1 + x)) volume 0 1 := by
      simpa using intervalIntegrable_logTwoIntegrand 0
    exact h0.const_mul _
  refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (intervalIntegrable_logTwoIntegrand n) hint0 fun x hx => ?_
  exact log2_kernel_ratio_bound n hx.1 hx.2

/-- **One-Step Geometric Contraction of `logTwoIntegral`:**
`logTwoIntegral (n + 1) ≤ (√2 - 1)^2 * logTwoIntegral n`. -/
theorem logTwoIntegral_succ_le (n : ℕ) :
    logTwoIntegral (n + 1) ≤ (Real.sqrt 2 - 1) ^ (2 : ℕ) * logTwoIntegral n := by
  unfold logTwoIntegral
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (intervalIntegrable_logTwoIntegrand (n + 1))
    ((intervalIntegrable_logTwoIntegrand n).const_mul _) fun x hx => ?_
  rcases hx with ⟨hx0, hx1⟩
  have hden : 0 < 1 + x := by linarith
  have hbase : x * (1 - x) / (1 + x) ≤ (Real.sqrt 2 - 1) ^ (2 : ℕ) :=
    (div_le_iff₀ hden).mpr (log2_kernel_numerator_bound x)
  have hker_nn : 0 ≤ (x * (1 - x)) ^ n / (1 + x) ^ (n + 1) := by
    have : 0 ≤ 1 - x := by linarith
    positivity
  have hsplit : (x * (1 - x)) ^ (n + 1) / (1 + x) ^ (n + 1 + 1) =
      (x * (1 - x) / (1 + x)) * ((x * (1 - x)) ^ n / (1 + x) ^ (n + 1)) := by
    rw [pow_succ, pow_succ]
    field_simp [hden.ne']
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right hbase hker_nn

/-- Strict decrease `logTwoIntegral (n + 1) < logTwoIntegral n` for every `n : ℕ`. -/
theorem logTwoIntegral_succ_lt (n : ℕ) :
    logTwoIntegral (n + 1) < logTwoIntegral n := by
  have h1 := logTwoIntegral_succ_le n
  have h2 : (Real.sqrt 2 - 1) ^ (2 : ℕ) < 1 :=
    pow_lt_one₀ silverInv_pos.le silverInv_lt_one (by norm_num : 2 ≠ 0)
  have h3 := mul_lt_mul_of_pos_right h2 (logTwoIntegral_pos n)
  rw [one_mul] at h3
  exact lt_of_le_of_lt h1 h3

/-- **`n`-Fold 1D Integration-by-Parts Identity for `Real.log 2`:**
`∫ x in 0..1, P_n(x) / (1 + x) = logTwoIntegral n`
(specializing `BeukersZetaThreeIrrationality.integral_shiftedLegendre_div_affine` at `b = 1, a = 1`,
where the `(-1)^n` from `n`-fold IBP cancels the `(-1)^n` from the `n`-th derivative of `(1 + x)⁻¹`). -/
theorem logTwoIntegral_eq_shiftedLegendre (n : ℕ) :
    ∫ x in (0 : ℝ)..1,
        ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x / (1 + x) =
      logTwoIntegral n := by
  have h := integral_shiftedLegendre_div_affine n (b := 1) (a := 1) zero_lt_one zero_le_one
  unfold logTwoIntegral
  have hlhs : (fun t : ℝ => ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval t / (1 + 1 * t)) =
      (fun t : ℝ => ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval t / (1 + t)) := by
    funext t; ring_nf
  have hrhs : (fun t : ℝ => t ^ n * (1 - t) ^ n * (1 : ℝ) ^ n / (1 + 1 * t) ^ (n + 1)) =
      (fun t : ℝ => (t * (1 - t)) ^ n / (1 + t) ^ (n + 1)) := by
    funext t
    rw [one_pow, mul_one, mul_pow]
    ring_nf
  rwa [hlhs, hrhs] at h

/-! ## Section 4: Monomial Integrals, Central Delannoy Numbers & Exact `lcmUpto n` Linear Forms -/

/-- **Exact Monomial Integral Evaluation (`∫_0^1 x^k / (1 + x) dx`):**
For every `k : ℕ`,
`∫ x in 0..1, x ^ k / (1 + x) = (-1) ^ k * (Real.log 2 - ∑_{m < k} (-1) ^ m / (m + 1))`. -/
theorem integral_pow_div_one_add (k : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ k / (1 + x) =
      (-1 : ℝ) ^ k *
        (Real.log 2 - ∑ m ∈ Finset.range k, (-1 : ℝ) ^ m / ((m : ℝ) + 1)) := by
  induction k with
  | zero =>
    simpa only [pow_zero, Finset.range_zero, Finset.sum_empty, sub_zero, one_mul]
      using integral_one_div_one_add
  | succ k ih =>
    have hcongr : ∫ x in (0 : ℝ)..1, x ^ (k + 1) / (1 + x) =
        ∫ x in (0 : ℝ)..1, (x ^ k - x ^ k / (1 + x)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      have hden : 1 + x ≠ 0 := by linarith [hx.1]
      rw [pow_succ]
      field_simp [hden]
      ring
    have hint1 : IntervalIntegrable (fun x : ℝ => x ^ k) volume 0 1 :=
      (continuous_pow k).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun x : ℝ => x ^ k / (1 + x)) volume 0 1 :=
      (continuousOn_pow_div_one_add k).intervalIntegrable
    rw [hcongr, intervalIntegral.integral_sub hint1 hint2, integral_pow_zero_one k, ih,
      Finset.sum_range_succ, pow_succ]
    have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    calc 1 / ((k : ℝ) + 1) -
          (-1 : ℝ) ^ k * (Real.log 2 - ∑ m ∈ Finset.range k, (-1 : ℝ) ^ m / ((m : ℝ) + 1))
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (1 / ((k : ℝ) + 1)) -
          (-1 : ℝ) ^ k * (Real.log 2 - ∑ m ∈ Finset.range k, (-1 : ℝ) ^ m / ((m : ℝ) + 1)) := by
            rw [hsign, one_mul]
      _ = (-1 : ℝ) ^ k * -1 *
          (Real.log 2 -
            (∑ m ∈ Finset.range k, (-1 : ℝ) ^ m / ((m : ℝ) + 1) +
              (-1 : ℝ) ^ k / ((k : ℝ) + 1))) := by ring

/-- The `n`-th central Delannoy number `D_n = ∑_{k=0}^n C(n, k) * C(n + k, k)`. -/
def delannoyCentral (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), n.choose k * (n + k).choose k

theorem delannoyCentral_pos (n : ℕ) : 0 < delannoyCentral n := by
  unfold delannoyCentral
  have hmem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have hle := Finset.single_le_sum (f := fun k => n.choose k * (n + k).choose k)
    (fun _ _ => Nat.zero_le _) hmem
  simp only [Nat.choose_zero_right, mul_one] at hle
  omega

/-- Strict monotonicity `delannoyCentral n < delannoyCentral (n + 1)` for every `n : ℕ`. -/
theorem delannoyCentral_strictMono (n : ℕ) : delannoyCentral n < delannoyCentral (n + 1) := by
  unfold delannoyCentral
  rw [Finset.sum_range_succ (fun k => (n + 1).choose k * (n + 1 + k).choose k) (n + 1)]
  have hsum_le : ∑ k ∈ Finset.range (n + 1), n.choose k * (n + k).choose k ≤
      ∑ k ∈ Finset.range (n + 1), (n + 1).choose k * (n + 1 + k).choose k := by
    refine Finset.sum_le_sum fun k _ => ?_
    exact Nat.mul_le_mul (Nat.choose_le_choose k (Nat.le_succ n))
      (Nat.choose_le_choose k (by omega))
  have hlast_pos : 0 < (n + 1).choose (n + 1) * (n + 1 + (n + 1)).choose (n + 1) := by
    have h1 : 0 < (n + 1).choose (n + 1) := Nat.choose_pos le_rfl
    have h2 : 0 < (n + 1 + (n + 1)).choose (n + 1) := Nat.choose_pos (by omega)
    positivity
  omega

/-- **Sharp Prefactor-1 Silver-Ratio Upper Bound on Central Delannoy Numbers:**
For every `n : ℕ`, `(delannoyCentral n : ℝ) ≤ ((1 + √2) ^ 2) ^ n`, proved via the AM-GM optimal
binomial weight `u = 1 / √2`. -/
theorem delannoyCentral_cast_le_silver_sq_pow (n : ℕ) :
    (delannoyCentral n : ℝ) ≤ ((1 + Real.sqrt 2) ^ (2 : ℕ)) ^ n := by
  set u : ℝ := (Real.sqrt 2)⁻¹
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hu_pos : 0 < u := inv_pos.mpr hs2_pos
  have hchoose_bound : ∀ k : ℕ,
      ((n + k).choose k : ℝ) ≤ (1 + u) ^ n * ((1 + u) / u) ^ k := by
    intro k
    have hpow := add_pow u (1 : ℝ) (n + k)
    rw [add_comm] at hpow
    have hmem : k ∈ Finset.range (n + k + 1) := Finset.mem_range.mpr (by omega)
    have hsingle : u ^ k * (1 : ℝ) ^ (n + k - k) * ((n + k).choose k : ℝ) ≤
        ∑ m ∈ Finset.range (n + k + 1), u ^ m * (1 : ℝ) ^ (n + k - m) * ((n + k).choose m : ℝ) :=
      Finset.single_le_sum
        (f := fun m => u ^ m * (1 : ℝ) ^ (n + k - m) * ((n + k).choose m : ℝ))
        (fun m _ => by positivity) hmem
    rw [← hpow, one_pow, mul_one] at hsingle
    have hdiv := div_le_div_of_nonneg_right hsingle (pow_nonneg hu_pos.le k)
    have hcancel : u ^ k * ((n + k).choose k : ℝ) / u ^ k = ((n + k).choose k : ℝ) := by
      field_simp [hu_pos.ne']
    rw [hcancel] at hdiv
    calc ((n + k).choose k : ℝ)
        ≤ (1 + u) ^ (n + k) / u ^ k := hdiv
      _ = (1 + u) ^ n * ((1 + u) / u) ^ k := by rw [pow_add, div_pow, mul_div_assoc]
  unfold delannoyCentral
  push_cast
  have hsum1 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ((n + k).choose k : ℝ) ≤
      (1 + u) ^ n * ∑ k ∈ Finset.range (n + 1), ((1 + u) / u) ^ k * (n.choose k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (hchoose_bound k) (Nat.cast_nonneg (n.choose k))
    linarith
  have hbinom : ∑ k ∈ Finset.range (n + 1), ((1 + u) / u) ^ k * (n.choose k : ℝ) =
      ((1 + u) / u + 1) ^ n := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one]
  have hbase : (1 + u) * ((1 + u) / u + 1) = (1 + Real.sqrt 2) ^ (2 : ℕ) := by
    simp only [u]
    field_simp [hs2_pos.ne']
    have h2_3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, h2]
    ring_nf
    rw [h2_3, h2]
    ring
  calc ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ((n + k).choose k : ℝ)
      ≤ (1 + u) ^ n * ∑ k ∈ Finset.range (n + 1), ((1 + u) / u) ^ k * (n.choose k : ℝ) := hsum1
    _ = (1 + u) ^ n * ((1 + u) / u + 1) ^ n := by rw [hbinom]
    _ = ((1 + u) * ((1 + u) / u + 1)) ^ n := (mul_pow _ _ n).symm
    _ = ((1 + Real.sqrt 2) ^ (2 : ℕ)) ^ n := by rw [hbase]

/-- Exact integer rational part `lcmUpto n * ∑_{m < k} (-1)^m / (m + 1)` for `k ≤ n`. -/
def clearedLogTwoMonomialRatPart (n k : ℕ) : ℤ :=
  ∑ m ∈ Finset.range k,
    (-1 : ℤ) ^ m * ((PiTower.ArcsinDenominatorAndS6.lcmUpto n / (m + 1) : ℕ) : ℤ)

/-- Exact `lcmUpto n`-cleared evaluation of `∫_0^1 x^k / (1 + x) dx` for `k ≤ n`. -/
theorem lcmUpto_mul_monomial_log2_integral {n k : ℕ} (hk : k ≤ n) :
    (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) *
        (∫ x in (0 : ℝ)..1, x ^ k / (1 + x)) =
      (-1 : ℝ) ^ k *
        ((PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) * Real.log 2 -
          (clearedLogTwoMonomialRatPart n k : ℝ)) := by
  rw [integral_pow_div_one_add]
  simp only [clearedLogTwoMonomialRatPart, Int.cast_sum, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast]
  have hsum : (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) *
        (∑ m ∈ Finset.range k, (-1 : ℝ) ^ m / ((m : ℝ) + 1)) =
      ∑ m ∈ Finset.range k,
        (-1 : ℝ) ^ m * ((PiTower.ArcsinDenominatorAndS6.lcmUpto n / (m + 1) : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmk : m < k := Finset.mem_range.mp hm
    have hdiv := lcmUpto_mul_one_div_eq_natDiv (n := n) (d := m + 1) (by omega) (by omega)
    push_cast at hdiv
    calc (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) * ((-1 : ℝ) ^ m / ((m : ℝ) + 1))
        = (-1 : ℝ) ^ m * ((PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) * (1 / ((m : ℝ) + 1))) := by
            ring
      _ = (-1 : ℝ) ^ m * ((PiTower.ArcsinDenominatorAndS6.lcmUpto n / (m + 1) : ℕ) : ℝ) := by
            rw [hdiv]
  rw [← hsum]
  ring

/-- Computable positive integer denominator `Q_n = lcmUpto n * delannoyCentral n` in the `n`-th
shifted-Legendre linear form for `Real.log 2` (note `lcmUpto n` enters to power `1`, not `2`!). -/
def logTwoDenom (n : ℕ) : ℤ :=
  (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℤ) * (delannoyCentral n : ℤ)

/-- Computable integer numerator `A_n` in the `n`-th shifted-Legendre linear form for `Real.log 2`. -/
def logTwoNumer (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (n.choose k : ℤ) * ((n + k).choose k : ℤ) * clearedLogTwoMonomialRatPart n k

theorem logTwoDenom_pos (n : ℕ) : 0 < logTwoDenom n := by
  unfold logTwoDenom
  have h1 : 0 < PiTower.ArcsinDenominatorAndS6.lcmUpto n :=
    PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos n
  have h2 : 0 < delannoyCentral n := delannoyCentral_pos n
  positivity

/-- Finite sum of `IntervalIntegrable` functions is `IntervalIntegrable`. -/
theorem intervalIntegrable_finset_sum {ι : Type*} [DecidableEq ι] (I : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ I, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun x : ℝ => ∑ i ∈ I, f i x) volume 0 1 := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have hfun : (fun x : ℝ => ∑ i ∈ insert a I, f i x) =
        (fun x : ℝ => f a x + ∑ i ∈ I, f i x) := by
      funext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a I)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Finite sum linearity of `intervalIntegral` on `0..1`. -/
theorem intervalIntegral_finset_sum {ι : Type*} [DecidableEq ι] (I : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ I, IntervalIntegrable (f i) volume 0 1) :
    ∫ x in (0 : ℝ)..1, ∑ i ∈ I, f i x = ∑ i ∈ I, ∫ x in (0 : ℝ)..1, f i x := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have hfun : (fun x : ℝ => ∑ i ∈ insert a I, f i x) =
        (fun x : ℝ => f a x + ∑ i ∈ I, f i x) := by
      funext x
      exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha,
      intervalIntegral.integral_add (hf a (Finset.mem_insert_self a I))
        (intervalIntegrable_finset_sum I fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Expansion of `∫_0^1 P_n(x) / (1 + x) dx` into a finite sum of monomial integrals. -/
theorem integral_shiftedLegendre_div_one_add_eq_sum (n : ℕ) :
    ∫ x in (0 : ℝ)..1,
        ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x / (1 + x) =
      ∑ k ∈ Finset.range (n + 1),
        (shiftedLegendreCoeff n k : ℝ) * (∫ x in (0 : ℝ)..1, x ^ k / (1 + x)) := by
  have hexpand : (fun x : ℝ =>
      ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval x / (1 + x)) =
      (fun x : ℝ =>
        ∑ k ∈ Finset.range (n + 1), (shiftedLegendreCoeff n k : ℝ) * (x ^ k / (1 + x))) := by
    funext x
    rw [shiftedLegendre_eval_real, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold shiftedLegendreCoeff
    push_cast
    ring
  rw [hexpand]
  rw [intervalIntegral_finset_sum _ fun k _ =>
    ((continuousOn_pow_div_one_add k).const_mul _).intervalIntegrable]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact intervalIntegral.integral_const_mul _ _

/-- **Exact `lcmUpto n` Linear Form in `Real.log 2`:**
For every `n : ℕ`,
`(logTwoDenom n : ℝ) * Real.log 2 - (logTwoNumer n : ℝ) = (lcmUpto n : ℝ) * logTwoIntegral n`. -/
theorem logTwo_linear_form_eq (n : ℕ) :
    (logTwoDenom n : ℝ) * Real.log 2 - (logTwoNumer n : ℝ) =
      (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) * logTwoIntegral n := by
  rw [← logTwoIntegral_eq_shiftedLegendre, integral_shiftedLegendre_div_one_add_eq_sum,
    Finset.mul_sum]
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
        (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) *
          ((shiftedLegendreCoeff n k : ℝ) * (∫ x in (0 : ℝ)..1, x ^ k / (1 + x))) =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * ((n + k).choose k : ℝ) *
          ((PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) * Real.log 2) -
        (n.choose k : ℝ) * ((n + k).choose k : ℝ) *
          (clearedLogTwoMonomialRatPart n k : ℝ)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hclear := lcmUpto_mul_monomial_log2_integral hkn
    have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    calc (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) *
          ((shiftedLegendreCoeff n k : ℝ) * (∫ x in (0 : ℝ)..1, x ^ k / (1 + x)))
        = (shiftedLegendreCoeff n k : ℝ) *
          ((PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) *
            (∫ x in (0 : ℝ)..1, x ^ k / (1 + x))) := by ring
      _ = (shiftedLegendreCoeff n k : ℝ) *
          ((-1 : ℝ) ^ k *
            ((PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) * Real.log 2 -
              (clearedLogTwoMonomialRatPart n k : ℝ))) := by rw [hclear]
      _ = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
          ((n.choose k : ℝ) * ((n + k).choose k : ℝ) *
            ((PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) * Real.log 2 -
              (clearedLogTwoMonomialRatPart n k : ℝ))) := by
            unfold shiftedLegendreCoeff
            push_cast
            ring
      _ = _ := by rw [hsign, one_mul]; ring
  rw [hsum, Finset.sum_sub_distrib, ← Finset.sum_mul]
  unfold logTwoDenom logTwoNumer delannoyCentral
  push_cast
  ring

/-! ## Section 5: Unconditional PNT-Free `Irrational (Real.log 2)` & `μ(log 2) < 53 / 10` -/

theorem logTwo_linear_form_pos (n : ℕ) :
    0 < (logTwoDenom n : ℝ) * Real.log 2 - (logTwoNumer n : ℝ) := by
  rw [logTwo_linear_form_eq]
  have hlcm : 0 < PiTower.ArcsinDenominatorAndS6.lcmUpto n :=
    PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos n
  have hint := logTwoIntegral_pos n
  positivity

theorem logTwo_linear_form_ne_zero (n : ℕ) :
    (logTwoDenom n : ℝ) * Real.log 2 - (logTwoNumer n : ℝ) ≠ 0 :=
  (logTwo_linear_form_pos n).ne'

theorem logTwo_linear_form_abs_eq (n : ℕ) :
    |(logTwoDenom n : ℝ) * Real.log 2 - (logTwoNumer n : ℝ)| =
      (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) * logTwoIntegral n := by
  rw [abs_of_pos (logTwo_linear_form_pos n), logTwo_linear_form_eq]

/-- **Positive Denominator Margin for `Real.log 2` (`149 / 50 < (1 + √2)^2`):**
Even at the unrefined base `4` (`4 < 5.8284`), and with wide margin at `149 / 50 = 2.98`,
`149 / 50 < (1 + √2) ^ 2`. -/
theorem log2_beukers_margin_pos_149_div_50 :
    (149 : ℝ) / 50 < (1 + Real.sqrt 2) ^ (2 : ℕ) := by
  have hsqrt := PiTower.ChebyshevSubThreeLcm.seven_div_five_lt_sqrt_two
  have h1 : (149 : ℝ) / 50 < (1 + (7 : ℝ) / 5) ^ (2 : ℕ) := by norm_num
  have h2 : (1 + (7 : ℝ) / 5) ^ (2 : ℕ) < (1 + Real.sqrt 2) ^ (2 : ℕ) := by gcongr
  exact h1.trans h2

/-- Geometric decay ratio `(149 / 50) * (√2 - 1)^2 < 1` (`≈ 0.51128 < 1`). -/
theorem logTwo_decay_ratio_lt_one :
    ((149 : ℝ) / 50) * (Real.sqrt 2 - 1) ^ (2 : ℕ) < 1 := by
  have hmargin := log2_beukers_margin_pos_149_div_50
  have hpos : 0 < (Real.sqrt 2 - 1) ^ (2 : ℕ) := pow_pos silverInv_pos 2
  have hmul := mul_lt_mul_of_pos_right hmargin hpos
  have hprod : (1 + Real.sqrt 2) ^ (2 : ℕ) * (Real.sqrt 2 - 1) ^ (2 : ℕ) = 1 := by
    rw [← mul_pow, mul_comm, silverInv_mul_silver, one_pow]
  rwa [hprod] at hmul

/-- Explicit geometric upper bound on the `n`-th `Real.log 2` linear form using
`ChebyshevSubThreeLcm.lcmUpto_cast_le_149_div_50_pow`. -/
theorem logTwo_linear_form_le_geom (n : ℕ) :
    |(logTwoDenom n : ℝ) * Real.log 2 - (logTwoNumer n : ℝ)| ≤
      (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) * Real.log 2 *
        (((149 : ℝ) / 50) * (Real.sqrt 2 - 1) ^ (2 : ℕ)) ^ n := by
  rw [logTwo_linear_form_abs_eq]
  have hlcm := PiTower.ChebyshevSubThreeLcm.lcmUpto_cast_le_149_div_50_pow n
  have hint := logTwoIntegral_le_silverInv_sq_pow n
  have hmul := mul_le_mul hlcm hint (logTwoIntegral_pos n).le (by positivity)
  calc (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) * logTwoIntegral n
      ≤ ((PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) * ((149 : ℝ) / 50) ^ n) *
          (Real.log 2 * (((Real.sqrt 2 - 1) ^ (2 : ℕ)) ^ n)) := hmul
    _ = (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) * Real.log 2 *
          (((149 : ℝ) / 50) ^ n * (((Real.sqrt 2 - 1) ^ (2 : ℕ)) ^ n)) := by ring
    _ = (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) * Real.log 2 *
          (((149 : ℝ) / 50) * (Real.sqrt 2 - 1) ^ (2 : ℕ)) ^ n := by rw [← mul_pow]

/-- The `Real.log 2` linear forms tend to `0` as `n → ∞`. -/
theorem logTwo_linear_form_tendsto_zero :
    Tendsto (fun n : ℕ => |(logTwoDenom n : ℝ) * Real.log 2 - (logTwoNumer n : ℝ)|)
      atTop (nhds 0) := by
  set r : ℝ := ((149 : ℝ) / 50) * (Real.sqrt 2 - 1) ^ (2 : ℕ)
  have hr0 : 0 ≤ r := by
    have := silverInv_pos.le
    positivity
  have hr1 : r < 1 := logTwo_decay_ratio_lt_one
  have hpow : Tendsto (fun n : ℕ => r ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hupper : Tendsto (fun n : ℕ =>
      (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) * Real.log 2 * r ^ n)
      atTop (nhds 0) := by
    simpa using hpow.const_mul
      ((PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) * Real.log 2)
  exact squeeze_zero (fun n => abs_nonneg _) logTwo_linear_form_le_geom hupper

/-- **Main Theorem (Unconditional, PNT-Free Irrationality of `Real.log 2`):**
`Real.log 2` is irrational, proved purely from the 1D shifted-Legendre integral
`∫_0^1 (x(1-x))^n / (1+x)^(n+1) dx` and `ChebyshevSubThreeLcm`. -/
theorem beukers_irrational_log_two : Irrational (Real.log 2) :=
  PiTower.IrrationalityMeasureCertificate.irrational_of_linear_forms
    (Real.log 2) logTwoNumer logTwoDenom
    (fun N => ⟨N, le_rfl, logTwo_linear_form_ne_zero N⟩)
    logTwo_linear_form_tendsto_zero

/-- Consecutive `2 × 2` integer approximant matrix `[[A_n, Q_n], [A_{n+1}, Q_{n+1}]]` for `Real.log 2`. -/
def logTwoMatrix (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![logTwoNumer n, logTwoDenom n;
     logTwoNumer (n + 1), logTwoDenom (n + 1)]

/-- **Monotonicity Wronskian Non-Vanishing (`(logTwoMatrix n).det ≠ 0`):**
Proved directly without any three-term recurrence! Since
`A_n * Q_{n+1} - Q_n * A_{n+1} = d_n * d_{n+1} * (D_n * I_{n+1} - D_{n+1} * I_n)`,
the LCM factors `d_n * d_{n+1}` factor out cleanly, and `0 < D_n < D_{n+1}` together with
`0 < I_{n+1} < I_n` forces `(logTwoMatrix n).det < 0` for every `n : ℕ`. -/
theorem logTwoMatrix_det_ne_zero (n : ℕ) : (logTwoMatrix n).det ≠ 0 := by
  intro hdet
  rw [logTwoMatrix, Matrix.det_fin_two] at hdet
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  have hdetR : (logTwoNumer n : ℝ) * (logTwoDenom (n + 1) : ℝ) -
      (logTwoDenom n : ℝ) * (logTwoNumer (n + 1) : ℝ) = 0 := by
    exact_mod_cast hdet
  have hrel : (logTwoDenom n : ℝ) *
        ((logTwoDenom (n + 1) : ℝ) * Real.log 2 - (logTwoNumer (n + 1) : ℝ)) =
      (logTwoDenom (n + 1) : ℝ) *
        ((logTwoDenom n : ℝ) * Real.log 2 - (logTwoNumer n : ℝ)) := by
    linarith
  rw [logTwo_linear_form_eq n, logTwo_linear_form_eq (n + 1)] at hrel
  unfold logTwoDenom at hrel
  push_cast at hrel
  have hd0 : (0 : ℝ) < (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) := by
    have := PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos n; positivity
  have hd1 : (0 : ℝ) < (PiTower.ArcsinDenominatorAndS6.lcmUpto (n + 1) : ℝ) := by
    have := PiTower.HolonomyCauchyAndVandermonde.lcmUpto_pos (n + 1); positivity
  have hfactor : ((PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) *
        (PiTower.ArcsinDenominatorAndS6.lcmUpto (n + 1) : ℝ)) *
      ((delannoyCentral n : ℝ) * logTwoIntegral (n + 1) -
        (delannoyCentral (n + 1) : ℝ) * logTwoIntegral n) = 0 := by
    linarith
  have hfac_pos : (0 : ℝ) < (PiTower.ArcsinDenominatorAndS6.lcmUpto n : ℝ) *
      (PiTower.ArcsinDenominatorAndS6.lcmUpto (n + 1) : ℝ) := mul_pos hd0 hd1
  have hdiff0 := (mul_eq_zero.mp hfactor).resolve_left hfac_pos.ne'
  have hD_lt : (delannoyCentral n : ℝ) < (delannoyCentral (n + 1) : ℝ) := by
    exact_mod_cast delannoyCentral_strictMono n
  have hD_pos : (0 : ℝ) < (delannoyCentral n : ℝ) := by exact_mod_cast delannoyCentral_pos n
  have hI_lt : logTwoIntegral (n + 1) < logTwoIntegral n := logTwoIntegral_succ_lt n
  have hI_pos : 0 < logTwoIntegral (n + 1) := logTwoIntegral_pos (n + 1)
  have hprod_lt : (delannoyCentral n : ℝ) * logTwoIntegral (n + 1) <
      (delannoyCentral (n + 1) : ℝ) * logTwoIntegral n :=
    mul_lt_mul'' hD_lt hI_lt hD_pos.le hI_pos.le
  linarith

/-- PNT-free `Real.log 2` growth exponent `σ = 2 log(1 + √2) + log(149 / 50)`. -/
noncomputable def logTwoSigma : ℝ :=
  2 * Real.log (1 + Real.sqrt 2) + Real.log ((149 : ℝ) / 50)

/-- PNT-free `Real.log 2` decay exponent `τ = 2 log(1 + √2) - log(149 / 50) > 0`. -/
noncomputable def logTwoTau : ℝ :=
  2 * Real.log (1 + Real.sqrt 2) - Real.log ((149 : ℝ) / 50)

theorem logTwoTau_pos : 0 < logTwoTau := by
  unfold logTwoTau
  have hlt := Real.log_lt_log (by norm_num) log2_beukers_margin_pos_149_div_50
  rw [Real.log_pow] at hlt
  norm_num at hlt
  linarith

theorem logTwoSigma_pos : 0 < logTwoSigma := by
  unfold logTwoSigma
  have hs : (1 : ℝ) < 1 + Real.sqrt 2 := by linarith [one_lt_sqrt_two]
  have h1 : 0 < Real.log (1 + Real.sqrt 2) := Real.log_pos hs
  have h2 : 0 < Real.log ((149 : ℝ) / 50) := Real.log_pos (by norm_num)
  linarith

theorem logTwoDenom_exp_bound (n : ℕ) :
    |(logTwoDenom n : ℝ)| ≤
      (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) * Real.exp (logTwoSigma * n) := by
  have hpos : (0 : ℝ) < (logTwoDenom n : ℝ) := by exact_mod_cast logTwoDenom_pos n
  rw [abs_of_pos hpos]
  have hlcm := PiTower.ChebyshevSubThreeLcm.lcmUpto_cast_le_149_div_50_pow n
  have hD := delannoyCentral_cast_le_silver_sq_pow n
  have hexp : Real.exp (logTwoSigma * n) =
      ((1 + Real.sqrt 2) ^ (2 : ℕ)) ^ n * ((149 : ℝ) / 50) ^ n := by
    unfold logTwoSigma
    have hs_pos : (0 : ℝ) < 1 + Real.sqrt 2 := by linarith [one_lt_sqrt_two]
    rw [add_mul, Real.exp_add]
    have h1 : Real.exp (2 * Real.log (1 + Real.sqrt 2) * n) =
        ((1 + Real.sqrt 2) ^ (2 : ℕ)) ^ n := by
      rw [show 2 * Real.log (1 + Real.sqrt 2) * n =
          (n : ℝ) * ((2 : ℕ) * Real.log (1 + Real.sqrt 2)) by push_cast; ring,
        ← Real.log_pow, Real.exp_nat_mul, Real.exp_log (pow_pos hs_pos 2)]
    have h2 : Real.exp (Real.log ((149 : ℝ) / 50) * n) = ((149 : ℝ) / 50) ^ n := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h1, h2]
  rw [hexp]
  unfold logTwoDenom
  push_cast
  have hmul := mul_le_mul hlcm hD (Nat.cast_nonneg _) (by positivity)
  linarith

theorem logTwo_rem_exp_bound (n : ℕ) :
    |(logTwoDenom n : ℝ) * Real.log 2 - (logTwoNumer n : ℝ)| ≤
      (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) * Real.log 2 *
        Real.exp (-logTwoTau * n) := by
  have hexp : Real.exp (-logTwoTau * n) =
      (((149 : ℝ) / 50) * (Real.sqrt 2 - 1) ^ (2 : ℕ)) ^ n := by
    unfold logTwoTau
    have hs_pos : (0 : ℝ) < 1 + Real.sqrt 2 := by linarith [one_lt_sqrt_two]
    have hinv_eq : Real.sqrt 2 - 1 = (1 + Real.sqrt 2)⁻¹ :=
      eq_inv_of_mul_eq_one_left silverInv_mul_silver
    have hbase : ((149 : ℝ) / 50) * (Real.sqrt 2 - 1) ^ (2 : ℕ) =
        Real.exp (- (2 * Real.log (1 + Real.sqrt 2) - Real.log ((149 : ℝ) / 50))) := by
      rw [neg_sub, Real.exp_sub,
        show 2 * Real.log (1 + Real.sqrt 2) =
          ((2 : ℕ) : ℝ) * Real.log (1 + Real.sqrt 2) by norm_num,
        ← Real.log_pow, Real.exp_log (by norm_num),
        Real.exp_log (pow_pos hs_pos 2), hinv_eq, inv_pow, div_eq_mul_inv]
      ring
    rw [hbase, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp]
  exact logTwo_linear_form_le_geom n

/-- **Full Bridge Discharge for `IrrationalityMeasureCertificate` on `Real.log 2`:**
Every hypothesis of `cmf_irrationality_measure_bound` and `cmf_irrationality_measure_le` holds
unconditionally for `θ = Real.log 2`, `P = logTwoMatrix`, `σ = logTwoSigma`, `τ = logTwoTau`. -/
theorem beukers_log_two_satisfies_measure_bridge :
    0 < logTwoSigma ∧ 0 < logTwoTau ∧
    (1 : ℝ) ≤ (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) * Real.exp logTwoSigma ∧
    0 < (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) * Real.log 2 ∧
    (∀ n, (logTwoMatrix n).det ≠ 0) ∧
    (∀ n (i : Fin 2), |(logTwoMatrix n i 1 : ℝ)| ≤
      ((PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) * Real.exp logTwoSigma) *
        Real.exp (logTwoSigma * n)) ∧
    (∀ n (i : Fin 2), |(logTwoMatrix n i 1 : ℝ) * Real.log 2 - (logTwoMatrix n i 0 : ℝ)| ≤
      ((PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) * Real.log 2) *
        Real.exp (-logTwoTau * n)) := by
  have hC1 : (1 : ℝ) ≤ (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) := by
    exact_mod_cast PiTower.ChebyshevSubThreeLcm.chebSubThreeConst_pos
  have hexp1 : (1 : ℝ) ≤ Real.exp logTwoSigma := Real.one_le_exp logTwoSigma_pos.le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨logTwoSigma_pos, logTwoTau_pos, by nlinarith,
    mul_pos (by linarith) hlog2_pos, logTwoMatrix_det_ne_zero, ?_, ?_⟩
  · intro n i
    fin_cases i
    · simp only [Fin.zero_eta, logTwoMatrix, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 := logTwoDenom_exp_bound n
      have hle : Real.exp (logTwoSigma * n) ≤
          Real.exp logTwoSigma * Real.exp (logTwoSigma * n) :=
        le_mul_of_one_le_left (Real.exp_pos _).le hexp1
      calc |(logTwoDenom n : ℝ)|
          ≤ (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) *
              Real.exp (logTwoSigma * n) := h0
        _ ≤ (PiTower.ChebyshevSubThreeLcm.chebSubThreeConst : ℝ) *
              (Real.exp logTwoSigma * Real.exp (logTwoSigma * n)) :=
              mul_le_mul_of_nonneg_left hle (by positivity)
        _ = _ := by ring
    · simp only [Fin.mk_one, logTwoMatrix, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 := logTwoDenom_exp_bound (n + 1)
      have heq : Real.exp (logTwoSigma * ((n + 1 : ℕ) : ℝ)) =
          Real.exp logTwoSigma * Real.exp (logTwoSigma * n) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [heq] at h1
      linarith
  · intro n i
    fin_cases i
    · simp only [Fin.zero_eta, logTwoMatrix, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact logTwo_rem_exp_bound n
    · simp only [Fin.mk_one, logTwoMatrix, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 := logTwo_rem_exp_bound (n + 1)
      have hle : Real.exp (-logTwoTau * ((n + 1 : ℕ) : ℝ)) ≤ Real.exp (-logTwoTau * n) := by
        apply Real.exp_le_exp.mpr
        push_cast
        linarith [logTwoTau_pos]
      exact h1.trans (mul_le_mul_of_nonneg_left hle (mul_pos (by linarith) hlog2_pos).le)

/-- **Unconditional PNT-Free Effective Irrationality Measure of `Real.log 2`:**
`μ(log 2) ≤ 1 + logTwoSigma / logTwoTau`. -/
theorem beukers_log_two_irrationality_measure_le (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |Real.log 2 - (a : ℝ) / (b : ℝ)| <
        (b : ℝ) ^ (-(1 + logTwoSigma / logTwoTau + ε)) →
        (b : ℝ) ≤ B := by
  obtain ⟨hσ, hτ, hCq, hCr, hdet, hden, hrem⟩ := beukers_log_two_satisfies_measure_bridge
  exact PiTower.IrrationalityMeasureCertificate.cmf_irrationality_measure_le
    (Real.log 2) logTwoMatrix logTwoSigma logTwoTau _ _ hσ hτ hCq hCr hdet hden hrem ε hε

/-- Explicit numerical upper bound `1 + logTwoSigma / logTwoTau < 53 / 10` (`≈ 5.2555 < 5.3`). -/
theorem beukers_log_two_exponent_lt_53_div_10 :
    1 + logTwoSigma / logTwoTau < (53 : ℝ) / 10 := by
  obtain ⟨hl1, hl2⟩ := PiTower.IrrationalityMeasureCertificate.log_one_add_sqrt_two_mem
  have hlog := log_149_div_50_lt
  have hσ_le : logTwoSigma ≤ 28548 / 10000 := by
    unfold logTwoSigma
    linarith
  have hτ_ge : 6706 / 10000 ≤ logTwoTau := by
    unfold logTwoTau
    linarith
  have hmon := PiTower.IrrationalityMeasureCertificate.exponent_le_of_interval
    logTwoSigma logTwoTau (28548 / 10000) (6706 / 10000)
    logTwoSigma_pos.le hσ_le (by norm_num) hτ_ge
  linarith [show (1 : ℝ) + (28548 / 10000) / (6706 / 10000) < 53 / 10 by norm_num]

/-- **Sharpened Unconditional PNT-Free Effective Irrationality Measure for `Real.log 2`
(`μ(log 2) < 53 / 10 = 5.3`):**
Every rational `a / b` (`b > 0`) satisfying `|Real.log 2 - a / b| < b ^ (-53 / 10)` has bounded
denominator `b ≤ B`. -/
theorem beukers_log_two_irrationality_measure_lt_53_div_10 :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |Real.log 2 - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-((53 : ℝ) / 10)) → (b : ℝ) ≤ B := by
  set ε : ℝ := (53 : ℝ) / 10 - (1 + logTwoSigma / logTwoTau)
  have hε : 0 < ε := by
    simp only [ε]
    linarith [beukers_log_two_exponent_lt_53_div_10]
  obtain ⟨B, hB⟩ := beukers_log_two_irrationality_measure_le ε hε
  refine ⟨B, fun a b hb hlt => hB a b hb ?_⟩
  have heq : -(1 + logTwoSigma / logTwoTau + ε) = -((53 : ℝ) / 10) := by
    simp only [ε]; ring
  rwa [heq]

/-- Integer-exponent corollary `μ(log 2) ≤ 6`. -/
theorem beukers_log_two_irrationality_measure_lt_6 :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |Real.log 2 - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-(6 : ℝ)) → (b : ℝ) ≤ B := by
  set ε : ℝ := (6 : ℝ) - (1 + logTwoSigma / logTwoTau)
  have hε : 0 < ε := by
    simp only [ε]
    linarith [beukers_log_two_exponent_lt_53_div_10]
  obtain ⟨B, hB⟩ := beukers_log_two_irrationality_measure_le ε hε
  refine ⟨B, fun a b hb hlt => hB a b hb ?_⟩
  have heq : -(1 + logTwoSigma / logTwoTau + ε) = -(6 : ℝ) := by
    simp only [ε]; ring
  rwa [heq]

/-! ## Section 6: O3 Concrete Identities, Rational Enclosure of `Real.log 2`, Kernel Sharpness & Necessity Witnesses -/

/-- Exact integer evaluations of `(logTwoDenom n, logTwoNumer n)` at `n = 0, 1, 2`. -/
theorem logTwo_small_coeffs :
    logTwoDenom 0 = 1 ∧ logTwoNumer 0 = 0 ∧
    logTwoDenom 1 = 3 ∧ logTwoNumer 1 = 2 ∧
    logTwoDenom 2 = 26 ∧ logTwoNumer 2 = 18 := by
  decide

/-- Exact `Real.log 2` Beukers integral evaluation at `n = 1`:
`logTwoIntegral 1 = 3 * Real.log 2 - 2`. -/
theorem logTwoIntegral_one : logTwoIntegral 1 = 3 * Real.log 2 - 2 := by
  have h := logTwo_linear_form_eq 1
  obtain ⟨_, _, hd1, hn1, _, _⟩ := logTwo_small_coeffs
  have hlcm1 : PiTower.ArcsinDenominatorAndS6.lcmUpto 1 = 1 :=
    PiTower.ChebyshevLcmBound.lcmUpto_one
  rw [hd1, hn1, hlcm1] at h
  norm_num at h
  linarith

/-- Exact `Real.log 2` Beukers integral evaluation at `n = 2`:
`logTwoIntegral 2 = 13 * Real.log 2 - 9`. -/
theorem logTwoIntegral_two : logTwoIntegral 2 = 13 * Real.log 2 - 9 := by
  have h := logTwo_linear_form_eq 2
  obtain ⟨_, _, _, _, hd2, hn2⟩ := logTwo_small_coeffs
  have hlcm2 : PiTower.ArcsinDenominatorAndS6.lcmUpto 2 = 2 :=
    PiTower.ChebyshevLcmBound.lcmUpto_two
  rw [hd2, hn2, hlcm2] at h
  norm_num at h
  linarith

/-- Concrete rational enclosure `9 / 13 < Real.log 2 < 43 / 62` (`0.692307... < log 2 < 0.693548...`)
proved directly from `0 < logTwoIntegral 2` and `logTwoIntegral 2 ≤ (√2 - 1)^2 * logTwoIntegral 1`
with `(√2 - 1)^2 = 3 - 2√2 < 1 / 5`. -/
theorem log_two_bounds_from_beukers :
    (9 : ℝ) / 13 < Real.log 2 ∧ Real.log 2 < 43 / 62 := by
  have h1 := logTwoIntegral_pos 1
  have h2 := logTwoIntegral_pos 2
  have hstep := logTwoIntegral_succ_le 1
  have hsq_lt : (Real.sqrt 2 - 1) ^ (2 : ℕ) < (1 : ℝ) / 5 := by
    rw [silverInv_sq]
    linarith [PiTower.ChebyshevSubThreeLcm.seven_div_five_lt_sqrt_two]
  have hmul : (Real.sqrt 2 - 1) ^ (2 : ℕ) * logTwoIntegral 1 < (1 / 5 : ℝ) * logTwoIntegral 1 :=
    mul_lt_mul_of_pos_right hsq_lt h1
  rw [logTwoIntegral_one] at h1 hstep hmul
  rw [logTwoIntegral_two] at h2 hstep
  constructor <;> linarith

/-- **O3 Kernel Sharpness Witness for `Real.log 2`:**
At the silver-ratio conjugate `t = √2 - 1 ∈ (0, 1)`, the 1D kernel inequality attains exact
equality `t * (1 - t) = (√2 - 1)^2 * (1 + t)`, so no constant `c < (√2 - 1)^2` satisfies
`∀ x ∈ [0, 1], x * (1 - x) ≤ c * (1 + x)`. -/
theorem O3_log2_kernel_sharp_at_silver :
    let t : ℝ := Real.sqrt 2 - 1
    0 < t ∧ t < 1 ∧
      t * (1 - t) = ((Real.sqrt 2 - 1) ^ (2 : ℕ)) * (1 + t) ∧
      ∀ c : ℝ, c < (Real.sqrt 2 - 1) ^ (2 : ℕ) →
        ¬ (∀ x : ℝ, 0 ≤ x → x ≤ 1 → x * (1 - x) ≤ c * (1 + x)) := by
  intro t
  have ht0 : 0 < t := silverInv_pos
  have ht1 : t < 1 := silverInv_lt_one
  have heq : t * (1 - t) = ((Real.sqrt 2 - 1) ^ (2 : ℕ)) * (1 + t) := by
    have hsos := log2_kernel_sos_identity t
    simp only [t, sub_self, sq, mul_zero] at hsos
    simp only [t]
    linarith
  refine ⟨ht0, ht1, heq, fun c hc hall => ?_⟩
  have hle := hall t ht0.le ht1.le
  rw [heq] at hle
  have hden : 0 < 1 + t := by linarith
  nlinarith

/-- **O3 True-Negative Witness (Finite Alternating Harmonic Partial Sums Are Rational):**
Unlike `Real.log 2`, every finite truncation `∑_{m < N} (-1)^m / (m + 1)` is rational
(not irrational). -/
theorem O3_partial_sum_logTwo_not_irrational (N : ℕ) :
    ¬ Irrational (∑ m ∈ Finset.range N, (-1 : ℝ) ^ m / ((m : ℝ) + 1)) := by
  intro hirr
  refine hirr ⟨∑ m ∈ Finset.range N, (-1 : ℚ) ^ m / ((m : ℚ) + 1), ?_⟩
  push_cast
  rfl

/-- **O3 Sign-Necessity Witness for `irrationality_measure_of_sq_measure` (`0 < θ`):**
When `θ < 0` (e.g. `θ = -1`) and `a / b = 1 / 1 > 0`, the squared error
`|θ ^ 2 - (a / b) ^ 2| = 0` vanishes identically while the linear error `|θ - a / b| = 2` is
large, showing why `0 < θ` (which rules out sign-flipped approximation `a / b ≈ -θ`) is
required to lower-bound `|θ + a / b|` away from `0` in `irrationality_measure_of_sq_measure`. -/
theorem O3_sq_transfer_sign_necessity :
    ∃ (θ : ℝ) (a : ℤ) (b : ℕ), θ < 0 ∧ 0 < b ∧
      |θ ^ 2 - ((a ^ 2 : ℤ) : ℝ) / ((b ^ 2 : ℕ) : ℝ)| = 0 ∧
      |θ - (a : ℝ) / (b : ℝ)| = 2 := by
  refine ⟨-1, 1, 1, by norm_num, by decide, ?_, ?_⟩
  · norm_num
  · norm_num

/-! ## Section 7: Mathlib `LiouvilleWith` & Non-Liouville Corollaries for `π`, `π²`, `ζ(2)`, `ζ(3)`, and `log 2` -/

/-- **General Bridge from Effective Irrationality Measure Bound to `¬ LiouvilleWith p θ`:**
If `q < p` and every rational approximation `|θ - a / b| < b ^ (-q)` (`0 < b`) has bounded
denominator `b ≤ B`, then `¬ LiouvilleWith p θ`. -/
theorem not_liouvilleWith_of_measure_bound {θ q p : ℝ} (hqp : q < p)
    (hbound : ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |θ - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-q) → (b : ℝ) ≤ B) :
    ¬ LiouvilleWith p θ := by
  intro hliouv
  obtain ⟨B, hB⟩ := hbound
  have hfreq := hliouv.frequently_lt_rpow_neg hqp
  have hev : ∀ᶠ n : ℕ in atTop, 0 < n ∧ B < (n : ℝ) :=
    (eventually_gt_atTop 0).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop B))
  obtain ⟨n, ⟨hn0, hnB⟩, m, _, hlt⟩ := (hev.and_frequently hfreq).exists
  exact hnB.not_ge (hB m n hn0 hlt)

/-- **General Bridge from `ε`-Family Irrationality Measure Bound to `¬ LiouvilleWith p θ`:**
If for every `ε > 0`, `θ` has irrationality measure bounded by `μ₀ + ε`, then for every `p > μ₀`,
`¬ LiouvilleWith p θ`. -/
theorem not_liouvilleWith_of_measure_le {θ μ₀ p : ℝ} (hμp : μ₀ < p)
    (hmeas : ∀ ε : ℝ, 0 < ε →
      ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
        |θ - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-(μ₀ + ε)) → (b : ℝ) ≤ B) :
    ¬ LiouvilleWith p θ := by
  set ε : ℝ := (p - μ₀) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  have hqp : μ₀ + ε < p := by simp only [ε]; linarith
  exact not_liouvilleWith_of_measure_bound hqp (hmeas ε hε)

/-- If `¬ LiouvilleWith p θ` for some exponent `p : ℝ`, then `θ` is not a Liouville number
(`¬ Liouville θ`). -/
theorem not_liouville_of_not_liouvilleWith {θ p : ℝ} (h : ¬ LiouvilleWith p θ) :
    ¬ Liouville θ :=
  fun hL => h (hL.liouvilleWith p)

/-- **`¬ LiouvilleWith (434 / 10) Real.pi` (`p = 43.4`):**
`Real.pi` is not `LiouvilleWith (434 / 10)`, proved with zero dependency on `irrational_pi`,
`transcendental_pi`, or the Prime Number Theorem. -/
theorem not_liouvilleWith_434_div_10_pi : ¬ LiouvilleWith ((434 : ℝ) / 10) Real.pi :=
  not_liouvilleWith_of_measure_le beukers_pi_exponent_lt_434_div_10
    beukers_pi_irrationality_measure_le

/-- **`¬ LiouvilleWith 44 Real.pi`:**
`Real.pi` is not `LiouvilleWith 44`, proved with zero dependency on `irrational_pi`,
`transcendental_pi`, or the Prime Number Theorem. -/
theorem not_liouvilleWith_44_pi : ¬ LiouvilleWith (44 : ℝ) Real.pi :=
  not_liouvilleWith_of_measure_bound (q := (434 : ℝ) / 10) (by norm_num)
    beukers_pi_irrationality_measure_lt_434_div_10

/-- **`Real.pi` Is Not a Liouville Number (`¬ Liouville Real.pi`):**
Proved unconditionally without `irrational_pi`, `transcendental_pi`, or PNT. -/
theorem not_liouville_pi : ¬ Liouville Real.pi :=
  not_liouville_of_not_liouvilleWith not_liouvilleWith_44_pi

/-- **`¬ LiouvilleWith (217 / 10) (Real.pi ^ 2)` (`p = 21.7`).** -/
theorem not_liouvilleWith_217_div_10_pi_sq : ¬ LiouvilleWith ((217 : ℝ) / 10) (Real.pi ^ 2) :=
  not_liouvilleWith_of_measure_le beukers_zeta_two_exponent_lt_217_div_10
    beukers_pi_sq_irrationality_measure_le

/-- **`¬ LiouvilleWith 22 (Real.pi ^ 2)`.** -/
theorem not_liouvilleWith_22_pi_sq : ¬ LiouvilleWith (22 : ℝ) (Real.pi ^ 2) :=
  not_liouvilleWith_of_measure_bound (q := (217 : ℝ) / 10) (by norm_num)
    beukers_pi_sq_irrationality_measure_lt_217_div_10

/-- **`Real.pi ^ 2` Is Not a Liouville Number (`¬ Liouville (Real.pi ^ 2)`).** -/
theorem not_liouville_pi_sq : ¬ Liouville (Real.pi ^ 2) :=
  not_liouville_of_not_liouvilleWith not_liouvilleWith_22_pi_sq

/-- **`¬ LiouvilleWith (217 / 10) zetaTwo` (`p = 21.7`).** -/
theorem not_liouvilleWith_217_div_10_zetaTwo : ¬ LiouvilleWith ((217 : ℝ) / 10) zetaTwo :=
  not_liouvilleWith_of_measure_le beukers_zeta_two_exponent_lt_217_div_10
    beukers_zeta_two_irrationality_measure_le

/-- **`¬ LiouvilleWith 22 zetaTwo`.** -/
theorem not_liouvilleWith_22_zetaTwo : ¬ LiouvilleWith (22 : ℝ) zetaTwo :=
  not_liouvilleWith_of_measure_le beukers_zeta_two_exponent_lt_22
    beukers_zeta_two_irrationality_measure_le

/-- **`zetaTwo` Is Not a Liouville Number (`¬ Liouville zetaTwo`).** -/
theorem not_liouville_zetaTwo : ¬ Liouville zetaTwo :=
  not_liouville_of_not_liouvilleWith not_liouvilleWith_22_zetaTwo

/-- **`¬ LiouvilleWith (283 / 10) zetaThree` (`p = 28.3`).** -/
theorem not_liouvilleWith_283_div_10_zetaThree : ¬ LiouvilleWith ((283 : ℝ) / 10) zetaThree :=
  not_liouvilleWith_of_measure_le beukers_zeta_three_exponent_lt_283_div_10
    beukers_zeta_three_irrationality_measure_le

/-- **`¬ LiouvilleWith 29 zetaThree`.** -/
theorem not_liouvilleWith_29_zetaThree : ¬ LiouvilleWith (29 : ℝ) zetaThree :=
  not_liouvilleWith_of_measure_le
    (lt_trans beukers_zeta_three_exponent_lt_283_div_10 (by norm_num))
    beukers_zeta_three_irrationality_measure_le

/-- **`zetaThree` Is Not a Liouville Number (`¬ Liouville zetaThree`).** -/
theorem not_liouville_zetaThree : ¬ Liouville zetaThree :=
  not_liouville_of_not_liouvilleWith not_liouvilleWith_29_zetaThree

/-- **`¬ LiouvilleWith (53 / 10) (Real.log 2)` (`p = 5.3`).** -/
theorem not_liouvilleWith_53_div_10_log_two :
    ¬ LiouvilleWith ((53 : ℝ) / 10) (Real.log 2) :=
  not_liouvilleWith_of_measure_le beukers_log_two_exponent_lt_53_div_10
    beukers_log_two_irrationality_measure_le

/-- **`¬ LiouvilleWith 6 (Real.log 2)`.** -/
theorem not_liouvilleWith_6_log_two : ¬ LiouvilleWith (6 : ℝ) (Real.log 2) :=
  not_liouvilleWith_of_measure_bound (q := (53 : ℝ) / 10) (by norm_num)
    beukers_log_two_irrationality_measure_lt_53_div_10

/-- **`Real.log 2` Is Not a Liouville Number (`¬ Liouville (Real.log 2)`).** -/
theorem not_liouville_log_two : ¬ Liouville (Real.log 2) :=
  not_liouville_of_not_liouvilleWith not_liouvilleWith_53_div_10_log_two

end PiTower.EffectivePiAndLogTwoMeasures
