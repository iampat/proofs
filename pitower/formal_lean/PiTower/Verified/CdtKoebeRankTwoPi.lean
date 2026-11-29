import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Rat.Cast.Order
import PiTower.Verified.HolonomyMonodromyIndependence
import PiTower.Verified.HansonConstantFreeLcm

/-!
# CDT §3.3 / §4 Rank-2 (`m = 2`) Koebe `a = i` Holonomy Engine, Quadratic-Pullback
# `2`-Adic Integrality & Sharp Exponent Enclosures (`< 564/25` PNT-Free & `< 1509/100` Unit-`τ`)
(`PiTower.Verified.CdtKoebeRankTwoPi`)

Clean-room, 100% Prime-Number-Theorem-free (`C1`+`C2`+`C3`+`C3b`+`C4`-clean) Lean 4 formalization of
the Calegari–Dimitrov–Tang (`arXiv:2510.04156` §3.2, §3.3, §4, Theorem 2.6) rank-2 (`m = 2`)
univalent Koebe `a = i` (`θ = π / 2`) holonomy engine for `π`:

1. **Part 1 — Exact `2`-Adic Integrality of the CDT §3.2 Quadratic-Pullback Series
   `(1 + 2w - w^2)^{-1/2}` & `H_quad(w)`:**
   - Integer-cleared numerator sequence `koebeQuadIntCoeff n : ℤ` and rational Taylor coefficient
     sequence `koebeQuadCoeff n : ℚ`.
   - Exact `2`-adic denominator clearing `(2 : ℚ) ^ (n / 2) * koebeQuadCoeff n = koebeQuadIntCoeff n`
     for all `n : ℕ` (`2 ^ ⌊n / 2⌋` clears the Taylor coefficients completely, improving the generic
     Eisenstein `2 ^ (2n)` bound by `2 ^ ⌈3n / 2⌉`), alongside explicit values
     `c_0 = 1, c_1 = -1, c_2 = 2, c_3 = -4, c_4 = 17/2, c_5 = -37/2`.
   - Three-term differential/binomial recurrence
     `(n + 1 : ℚ) * koebeQuadCoeff (n + 1) = -(2 * n + 1 : ℚ) * koebeQuadCoeff n + (n : ℚ) * koebeQuadCoeff (n - 1)`
     for all `n ≥ 1`, proved via a 1-step Pascal/absorption binomial identity.
   - Integrated log-type pullback coefficient `koebeQuadLogCoeff n : ℚ`, exact denominator clearing
     by `2 ^ ((n - 1) / 2) * lcmUpto n`, and constant-free `C = 1` global denominator upper bounds
     via `HansonConstantFreeLcm.lcmUpto_le_three_pow` (`≤ 2 ^ ((n - 1) / 2) * 3 ^ n`) and
     `HansonConstantFreeLcm.lcmUpto_mul_50_pow_le_149_pow` (`(149 / 50) ^ n`).
2. **Part 2 — Exact Radical & Trigonometric Closed Forms for the `a = i` (`θ = π / 2`)
   Univalent Koebe Slit Map:**
   - Radical definitions `koebeConformalL = log (4 + 2√2)` (`≈ 1.92109436`) and
     `koebePenaltyAlpha = 2 * log (√(4 + 2√2) + √2 + 1)` (`≈ 3.22978183`).
   - Exact trigonometric bridges to CDT §4's `θ = π / 2` formulas:
     * `koebeConformalL_eq_neg_two_log_sin_pi_div_eight`:
       `koebeConformalL = -2 * Real.log (Real.sin (Real.pi / 8))`,
     * `koebePenaltyAlpha_eq_neg_two_log_tan_pi_div_sixteen`:
       `koebePenaltyAlpha = -2 * Real.log (Real.tan (Real.pi / 16))`.
3. **Part 3 — CDT Theorem 2.6 Holonomy Functional `cdtMuHol` & Certified Exponent Bounds
   (`< 23.4`, `< 564 / 25 = 22.56`, and `15.084 < μ < 15.086 < 15.09`):**
   - `cdtMuHol S α E := E / (1 - √(1 - S / α))`, proved strictly greater than `E`, strictly
     antitone in the asymptotic holonomy slope `S`, strictly isotone in the boundary penalty `α`,
     and algebraically equivalent to CDT Theorem 2.6's linearized quadratic inequality
     `α * (2 * E / μ - (E / μ) ^ 2) < S`.
   - Three certified CDT §4 `a = i` (`E = 1 / 2`) slope-positivity and exponent theorems:
     * Constant-free `C = 1` Hanson `3 ^ n` (`τ = (3 / 4) * log 3`):
       `koebe_slope_pos_log_three` and `cdt_koebe_muHol_lt_234_div_10_log_three` (`< 23.4`),
     * Constant-free `C = 1` Hanson `(149 / 50) ^ n` (`τ = (3 / 4) * log (149 / 50)`):
       `koebe_slope_pos_hanson_298` and `cdt_koebe_muHol_lt_564_div_25_hanson_298` (`< 22.56`),
     * Asymptotic unit-`τ` rate (`τ = 3 / 4`, algebraic parameter with zero `WeakPNT` dependency):
       `koebe_slope_pos_unit_tau`, `cdt_koebe_muHol_in_15084_to_15086` (`7542 / 500 < μ < 7543 / 500`,
       reproducing CDT ICM §3.3's printed `15.086` to 5 significant digits in the Lean kernel), and
       `cdt_koebe_muHol_lt_1509_div_100_unit_tau` (`< 15.09`).
4. **Part 4 — Rank-2 (`m = 2`) Monodromy `ℂ[X]`-Linear Independence & `O3` True-Negative Falsifiers:**
   - `cdt_rank2_poly_indep` and `cdt_rank2_poly_indep_fin2`: unconditional rank-2 `ℂ[X]`-linear
     independence of `{1, cdtComplexH c}` on `Metric.ball (0 : ℂ) (1 / 2)` for every `c : ℂ`.
   - `O3` hypothesis-necessity & true-negative witnesses:
     * `o3_koebe_a_neg_one_slope_neg`: `Real.log 4 / 2 - 3 / 4 < 0` (proving why `a = -1`, `θ = π`
       fails with negative slope `-0.05685 < 0` and why `n_root ≥ 4`, `a = i` is required),
     * `o3_subthreshold_tau_slope_nonpos`, `o3_cdtMuHol_degenerate_at_zero_slope`, and
       `o3_koebe_four_pow_lcm_slope_neg` (proving why `τ < koebeConformalL / 2` and sub-`4` LCM
       bounds are strictly necessary).
-/

namespace PiTower.CdtKoebeRankTwoPi

open Finset Complex
open scoped Polynomial
open PiTower.ArcsinDenominatorAndS6
open PiTower.ChebyshevLcmBound
open PiTower.ChebyshevSubThreeLcm
open PiTower.HansonConstantFreeLcm
open PiTower.HolonomyMonodromyIndependence

/-! ## Part 1: Exact `2`-Adic Integrality of CDT §3.2 Quadratic-Pullback Series `(1 + 2w - w^2)^{-1/2}` -/

/-- Integer-cleared numerator sequence of the CDT §3.2 quadratic-pullback series
`(1 + 2w - w^2)^{-1/2} = ∑_{n≥0} c_n w^n`, where `2 ^ ⌊n / 2⌋ * c_n = koebeQuadIntCoeff n ∈ ℤ`:
`(-1)^n * ∑_{m=0}^{⌊n/2⌋} 2^(⌊n/2⌋ - m) * C(2m, m) * C(n, 2m)`. -/
def koebeQuadIntCoeff (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ n * ∑ m ∈ Finset.range (n / 2 + 1),
    (2 : ℤ) ^ (n / 2 - m) * (Nat.choose (2 * m) m : ℤ) * (Nat.choose n (2 * m) : ℤ)

/-- Rational Taylor coefficient sequence of `(1 + 2w - w^2)^{-1/2}`:
`c_n = (-1)^n * ∑_{m=0}^{⌊n/2⌋} (C(2m, m) / 2^m) * C(n, 2m)`. -/
def koebeQuadCoeff (n : ℕ) : ℚ :=
  (-1 : ℚ) ^ n * ∑ m ∈ Finset.range (n / 2 + 1),
    ((Nat.choose (2 * m) m : ℚ) / (2 : ℚ) ^ m) * (Nat.choose n (2 * m) : ℚ)

/-- **Exact `2 ^ ⌊n / 2⌋` Denominator Clearing Identity for `koebeQuadCoeff`:**
For every `n : ℕ`, `(2 : ℚ) ^ (n / 2) * koebeQuadCoeff n = (koebeQuadIntCoeff n : ℚ)`. -/
theorem two_pow_half_mul_koebeQuadCoeff (n : ℕ) :
    (2 : ℚ) ^ (n / 2) * koebeQuadCoeff n = (koebeQuadIntCoeff n : ℚ) := by
  unfold koebeQuadCoeff koebeQuadIntCoeff
  push_cast
  rw [← mul_assoc, mul_comm ((2 : ℚ) ^ (n / 2)) ((-1 : ℚ) ^ n), mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_le : m ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hpow : (2 : ℚ) ^ (n / 2) = (2 : ℚ) ^ (n / 2 - m) * (2 : ℚ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hm_le]
  have h2m : (2 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  rw [hpow]
  calc (2 : ℚ) ^ (n / 2 - m) * (2 : ℚ) ^ m *
        ((Nat.choose (2 * m) m : ℚ) / (2 : ℚ) ^ m * (Nat.choose n (2 * m) : ℚ))
      = (2 : ℚ) ^ (n / 2 - m) *
        (((Nat.choose (2 * m) m : ℚ) / (2 : ℚ) ^ m) * (2 : ℚ) ^ m) *
        (Nat.choose n (2 * m) : ℚ) := by ring
    _ = (2 : ℚ) ^ (n / 2 - m) * (Nat.choose (2 * m) m : ℚ) *
        (Nat.choose n (2 * m) : ℚ) := by rw [div_mul_cancel₀ _ h2m]

/-- Existential integer-clearing witness for `koebeQuadCoeff n`. -/
theorem exists_int_two_pow_half_mul_koebeQuadCoeff (n : ℕ) :
    ∃ A : ℤ, (2 : ℚ) ^ (n / 2) * koebeQuadCoeff n = (A : ℚ) :=
  ⟨koebeQuadIntCoeff n, two_pow_half_mul_koebeQuadCoeff n⟩

/-- Explicit evaluation `koebeQuadCoeff 0 = 1`. -/
theorem koebeQuadCoeff_zero : koebeQuadCoeff 0 = 1 := by
  norm_num [koebeQuadCoeff]

/-- Explicit evaluation `koebeQuadCoeff 1 = -1`. -/
theorem koebeQuadCoeff_one : koebeQuadCoeff 1 = -1 := by
  norm_num [koebeQuadCoeff]

/-- Explicit evaluation `koebeQuadCoeff 2 = 2`. -/
theorem koebeQuadCoeff_two : koebeQuadCoeff 2 = 2 := by
  norm_num [koebeQuadCoeff, Finset.sum_range_succ, Nat.choose]

/-- Explicit evaluation `koebeQuadCoeff 3 = -4`. -/
theorem koebeQuadCoeff_three : koebeQuadCoeff 3 = -4 := by
  norm_num [koebeQuadCoeff, Finset.sum_range_succ, Nat.choose]

/-- Explicit evaluation `koebeQuadCoeff 4 = 17 / 2`. -/
theorem koebeQuadCoeff_four : koebeQuadCoeff 4 = 17 / 2 := by
  norm_num [koebeQuadCoeff, Finset.sum_range_succ, Nat.choose]

/-- Explicit evaluation `koebeQuadCoeff 5 = -37 / 2`. -/
theorem koebeQuadCoeff_five : koebeQuadCoeff 5 = -37 / 2 := by
  norm_num [koebeQuadCoeff, Finset.sum_range_succ, Nat.choose]

/-- Explicit evaluation bundle for `c_0, ..., c_5`. -/
theorem koebeQuadCoeff_first_six :
    koebeQuadCoeff 0 = 1 ∧
    koebeQuadCoeff 1 = -1 ∧
    koebeQuadCoeff 2 = 2 ∧
    koebeQuadCoeff 3 = -4 ∧
    koebeQuadCoeff 4 = 17 / 2 ∧
    koebeQuadCoeff 5 = -37 / 2 :=
  ⟨koebeQuadCoeff_zero, koebeQuadCoeff_one, koebeQuadCoeff_two,
   koebeQuadCoeff_three, koebeQuadCoeff_four, koebeQuadCoeff_five⟩

/-- Unsigned rational sum `∑_{m=0}^{⌊n/2⌋} (C(2m, m) / 2^m) * C(n, 2m)`. -/
def koebeQuadUnsigned (n : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (n / 2 + 1),
    ((Nat.choose (2 * m) m : ℚ) / (2 : ℚ) ^ m) * (Nat.choose n (2 * m) : ℚ)

/-- `koebeQuadCoeff n = (-1)^n * koebeQuadUnsigned n`. -/
theorem koebeQuadCoeff_eq_neg_one_pow_mul (n : ℕ) :
    koebeQuadCoeff n = (-1 : ℚ) ^ n * koebeQuadUnsigned n :=
  rfl

/-- Extending the summation range of `koebeQuadUnsigned n` to any `M ≥ n / 2 + 1` leaves the sum
unchanged because `Nat.choose n (2 * m) = 0` for `m > n / 2`. -/
theorem koebeQuadUnsigned_eq_sum_range (n M : ℕ) (hM : n / 2 + 1 ≤ M) :
    koebeQuadUnsigned n =
      ∑ m ∈ Finset.range M,
        ((Nat.choose (2 * m) m : ℚ) / (2 : ℚ) ^ m) * (Nat.choose n (2 * m) : ℚ) := by
  unfold koebeQuadUnsigned
  refine Finset.sum_subset (fun m hm => Finset.mem_range.mpr
    (lt_of_lt_of_le (Finset.mem_range.mp hm) hM)) fun m _ hnot => ?_
  have hm : n / 2 + 1 ≤ m := by
    simp only [Finset.mem_range, not_lt] at hnot
    exact hnot
  have hgt : n < 2 * m := by omega
  rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]

/-- Central-binomial absorption identity in `ℚ`:
`(k + 1) * (C(2k + 2, k + 1) / 2^(k + 1)) = (2k + 1) * (C(2k, k) / 2^k)`. -/
theorem succ_mul_centralBinom_div_two_pow (k : ℕ) :
    ((k + 1 : ℕ) : ℚ) * ((Nat.choose (2 * (k + 1)) (k + 1) : ℚ) / (2 : ℚ) ^ (k + 1)) =
      ((2 * k + 1 : ℕ) : ℚ) * ((Nat.choose (2 * k) k : ℚ) / (2 : ℚ) ^ k) := by
  have hcb : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) =
      2 * (2 * k + 1) * Nat.choose (2 * k) k := by
    simpa [Nat.centralBinom] using Nat.succ_mul_centralBinom_succ k
  have hcbQ : ((k + 1 : ℕ) : ℚ) * (Nat.choose (2 * (k + 1)) (k + 1) : ℚ) =
      2 * ((2 * k + 1 : ℕ) : ℚ) * (Nat.choose (2 * k) k : ℚ) := by
    exact_mod_cast hcb
  rw [pow_succ, ← mul_div_assoc, hcbQ]
  ring

/-- **Fundamental 1-Step Binomial Recurrence Identity in `ℕ`:**
For all `r, k : ℕ`,
`(r + 2) * C(r + 2, 2k + 2) + (r + 1) * C(r, 2k + 2) =
 (2r + 3) * C(r + 1, 2k + 2) + 2 * (k + 1) * C(r + 1, 2k + 1)`. -/
theorem koebe_choose_step_nat (r k : ℕ) :
    (r + 2) * Nat.choose (r + 2) (2 * k + 2) + (r + 1) * Nat.choose r (2 * k + 2) =
      (2 * r + 3) * Nat.choose (r + 1) (2 * k + 2) +
        2 * (k + 1) * Nat.choose (r + 1) (2 * k + 1) := by
  have hp1 : Nat.choose (r + 2) (2 * k + 2) =
      Nat.choose (r + 1) (2 * k + 1) + Nat.choose (r + 1) (2 * k + 2) :=
    Nat.choose_succ_succ (r + 1) (2 * k + 1)
  have hp2 : Nat.choose (r + 1) (2 * k + 2) =
      Nat.choose r (2 * k + 1) + Nat.choose r (2 * k + 2) :=
    Nat.choose_succ_succ r (2 * k + 1)
  have habs1 : (r + 2) * Nat.choose (r + 1) (2 * k + 1) =
      (2 * k + 2) * Nat.choose (r + 2) (2 * k + 2) := by
    have h := Nat.add_one_mul_choose_eq (r + 1) (2 * k + 1)
    linarith
  have habs2 : (r + 1) * Nat.choose r (2 * k + 1) =
      (2 * k + 2) * Nat.choose (r + 1) (2 * k + 2) := by
    have h := Nat.add_one_mul_choose_eq r (2 * k + 1)
    linarith
  have hmul1 : (r + 2) * Nat.choose (r + 2) (2 * k + 2) =
      (2 * k + 2) * Nat.choose (r + 1) (2 * k + 1) +
        (2 * k + 2 + (r + 2)) * Nat.choose (r + 1) (2 * k + 2) := by
    calc (r + 2) * Nat.choose (r + 2) (2 * k + 2)
        = (r + 2) * Nat.choose (r + 1) (2 * k + 1) +
            (r + 2) * Nat.choose (r + 1) (2 * k + 2) := by rw [hp1, mul_add]
      _ = (2 * k + 2) * (Nat.choose (r + 1) (2 * k + 1) + Nat.choose (r + 1) (2 * k + 2)) +
            (r + 2) * Nat.choose (r + 1) (2 * k + 2) := by rw [habs1, hp1]
      _ = (2 * k + 2) * Nat.choose (r + 1) (2 * k + 1) +
            (2 * k + 2 + (r + 2)) * Nat.choose (r + 1) (2 * k + 2) := by ring
  have hmul2 : (r + 1) * Nat.choose (r + 1) (2 * k + 2) =
      (2 * k + 2) * Nat.choose (r + 1) (2 * k + 2) +
        (r + 1) * Nat.choose r (2 * k + 2) := by
    calc (r + 1) * Nat.choose (r + 1) (2 * k + 2)
        = (r + 1) * Nat.choose r (2 * k + 1) + (r + 1) * Nat.choose r (2 * k + 2) := by
          rw [hp2, mul_add]
      _ = (2 * k + 2) * Nat.choose (r + 1) (2 * k + 2) +
          (r + 1) * Nat.choose r (2 * k + 2) := by rw [habs2]
  linarith

/-- Termwise rational recurrence linking index `k + 1` on `(r + 2, r + 1, r)` to index `k` on `r`:
`((C(2k+2, k+1) / 2^(k+1)) * ((r+2) C(r+2, 2k+2) - (2r+3) C(r+1, 2k+2) + (r+1) C(r, 2k+2)))
 = 2 * (r + 1) * (C(2k, k) / 2^k) * C(r, 2k)`. -/
theorem koebe_term_recurrence_rat (r k : ℕ) :
    ((Nat.choose (2 * (k + 1)) (k + 1) : ℚ) / (2 : ℚ) ^ (k + 1)) *
      (((r + 2 : ℕ) : ℚ) * (Nat.choose (r + 2) (2 * (k + 1)) : ℚ) -
        ((2 * r + 3 : ℕ) : ℚ) * (Nat.choose (r + 1) (2 * (k + 1)) : ℚ) +
        ((r + 1 : ℕ) : ℚ) * (Nat.choose r (2 * (k + 1)) : ℚ)) =
    2 * ((r + 1 : ℕ) : ℚ) *
      (((Nat.choose (2 * k) k : ℚ) / (2 : ℚ) ^ k) * (Nat.choose r (2 * k) : ℚ)) := by
  have hstepQ :
      ((r + 2 : ℕ) : ℚ) * (Nat.choose (r + 2) (2 * k + 2) : ℚ) -
        ((2 * r + 3 : ℕ) : ℚ) * (Nat.choose (r + 1) (2 * k + 2) : ℚ) +
        ((r + 1 : ℕ) : ℚ) * (Nat.choose r (2 * k + 2) : ℚ) =
      2 * ((k + 1 : ℕ) : ℚ) * (Nat.choose (r + 1) (2 * k + 1) : ℚ) := by
    have h := koebe_choose_step_nat r k
    have hQ : ((r + 2 : ℕ) : ℚ) * (Nat.choose (r + 2) (2 * k + 2) : ℚ) +
        ((r + 1 : ℕ) : ℚ) * (Nat.choose r (2 * k + 2) : ℚ) =
        ((2 * r + 3 : ℕ) : ℚ) * (Nat.choose (r + 1) (2 * k + 2) : ℚ) +
          2 * ((k + 1 : ℕ) : ℚ) * (Nat.choose (r + 1) (2 * k + 1) : ℚ) := by
      exact_mod_cast h
    linarith
  have habs0 : ((2 * k + 1 : ℕ) : ℚ) * (Nat.choose (r + 1) (2 * k + 1) : ℚ) =
      ((r + 1 : ℕ) : ℚ) * (Nat.choose r (2 * k) : ℚ) := by
    have h0 : (r + 1) * Nat.choose r (2 * k) = (2 * k + 1) * Nat.choose (r + 1) (2 * k + 1) := by
      have h := Nat.add_one_mul_choose_eq r (2 * k)
      linarith
    exact_mod_cast h0.symm
  have h2k2 : 2 * (k + 1) = 2 * k + 2 := by ring
  have hcb := succ_mul_centralBinom_div_two_pow k
  rw [h2k2] at hcb ⊢
  rw [hstepQ]
  calc ((Nat.choose (2 * k + 2) (k + 1) : ℚ) / (2 : ℚ) ^ (k + 1)) *
        (2 * ((k + 1 : ℕ) : ℚ) * (Nat.choose (r + 1) (2 * k + 1) : ℚ))
      = 2 * (((k + 1 : ℕ) : ℚ) *
          ((Nat.choose (2 * k + 2) (k + 1) : ℚ) / (2 : ℚ) ^ (k + 1))) *
        (Nat.choose (r + 1) (2 * k + 1) : ℚ) := by ring
    _ = 2 * (((2 * k + 1 : ℕ) : ℚ) * ((Nat.choose (2 * k) k : ℚ) / (2 : ℚ) ^ k)) *
        (Nat.choose (r + 1) (2 * k + 1) : ℚ) := by rw [hcb]
    _ = 2 * ((Nat.choose (2 * k) k : ℚ) / (2 : ℚ) ^ k) *
        (((2 * k + 1 : ℕ) : ℚ) * (Nat.choose (r + 1) (2 * k + 1) : ℚ)) := by ring
    _ = 2 * ((r + 1 : ℕ) : ℚ) *
        (((Nat.choose (2 * k) k : ℚ) / (2 : ℚ) ^ k) * (Nat.choose r (2 * k) : ℚ)) := by
          rw [habs0]; ring

/-- Unsigned three-term recurrence:
`(r + 2) * koebeQuadUnsigned (r + 2) = (2r + 3) * koebeQuadUnsigned (r + 1) + (r + 1) * koebeQuadUnsigned r`. -/
theorem koebeQuadUnsigned_recurrence_succ (r : ℕ) :
    ((r + 2 : ℕ) : ℚ) * koebeQuadUnsigned (r + 2) =
      ((2 * r + 3 : ℕ) : ℚ) * koebeQuadUnsigned (r + 1) +
        ((r + 1 : ℕ) : ℚ) * koebeQuadUnsigned r := by
  set M := r / 2 + 1
  have h2 : koebeQuadUnsigned (r + 2) =
      ∑ m ∈ Finset.range (M + 1),
        ((Nat.choose (2 * m) m : ℚ) / (2 : ℚ) ^ m) * (Nat.choose (r + 2) (2 * m) : ℚ) :=
    koebeQuadUnsigned_eq_sum_range (r + 2) (M + 1) (by omega)
  have h1 : koebeQuadUnsigned (r + 1) =
      ∑ m ∈ Finset.range (M + 1),
        ((Nat.choose (2 * m) m : ℚ) / (2 : ℚ) ^ m) * (Nat.choose (r + 1) (2 * m) : ℚ) :=
    koebeQuadUnsigned_eq_sum_range (r + 1) (M + 1) (by omega)
  have h0 : koebeQuadUnsigned r =
      ∑ m ∈ Finset.range (M + 1),
        ((Nat.choose (2 * m) m : ℚ) / (2 : ℚ) ^ m) * (Nat.choose r (2 * m) : ℚ) :=
    koebeQuadUnsigned_eq_sum_range r (M + 1) (by omega)
  have hcomb :
      ((r + 2 : ℕ) : ℚ) * koebeQuadUnsigned (r + 2) -
        ((2 * r + 3 : ℕ) : ℚ) * koebeQuadUnsigned (r + 1) +
        ((r + 1 : ℕ) : ℚ) * koebeQuadUnsigned r =
      2 * ((r + 1 : ℕ) : ℚ) * koebeQuadUnsigned r := by
    conv_lhs => rw [h2, h1, h0]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_range_succ']
    have hzero :
        ((r + 2 : ℕ) : ℚ) *
            (((Nat.choose 0 0 : ℚ) / (2 : ℚ) ^ 0) * (Nat.choose (r + 2) 0 : ℚ)) -
          ((2 * r + 3 : ℕ) : ℚ) *
            (((Nat.choose 0 0 : ℚ) / (2 : ℚ) ^ 0) * (Nat.choose (r + 1) 0 : ℚ)) +
          ((r + 1 : ℕ) : ℚ) *
            (((Nat.choose 0 0 : ℚ) / (2 : ℚ) ^ 0) * (Nat.choose r 0 : ℚ)) = 0 := by
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, div_one, mul_one]
      push_cast
      ring
    rw [hzero, add_zero]
    have hsum_eq :
        (∑ k ∈ Finset.range M,
          (((r + 2 : ℕ) : ℚ) *
              (((Nat.choose (2 * (k + 1)) (k + 1) : ℚ) / (2 : ℚ) ^ (k + 1)) *
                (Nat.choose (r + 2) (2 * (k + 1)) : ℚ)) -
            ((2 * r + 3 : ℕ) : ℚ) *
              (((Nat.choose (2 * (k + 1)) (k + 1) : ℚ) / (2 : ℚ) ^ (k + 1)) *
                (Nat.choose (r + 1) (2 * (k + 1)) : ℚ)) +
            ((r + 1 : ℕ) : ℚ) *
              (((Nat.choose (2 * (k + 1)) (k + 1) : ℚ) / (2 : ℚ) ^ (k + 1)) *
                (Nat.choose r (2 * (k + 1)) : ℚ)))) =
        ∑ k ∈ Finset.range M,
          2 * ((r + 1 : ℕ) : ℚ) *
            (((Nat.choose (2 * k) k : ℚ) / (2 : ℚ) ^ k) * (Nat.choose r (2 * k) : ℚ)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← koebe_term_recurrence_rat r k]
      ring
    rw [hsum_eq, ← Finset.mul_sum]
    rfl
  linarith

/-- **Three-Term Differential/Binomial Recurrence for `koebeQuadCoeff` (`r + 2` Form):**
For all `r : ℕ`,
`(r + 2 : ℚ) * koebeQuadCoeff (r + 2) =
 -(2 * r + 3 : ℚ) * koebeQuadCoeff (r + 1) + (r + 1 : ℚ) * koebeQuadCoeff r`. -/
theorem koebeQuadCoeff_recurrence_succ (r : ℕ) :
    ((r + 2 : ℕ) : ℚ) * koebeQuadCoeff (r + 2) =
      -((2 * r + 3 : ℕ) : ℚ) * koebeQuadCoeff (r + 1) +
        ((r + 1 : ℕ) : ℚ) * koebeQuadCoeff r := by
  simp only [koebeQuadCoeff_eq_neg_one_pow_mul]
  have hp2 : (-1 : ℚ) ^ (r + 2) = (-1 : ℚ) ^ r := by rw [pow_add]; norm_num
  have hp1 : (-1 : ℚ) ^ (r + 1) = -((-1 : ℚ) ^ r) := by rw [pow_succ]; ring
  rw [hp2, hp1]
  have h := congrArg (fun x : ℚ => (-1 : ℚ) ^ r * x) (koebeQuadUnsigned_recurrence_succ r)
  linarith

/-- **Three-Term Differential/Binomial Recurrence for `koebeQuadCoeff` (`n ≥ 1` Form):**
For every `n ≥ 1`,
`(n + 1 : ℚ) * koebeQuadCoeff (n + 1) =
 -(2 * n + 1 : ℚ) * koebeQuadCoeff n + (n : ℚ) * koebeQuadCoeff (n - 1)`. -/
theorem koebeQuadCoeff_recurrence {n : ℕ} (hn : 1 ≤ n) :
    (n + 1 : ℚ) * koebeQuadCoeff (n + 1) =
      -(2 * n + 1 : ℚ) * koebeQuadCoeff n + (n : ℚ) * koebeQuadCoeff (n - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := koebeQuadCoeff_recurrence_succ r
  simp only [Nat.add_sub_cancel]
  push_cast at h ⊢
  linarith

/-- Integrated log-type quadratic-pullback coefficient sequence (`H_quad(w)`):
`koebeQuadLogCoeff n = 0` for `n = 0`, and `koebeQuadCoeff (n - 1) / n` for `n ≥ 1`. -/
def koebeQuadLogCoeff (n : ℕ) : ℚ :=
  if n = 0 then 0 else koebeQuadCoeff (n - 1) / (n : ℚ)

/-- Explicit integer sequence cleared by `2 ^ ((n - 1) / 2) * lcmUpto n`:
`koebeQuadLogIntCoeff n = (lcmUpto n / n) * koebeQuadIntCoeff (n - 1)` for `n ≥ 1` (`0` at `n = 0`). -/
def koebeQuadLogIntCoeff (n : ℕ) : ℤ :=
  if n = 0 then 0 else ((lcmUpto n / n : ℕ) : ℤ) * koebeQuadIntCoeff (n - 1)

/-- **Exact Denominator Clearing for `koebeQuadLogCoeff`:**
For every `n : ℕ`,
`((2 ^ ((n - 1) / 2) * lcmUpto n : ℕ) : ℚ) * koebeQuadLogCoeff n = koebeQuadLogIntCoeff n`. -/
theorem two_pow_mul_lcmUpto_mul_koebeQuadLogCoeff (n : ℕ) :
    ((2 ^ ((n - 1) / 2) * lcmUpto n : ℕ) : ℚ) * koebeQuadLogCoeff n =
      (koebeQuadLogIntCoeff n : ℚ) := by
  unfold koebeQuadLogCoeff koebeQuadLogIntCoeff
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have hdvd : n ∣ lcmUpto n := dvd_lcmUpto_of_le (Nat.pos_of_ne_zero hn) le_rfl
    have hmul : (lcmUpto n / n) * n = lcmUpto n := Nat.div_mul_cancel hdvd
    have hmulQ : ((lcmUpto n / n : ℕ) : ℚ) * (n : ℚ) = (lcmUpto n : ℚ) := by
      exact_mod_cast hmul
    have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    push_cast
    rw [← hmulQ]
    calc (2 : ℚ) ^ ((n - 1) / 2) * (((lcmUpto n / n : ℕ) : ℚ) * (n : ℚ)) *
          (koebeQuadCoeff (n - 1) / (n : ℚ))
        = ((lcmUpto n / n : ℕ) : ℚ) *
          ((2 : ℚ) ^ ((n - 1) / 2) * koebeQuadCoeff (n - 1)) *
          ((n : ℚ) / (n : ℚ)) := by ring
      _ = ((lcmUpto n / n : ℕ) : ℚ) * (koebeQuadIntCoeff (n - 1) : ℚ) := by
          rw [div_self hnQ, mul_one, two_pow_half_mul_koebeQuadCoeff (n - 1)]

/-- **Existential Denominator Clearing for `koebeQuadLogCoeff`:**
For all `n : ℕ`, `∃ A : ℤ, ((2 ^ ((n - 1) / 2) * lcmUpto n : ℕ) : ℚ) * koebeQuadLogCoeff n = A`. -/
theorem exists_int_two_pow_mul_lcmUpto_mul_koebeQuadLogCoeff (n : ℕ) :
    ∃ A : ℤ, ((2 ^ ((n - 1) / 2) * lcmUpto n : ℕ) : ℚ) * koebeQuadLogCoeff n = (A : ℚ) :=
  ⟨koebeQuadLogIntCoeff n, two_pow_mul_lcmUpto_mul_koebeQuadLogCoeff n⟩

/-- **Constant-Free (`C = 1`) Hanson `3 ^ n` Global Upper Bound on the Quadratic-Pullback Denominator:**
For every `n : ℕ`, `2 ^ ((n - 1) / 2) * lcmUpto n ≤ 2 ^ ((n - 1) / 2) * 3 ^ n`. -/
theorem koebeQuadLogDenom_le_two_pow_mul_three_pow (n : ℕ) :
    2 ^ ((n - 1) / 2) * lcmUpto n ≤ 2 ^ ((n - 1) / 2) * 3 ^ n :=
  Nat.mul_le_mul_left _ (lcmUpto_le_three_pow n)

/-- **Constant-Free (`C = 1`) Hanson `(149 / 50) ^ n` Global Upper Bound on the Quadratic-Pullback
Denominator:**
For every `n : ℕ`, `(2 ^ ((n - 1) / 2) * lcmUpto n) * 50 ^ n ≤ 2 ^ ((n - 1) / 2) * 149 ^ n`. -/
theorem koebeQuadLogDenom_mul_50_pow_le_149_pow (n : ℕ) :
    (2 ^ ((n - 1) / 2) * lcmUpto n) * 50 ^ n ≤ 2 ^ ((n - 1) / 2) * 149 ^ n := by
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (lcmUpto_mul_50_pow_le_149_pow n)

/-- Real-cast constant-free `(149 / 50) ^ n` bound on `2 ^ ((n - 1) / 2) * lcmUpto n`. -/
theorem koebeQuadLogDenom_cast_le_149_div_50_pow (n : ℕ) :
    ((2 ^ ((n - 1) / 2) * lcmUpto n : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((n - 1) / 2) * ((149 : ℝ) / 50) ^ n := by
  push_cast
  exact mul_le_mul_of_nonneg_left
    (PiTower.HansonConstantFreeLcm.lcmUpto_cast_le_149_div_50_pow n) (by positivity)

/-! ## Part 2: Exact Radical & Trigonometric Closed Forms for the `a = i` (`θ = π / 2`) Koebe Slit Map -/

/-- Logarithmic conformal capacity `L = log |φ'_{a=i}(0)| = log (4 + 2√2) ≈ 1.92109436`
of the univalent Koebe slit map on `ℂ \ ([1, ∞) ∪ (-∞, i])` (`a = i`, `θ = π / 2`). -/
noncomputable def koebeConformalL : ℝ :=
  Real.log (4 + 2 * Real.sqrt 2)

/-- Boundary circle-supremum penalty `α = log (M / |φ'_{a=i}(0)|) = 2 log (√(4 + 2√2) + √2 + 1) ≈ 3.22978183`
of the univalent Koebe slit map at `a = i` (`θ = π / 2`). -/
noncomputable def koebePenaltyAlpha : ℝ :=
  2 * Real.log (Real.sqrt (4 + 2 * Real.sqrt 2) + Real.sqrt 2 + 1)

/-- Strict positivity of `4 + 2 * Real.sqrt 2`. -/
theorem four_add_two_sqrt_two_pos : (0 : ℝ) < 4 + 2 * Real.sqrt 2 := by
  positivity

/-- Strict positivity of `Real.sin (Real.pi / 8)`. -/
theorem sin_pi_div_eight_pos : 0 < Real.sin (Real.pi / 8) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

/-- Strict positivity of `Real.cos (Real.pi / 8)`. -/
theorem cos_pi_div_eight_pos : 0 < Real.cos (Real.pi / 8) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Strict positivity of `Real.sin (Real.pi / 16)`. -/
theorem sin_pi_div_sixteen_pos : 0 < Real.sin (Real.pi / 16) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

/-- Strict positivity of `Real.cos (Real.pi / 16)`. -/
theorem cos_pi_div_sixteen_pos : 0 < Real.cos (Real.pi / 16) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Strict positivity of `Real.tan (Real.pi / 16)`. -/
theorem tan_pi_div_sixteen_pos : 0 < Real.tan (Real.pi / 16) := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos sin_pi_div_sixteen_pos cos_pi_div_sixteen_pos

/-- Exact half-angle formula `Real.sin (Real.pi / 8) ^ 2 = (2 - Real.sqrt 2) / 4`. -/
theorem sin_pi_div_eight_sq :
    Real.sin (Real.pi / 8) ^ 2 = (2 - Real.sqrt 2) / 4 := by
  have h2 : (2 : ℝ) * (Real.pi / 8) = Real.pi / 4 := by ring
  have hcos := Real.cos_two_mul (Real.pi / 8)
  rw [h2, Real.cos_pi_div_four] at hcos
  have hpyth := Real.sin_sq_add_cos_sq (Real.pi / 8)
  linarith

/-- Reciprocal-square identity `Real.sin (Real.pi / 8) ^ 2 * (4 + 2 * Real.sqrt 2) = 1`. -/
theorem sin_pi_div_eight_sq_mul_four_add_two_sqrt_two :
    Real.sin (Real.pi / 8) ^ 2 * (4 + 2 * Real.sqrt 2) = 1 := by
  rw [sin_pi_div_eight_sq]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc (2 - Real.sqrt 2) / 4 * (4 + 2 * Real.sqrt 2)
      = (4 - Real.sqrt 2 * Real.sqrt 2) / 2 := by ring
    _ = 1 := by rw [hsq]; norm_num

/-- Exact radical formula `(Real.sin (Real.pi / 8))⁻¹ = Real.sqrt (4 + 2 * Real.sqrt 2)`. -/
theorem inv_sin_pi_div_eight_eq_sqrt :
    (Real.sin (Real.pi / 8))⁻¹ = Real.sqrt (4 + 2 * Real.sqrt 2) := by
  have hpos : 0 < Real.sin (Real.pi / 8) := sin_pi_div_eight_pos
  have heq : 4 + 2 * Real.sqrt 2 = ((Real.sin (Real.pi / 8))⁻¹) ^ 2 := by
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_right sin_pi_div_eight_sq_mul_four_add_two_sqrt_two
  rw [heq, Real.sqrt_sq (inv_nonneg.mpr hpos.le)]

/-- **Exact Trigonometric Closed Form for `koebeConformalL` (CDT §4 at `θ = π / 2`):**
`koebeConformalL = -2 * Real.log (Real.sin (Real.pi / 8))`. -/
theorem koebeConformalL_eq_neg_two_log_sin_pi_div_eight :
    koebeConformalL = -2 * Real.log (Real.sin (Real.pi / 8)) := by
  unfold koebeConformalL
  have heq : 4 + 2 * Real.sqrt 2 = (Real.sin (Real.pi / 8) ^ 2)⁻¹ :=
    eq_inv_of_mul_eq_one_right sin_pi_div_eight_sq_mul_four_add_two_sqrt_two
  rw [heq, Real.log_inv, Real.log_pow]
  ring

/-- Universal half-angle cotangent identity: whenever `cos φ ≠ 0`,
`(1 + cos (2 * φ)) / sin (2 * φ) = (tan φ)⁻¹`. -/
theorem one_add_cos_two_mul_div_sin_two_mul {φ : ℝ}
    (_hsin : Real.sin φ ≠ 0) (hcos : Real.cos φ ≠ 0) :
    (1 + Real.cos (2 * φ)) / Real.sin (2 * φ) = (Real.tan φ)⁻¹ := by
  rw [Real.cos_two_mul, Real.sin_two_mul, Real.tan_eq_sin_div_cos, inv_div]
  have h1 : 1 + (2 * Real.cos φ ^ 2 - 1) = (2 * Real.cos φ) * Real.cos φ := by ring
  have h2 : 2 * Real.sin φ * Real.cos φ = (2 * Real.cos φ) * Real.sin φ := by ring
  rw [h1, h2, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero hcos)]

/-- Exact radical evaluation `Real.cos (Real.pi / 8) / Real.sin (Real.pi / 8) = Real.sqrt 2 + 1`. -/
theorem cos_div_sin_pi_div_eight :
    Real.cos (Real.pi / 8) / Real.sin (Real.pi / 8) = Real.sqrt 2 + 1 := by
  have hhalf := one_add_cos_two_mul_div_sin_two_mul
    sin_pi_div_eight_pos.ne' cos_pi_div_eight_pos.ne'
  rw [Real.tan_eq_sin_div_cos, inv_div,
    show (2 : ℝ) * (Real.pi / 8) = Real.pi / 4 by ring,
    Real.cos_pi_div_four, Real.sin_pi_div_four] at hhalf
  rw [← hhalf]
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  apply mul_right_cancel₀ hs2
  calc (1 + Real.sqrt 2 / 2) / (Real.sqrt 2 / 2) * Real.sqrt 2
      = (1 + Real.sqrt 2 / 2) * ((Real.sqrt 2 / 2)⁻¹ * Real.sqrt 2) := by ring
    _ = (1 + Real.sqrt 2 / 2) * 2 := by
        rw [inv_div, div_mul_cancel₀ _ hs2]
    _ = 2 + Real.sqrt 2 := by ring
    _ = Real.sqrt 2 * Real.sqrt 2 + Real.sqrt 2 := by rw [hsq]
    _ = (Real.sqrt 2 + 1) * Real.sqrt 2 := by ring

/-- Exact radical evaluation `(Real.tan (Real.pi / 16))⁻¹ = √(4 + 2√2) + √2 + 1`. -/
theorem inv_tan_pi_div_sixteen_eq_radical :
    (Real.tan (Real.pi / 16))⁻¹ =
      Real.sqrt (4 + 2 * Real.sqrt 2) + Real.sqrt 2 + 1 := by
  have hhalf := one_add_cos_two_mul_div_sin_two_mul
    sin_pi_div_sixteen_pos.ne' cos_pi_div_sixteen_pos.ne'
  rw [show (2 : ℝ) * (Real.pi / 16) = Real.pi / 8 by ring] at hhalf
  rw [← hhalf, add_div, one_div, inv_sin_pi_div_eight_eq_sqrt, cos_div_sin_pi_div_eight,
    add_assoc]

/-- **Exact Trigonometric Closed Form for `koebePenaltyAlpha` (CDT §4 at `θ = π / 2`):**
`koebePenaltyAlpha = -2 * Real.log (Real.tan (Real.pi / 16))`. -/
theorem koebePenaltyAlpha_eq_neg_two_log_tan_pi_div_sixteen :
    koebePenaltyAlpha = -2 * Real.log (Real.tan (Real.pi / 16)) := by
  unfold koebePenaltyAlpha
  rw [← inv_tan_pi_div_sixteen_eq_radical, Real.log_inv]
  ring

/-! ## Part 3: CDT Theorem 2.6 Holonomy Functional `cdtMuHol` & Certified Exponent Bounds -/

/-- The CDT Theorem 2.6 asymptotic holonomy irrationality-measure functional:
`cdtMuHol S α E = E / (1 - √(1 - S / α))`,
where `S = L / m - τ` is the net per-degree holonomy denominator slope,
`α = log (M / |φ'(0)|)` is the boundary circle-supremum penalty, and
`E = (m - 1) / m` (`E = 1 / 2` for rank `m = 2`). -/
noncomputable def cdtMuHol (S α E : ℝ) : ℝ :=
  E / (1 - Real.sqrt (1 - S / α))

/-- For `0 < S < α`, `0 < 1 - S / α` and `1 - S / α < 1`. -/
theorem one_sub_div_mem_Ioo {S α : ℝ} (hS : 0 < S) (hSα : S < α) :
    0 < 1 - S / α ∧ 1 - S / α < 1 := by
  have hα : 0 < α := hS.trans hSα
  constructor
  · linarith [(div_lt_one hα).mpr hSα]
  · linarith [div_pos hS hα]

/-- For `0 < S < α`, `0 < Real.sqrt (1 - S / α)` and `Real.sqrt (1 - S / α) < 1`. -/
theorem sqrt_one_sub_div_mem_Ioo {S α : ℝ} (hS : 0 < S) (hSα : S < α) :
    0 < Real.sqrt (1 - S / α) ∧ Real.sqrt (1 - S / α) < 1 := by
  obtain ⟨h1, h2⟩ := one_sub_div_mem_Ioo hS hSα
  refine ⟨Real.sqrt_pos.mpr h1, ?_⟩
  have hlt := Real.sqrt_lt_sqrt h1.le h2
  rwa [Real.sqrt_one] at hlt

/-- For `0 < S < α`, the denominator `1 - Real.sqrt (1 - S / α)` lies in `(0, 1)`. -/
theorem cdtMuHol_denom_mem_Ioo {S α : ℝ} (hS : 0 < S) (hSα : S < α) :
    0 < 1 - Real.sqrt (1 - S / α) ∧ 1 - Real.sqrt (1 - S / α) < 1 := by
  obtain ⟨h1, h2⟩ := sqrt_one_sub_div_mem_Ioo hS hSα
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity of `cdtMuHol S α E` for `0 < S < α` and `0 < E`. -/
theorem cdtMuHol_pos {S α E : ℝ} (hS : 0 < S) (hSα : S < α) (hE : 0 < E) :
    0 < cdtMuHol S α E :=
  div_pos hE (cdtMuHol_denom_mem_Ioo hS hSα).1

/-- **Lower Bound `E < cdtMuHol S α E`:**
For `0 < S < α` and `0 < E`, `E < cdtMuHol S α E`. -/
theorem lt_cdtMuHol_self {S α E : ℝ} (hS : 0 < S) (hSα : S < α) (hE : 0 < E) :
    E < cdtMuHol S α E := by
  unfold cdtMuHol
  obtain ⟨hd_pos, hd_lt⟩ := cdtMuHol_denom_mem_Ioo hS hSα
  rw [lt_div_iff₀ hd_pos]
  nlinarith

/-- Rationalized-numerator identity for `cdtMuHol`:
for `0 < S ≤ α`, `cdtMuHol S α E = E * (α / S) * (1 + Real.sqrt (1 - S / α))`. -/
theorem cdtMuHol_eq_rationalized {S α E : ℝ} (hS : 0 < S) (hSα : S ≤ α) :
    cdtMuHol S α E = E * (α / S) * (1 + Real.sqrt (1 - S / α)) := by
  unfold cdtMuHol
  have hα : 0 < α := lt_of_lt_of_le hS hSα
  have hnn : 0 ≤ 1 - S / α := by linarith [(div_le_one hα).mpr hSα]
  have hsq : Real.sqrt (1 - S / α) ^ 2 = 1 - S / α := Real.sq_sqrt hnn
  have hprod : (1 - Real.sqrt (1 - S / α)) * (1 + Real.sqrt (1 - S / α)) = S / α := by
    calc (1 - Real.sqrt (1 - S / α)) * (1 + Real.sqrt (1 - S / α))
        = 1 - Real.sqrt (1 - S / α) ^ 2 := by ring
      _ = S / α := by rw [hsq]; ring
  have hd_ne : 1 - Real.sqrt (1 - S / α) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    exact (div_pos hS hα).ne hprod
  rw [div_eq_iff hd_ne]
  symm
  calc E * (α / S) * (1 + Real.sqrt (1 - S / α)) * (1 - Real.sqrt (1 - S / α))
      = E * (α / S) * ((1 - Real.sqrt (1 - S / α)) * (1 + Real.sqrt (1 - S / α))) := by ring
    _ = E * ((α / S) * (S / α)) := by rw [hprod, mul_assoc]
    _ = E := by field_simp [hS.ne', hα.ne']

/-- **Strict Antitone Monotonicity of `cdtMuHol` in the Holonomy Slope `S`:**
If `0 < S₁ < S₂ < α` and `0 < E`, then `cdtMuHol S₂ α E < cdtMuHol S₁ α E`
(sharper denominator bounds increase `S` and strictly decrease `μ_hol`). -/
theorem cdtMuHol_strictAnti_S {S₁ S₂ α E : ℝ}
    (hS₁ : 0 < S₁) (hS₁₂ : S₁ < S₂) (hS₂α : S₂ < α) (hE : 0 < E) :
    cdtMuHol S₂ α E < cdtMuHol S₁ α E := by
  unfold cdtMuHol
  have hα : 0 < α := (hS₁.trans hS₁₂).trans hS₂α
  have hdiv : S₁ / α < S₂ / α := div_lt_div_of_pos_right hS₁₂ hα
  have hsub : 1 - S₂ / α < 1 - S₁ / α := by linarith
  have hnn₂ : 0 ≤ 1 - S₂ / α := (one_sub_div_mem_Ioo (hS₁.trans hS₁₂) hS₂α).1.le
  have hsqrt : Real.sqrt (1 - S₂ / α) < Real.sqrt (1 - S₁ / α) :=
    Real.sqrt_lt_sqrt hnn₂ hsub
  have hden : 1 - Real.sqrt (1 - S₁ / α) < 1 - Real.sqrt (1 - S₂ / α) := by linarith
  have hd₁ : 0 < 1 - Real.sqrt (1 - S₁ / α) :=
    (cdtMuHol_denom_mem_Ioo hS₁ (hS₁₂.trans hS₂α)).1
  exact div_lt_div_of_pos_left hE hd₁ hden

/-- **Strict Isotone Monotonicity of `cdtMuHol` in the Boundary Penalty `α`:**
If `0 < S < α₁ < α₂` and `0 < E`, then `cdtMuHol S α₁ E < cdtMuHol S α₂ E`. -/
theorem cdtMuHol_strictMono_alpha {S α₁ α₂ E : ℝ}
    (hS : 0 < S) (hSα₁ : S < α₁) (hα₁₂ : α₁ < α₂) (hE : 0 < E) :
    cdtMuHol S α₁ E < cdtMuHol S α₂ E := by
  unfold cdtMuHol
  have hα₁ : 0 < α₁ := hS.trans hSα₁
  have hdiv : S / α₂ < S / α₁ := div_lt_div_of_pos_left hS hα₁ hα₁₂
  have hsub : 1 - S / α₁ < 1 - S / α₂ := by linarith
  have hnn₁ : 0 ≤ 1 - S / α₁ := (one_sub_div_mem_Ioo hS hSα₁).1.le
  have hsqrt : Real.sqrt (1 - S / α₁) < Real.sqrt (1 - S / α₂) :=
    Real.sqrt_lt_sqrt hnn₁ hsub
  have hden : 1 - Real.sqrt (1 - S / α₂) < 1 - Real.sqrt (1 - S / α₁) := by linarith
  have hd₂ : 0 < 1 - Real.sqrt (1 - S / α₂) :=
    (cdtMuHol_denom_mem_Ioo hS (hSα₁.trans hα₁₂)).1
  exact div_lt_div_of_pos_left hE hd₂ hden

/-- **Exact Root Equivalence with CDT Theorem 2.6's Linearized Quadratic Holonomy Inequality
(Upper Bound `cdtMuHol S α E < μ`):**
For `0 < S < α` and `0 < E < μ`,
`cdtMuHol S α E < μ ↔ α * (2 * E / μ - (E / μ) ^ 2) < S`. -/
theorem cdtMuHol_lt_iff {S α E μ : ℝ}
    (hS : 0 < S) (hSα : S < α) (hE : 0 < E) (hEμ : E < μ) :
    cdtMuHol S α E < μ ↔ α * (2 * E / μ - (E / μ) ^ 2) < S := by
  unfold cdtMuHol
  have hα : 0 < α := hS.trans hSα
  have hμ : 0 < μ := hE.trans hEμ
  have hd : 0 < 1 - Real.sqrt (1 - S / α) := (cdtMuHol_denom_mem_Ioo hS hSα).1
  have hnn : 0 ≤ 1 - S / α := (one_sub_div_mem_Ioo hS hSα).1.le
  have h1Eμ : 0 < 1 - E / μ := by linarith [(div_lt_one hμ).mpr hEμ]
  rw [div_lt_iff₀ hd, ← div_lt_iff₀' hμ]
  have hsub_iff : E / μ < 1 - Real.sqrt (1 - S / α) ↔ Real.sqrt (1 - S / α) < 1 - E / μ :=
    ⟨fun h => by linarith, fun h => by linarith⟩
  rw [hsub_iff, Real.sqrt_lt' h1Eμ]
  have halg : 1 - S / α < (1 - E / μ) ^ 2 ↔ 2 * E / μ - (E / μ) ^ 2 < S / α := by
    constructor <;> intro h <;> linarith [show (1 - E / μ) ^ 2 = 1 - 2 * E / μ + (E / μ) ^ 2 by ring]
  rw [halg, lt_div_iff₀ hα, mul_comm]

/-- **Exact Root Equivalence with CDT Theorem 2.6's Linearized Quadratic Holonomy Inequality
(Lower Bound `μ < cdtMuHol S α E`):**
For `0 < S < α` and `0 < E < μ`,
`μ < cdtMuHol S α E ↔ S < α * (2 * E / μ - (E / μ) ^ 2)`. -/
theorem lt_cdtMuHol_iff {S α E μ : ℝ}
    (hS : 0 < S) (hSα : S < α) (hE : 0 < E) (hEμ : E < μ) :
    μ < cdtMuHol S α E ↔ S < α * (2 * E / μ - (E / μ) ^ 2) := by
  unfold cdtMuHol
  have hα : 0 < α := hS.trans hSα
  have hμ : 0 < μ := hE.trans hEμ
  have hd : 0 < 1 - Real.sqrt (1 - S / α) := (cdtMuHol_denom_mem_Ioo hS hSα).1
  have hnn : 0 ≤ 1 - S / α := (one_sub_div_mem_Ioo hS hSα).1.le
  have h1Eμ : 0 ≤ 1 - E / μ := by linarith [(div_lt_one hμ).mpr hEμ]
  rw [lt_div_iff₀ hd, ← lt_div_iff₀' hμ]
  have hsub_iff : 1 - Real.sqrt (1 - S / α) < E / μ ↔ 1 - E / μ < Real.sqrt (1 - S / α) :=
    ⟨fun h => by linarith, fun h => by linarith⟩
  rw [hsub_iff, Real.lt_sqrt h1Eμ]
  have halg : (1 - E / μ) ^ 2 < 1 - S / α ↔ S / α < 2 * E / μ - (E / μ) ^ 2 := by
    constructor <;> intro h <;> linarith [show (1 - E / μ) ^ 2 = 1 - 2 * E / μ + (E / μ) ^ 2 by ring]
  rw [halg, div_lt_iff₀ hα, mul_comm]

/-- Polynomial quadratic form of `cdtMuHol_lt_iff`:
for `0 < S < α` and `0 < E < μ`,
`cdtMuHol S α E < μ ↔ 0 < S * μ ^ 2 - 2 * α * E * μ + α * E ^ 2`. -/
theorem cdtMuHol_lt_iff_quad_pos {S α E μ : ℝ}
    (hS : 0 < S) (hSα : S < α) (hE : 0 < E) (hEμ : E < μ) :
    cdtMuHol S α E < μ ↔ 0 < S * μ ^ 2 - 2 * α * E * μ + α * E ^ 2 := by
  have hμ : 0 < μ := hE.trans hEμ
  have hμ2 : 0 < μ ^ 2 := sq_pos_of_pos hμ
  rw [cdtMuHol_lt_iff hS hSα hE hEμ]
  have hid : S * μ ^ 2 - 2 * α * E * μ + α * E ^ 2 =
      (S - α * (2 * E / μ - (E / μ) ^ 2)) * μ ^ 2 := by
    field_simp [hμ.ne']
    ring
  rw [hid]
  exact ⟨fun h => mul_pos (by linarith) hμ2,
    fun h => by linarith [(mul_pos_iff_of_pos_right hμ2).mp h]⟩

/-! ### Certified Rational Enclosures for `koebeConformalL`, `koebePenaltyAlpha`, `log 3`, `log (149/50)` -/

/-- Two-sided Taylor enclosure of `Real.exp x` for `|x| ≤ 1` (from `Real.exp_bound`). -/
theorem exp_mem_of_bound (x : ℝ) (hx : |x| ≤ 1) (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ)) - |x| ^ n * (n.succ / (n.factorial * n))
        ≤ Real.exp x ∧
      Real.exp x ≤ (∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ))
        + |x| ^ n * (n.succ / (n.factorial * n)) := by
  have h := Real.exp_bound hx hn
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- Certified `10^-8` rational enclosure of `Real.sqrt 2`. -/
theorem sqrt_two_mem :
    (141421356 : ℝ) / 10 ^ 8 < Real.sqrt 2 ∧ Real.sqrt 2 < (141421357 : ℝ) / 10 ^ 8 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Helper: `Real.exp (2 * x) = (Real.exp x) ^ 2`. -/
theorem exp_two_mul_eq_sq (x : ℝ) : Real.exp (2 * x) = Real.exp x ^ 2 := by
  rw [two_mul, Real.exp_add, sq]

/-- Certified `10^-6` rational enclosure of `koebeConformalL = log (4 + 2√2)`:
`1921094 / 1000000 < koebeConformalL < 1921095 / 1000000`. -/
theorem koebeConformalL_mem :
    (1921094 : ℝ) / 1000000 < koebeConformalL ∧
      koebeConformalL < (1921095 : ℝ) / 1000000 := by
  unfold koebeConformalL
  obtain ⟨hs1, hs2⟩ := sqrt_two_mem
  have hpos : (0 : ℝ) < 4 + 2 * Real.sqrt 2 := four_add_two_sqrt_two_pos
  constructor
  · rw [Real.lt_log_iff_exp_lt hpos,
      show (1921094 : ℝ) / 1000000 = 2 * (960547 / 1000000) by norm_num,
      exp_two_mul_eq_sq]
    have hexp := (exp_mem_of_bound (960547 / 1000000)
      (by rw [abs_le]; constructor <;> norm_num) 12 (by norm_num)).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
    have h0 : 0 ≤ Real.exp (960547 / 1000000) := (Real.exp_pos _).le
    nlinarith
  · rw [Real.log_lt_iff_lt_exp hpos,
      show (1921095 : ℝ) / 1000000 = 2 * (1921095 / 2000000) by norm_num,
      exp_two_mul_eq_sq]
    have hexp := (exp_mem_of_bound (1921095 / 2000000)
      (by rw [abs_le]; constructor <;> norm_num) 12 (by norm_num)).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
    nlinarith

/-- Certified `10^-7` rational enclosure of `Real.sqrt (4 + 2 * Real.sqrt 2)`:
`26131259 / 10000000 < √(4 + 2√2) < 26131260 / 10000000`. -/
theorem sqrt_four_add_two_sqrt_two_mem :
    (26131259 : ℝ) / 10000000 < Real.sqrt (4 + 2 * Real.sqrt 2) ∧
      Real.sqrt (4 + 2 * Real.sqrt 2) < (26131260 : ℝ) / 10000000 := by
  obtain ⟨hs1, hs2⟩ := sqrt_two_mem
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    linarith
  · rw [Real.sqrt_lt' (by norm_num)]
    linarith

/-- Certified `10^-6` rational enclosure of `koebePenaltyAlpha = 2 * log (√(4 + 2√2) + √2 + 1)`:
`3229781 / 1000000 < koebePenaltyAlpha < 3229782 / 1000000`. -/
theorem koebePenaltyAlpha_mem :
    (3229781 : ℝ) / 1000000 < koebePenaltyAlpha ∧
      koebePenaltyAlpha < (3229782 : ℝ) / 1000000 := by
  unfold koebePenaltyAlpha
  obtain ⟨hs1, hs2⟩ := sqrt_two_mem
  obtain ⟨hr1, hr2⟩ := sqrt_four_add_two_sqrt_two_mem
  set R : ℝ := Real.sqrt (4 + 2 * Real.sqrt 2) + Real.sqrt 2 + 1
  have hRpos : 0 < R := by dsimp only [R]; linarith
  constructor
  · have hlt : (3229781 : ℝ) / 2000000 < Real.log R := by
      rw [Real.lt_log_iff_exp_lt hRpos,
        show (3229781 : ℝ) / 2000000 = 2 * (3229781 / 4000000) by norm_num,
        exp_two_mul_eq_sq]
      have hexp := (exp_mem_of_bound (3229781 / 4000000)
        (by rw [abs_le]; constructor <;> norm_num) 12 (by norm_num)).2
      norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
      have h0 : 0 ≤ Real.exp (3229781 / 4000000) := (Real.exp_pos _).le
      dsimp only [R]
      nlinarith
    linarith
  · have hlt : Real.log R < (3229782 : ℝ) / 2000000 := by
      rw [Real.log_lt_iff_lt_exp hRpos,
        show (3229782 : ℝ) / 2000000 = 2 * (1614891 / 2000000) by norm_num,
        exp_two_mul_eq_sq]
      have hexp := (exp_mem_of_bound (1614891 / 2000000)
        (by rw [abs_le]; constructor <;> norm_num) 12 (by norm_num)).1
      norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
      dsimp only [R]
      nlinarith
    linarith

/-- Certified `10^-6` rational enclosure of `Real.log 3`:
`1098612 / 1000000 < Real.log 3 < 1098613 / 1000000`. -/
theorem log_three_mem :
    (1098612 : ℝ) / 1000000 < Real.log 3 ∧
      Real.log 3 < (1098613 : ℝ) / 1000000 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num),
      show (1098612 : ℝ) / 1000000 = 2 * (549306 / 1000000) by norm_num,
      exp_two_mul_eq_sq]
    have hexp := (exp_mem_of_bound (549306 / 1000000)
      (by rw [abs_le]; constructor <;> norm_num) 11 (by norm_num)).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
    have h0 : 0 ≤ Real.exp (549306 / 1000000) := (Real.exp_pos _).le
    nlinarith
  · rw [Real.log_lt_iff_lt_exp (by norm_num),
      show (1098613 : ℝ) / 1000000 = 2 * (1098613 / 2000000) by norm_num,
      exp_two_mul_eq_sq]
    have hexp := (exp_mem_of_bound (1098613 / 2000000)
      (by rw [abs_le]; constructor <;> norm_num) 11 (by norm_num)).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
    nlinarith

/-- Certified `10^-6` rational enclosure of `Real.log (149 / 50)`:
`1091923 / 1000000 < Real.log (149 / 50) < 1091924 / 1000000`. -/
theorem log_149_div_50_mem :
    (1091923 : ℝ) / 1000000 < Real.log ((149 : ℝ) / 50) ∧
      Real.log ((149 : ℝ) / 50) < (1091924 : ℝ) / 1000000 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num),
      show (1091923 : ℝ) / 1000000 = 2 * (1091923 / 2000000) by norm_num,
      exp_two_mul_eq_sq]
    have hexp := (exp_mem_of_bound (1091923 / 2000000)
      (by rw [abs_le]; constructor <;> norm_num) 11 (by norm_num)).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
    have h0 : 0 ≤ Real.exp (1091923 / 2000000) := (Real.exp_pos _).le
    nlinarith
  · rw [Real.log_lt_iff_lt_exp (by norm_num),
      show (1091924 : ℝ) / 1000000 = 2 * (545962 / 1000000) by norm_num,
      exp_two_mul_eq_sq]
    have hexp := (exp_mem_of_bound (545962 / 1000000)
      (by rw [abs_le]; constructor <;> norm_num) 11 (by norm_num)).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
    nlinarith

/-! ### Three Certified CDT §4 `a = i` (`E = 1 / 2`) Slope-Positivity & Exponent Theorems -/

/-- **1(a). Constant-Free `C = 1` Hanson `3 ^ n` (`τ = (3 / 4) * log 3`) Koebe Slope Positivity:**
`0 < koebeConformalL / 2 - (3 / 4 : ℝ) * Real.log 3`, proved purely algebraically from
`3 ^ 3 = 27 < 24 + 16√2 = (4 + 2√2) ^ 2` (`512 > 9`). -/
theorem koebe_slope_pos_log_three :
    0 < koebeConformalL / 2 - (3 / 4 : ℝ) * Real.log 3 := by
  unfold koebeConformalL
  have h := pi_rank2_log_slope_pos_three
  linarith

/-- **1(b). Certified CDT §4 `a = i` Holonomy Exponent Bound under Constant-Free Hanson `3 ^ n`:**
`cdtMuHol (koebeConformalL / 2 - (3 / 4) * Real.log 3) koebePenaltyAlpha (1 / 2) < 234 / 10`
(`23.3935 < 23.4`). -/
theorem cdt_koebe_muHol_lt_234_div_10_log_three :
    cdtMuHol (koebeConformalL / 2 - (3 / 4 : ℝ) * Real.log 3)
      koebePenaltyAlpha (1 / 2) < (234 : ℝ) / 10 := by
  obtain ⟨hL1, hL2⟩ := koebeConformalL_mem
  obtain ⟨hα1, hα2⟩ := koebePenaltyAlpha_mem
  obtain ⟨hl3_1, hl3_2⟩ := log_three_mem
  rw [cdtMuHol_lt_iff koebe_slope_pos_log_three (by linarith) (by norm_num) (by norm_num)]
  linarith

/-- **2(a). Constant-Free `C = 1` Hanson `(149 / 50) ^ n` (`τ = (3 / 4) * log (149 / 50)`) Koebe
Slope Positivity:**
`0 < koebeConformalL / 2 - (3 / 4 : ℝ) * Real.log (149 / 50)`. -/
theorem koebe_slope_pos_hanson_298 :
    0 < koebeConformalL / 2 - (3 / 4 : ℝ) * Real.log ((149 : ℝ) / 50) := by
  unfold koebeConformalL
  have h := pi_rank2_log_slope_pos_149_div_50
  linarith

/-- **2(b). Sharp PNT-Free CDT §4 `a = i` Holonomy Exponent Bound under Constant-Free `(149 / 50) ^ n`:**
`cdtMuHol (koebeConformalL / 2 - (3 / 4) * Real.log (149 / 50)) koebePenaltyAlpha (1 / 2) < 564 / 25`
(`22.5556 < 22.56 = 564 / 25`). -/
theorem cdt_koebe_muHol_lt_564_div_25_hanson_298 :
    cdtMuHol (koebeConformalL / 2 - (3 / 4 : ℝ) * Real.log ((149 : ℝ) / 50))
      koebePenaltyAlpha (1 / 2) < (564 : ℝ) / 25 := by
  obtain ⟨hL1, hL2⟩ := koebeConformalL_mem
  obtain ⟨hα1, hα2⟩ := koebePenaltyAlpha_mem
  obtain ⟨hl1, hl2⟩ := log_149_div_50_mem
  rw [cdtMuHol_lt_iff koebe_slope_pos_hanson_298 (by linarith) (by norm_num) (by norm_num)]
  linarith

/-- Strict improvement of the `(149 / 50) ^ n` holonomy exponent over the `3 ^ n` exponent. -/
theorem cdt_koebe_muHol_hanson_298_lt_log_three :
    cdtMuHol (koebeConformalL / 2 - (3 / 4 : ℝ) * Real.log ((149 : ℝ) / 50))
      koebePenaltyAlpha (1 / 2) <
    cdtMuHol (koebeConformalL / 2 - (3 / 4 : ℝ) * Real.log 3)
      koebePenaltyAlpha (1 / 2) := by
  obtain ⟨_, hL2⟩ := koebeConformalL_mem
  obtain ⟨hα1, _⟩ := koebePenaltyAlpha_mem
  obtain ⟨hl1, _⟩ := log_149_div_50_mem
  have hlog : Real.log ((149 : ℝ) / 50) < Real.log 3 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  exact cdtMuHol_strictAnti_S koebe_slope_pos_log_three (by linarith) (by linarith) (by norm_num)

/-- **3(a). Unit-`τ` (`τ = 3 / 4`) Koebe Slope Positivity (`100%` PNT-Free Algebraic Parameter):**
`0 < koebeConformalL / 2 - 3 / 4` (`0.210547 > 0`). -/
theorem koebe_slope_pos_unit_tau :
    0 < koebeConformalL / 2 - (3 / 4 : ℝ) := by
  obtain ⟨hL1, _⟩ := koebeConformalL_mem
  linarith

/-- **3(b). Five-Digit Kernel Certification of CDT ICM §3.3's Printed `15.086` (`15.084 < μ < 15.086`):**
`(7542 : ℝ) / 500 < cdtMuHol (koebeConformalL / 2 - 3 / 4) koebePenaltyAlpha (1 / 2)` and
`cdtMuHol (koebeConformalL / 2 - 3 / 4) koebePenaltyAlpha (1 / 2) < (7543 : ℝ) / 500`
(`μ ≈ 15.0857307 ∈ (15.084, 15.086)`), proved with zero `WeakPNT` dependency. -/
theorem cdt_koebe_muHol_in_15084_to_15086 :
    (7542 : ℝ) / 500 <
      cdtMuHol (koebeConformalL / 2 - (3 / 4 : ℝ)) koebePenaltyAlpha (1 / 2) ∧
    cdtMuHol (koebeConformalL / 2 - (3 / 4 : ℝ)) koebePenaltyAlpha (1 / 2) <
      (7543 : ℝ) / 500 := by
  obtain ⟨hL1, hL2⟩ := koebeConformalL_mem
  obtain ⟨hα1, hα2⟩ := koebePenaltyAlpha_mem
  constructor
  · rw [lt_cdtMuHol_iff koebe_slope_pos_unit_tau (by linarith) (by norm_num) (by norm_num)]
    linarith
  · rw [cdtMuHol_lt_iff koebe_slope_pos_unit_tau (by linarith) (by norm_num) (by norm_num)]
    linarith

/-- **3(c). Unit-`τ` Two-Decimal Corollary (`< 1509 / 100 = 15.09`):**
`cdtMuHol (koebeConformalL / 2 - 3 / 4) koebePenaltyAlpha (1 / 2) < 1509 / 100`. -/
theorem cdt_koebe_muHol_lt_1509_div_100_unit_tau :
    cdtMuHol (koebeConformalL / 2 - (3 / 4 : ℝ)) koebePenaltyAlpha (1 / 2) <
      (1509 : ℝ) / 100 := by
  linarith [cdt_koebe_muHol_in_15084_to_15086.2]

/-! ## Part 4: Rank-2 (`m = 2`) Monodromy `ℂ[X]`-Linear Independence & `O3` True-Negative Falsifiers -/

/-- **Unconditional Rank-2 (`m = 2`) `ℂ[X]`-Linear Independence of `{1, cdtComplexH c}` (`Fin 2` Form):**
For every `c : ℂ` and `P : Fin 2 → ℂ[X]`, if
`∑ j : Fin 2, (P j).eval w * cdtComplexH c w ^ (j : ℕ) = 0` on `Metric.ball (0 : ℂ) (1 / 2)`,
then `P 0 = 0` and `P 1 = 0`. -/
theorem cdt_rank2_poly_indep_fin2 (c : ℂ) (P : Fin 2 → ℂ[X])
    (hrel : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2),
      ∑ j : Fin 2, (P j).eval w * cdtComplexH c w ^ (j : ℕ) = 0) :
    ∀ j : Fin 2, P j = 0 :=
  cdtComplexH_poly_indep c P hrel

/-- **Unconditional Rank-2 (`m = 2`) `ℂ[X]`-Linear Independence of `{1, cdtComplexH c}`
(Explicit Pair Form `P₀ + P₁ · H_c = 0 ⇒ P₀ = 0 ∧ P₁ = 0`):**
For every `c : ℂ` and `P₀, P₁ : ℂ[X]`, if `P₀(w) + P₁(w) * cdtComplexH c w = 0` for all
`w ∈ Metric.ball (0 : ℂ) (1 / 2)`, then `P₀ = 0 ∧ P₁ = 0`. -/
theorem cdt_rank2_poly_indep (c : ℂ) (P₀ P₁ : ℂ[X])
    (hrel : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2),
      P₀.eval w + P₁.eval w * cdtComplexH c w = 0) :
    P₀ = 0 ∧ P₁ = 0 := by
  let P : Fin 2 → ℂ[X] := ![P₀, P₁]
  have hsum : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2),
      ∑ j : Fin 2, (P j).eval w * cdtComplexH c w ^ (j : ℕ) = 0 := by
    intro w hw
    rw [Fin.sum_univ_two]
    simpa [P] using hrel w hw
  have hall := cdtComplexH_poly_indep c P hsum
  exact ⟨hall 0, hall 1⟩

/-- Neighborhood-germ form of `cdt_rank2_poly_indep`: on any `U ∈ nhds (0 : ℂ)`,
`P₀(w) + P₁(w) * cdtComplexH c w = 0` for all `w ∈ U` forces `P₀ = 0 ∧ P₁ = 0`. -/
theorem cdt_rank2_poly_indep_of_mem_nhds (c : ℂ) {U : Set ℂ} (hU : U ∈ nhds (0 : ℂ))
    (P₀ P₁ : ℂ[X])
    (hrel : ∀ w ∈ U, P₀.eval w + P₁.eval w * cdtComplexH c w = 0) :
    P₀ = 0 ∧ P₁ = 0 := by
  let P : Fin 2 → ℂ[X] := ![P₀, P₁]
  have hsum : ∀ w ∈ U, ∑ j : Fin 2, (P j).eval w * cdtComplexH c w ^ (j : ℕ) = 0 := by
    intro w hw
    rw [Fin.sum_univ_two]
    simpa [P] using hrel w hw
  have hall := cdtComplexH_poly_indep_of_mem_nhds c hU P hsum
  exact ⟨hall 0, hall 1⟩

/-- Elementary exponential bound `16 < Real.exp 3` (`16 < 2.71828...^3 ≈ 20.0855`). -/
theorem sixteen_lt_exp_three : (16 : ℝ) < Real.exp 3 := by
  have he : (271 : ℝ) / 100 < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have h3 : Real.exp (3 : ℝ) = Real.exp 1 ^ (3 : ℕ) := by
    have hnat : (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 := by norm_num
    rw [hnat, Real.exp_nat_mul]
  rw [h3]
  have hpow : ((271 : ℝ) / 100) ^ (3 : ℕ) < Real.exp 1 ^ (3 : ℕ) := by gcongr
  linarith [show (16 : ℝ) < ((271 : ℝ) / 100) ^ (3 : ℕ) by norm_num]

/-- **O3 True-Negative Witness 1 (`a = -1`, `θ = π` Koebe Slope Failure):**
At `a = -1` (`n_root = 2`, classical `log 2` slit map `ℂ \ ([1, ∞) ∪ (-∞, -1])` where
`L_{a=-1} = log 4`), the rank-2 holonomy slope `L_{a=-1} / 2 - 3 / 4 = log 4 / 2 - 3 / 4` is
**strictly negative** (`≈ -0.05685 < 0`, since `4^2 = 16 < e^3`), proving why `n_root = 2` fails
for `m = 2` with `3 / 4` denominator rate and why `n_root ≥ 4` (`a = i`, `L = log(4 + 2√2)`) is
strictly necessary! -/
theorem o3_koebe_a_neg_one_slope_neg :
    Real.log 4 / 2 - (3 / 4 : ℝ) < 0 := by
  have hlog : Real.log (16 : ℝ) < 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact sixteen_lt_exp_three
  have h16 : Real.log (16 : ℝ) = 2 * Real.log 4 := by
    have hsq : (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [hsq, Real.log_pow]
    norm_num
  linarith

/-- **O3 Witness 1(b) (`a = -1` Slope Failure under PNT-Free `(149 / 50) ^ n` and `3 ^ n` Rates):**
Since `1 < Real.log (149 / 50) < Real.log 3`, the `a = -1` rank-2 slope is even more negative
under `(149 / 50) ^ n` (`≈ -0.1258 < 0`) and `3 ^ n` (`≈ -0.1308 < 0`). -/
theorem o3_koebe_a_neg_one_slope_neg_pnt_free :
    Real.log 4 / 2 - (3 / 4 : ℝ) * Real.log ((149 : ℝ) / 50) < 0 ∧
    Real.log 4 / 2 - (3 / 4 : ℝ) * Real.log 3 < 0 := by
  have h1 : 1 < Real.log ((149 : ℝ) / 50) := by linarith [log_149_div_50_mem.1]
  have h2 : 1 < Real.log 3 := by linarith [log_three_mem.1]
  have hbase := o3_koebe_a_neg_one_slope_neg
  exact ⟨by linarith, by linarith⟩

/-- **O3 True-Negative Witness 2(a) (Sub-Threshold `τ ≥ koebeConformalL / 2` Non-Positivity):**
Whenever the denominator growth rate satisfies `koebeConformalL / 2 ≤ τ`, the net holonomy slope
`S = koebeConformalL / 2 - τ` is non-positive (`S ≤ 0`), failing the positive-slope separation
hypothesis `0 < S` of `cdtMuHol`. -/
theorem o3_subthreshold_tau_slope_nonpos {τ : ℝ} (hτ : koebeConformalL / 2 ≤ τ) :
    koebeConformalL / 2 - τ ≤ 0 := by
  linarith

/-- **O3 Witness 2(b) (Degeneracy of `cdtMuHol` at Zero Slope `S = 0`):**
At `S = 0`, `1 - Real.sqrt (1 - 0 / α) = 0`, so `cdtMuHol 0 α E = 0` (Division by zero in `ℝ`)
and `lt_cdtMuHol_self` (`E < cdtMuHol S α E`) fails for every `E > 0`. -/
theorem o3_cdtMuHol_degenerate_at_zero_slope (α E : ℝ) :
    cdtMuHol 0 α E = 0 ∧ (0 < E → ¬ (E < cdtMuHol 0 α E)) := by
  have h0 : cdtMuHol 0 α E = 0 := by
    unfold cdtMuHol
    simp
  refine ⟨h0, fun hE hlt => ?_⟩
  rw [h0] at hlt
  linarith

/-- **O3 Witness 2(c) (Unrefined Erdős–Chebyshev `4 ^ n` LCM Bound Fails Koebe `a = i` Slope):**
At the unrefined `4 ^ n` LCM base (`τ = (3 / 4) * Real.log 4`), the Koebe `a = i` slope is
strictly negative (`koebeConformalL / 2 - (3 / 4) * Real.log 4 < 0`, since `(4 + 2√2)^2 < 4^3`),
proving that sub-`4` Sylvester–Chebyshev / Hanson LCM bounds (`3 ^ n`, `(149 / 50) ^ n`) are
strictly necessary for PNT-free rank-2 Koebe holonomy! -/
theorem o3_koebe_four_pow_lcm_slope_neg :
    koebeConformalL / 2 - (3 / 4 : ℝ) * Real.log 4 < 0 := by
  unfold koebeConformalL
  have h4 : (4 + 2 * Real.sqrt 2) ^ (2 : ℕ) < (4 : ℝ) ^ (3 : ℕ) :=
    O3_four_base_fails_pi_zeta2_zeta3.1
  have hlog := Real.log_lt_log (by positivity) h4
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  linarith

/-- **Master Wave-10 `R5.13c` CDT Rank-2 (`m = 2`) Koebe `a = i` Holonomy Package:**
Bundles in one kernel-verified theorem:
1. Exact `2 ^ ⌊n / 2⌋` quadratic-pullback clearing `(2 : ℚ) ^ (n / 2) * koebeQuadCoeff n = koebeQuadIntCoeff n`,
2. Exact 3-term binomial recurrence for `koebeQuadCoeff`,
3. Exact `2 ^ ⌊(n - 1) / 2⌋ * lcmUpto n` clearing of `koebeQuadLogCoeff n`,
4. Trigonometric closed forms `koebeConformalL = -2 log(sin(π/8))` and `koebePenaltyAlpha = -2 log(tan(π/16))`,
5. Certified CDT §4 `a = i` holonomy exponent bounds `< 234 / 10` (`3 ^ n`), `< 564 / 25` (`(149 / 50) ^ n`),
   and `∈ (7542 / 500, 7543 / 500)` (`unit-τ`),
6. Unconditional rank-2 `ℂ[X]`-linear independence of `{1, cdtComplexH c}`, and
7. `O3` `a = -1` and `4 ^ n` negative-slope falsifiers. -/
theorem cdt_koebe_rank_two_master_package :
    (∀ n : ℕ, (2 : ℚ) ^ (n / 2) * koebeQuadCoeff n = (koebeQuadIntCoeff n : ℚ)) ∧
    (∀ n : ℕ, 1 ≤ n → (n + 1 : ℚ) * koebeQuadCoeff (n + 1) =
      -(2 * n + 1 : ℚ) * koebeQuadCoeff n + (n : ℚ) * koebeQuadCoeff (n - 1)) ∧
    (∀ n : ℕ, ∃ A : ℤ,
      ((2 ^ ((n - 1) / 2) * lcmUpto n : ℕ) : ℚ) * koebeQuadLogCoeff n = (A : ℚ)) ∧
    (koebeConformalL = -2 * Real.log (Real.sin (Real.pi / 8))) ∧
    (koebePenaltyAlpha = -2 * Real.log (Real.tan (Real.pi / 16))) ∧
    (cdtMuHol (koebeConformalL / 2 - (3 / 4 : ℝ) * Real.log 3)
      koebePenaltyAlpha (1 / 2) < (234 : ℝ) / 10) ∧
    (cdtMuHol (koebeConformalL / 2 - (3 / 4 : ℝ) * Real.log ((149 : ℝ) / 50))
      koebePenaltyAlpha (1 / 2) < (564 : ℝ) / 25) ∧
    ((7542 : ℝ) / 500 <
      cdtMuHol (koebeConformalL / 2 - (3 / 4 : ℝ)) koebePenaltyAlpha (1 / 2) ∧
      cdtMuHol (koebeConformalL / 2 - (3 / 4 : ℝ)) koebePenaltyAlpha (1 / 2) <
        (7543 : ℝ) / 500) ∧
    (∀ (c : ℂ) (P₀ P₁ : ℂ[X]),
      (∀ w ∈ Metric.ball (0 : ℂ) (1 / 2), P₀.eval w + P₁.eval w * cdtComplexH c w = 0) →
        P₀ = 0 ∧ P₁ = 0) ∧
    (Real.log 4 / 2 - (3 / 4 : ℝ) < 0) ∧
    (koebeConformalL / 2 - (3 / 4 : ℝ) * Real.log 4 < 0) :=
  ⟨two_pow_half_mul_koebeQuadCoeff,
   fun _ hn => koebeQuadCoeff_recurrence hn,
   exists_int_two_pow_mul_lcmUpto_mul_koebeQuadLogCoeff,
   koebeConformalL_eq_neg_two_log_sin_pi_div_eight,
   koebePenaltyAlpha_eq_neg_two_log_tan_pi_div_sixteen,
   cdt_koebe_muHol_lt_234_div_10_log_three,
   cdt_koebe_muHol_lt_564_div_25_hanson_298,
   cdt_koebe_muHol_in_15084_to_15086,
   cdt_rank2_poly_indep,
   o3_koebe_a_neg_one_slope_neg,
   o3_koebe_four_pow_lcm_slope_neg⟩

end PiTower.CdtKoebeRankTwoPi
