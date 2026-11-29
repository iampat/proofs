import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.PowerSeries.Derivative
import PiTower.Verified.ChebyshevSubThreeLcm
import PiTower.Verified.HansonConstantFreeLcm
import PiTower.Verified.RiemannZetaThreeAndDstepMeasure
import PiTower.Verified.SzzbPiMeasurePntFree

/-!
# Zeilberger–Zudilin `ZZ(2, 2, 3)` Stage 1: Exact `I_n = a_n + b_n π` Linear Forms,
# `2^{⌊5n/2⌋ - 2}` `2`-Adic Cancellation, Uniform `∀ k : ℕ` Prime-Window Exclusion &
# Degree-15 Creative-Telescoping Recurrence
(`PiTower.Verified.ZudilinZzTwoTwoThreeIntegrality`)

Clean-room, 100% unconditional, Prime-Number-Theorem-free (`C1`+`C2`+`C3`-clean — zero
`Real.irrational_pi`, zero `HermiteLindemann`, zero `hasSum_zeta_two`, zero `WeakPNT`!) Lean 4
Stage-1 formalization of Zeilberger–Zudilin's (`2020`, `arXiv:1912.06345`) contour integral
`ZZ(2, 2, 3)` (`P = 5, u₀ = 1, v₀ = 2, a₀ = 2, a₁ = 2, b = 3`):

$$R_n(t) := \frac{5 \, t^{2n} (t^4 + 6 t^2 + 25)^{2n}}{(25 - t^2)^{3n + 1}}, \qquad
  I_n := \frac{1}{i} \int_{-1 - 2i}^{-1 + 2i} R_n(t) \, dt = a_n + b_n \pi.$$

1. **Exact `t ↔ u ↔ w ↔ s` Decomposition, `Complex.slitPlane` Global Antiderivative & 1D-FTC
   Contour Invariance:**
   - Under `t = 10 u - 5`, `w = u(1 - u) = (25 - t²)/100`,
     `R_n(t) = (1/20) * (4 (1 - 4w)(2 - 14w + 25w²)²)^n / w^{3n+1}`, with
     `2 - 14w + 25w² = (5u² - 4u + 1)(5u² - 6u + 2)` vanishing at `t = -1 ± 2i`.
   - Exact rational definitions `zzA n : ℚ` and `zzB n : ℚ` (`zzB n = zzFourB n / 4`) via exact
     Gaussian-integer pair powers `giPow`.
   - Global `HasDerivAt` antiderivative `zzAntideriv n` on the strip `-5 < t.re < 5` proves
     `zz_contour_integral_eq` for ANY smooth curve `γ` in `-5 < Re(t) < 5` from `-1 - 2i` to
     `-1 + 2i`, yielding `zzI n = (zzA n : ℝ) + (zzB n : ℝ) * Real.pi` with zero 2D Cauchy
     theorem.
2. **Exact `2`-Adic Cancellation (`2^{⌊5n/2⌋ - 2} ∣ zzB n` and `2 ∤ (zzA n / 2^{⌊5n/2⌋ - 2}).den`):**
   - From `(5u² - 6u + 2)^{2n}` and `4^n` in `PowerSeries ℤ`, `2^{2n + (n + k)/2} ∣ zzPoleCoeff n k`
     for all `1 ≤ k ≤ 3n + 1`, immediately yielding `(zzB n).den = 1`, `2^{5n/2 - 2} ∣ zzBInt n`
     for all `n ≥ 1`, and `(zzA n).den ∣ lcmUpto (4 * n)` for all `n : ℕ`.
   - Under the Möbius substitution `v = (5 + t) / (5 - t)` (`v₁ = (1 + i)/2`, `1/v₁ = 1 - i`,
     `1/(v₁ + 1) = (3 - i)/5`), pure rational-function 1D-FTC (zero logarithms, zero `π`!) proves
     two exact rational re-expressions of `zzAQuot n` and `zzAPolar n` whose terms have strictly
     odd denominators even after dividing by `2^{5n/2 - 2}` (combining `4^n`, `(2 - 2v + v²)^{2n}`,
     `zzPsPoly^n` Newton-polygon divisibility `2^{(5(4n - M) + 1)/2} ∣ [s^M] zzPsPoly^n`, the
     vanishing `Im((1 ± i)^{4m}) = 0`, and lifting-the-exponent on `(3 - i)^m`!), proving
     `¬ (2 ∣ (zzA n / (2 : ℚ) ^ (5 * n / 2 - 2)).den)` and
     `(zzA n / (2 : ℚ) ^ (5 * n / 2 - 2)).den ∣ lcmUpto (4 * n)` for ALL `n ≥ 1`.
3. **Uniform `∀ k : ℕ` Prime-Window Exclusion `(3n / (3k + 2), 2n / (2k + 1)]` via Frobenius
   Exact Derivative in `ZMod p`:**
   - For EVERY `n ≥ 1`, EVERY `k : ℕ`, and EVERY prime `p > 5` with `(2k + 1) p ≤ 2n` and
     `3n < (3k + 2) p` (equivalently `⌊n/p⌋ = k` and `p/2 ≤ n % p < 2p/3`), the non-`p`-power
     polynomial `H(t) = t^{2r - p} (t⁴ + 6t² + 25)^{2r - p} (25 - t²)^{2p - 3r - 1} ∈ 𝔽_p[t]` is
     strictly odd of degree `≤ 4r - p - 2 < 2p - 1`, so `[t^d] H = 0` whenever `p ∣ (d + 1)`,
     giving an exact polynomial antiderivative `A'(t) = H(t)` in `𝔽_p[t]`.
   - Differentiating Euclidean division by `((25 - t²)^{3k+2})^p` in `𝔽_p[t]` proves
     `(p : ℤ) ∣ (zzQuotPoly n).coeff d` whenever `p ∣ (d + 1)`, while `PowerSeries (ZMod p)`
     differentiation of `g(X)^p * A(10 X - 5)` proves `(p : ℤ) ∣ zzPoleCoeff n m` whenever
     `p ∣ (m - 1)` (including `m = 1 ⇒ p ∣ zzBInt n`!).
   - Whenever `4 * n < p ^ 2`, every denominator `r + 1 ≤ 4n` and `j ≤ 3n` has `v_p ≤ 1`,
     proving `¬ (p ∣ (zzA n).den)` and exact multi-window integer clearing by
     `(lcmUpto (4 * n) / ∏_{k < K} zzWindowProd k n) / 2^{5n/2 - 2}` for EVERY `K : ℕ` (ready
     for Stage 2 `WeakPntSzzbAndPrimeWindow.exists_lcmUpto_div_primeWindows_le_exp`!).
4. **Degree-15 `w`-Coordinate Creative Telescoping, Pure `PowerSeries ℤ` Recurrence &
   `Irrational Real.pi`-Free Non-Vanishing (`zzI_ne_zero_frequently`):**
   - A single degree-15 integer polynomial identity in `w` over any `CommRing R` certifies the
     4-term (`d = 3`) recurrence `∑_{k < 4} zzRecC n k * zzI (n + k) = 0`, the pure `PowerSeries ℤ`
     recurrence for `zzFourB n` / `zzB n` (hence `zzA n` without `Irrational Real.pi`), and
     backward induction from `zzRecC n 0 < 0` and `zzI 0 = Real.pi / 4 > 0` proving
     `∀ N : ℕ, ∃ m ≥ N, zzI m ≠ 0`.
5. **Exact Concrete Forms & O3 Hypothesis-Necessity / Sharpness Witnesses:**
   - Exact forms at `n = 0, 1, 2` (`zzA 1 = 11272 / 3`, `zzB 1 = -1196`,
     `zzA 2 = -6156093056 / 105`, `zzB 2 = 18662336`), proving `5 ∣ (zzA 2).den = 105`,
     sharpness `2^2 ∣ zzBInt 1 ∧ ¬ (2^3 ∣ zzBInt 1)`, sign change `0 < zzI 0`, `zzI 1 < 0`,
     `0 < zzI 2`, and the `n = 11` prime-window witness `¬ (19 ∣ (zzA 11).den)` vs.
     `23 ∣ (zzA 11).den` (via exact mod-23 two-term residue `14 + 14 ≡ 5 ≠ 0 (mod 23)`).

## O5 Novelty & Literature Check (`2026-11-29`)
- **Novelty tag:** `re-formalization` of the Zeilberger–Zudilin (`2020`, `arXiv:1912.06345`)
  `ZZ(2, 2, 3)` linear-form integrality, `2`-adic cancellation, and prime-window exclusion
  (Proposition 1), and **`first formalization`** in Lean 4 inside `PiTower` of a uniform
  `∀ k : ℕ` prime-window exclusion theorem via Frobenius exact derivatives in `ZMod p` (100%
  PNT-free, `C1`+`C2`+`C3`-clean).
- **Evidence class:** `Lean kernel`
- **External / Human Gate:** `no`
-/

namespace PiTower.ZudilinZzTwoTwoThreeIntegrality

open Finset Filter MeasureTheory Complex
open scoped Polynomial PowerSeries ComplexConjugate
open PiTower.ArcsinDenominatorAndS6
open PiTower.ChebyshevLcmBound
open PiTower.ChebyshevSubThreeLcm
open PiTower.HansonConstantFreeLcm
open PiTower.RiemannZetaThreeAndDstepMeasure
open PiTower.SzzbPiMeasurePntFree

/-! ## Section 1: Core Rational Integrand `zzR n t` & `t ↔ u ↔ w ↔ s` Algebraic Identities -/

/-- The Zeilberger–Zudilin `ZZ(2, 2, 3)` rational integrand
`R_n(t) = 5 t^{2n} (t⁴ + 6 t² + 25)^{2n} / (25 - t²)^{3n + 1}`. -/
noncomputable def zzR (n : ℕ) (t : ℂ) : ℂ :=
  5 * (t ^ 2 * (szzbP4 t) ^ 2) ^ n / (szzbQ2 t) ^ (3 * n + 1)

/-- The `w`-polynomial `P_w(w) = (1 - 4w)(2 - 14w + 25w²)²` over `ℤ[X]`. -/
noncomputable def zzPwPoly : Polynomial ℤ :=
  (1 - 4 * Polynomial.X) * (2 - 14 * Polynomial.X + 25 * Polynomial.X ^ 2) ^ 2

/-- The scaled `w`-polynomial `P̂_w(w) = 4 P_w(w) = 4(1 - 4w)(2 - 14w + 25w²)²` over `ℤ[X]`. -/
noncomputable def zzPwHatPoly : Polynomial ℤ :=
  4 * zzPwPoly

/-- The `u`-polynomial `P_u(u) = (2u - 1)² (5u² - 4u + 1)² (5u² - 6u + 2)²` over `ℤ[X]`. -/
noncomputable def zzPuPoly : Polynomial ℤ :=
  (2 * Polynomial.X - 1) ^ 2 * (5 * Polynomial.X ^ 2 - 4 * Polynomial.X + 1) ^ 2 *
    (5 * Polynomial.X ^ 2 - 6 * Polynomial.X + 2) ^ 2

/-- The complementary factor `(2u - 1)² (5u² - 4u + 1)²` in `ℤ[X]`. -/
noncomputable def zzOtherFactor : Polynomial ℤ :=
  (2 * Polynomial.X - 1) ^ 2 * (5 * Polynomial.X ^ 2 - 4 * Polynomial.X + 1) ^ 2

/-- The `s`-polynomial `P_s(s) = (25 - s)((25 - s)² + 6(25 - s) + 25)²` (`s = 25 - t²`) over `ℤ[X]`. -/
noncomputable def zzPsPoly : Polynomial ℤ :=
  Polynomial.C 16000000 - Polynomial.C 2880000 * Polynomial.X +
    Polynomial.C 208000 * Polynomial.X ^ 2 - Polynomial.C 7536 * Polynomial.X ^ 3 +
    Polynomial.C 137 * Polynomial.X ^ 4 - Polynomial.X ^ 5

theorem zzPuPoly_eq_mul_twoAdic :
    zzPuPoly = szzbTwoAdicFactor ^ 2 * zzOtherFactor := by
  unfold zzPuPoly szzbTwoAdicFactor zzOtherFactor
  ring

theorem zzPwPoly_expanded :
    zzPwPoly = 4 - 72 * Polynomial.X + 520 * Polynomial.X ^ 2 - 1884 * Polynomial.X ^ 3 +
      3425 * Polynomial.X ^ 4 - 2500 * Polynomial.X ^ 5 := by
  unfold zzPwPoly
  ring

theorem zzPwHatPoly_expanded :
    zzPwHatPoly = 16 - 288 * Polynomial.X + 2080 * Polynomial.X ^ 2 - 7536 * Polynomial.X ^ 3 +
      13700 * Polynomial.X ^ 4 - 10000 * Polynomial.X ^ 5 := by
  unfold zzPwHatPoly
  rw [zzPwPoly_expanded]
  ring

theorem zzPuPoly_eq_comp_zzPwPoly :
    zzPuPoly = zzPwPoly.comp (Polynomial.X * (1 - Polynomial.X)) := by
  rw [zzPwPoly_expanded]
  unfold zzPuPoly
  simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
    Polynomial.ofNat_comp, Polynomial.X_comp, Polynomial.pow_comp]
  ring

theorem zzPsPoly_comp_100X :
    zzPsPoly.comp (100 * Polynomial.X) = 1000000 * zzPwHatPoly := by
  rw [zzPwHatPoly_expanded]
  unfold zzPsPoly
  simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.X_comp, Polynomial.pow_comp]
  norm_num [Polynomial.C_eq_natCast]
  ring

theorem zzPsPoly_eval_Q2 (t : ℂ) :
    Polynomial.aeval (szzbQ2 t) zzPsPoly = t ^ 2 * (szzbP4 t) ^ 2 := by
  unfold zzPsPoly szzbQ2 szzbP4
  simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, map_ofNat]
  ring

/-- Polynomial identity in `ℤ[X]`: `zzPsPoly.comp (25 - X²) = X² (X⁴ + 6 X² + 25)²`. -/
theorem zzPsPoly_comp_25_sub_X_sq :
    zzPsPoly.comp (Polynomial.C 25 - Polynomial.X ^ 2) =
      Polynomial.X ^ 2 * (Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 + 25) ^ 2 := by
  unfold zzPsPoly
  simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.X_comp, Polynomial.pow_comp]
  norm_num [Polynomial.C_eq_natCast]
  ring

theorem zzPsPoly_natDegree_le : zzPsPoly.natDegree ≤ 5 := by
  unfold zzPsPoly
  compute_degree!

theorem zzPwHatPoly_natDegree_le : zzPwHatPoly.natDegree ≤ 5 := by
  rw [zzPwHatPoly_expanded]
  compute_degree!

theorem zzPwPoly_natDegree_le : zzPwPoly.natDegree ≤ 5 := by
  rw [zzPwPoly_expanded]
  compute_degree!

theorem zzPsPoly_pow_coeff_mul_100_pow (n m : ℕ) :
    (zzPsPoly ^ n).coeff m * 100 ^ m = 100 ^ (3 * n) * (zzPwHatPoly ^ n).coeff m := by
  have hcomp : (zzPsPoly ^ n).comp (100 * Polynomial.X) = 100 ^ (3 * n) * zzPwHatPoly ^ n := by
    rw [Polynomial.pow_comp, zzPsPoly_comp_100X, mul_pow]
    have h100 : (1000000 : Polynomial ℤ) ^ n = 100 ^ (3 * n) := by
      rw [pow_mul]
      norm_num
    rw [h100]
  have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff m) hcomp
  have hlhs : ((zzPsPoly ^ n).comp (100 * Polynomial.X)).coeff m =
      (zzPsPoly ^ n).coeff m * 100 ^ m := by
    have h100X : (100 * Polynomial.X : Polynomial ℤ) = Polynomial.C 100 * Polynomial.X := by simp
    rw [h100X, coeff_comp_C_mul_X_int]
  have hrhs : (100 ^ (3 * n) * zzPwHatPoly ^ n).coeff m =
      100 ^ (3 * n) * (zzPwHatPoly ^ n).coeff m := by
    have hC : (100 : Polynomial ℤ) ^ (3 * n) = Polynomial.C (100 ^ (3 * n)) := by simp
    rw [hC, Polynomial.coeff_C_mul]
  rw [hlhs, hrhs] at hcoeff
  exact hcoeff

theorem zzPsPoly_pow_coeff_eq (n m : ℕ) (hm : m ≤ 3 * n) :
    (zzPsPoly ^ n).coeff m = 100 ^ (3 * n - m) * (zzPwHatPoly ^ n).coeff m := by
  have h := zzPsPoly_pow_coeff_mul_100_pow n m
  have hsplit : (100 : ℤ) ^ (3 * n) = 100 ^ (3 * n - m) * 100 ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  rw [hsplit] at h
  have h0 : (100 : ℤ) ^ m ≠ 0 := by positivity
  exact mul_right_cancel₀ h0 (by linarith)

/-- The integer quotient polynomial
`Q_n(t) = ∑_{j < 2n} 5 * [s^{3n + 1 + j}] P_s(s)^n * (25 - t²)^j ∈ ℤ[t]`. -/
noncomputable def zzQuotPoly (n : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (2 * n),
    Polynomial.C (5 * (zzPsPoly ^ n).coeff (3 * n + 1 + j)) *
      (Polynomial.C 25 - Polynomial.X ^ 2) ^ j

/-- The integer remainder polynomial
`Rem_n(t) = ∑_{m ≤ 3n} 5 * [s^m] P_s(s)^n * (25 - t²)^m ∈ ℤ[t]` (degree `≤ 6n < 6n + 2`). -/
noncomputable def zzRemPoly (n : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (3 * n + 1),
    Polynomial.C (5 * (zzPsPoly ^ n).coeff m) *
      (Polynomial.C 25 - Polynomial.X ^ 2) ^ m

/-- Exact `ℤ[t]` polynomial division identity for `ZZ(2, 2, 3)`:
`5 X^{2n} (X⁴ + 6 X² + 25)^{2n} = zzQuotPoly n * (25 - X²)^{3n + 1} + zzRemPoly n`. -/
theorem zz_poly_div_eq (n : ℕ) :
    Polynomial.C 5 * Polynomial.X ^ (2 * n) *
        (Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 + 25) ^ (2 * n) =
      zzQuotPoly n * (Polynomial.C 25 - Polynomial.X ^ 2) ^ (3 * n + 1) + zzRemPoly n := by
  have hdeg : (zzPsPoly ^ n).natDegree ≤ 5 * n := by
    refine le_trans Polynomial.natDegree_pow_le ?_
    calc n * zzPsPoly.natDegree ≤ n * 5 := Nat.mul_le_mul_left n zzPsPoly_natDegree_le
      _ = 5 * n := Nat.mul_comm n 5
  have hlhs : Polynomial.X ^ (2 * n) * (Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 + 25) ^ (2 * n) =
      (zzPsPoly ^ n).comp (Polynomial.C 25 - Polynomial.X ^ 2) := by
    rw [Polynomial.pow_comp, zzPsPoly_comp_25_sub_X_sq, mul_pow, ← pow_mul, ← pow_mul]
  rw [mul_assoc, hlhs]
  conv_lhs =>
    rw [Polynomial.as_sum_range' (zzPsPoly ^ n) (5 * n + 1) (Nat.lt_succ_of_le hdeg),
      Polynomial.sum_comp]
  have hsplit : 5 * n + 1 = (3 * n + 1) + (2 * n) := by omega
  rw [hsplit, Finset.sum_range_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  rw [add_comm]
  congr 1
  · unfold zzQuotPoly
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, pow_add, map_mul]
    ring
  · unfold zzRemPoly
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, map_mul]
    ring

theorem zzRemPoly_natDegree_le (n : ℕ) : (zzRemPoly n).natDegree ≤ 6 * n := by
  unfold zzRemPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [Finset.mem_range] at hm
  have hdeg : (Polynomial.C (5 * (zzPsPoly ^ n).coeff m) *
      (Polynomial.C 25 - Polynomial.X ^ 2) ^ m).natDegree ≤ 2 * m := by
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans Polynomial.natDegree_pow_le ?_
    have h2 : (Polynomial.C (25 : ℤ) - Polynomial.X ^ 2).natDegree ≤ 2 := by compute_degree!
    nlinarith
  omega

theorem zzQuotPoly_natDegree_lt (n : ℕ) (hn : 1 ≤ n) :
    (zzQuotPoly n).natDegree < 4 * n := by
  have hle : (zzQuotPoly n).natDegree ≤ 4 * n - 1 := by
    unfold zzQuotPoly
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hdeg : (Polynomial.C (5 * (zzPsPoly ^ n).coeff (3 * n + 1 + j)) *
        (Polynomial.C 25 - Polynomial.X ^ 2) ^ j).natDegree ≤ 2 * j := by
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans Polynomial.natDegree_pow_le ?_
      have h2 : (Polynomial.C (25 : ℤ) - Polynomial.X ^ 2).natDegree ≤ 2 := by compute_degree!
      nlinarith
    omega
  omega

theorem zzQuotPoly_zero : zzQuotPoly 0 = 0 := by
  simp [zzQuotPoly]

/-- The integer polar coefficients
`c_{n, k} = ∑_{m = 0}^{3n + 1 - k} ([w^m] P̂_w^n) * C(6n + 1 - 2m - k, 3n - m)`
for `1 ≤ k ≤ 3n + 1`. -/
noncomputable def zzPoleCoeff (n k : ℕ) : ℤ :=
  ∑ m ∈ Finset.range (3 * n + 2 - k),
    (zzPwHatPoly ^ n).coeff m * (Nat.choose (6 * n + 1 - 2 * m - k) (3 * n - m) : ℤ)

/-- `zzFourB n = 4 * b_n = zzPoleCoeff n 1`. -/
noncomputable def zzFourB (n : ℕ) : ℤ := zzPoleCoeff n 1

theorem zzFourB_eq_sum (n : ℕ) :
    zzFourB n = ∑ m ∈ Finset.range (3 * n + 1),
      (zzPwHatPoly ^ n).coeff m * (Nat.choose (6 * n - 2 * m) (3 * n - m) : ℤ) := by
  unfold zzFourB zzPoleCoeff
  have h1 : 3 * n + 2 - 1 = 3 * n + 1 := by omega
  rw [h1]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h2 : 6 * n + 1 - 2 * m - 1 = 6 * n - 2 * m := by omega
  rw [h2]

/-- Exact partial-fraction decomposition of `zzR n t` for any `t : ℂ` with `t ≠ ±5` (`Q₂(t) ≠ 0`). -/
theorem zzR_eq_quot_add_polar (n : ℕ) (t : ℂ) (hQ : szzbQ2 t ≠ 0) :
    let u : ℂ := (5 + t) / 10
    zzR n t =
      Polynomial.aeval t (zzQuotPoly n) +
        (1 / 20 : ℂ) * ∑ k ∈ Finset.Icc 1 (3 * n + 1),
          (zzPoleCoeff n k : ℂ) * (1 / u ^ k + 1 / (1 - u) ^ k) := by
  intro u
  have hQ_eq : szzbQ2 t = 100 * (u * (1 - u)) := by
    simp only [szzbQ2, u]
    ring
  have hu : u ≠ 0 := by
    intro h0; apply hQ; rw [hQ_eq, h0, zero_mul, mul_zero]
  have hu1 : 1 - u ≠ 0 := by
    intro h0; apply hQ; rw [hQ_eq, h0, mul_zero, mul_zero]
  have hdeg : (zzPsPoly ^ n).natDegree ≤ 5 * n := by
    refine le_trans Polynomial.natDegree_pow_le ?_
    calc n * zzPsPoly.natDegree ≤ n * 5 := Nat.mul_le_mul_left n zzPsPoly_natDegree_le
      _ = 5 * n := Nat.mul_comm n 5
  have hexp : (t ^ 2 * (szzbP4 t) ^ 2) ^ n =
      ∑ m ∈ Finset.range (5 * n + 1),
        ((zzPsPoly ^ n).coeff m : ℂ) * (szzbQ2 t) ^ m := by
    rw [← zzPsPoly_eval_Q2 t, ← map_pow]
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    refine Finset.sum_congr rfl fun m _ => by simp
  have hsplit : (∑ m ∈ Finset.range (5 * n + 1),
        ((zzPsPoly ^ n).coeff m : ℂ) * (szzbQ2 t) ^ m) =
      (∑ m ∈ Finset.range (3 * n + 1),
        ((zzPsPoly ^ n).coeff m : ℂ) * (szzbQ2 t) ^ m) +
      (∑ j ∈ Finset.range (2 * n),
        ((zzPsPoly ^ n).coeff (3 * n + 1 + j) : ℂ) * (szzbQ2 t) ^ (3 * n + 1 + j)) := by
    have h1 : 3 * n + 1 + 2 * n = 5 * n + 1 := by omega
    rw [← h1, Finset.sum_range_add]
  unfold zzR
  rw [hexp, hsplit, mul_add, add_div]
  have hquot : 5 * (∑ j ∈ Finset.range (2 * n),
        ((zzPsPoly ^ n).coeff (3 * n + 1 + j) : ℂ) * (szzbQ2 t) ^ (3 * n + 1 + j)) /
        (szzbQ2 t) ^ (3 * n + 1) =
      Polynomial.aeval t (zzQuotPoly n) := by
    rw [Finset.mul_sum, Finset.sum_div]
    unfold zzQuotPoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hQp : (szzbQ2 t) ^ (3 * n + 1) ≠ 0 := pow_ne_zero _ hQ
    rw [pow_add]
    have hcancel : 5 * (((zzPsPoly ^ n).coeff (3 * n + 1 + j) : ℂ) *
          ((szzbQ2 t) ^ (3 * n + 1) * (szzbQ2 t) ^ j)) / (szzbQ2 t) ^ (3 * n + 1) =
        5 * ((zzPsPoly ^ n).coeff (3 * n + 1 + j) : ℂ) * (szzbQ2 t) ^ j := by
      field_simp [hQp]
    rw [hcancel]
    simp [szzbQ2, map_ofNat]
  have hpol : 5 * (∑ m ∈ Finset.range (3 * n + 1),
        ((zzPsPoly ^ n).coeff m : ℂ) * (szzbQ2 t) ^ m) /
        (szzbQ2 t) ^ (3 * n + 1) =
      (1 / 20 : ℂ) * ∑ k ∈ Finset.Icc 1 (3 * n + 1),
        (zzPoleCoeff n k : ℂ) * (1 / u ^ k + 1 / (1 - u) ^ k) := by
    rw [Finset.mul_sum, Finset.sum_div]
    have hterm : ∀ m ∈ Finset.range (3 * n + 1),
        5 * (((zzPsPoly ^ n).coeff m : ℂ) * (szzbQ2 t) ^ m) / (szzbQ2 t) ^ (3 * n + 1) =
        (1 / 20 : ℂ) * (((zzPwHatPoly ^ n).coeff m : ℂ) *
          (1 / (u * (1 - u)) ^ (3 * n + 1 - m))) := by
      intro m hm
      rw [Finset.mem_range] at hm
      have hmle : m ≤ 3 * n := by omega
      have hcoeff : ((zzPsPoly ^ n).coeff m : ℂ) =
          (100 : ℂ) ^ (3 * n - m) * ((zzPwHatPoly ^ n).coeff m : ℂ) := by
        exact_mod_cast zzPsPoly_pow_coeff_eq n m hmle
      rw [hcoeff]
      have hQm : (szzbQ2 t) ^ m ≠ 0 := pow_ne_zero _ hQ
      have hpow_split : (szzbQ2 t) ^ (3 * n + 1) =
          (szzbQ2 t) ^ m * (szzbQ2 t) ^ (3 * n + 1 - m) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [hpow_split]
      have hcancel : 5 * ((100 : ℂ) ^ (3 * n - m) * ((zzPwHatPoly ^ n).coeff m : ℂ) * (szzbQ2 t) ^ m) /
            ((szzbQ2 t) ^ m * (szzbQ2 t) ^ (3 * n + 1 - m)) =
          5 * ((100 : ℂ) ^ (3 * n - m) * ((zzPwHatPoly ^ n).coeff m : ℂ)) /
            (szzbQ2 t) ^ (3 * n + 1 - m) := by
        field_simp [hQm]
      rw [hcancel, hQ_eq, mul_pow]
      have hexp_100 : 3 * n + 1 - m = (3 * n - m) + 1 := by omega
      rw [hexp_100, pow_succ (100 : ℂ) (3 * n - m)]
      have h100ne : (100 : ℂ) ^ (3 * n - m) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hune : (u * (1 - u)) ^ (3 * n - m + 1) ≠ 0 := pow_ne_zero _ (mul_ne_zero hu hu1)
      field_simp [h100ne, hune]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    have hpf : ∀ m ∈ Finset.range (3 * n + 1),
        ((zzPwHatPoly ^ n).coeff m : ℂ) * (1 / (u * (1 - u)) ^ (3 * n + 1 - m)) =
        ∑ k ∈ Finset.Icc 1 (3 * n + 1),
          if k ≤ 3 * n + 1 - m then
            ((zzPwHatPoly ^ n).coeff m : ℂ) *
              (Nat.choose (6 * n + 1 - 2 * m - k) (3 * n - m) : ℂ) *
              (1 / u ^ k + 1 / (1 - u) ^ k)
          else 0 := by
      intro m hm
      rw [Finset.mem_range] at hm
      have hM : 1 ≤ 3 * n + 1 - m := by omega
      rw [inv_mul_one_sub_pow_pf (3 * n + 1 - m) hM u hu hu1, Finset.mul_sum, ← Finset.sum_filter]
      have hfilt : (Finset.Icc 1 (3 * n + 1)).filter (fun k => k ≤ 3 * n + 1 - m) =
          Finset.Icc 1 (3 * n + 1 - m) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfilt]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : 2 * (3 * n + 1 - m) - 1 - k = 6 * n + 1 - 2 * m - k := by omega
      have h2 : 3 * n + 1 - m - 1 = 3 * n - m := by omega
      rw [h1, h2]
      ring
    rw [Finset.sum_congr rfl hpf, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (3 * n + 1)).filter (fun m => k ≤ 3 * n + 1 - m) =
        Finset.range (3 * n + 2 - k) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
    unfold zzPoleCoeff
    push_cast
    rw [Finset.sum_mul]
  rw [hquot, hpol, add_comm]

/-! ## Section 2: Exact `ℚ`-Valued Linear Forms `zzA n`, `zzB n` & Global 1D-FTC Contour Invariance -/

/-- Exact Gaussian-integer multiplication `(a + b i)(c + d i)` on `ℤ × ℤ`. -/
def giMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Exact Gaussian-integer power `(a + b i)^k` on `ℤ × ℤ`. -/
def giPow (a b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => giMul (giPow a b k) (a, b)

theorem giPow_re_im (a b : ℤ) (k : ℕ) :
    ((giPow a b k).1 : ℝ) = (((a : ℂ) + (b : ℂ) * Complex.I) ^ k).re ∧
    ((giPow a b k).2 : ℝ) = (((a : ℂ) + (b : ℂ) * Complex.I) ^ k).im := by
  induction k with
  | zero => simp [giPow]
  | succ k ih =>
    simp only [giPow, giMul, pow_succ, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]
    push_cast
    rw [ih.1, ih.2]
    constructor <;> ring

theorem giPow_cast_complex (a b : ℤ) (k : ℕ) :
    ((giPow a b k).1 : ℂ) + ((giPow a b k).2 : ℂ) * Complex.I =
      ((a : ℂ) + (b : ℂ) * Complex.I) ^ k := by
  have h := giPow_re_im a b k
  apply Complex.ext
  · simp [h.1]
  · simp [h.2]

theorem giPow_add (a b : ℤ) (m n : ℕ) :
    giPow a b (m + n) = giMul (giPow a b m) (giPow a b n) := by
  have hc := giPow_cast_complex a b (m + n)
  have hm := giPow_cast_complex a b m
  have hn := giPow_cast_complex a b n
  rw [pow_add, ← hm, ← hn] at hc
  have hre := congrArg Complex.re hc
  have him := congrArg Complex.im hc
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_add] at hre him
  ext
  · exact_mod_cast hre
  · exact_mod_cast him

theorem giPow_mul_eq (a b : ℤ) (k : ℕ) :
    ((giPow a b k).2 : ℝ) = (((a : ℂ) + (b : ℂ) * Complex.I) ^ k).im :=
  (giPow_re_im a b k).2

/-- Exact rational quotient part `zzAQuot n : ℚ` of `zzA n`. -/
noncomputable def zzAQuot (n : ℕ) : ℚ :=
  ∑ r ∈ Finset.range (4 * n),
    ((zzQuotPoly n).coeff r : ℚ) / ((r + 1 : ℕ) : ℚ) * (2 * ((giPow (-1) 2 (r + 1)).2 : ℚ))

/-- Exact rational polar part `zzAPolar n : ℚ` of `zzA n`. -/
noncomputable def zzAPolar (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.Icc 1 (3 * n),
    (zzPoleCoeff n (j + 1) : ℚ) / (j : ℚ) *
      (-((giPow 2 (-1) j).2 : ℚ) + ((giPow 3 1 j).2 : ℚ) / (2 : ℚ) ^ j)

/-- Exact rational part `a_n : ℚ` of `I_n = a_n + b_n * Real.pi`. -/
noncomputable def zzA (n : ℕ) : ℚ := zzAQuot n + zzAPolar n

/-- Exact rational `π`-coefficient `b_n = zzFourB n / 4 : ℚ`. -/
noncomputable def zzB (n : ℕ) : ℚ := (zzFourB n : ℚ) / 4

/-- Exact integer `π`-coefficient `zzBInt n = zzFourB n / 4 : ℤ` (equals `zzB n` for all `n ≥ 1`). -/
noncomputable def zzBInt (n : ℕ) : ℤ := zzFourB n / 4

/-- Global antiderivative `F_n(t)` of `zzR n t` on the open strip `-5 < t.re < 5`. -/
noncomputable def zzAntideriv (n : ℕ) (t : ℂ) : ℂ :=
  let u : ℂ := (5 + t) / 10
  (∑ r ∈ Finset.range (4 * n),
      ((zzQuotPoly n).coeff r : ℂ) * t ^ (r + 1) / (r + 1 : ℂ)) +
    (1 / 2 : ℂ) * (zzFourB n : ℂ) * (Complex.log u - Complex.log (1 - u)) +
    (1 / 2 : ℂ) * ∑ j ∈ Finset.Icc 1 (3 * n),
      (zzPoleCoeff n (j + 1) : ℂ) *
        (-(1 / (j : ℂ)) * u ^ (-(j : ℤ)) + (1 / (j : ℂ)) * (1 - u) ^ (-(j : ℤ)))

/-- On the open strip `-5 < t.re < 5`, `zzAntideriv n` has complex derivative `zzR n t`. -/
theorem hasDerivAt_zzAntideriv (n : ℕ) {t : ℂ} (hlo : -5 < t.re) (hhi : t.re < 5) :
    HasDerivAt (zzAntideriv n) (zzR n t) t := by
  set u : ℂ := (5 + t) / 10 with hu_def
  have hu_re : 0 < u.re := by simp [hu_def]; linarith
  have hu1_re : 0 < (1 - u).re := by simp [hu_def]; linarith
  have hu_slit : u ∈ Complex.slitPlane := Or.inl hu_re
  have hu1_slit : 1 - u ∈ Complex.slitPlane := Or.inl hu1_re
  have hu_ne : u ≠ 0 := Complex.slitPlane_ne_zero hu_slit
  have hu1_ne : 1 - u ≠ 0 := Complex.slitPlane_ne_zero hu1_slit
  have hQ_ne : szzbQ2 t ≠ 0 := by
    have hQeq : szzbQ2 t = 100 * (u * (1 - u)) := by simp [szzbQ2, hu_def]; ring
    rw [hQeq]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hu_ne hu1_ne)
  have hdu : HasDerivAt (fun z : ℂ => (5 + z) / 10) (1 / 10 : ℂ) t := by
    have h1 : HasDerivAt (fun z : ℂ => (5 : ℂ) + z) 1 t := (hasDerivAt_id t).const_add 5
    simpa using h1.div_const (10 : ℂ)
  have hdu1 : HasDerivAt (fun z : ℂ => 1 - (5 + z) / 10) (-(1 / 10 : ℂ)) t :=
    hdu.const_sub (1 : ℂ)
  -- 1. Quotient polynomial term
  have hd_quot : HasDerivAt
      (fun z : ℂ => ∑ r ∈ Finset.range (4 * n),
        ((zzQuotPoly n).coeff r : ℂ) * z ^ (r + 1) / (r + 1 : ℂ))
      (Polynomial.aeval t (zzQuotPoly n)) t := by
    have hsum : HasDerivAt
        (fun z : ℂ => ∑ r ∈ Finset.range (4 * n),
          ((zzQuotPoly n).coeff r : ℂ) * z ^ (r + 1) / (r + 1 : ℂ))
        (∑ r ∈ Finset.range (4 * n), ((zzQuotPoly n).coeff r : ℂ) * t ^ r) t := by
      refine HasDerivAt.fun_sum fun r _ => ?_
      have hp : HasDerivAt (fun z : ℂ => z ^ (r + 1)) (((r + 1 : ℕ) : ℂ) * t ^ r) t := by
        simpa using hasDerivAt_pow (r + 1) t
      have hm := (hp.const_mul ((zzQuotPoly n).coeff r : ℂ)).div_const (r + 1 : ℂ)
      have hrne : (r + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
      have hval : ((zzQuotPoly n).coeff r : ℂ) * (((r + 1 : ℕ) : ℂ) * t ^ r) / (r + 1 : ℂ) =
          ((zzQuotPoly n).coeff r : ℂ) * t ^ r := by
        push_cast; field_simp [hrne]
      rwa [hval] at hm
    have haeval : (∑ r ∈ Finset.range (4 * n), ((zzQuotPoly n).coeff r : ℂ) * t ^ r) =
        Polynomial.aeval t (zzQuotPoly n) := by
      by_cases hn : n = 0
      · subst hn; simp [zzQuotPoly_zero]
      · have hlt := zzQuotPoly_natDegree_lt n (Nat.one_le_iff_ne_zero.mpr hn)
        rw [Polynomial.aeval_eq_sum_range' hlt]
        refine Finset.sum_congr rfl fun r _ => by simp
    rwa [haeval] at hsum
  -- 2. Log term (k = 1)
  have hd_log : HasDerivAt
      (fun z : ℂ => (1 / 2 : ℂ) * (zzFourB n : ℂ) *
        (Complex.log ((5 + z) / 10) - Complex.log (1 - (5 + z) / 10)))
      ((1 / 20 : ℂ) * (zzFourB n : ℂ) * (1 / u + 1 / (1 - u))) t := by
    have h1 : HasDerivAt (fun z : ℂ => Complex.log ((5 + z) / 10)) ((1 / 10 : ℂ) / u) t :=
      hdu.clog hu_slit
    have h2 : HasDerivAt (fun z : ℂ => Complex.log (1 - (5 + z) / 10)) ((-(1 / 10 : ℂ)) / (1 - u)) t :=
      hdu1.clog hu1_slit
    have h3 := (h1.sub h2).const_mul ((1 / 2 : ℂ) * (zzFourB n : ℂ))
    have hval : (1 / 2 : ℂ) * (zzFourB n : ℂ) *
          ((1 / 10 : ℂ) / u - (-(1 / 10 : ℂ)) / (1 - u)) =
        (1 / 20 : ℂ) * (zzFourB n : ℂ) * (1 / u + 1 / (1 - u)) := by
      field_simp [hu_ne, hu1_ne]; ring
    rwa [hval] at h3
  -- 3. Higher polar terms (k = j + 1, 1 ≤ j ≤ 3n)
  have hd_pol : HasDerivAt
      (fun z : ℂ => (1 / 2 : ℂ) * ∑ j ∈ Finset.Icc 1 (3 * n),
        (zzPoleCoeff n (j + 1) : ℂ) *
          (-(1 / (j : ℂ)) * ((5 + z) / 10) ^ (-(j : ℤ)) +
            (1 / (j : ℂ)) * (1 - (5 + z) / 10) ^ (-(j : ℤ))))
      ((1 / 20 : ℂ) * ∑ j ∈ Finset.Icc 1 (3 * n),
        (zzPoleCoeff n (j + 1) : ℂ) * (1 / u ^ (j + 1) + 1 / (1 - u) ^ (j + 1))) t := by
    have hsum : HasDerivAt
        (fun z : ℂ => ∑ j ∈ Finset.Icc 1 (3 * n),
          (zzPoleCoeff n (j + 1) : ℂ) *
            (-(1 / (j : ℂ)) * ((5 + z) / 10) ^ (-(j : ℤ)) +
              (1 / (j : ℂ)) * (1 - (5 + z) / 10) ^ (-(j : ℤ))))
        (∑ j ∈ Finset.Icc 1 (3 * n),
          (1 / 10 : ℂ) * (zzPoleCoeff n (j + 1) : ℂ) *
            (1 / u ^ (j + 1) + 1 / (1 - u) ^ (j + 1))) t := by
      refine HasDerivAt.fun_sum fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hjne : (j : ℂ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
      have hz1 : HasDerivAt (fun z : ℂ => ((5 + z) / 10) ^ (-(j : ℤ)))
          (-(j : ℂ) * (1 / 10 : ℂ) / u ^ (j + 1)) t :=
        hasDerivAt_zpow_neg_nat hdu hu_ne hj.1
      have hz2 : HasDerivAt (fun z : ℂ => (1 - (5 + z) / 10) ^ (-(j : ℤ)))
          (-(j : ℂ) * (-(1 / 10 : ℂ)) / (1 - u) ^ (j + 1)) t :=
        hasDerivAt_zpow_neg_nat hdu1 hu1_ne hj.1
      have hcomb := ((hz1.const_mul (-(1 / (j : ℂ)))).add
        (hz2.const_mul (1 / (j : ℂ)))).const_mul (zzPoleCoeff n (j + 1) : ℂ)
      have hval : (zzPoleCoeff n (j + 1) : ℂ) *
            (-(1 / (j : ℂ)) * (-(j : ℂ) * (1 / 10 : ℂ) / u ^ (j + 1)) +
              1 / (j : ℂ) * (-(j : ℂ) * (-(1 / 10 : ℂ)) / (1 - u) ^ (j + 1))) =
          (1 / 10 : ℂ) * (zzPoleCoeff n (j + 1) : ℂ) *
            (1 / u ^ (j + 1) + 1 / (1 - u) ^ (j + 1)) := by
        field_simp [hjne, pow_ne_zero (j + 1) hu_ne, pow_ne_zero (j + 1) hu1_ne]
      rwa [hval] at hcomb
    have hmul := hsum.const_mul (1 / 2 : ℂ)
    have hval : (1 / 2 : ℂ) * (∑ j ∈ Finset.Icc 1 (3 * n),
          (1 / 10 : ℂ) * (zzPoleCoeff n (j + 1) : ℂ) *
            (1 / u ^ (j + 1) + 1 / (1 - u) ^ (j + 1))) =
        (1 / 20 : ℂ) * ∑ j ∈ Finset.Icc 1 (3 * n),
          (zzPoleCoeff n (j + 1) : ℂ) * (1 / u ^ (j + 1) + 1 / (1 - u) ^ (j + 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rwa [hval] at hmul
  have htot := (hd_quot.add hd_log).add hd_pol
  have hsum_eq : Polynomial.aeval t (zzQuotPoly n) +
        (1 / 20 : ℂ) * (zzFourB n : ℂ) * (1 / u + 1 / (1 - u)) +
        (1 / 20 : ℂ) * ∑ j ∈ Finset.Icc 1 (3 * n),
          (zzPoleCoeff n (j + 1) : ℂ) * (1 / u ^ (j + 1) + 1 / (1 - u) ^ (j + 1)) =
      zzR n t := by
    rw [zzR_eq_quot_add_polar n t hQ_ne]
    have hIcc_split : Finset.Icc 1 (3 * n + 1) = insert 1 (Finset.Icc 2 (3 * n + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc_split, Finset.sum_insert (by simp)]
    have hshift_sum : ∑ k ∈ Finset.Icc 2 (3 * n + 1),
        (zzPoleCoeff n k : ℂ) * (1 / u ^ k + 1 / (1 - u) ^ k) =
        ∑ j ∈ Finset.Icc 1 (3 * n),
          (zzPoleCoeff n (j + 1) : ℂ) * (1 / u ^ (j + 1) + 1 / (1 - u) ^ (j + 1)) := by
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
      · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Icc] at hk1 hk2; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro k hk; rw [Finset.mem_Icc] at hk
        have hk1 : k - 1 + 1 = k := by omega
        rw [hk1]
    rw [hshift_sum]
    simp only [zzFourB, pow_one, hu_def]
    ring
  rw [← hsum_eq]
  exact htot

/-- Straight-segment integral `I_n = ∫_{-2}^2 R_n(-1 + i y) dy` (complex value). -/
noncomputable def zzIComplex (n : ℕ) : ℂ :=
  ∫ y in (-2 : ℝ)..2, zzR n (-1 + Complex.I * (y : ℂ))

/-- Real value of the `ZZ(2, 2, 3)` linear form `I_n = (zzIComplex n).re`. -/
noncomputable def zzI (n : ℕ) : ℝ := (zzIComplex n).re

theorem one_div_one_sub_szzbU1_eq_three_add_I_div_two :
    1 / (1 - szzbU1) = (3 + Complex.I) / 2 := by
  rw [one_div_one_sub_szzbU1_eq]
  apply Complex.ext <;> simp <;> ring

theorem zzAntideriv_endpoint_diff_div_I (n : ℕ) :
    (zzAntideriv n (-1 + 2 * Complex.I) - zzAntideriv n (-1 - 2 * Complex.I)) / Complex.I =
      (((zzA n : ℝ) + (zzB n : ℝ) * Real.pi : ℝ) : ℂ) := by
  have hu1 : (5 + (-1 + 2 * Complex.I)) / 10 = szzbU1 := by unfold szzbU1; ring
  have hu0 : (5 + (-1 - 2 * Complex.I)) / 10 = szzbU0 := by unfold szzbU0; ring
  unfold zzAntideriv
  simp only [hu1, hu0]
  have hsplit :
      (((∑ r ∈ Finset.range (4 * n),
          ((zzQuotPoly n).coeff r : ℂ) * (-1 + 2 * Complex.I) ^ (r + 1) / (r + 1 : ℂ)) +
        (1 / 2 : ℂ) * (zzFourB n : ℂ) * (Complex.log szzbU1 - Complex.log (1 - szzbU1)) +
        (1 / 2 : ℂ) * ∑ j ∈ Finset.Icc 1 (3 * n),
          (zzPoleCoeff n (j + 1) : ℂ) *
            (-(1 / (j : ℂ)) * szzbU1 ^ (-(j : ℤ)) +
              (1 / (j : ℂ)) * (1 - szzbU1) ^ (-(j : ℤ)))) -
      ((∑ r ∈ Finset.range (4 * n),
          ((zzQuotPoly n).coeff r : ℂ) * (-1 - 2 * Complex.I) ^ (r + 1) / (r + 1 : ℂ)) +
        (1 / 2 : ℂ) * (zzFourB n : ℂ) * (Complex.log szzbU0 - Complex.log (1 - szzbU0)) +
        (1 / 2 : ℂ) * ∑ j ∈ Finset.Icc 1 (3 * n),
          (zzPoleCoeff n (j + 1) : ℂ) *
            (-(1 / (j : ℂ)) * szzbU0 ^ (-(j : ℤ)) +
              (1 / (j : ℂ)) * (1 - szzbU0) ^ (-(j : ℤ))))) / Complex.I =
      (∑ r ∈ Finset.range (4 * n),
          ((zzQuotPoly n).coeff r : ℂ) / (r + 1 : ℂ) *
            (((-1 + 2 * Complex.I) ^ (r + 1) - (-1 - 2 * Complex.I) ^ (r + 1)) / Complex.I)) +
      (1 / 2 : ℂ) * (zzFourB n : ℂ) *
        (((Complex.log szzbU1 - Complex.log (1 - szzbU1)) -
          (Complex.log szzbU0 - Complex.log (1 - szzbU0))) / Complex.I) +
      (1 / 2 : ℂ) * ∑ j ∈ Finset.Icc 1 (3 * n),
        (zzPoleCoeff n (j + 1) : ℂ) / (j : ℂ) *
          (-((szzbU1 ^ (-(j : ℤ)) - szzbU0 ^ (-(j : ℤ))) / Complex.I) +
            (((1 - szzbU1) ^ (-(j : ℤ)) - (1 - szzbU0) ^ (-(j : ℤ))) / Complex.I)) := by
    have h1 : ∀ a b c d e f : ℂ, ((a + b + c) - (d + e + f)) / Complex.I =
        (a - d) / Complex.I + (b - e) / Complex.I + (c - f) / Complex.I := fun _ _ _ _ _ _ => by ring
    rw [h1]
    congr 1
    · congr 1
      · rw [← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ => by ring
      · ring
    · rw [← mul_sub, ← Finset.sum_sub_distrib, mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit]
  have hQterm : ∀ r ∈ Finset.range (4 * n),
      ((zzQuotPoly n).coeff r : ℂ) / (r + 1 : ℂ) *
        (((-1 + 2 * Complex.I) ^ (r + 1) - (-1 - 2 * Complex.I) ^ (r + 1)) / Complex.I) =
      ((((zzQuotPoly n).coeff r : ℝ) / ((r + 1 : ℕ) : ℝ) *
        (2 * ((giPow (-1) 2 (r + 1)).2 : ℝ)) : ℝ) : ℂ) := by
    intro r _
    have hconj : (-1 - 2 * Complex.I) ^ (r + 1) = conj ((-1 + 2 * Complex.I) ^ (r + 1)) := by
      rw [map_pow, map_add, map_neg, map_one, map_mul, map_ofNat, Complex.conj_I]; ring
    rw [hconj, sub_conj_div_I]
    have him : ((-1 + 2 * Complex.I) ^ (r + 1)).im = ((giPow (-1) 2 (r + 1)).2 : ℝ) := by
      simpa using (giPow_mul_eq (-1) 2 (r + 1)).symm
    rw [him]
    push_cast; ring
  have hLterm : (1 / 2 : ℂ) * (zzFourB n : ℂ) *
      (((Complex.log szzbU1 - Complex.log (1 - szzbU1)) -
        (Complex.log szzbU0 - Complex.log (1 - szzbU0))) / Complex.I) =
      (((zzB n : ℝ) * Real.pi : ℝ) : ℂ) := by
    rw [szzb_log_endpoint_diff, mul_div_cancel_left₀ _ Complex.I_ne_zero]
    unfold zzB
    push_cast; ring
  have hPterm : (1 / 2 : ℂ) * ∑ j ∈ Finset.Icc 1 (3 * n),
      (zzPoleCoeff n (j + 1) : ℂ) / (j : ℂ) *
        (-((szzbU1 ^ (-(j : ℤ)) - szzbU0 ^ (-(j : ℤ))) / Complex.I) +
          (((1 - szzbU1) ^ (-(j : ℤ)) - (1 - szzbU0) ^ (-(j : ℤ))) / Complex.I)) =
      ((∑ j ∈ Finset.Icc 1 (3 * n),
        (zzPoleCoeff n (j + 1) : ℝ) / (j : ℝ) *
          (-((giPow 2 (-1) j).2 : ℝ) + ((giPow 3 1 j).2 : ℝ) / (2 : ℝ) ^ j) : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    have hz1 : szzbU1 ^ (-(j : ℤ)) = (1 / szzbU1) ^ j := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    have hz0 : szzbU0 ^ (-(j : ℤ)) = conj ((1 / szzbU1) ^ j) := by
      rw [zpow_neg, zpow_natCast, szzbU0_eq_conj_szzbU1, map_pow, map_div₀, map_one, one_div, inv_pow]
    have hw1 : (1 - szzbU1) ^ (-(j : ℤ)) = (1 / (1 - szzbU1)) ^ j := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    have hw0 : (1 - szzbU0) ^ (-(j : ℤ)) = conj ((1 / (1 - szzbU1)) ^ j) := by
      rw [zpow_neg, zpow_natCast, one_sub_szzbU0_eq_conj, map_pow, map_div₀, map_one, one_div, inv_pow]
    rw [hz1, hz0, hw1, hw0, sub_conj_div_I, sub_conj_div_I]
    have him1 : ((1 / szzbU1) ^ j).im = ((giPow 2 (-1) j).2 : ℝ) := by
      rw [one_div_szzbU1_eq]
      have h := (giPow_mul_eq 2 (-1) j).symm
      convert h using 2
      push_cast; ring
    have him2 : ((1 / (1 - szzbU1)) ^ j).im = ((giPow 3 1 j).2 : ℝ) / (2 : ℝ) ^ j := by
      rw [one_div_one_sub_szzbU1_eq_three_add_I_div_two, div_pow]
      have hdiv : (((3 + Complex.I) ^ j) / (2 : ℂ) ^ j).im =
          ((3 + Complex.I) ^ j).im / (2 : ℝ) ^ j := by
        have h2c : ((2 : ℂ) ^ j) = (((2 : ℝ) ^ j : ℝ) : ℂ) := by push_cast; rfl
        rw [h2c, Complex.div_ofReal_im]
      rw [hdiv]
      congr 1
      have h := (giPow_mul_eq 3 1 j).symm
      convert h using 2
      push_cast; ring
    rw [him1, him2]
    push_cast; ring
  rw [Finset.sum_congr rfl hQterm, hLterm, hPterm]
  unfold zzA zzAQuot zzAPolar
  push_cast
  ring

/-- **General 1D-FTC Contour Evaluation Theorem for `ZZ(2, 2, 3)` on `-5 < Re(t) < 5`:**
For ANY smooth curve `γ : ℝ → ℂ` on `[-2, 2]` staying inside `-5 < (γ y).re < 5` with endpoints
`γ (-2) = -1 - 2I` and `γ 2 = -1 + 2I`, `(1 / I) * ∫_{-2}^2 R_n(γ y) * γ'(y) dy = a_n + b_n π`. -/
theorem zz_contour_integral_eq (n : ℕ) (γ γ' : ℝ → ℂ)
    (hstrip : ∀ y ∈ Set.Icc (-2 : ℝ) 2, -5 < (γ y).re ∧ (γ y).re < 5)
    (hderiv : ∀ y ∈ Set.Icc (-2 : ℝ) 2, HasDerivAt γ (γ' y) y)
    (hcont : ContinuousOn γ' (Set.Icc (-2 : ℝ) 2))
    (hlo : γ (-2) = -1 - 2 * Complex.I)
    (hhi : γ 2 = -1 + 2 * Complex.I) :
    (∫ y in (-2 : ℝ)..2, zzR n (γ y) * γ' y) / Complex.I =
      (((zzA n : ℝ) + (zzB n : ℝ) * Real.pi : ℝ) : ℂ) := by
  have hIcc : Set.uIcc (-2 : ℝ) 2 = Set.Icc (-2 : ℝ) 2 := Set.uIcc_of_le (by norm_num)
  have hcont_γ : ContinuousOn γ (Set.Icc (-2 : ℝ) 2) := fun y hy =>
    (hderiv y hy).continuousAt.continuousWithinAt
  have hcomp : ∀ y ∈ Set.uIcc (-2 : ℝ) 2,
      HasDerivAt (fun x => zzAntideriv n (γ x)) (zzR n (γ y) * γ' y) y := by
    intro y hy
    rw [hIcc] at hy
    have hs := hstrip y hy
    exact (hasDerivAt_zzAntideriv n hs.1 hs.2).comp y (hderiv y hy)
  have hcont_R : ContinuousOn (fun y => zzR n (γ y)) (Set.Icc (-2 : ℝ) 2) := by
    have hc2 : ContinuousOn (fun y => (γ y) ^ 2) (Set.Icc (-2 : ℝ) 2) := hcont_γ.pow 2
    have hc4 : ContinuousOn (fun y => (γ y) ^ 4) (Set.Icc (-2 : ℝ) 2) := hcont_γ.pow 4
    have hcP4 : ContinuousOn (fun y => szzbP4 (γ y)) (Set.Icc (-2 : ℝ) 2) :=
      (hc4.add (continuousOn_const.mul hc2)).add continuousOn_const
    have hcNum : ContinuousOn (fun y => 5 * ((γ y) ^ 2 * (szzbP4 (γ y)) ^ 2) ^ n) (Set.Icc (-2 : ℝ) 2) :=
      continuousOn_const.mul ((hc2.mul (hcP4.pow 2)).pow n)
    have hcQ2 : ContinuousOn (fun y => szzbQ2 (γ y)) (Set.Icc (-2 : ℝ) 2) :=
      continuousOn_const.sub hc2
    have hcDen : ContinuousOn (fun y => (szzbQ2 (γ y)) ^ (3 * n + 1)) (Set.Icc (-2 : ℝ) 2) :=
      hcQ2.pow (3 * n + 1)
    refine hcNum.div hcDen fun y hy => ?_
    have hs := hstrip y hy
    have hQne : szzbQ2 (γ y) ≠ 0 := by
      have hfac : szzbQ2 (γ y) = (5 - γ y) * (5 + γ y) := by unfold szzbQ2; ring
      rw [hfac]
      refine mul_ne_zero ?_ ?_
      · intro h0; have := congrArg Complex.re h0; simp at this; linarith
      · intro h0; have := congrArg Complex.re h0; simp at this; linarith
    exact pow_ne_zero _ hQne
  have hint : IntervalIntegrable (fun y => zzR n (γ y) * γ' y) volume (-2) 2 :=
    (hcont_R.mul hcont).intervalIntegrable_of_Icc (by norm_num)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp hint, hhi, hlo]
  exact zzAntideriv_endpoint_diff_div_I n

/-- The straight-segment contour `γ₀(y) = -1 + i y` evaluates to `zzA n + zzB n * π`. -/
theorem zzIComplex_eq (n : ℕ) :
    zzIComplex n = (((zzA n : ℝ) + (zzB n : ℝ) * Real.pi : ℝ) : ℂ) := by
  have h := zz_contour_integral_eq n
    (fun y : ℝ => -1 + Complex.I * (y : ℂ))
    (fun _ : ℝ => Complex.I)
    (fun y _ => by simp; norm_num)
    (fun y _ => by
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
      simpa using (h1.const_mul Complex.I).const_add (-1 : ℂ))
    continuousOn_const
    (by push_cast; ring)
    (by push_cast; ring)
  unfold zzIComplex
  have hmul : (∫ y in (-2 : ℝ)..2, zzR n (-1 + Complex.I * (y : ℂ)) * Complex.I) / Complex.I =
      ∫ y in (-2 : ℝ)..2, zzR n (-1 + Complex.I * (y : ℂ)) := by
    rw [intervalIntegral.integral_mul_const, mul_div_cancel_right₀ _ Complex.I_ne_zero]
  rwa [hmul] at h

/-- **Linear Form Identity:** `zzI n = (zzA n : ℝ) + (zzB n : ℝ) * Real.pi`. -/
theorem zzI_eq (n : ℕ) : zzI n = (zzA n : ℝ) + (zzB n : ℝ) * Real.pi := by
  unfold zzI
  rw [zzIComplex_eq, Complex.ofReal_re]

/-! ## Section 3: `PowerSeries ℤ` Integrality (`zzB n ∈ ℤ`, `2^{5n/2 - 2} ∣ zzB n`, `(zzA n).den ∣ lcmUpto (4n)`) -/

/-- Identification of `zzPoleCoeff n k` with the `PowerSeries ℤ` coefficient of
`4^n * P_u(X)^n * (1 - X)^{-(3n + 1)}`. -/
theorem zzPoleCoeff_eq_powerSeries_coeff (n k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 3 * n + 1) :
    zzPoleCoeff n k =
      PowerSeries.coeff (3 * n + 1 - k)
        (((Polynomial.C ((4 : ℤ) ^ n) * zzPuPoly ^ n : Polynomial ℤ) : PowerSeries ℤ) *
          invOneSub ^ (3 * n + 1)) := by
  have hdeg : (zzPwHatPoly ^ n).natDegree ≤ 5 * n := by
    refine le_trans Polynomial.natDegree_pow_le ?_
    calc n * zzPwHatPoly.natDegree ≤ n * 5 := Nat.mul_le_mul_left n zzPwHatPoly_natDegree_le
      _ = 5 * n := Nat.mul_comm n 5
  have hPu_sum :
      ((Polynomial.C ((4 : ℤ) ^ n) * zzPuPoly ^ n : Polynomial ℤ) : PowerSeries ℤ) =
      ∑ m ∈ Finset.range (5 * n + 1),
        PowerSeries.C ((zzPwHatPoly ^ n).coeff m) *
          PowerSeries.X ^ m * (1 - PowerSeries.X) ^ m := by
    have hpoly : Polynomial.C ((4 : ℤ) ^ n) * zzPuPoly ^ n =
        ∑ m ∈ Finset.range (5 * n + 1),
          Polynomial.C ((zzPwHatPoly ^ n).coeff m) *
            Polynomial.X ^ m * (1 - Polynomial.X) ^ m := by
      have hhat : Polynomial.C ((4 : ℤ) ^ n) * zzPuPoly ^ n =
          (zzPwHatPoly ^ n).comp (Polynomial.X * (1 - Polynomial.X)) := by
        unfold zzPwHatPoly
        rw [mul_pow, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.pow_comp,
          zzPuPoly_eq_comp_zzPwPoly]
        have h4 : (4 : Polynomial ℤ).comp (Polynomial.X * (1 - Polynomial.X)) = Polynomial.C 4 := by
          rw [show (4 : Polynomial ℤ) = Polynomial.C 4 by simp, Polynomial.C_comp]
        rw [h4, ← map_pow]
      rw [hhat]
      conv_lhs => rw [Polynomial.as_sum_range' (zzPwHatPoly ^ n) (5 * n + 1) (Nat.lt_succ_of_le hdeg)]
      rw [Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, mul_pow, mul_assoc]
    change (Polynomial.coeToPowerSeries.ringHom : Polynomial ℤ →+* PowerSeries ℤ)
      (Polynomial.C ((4 : ℤ) ^ n) * zzPuPoly ^ n) = _
    rw [hpoly, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [map_mul, map_pow, map_sub, map_one, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C, Polynomial.coe_X]
  rw [hPu_sum, Finset.sum_mul, map_sum]
  set s := 3 * n + 1 - k with hs_def
  have hs_le : s ≤ 3 * n := by omega
  have hsub : ∀ m ∈ Finset.range (5 * n + 1),
      PowerSeries.coeff s
        (PowerSeries.C ((zzPwHatPoly ^ n).coeff m) * PowerSeries.X ^ m *
          (1 - PowerSeries.X) ^ m * invOneSub ^ (3 * n + 1)) =
      if m ≤ s then
        (zzPwHatPoly ^ n).coeff m * (Nat.choose (6 * n + 1 - 2 * m - k) (3 * n - m) : ℤ)
      else 0 := by
    intro m _
    rw [mul_assoc, mul_assoc, PowerSeries.coeff_C_mul]
    by_cases hms : m ≤ s
    · simp only [hms, ↓reduceIte]
      have hm3n : m ≤ 3 * n := le_trans hms hs_le
      have hcancel : (1 - PowerSeries.X) ^ m * invOneSub ^ (3 * n + 1) =
          invOneSub ^ ((3 * n - m) + 1) := by
        have hsplit : 3 * n + 1 = m + ((3 * n - m) + 1) := by omega
        rw [hsplit, pow_add, ← mul_assoc, ← mul_pow, one_sub_X_mul_invOneSub, one_pow, one_mul]
      rw [hcancel]
      have hshift : PowerSeries.coeff s (PowerSeries.X ^ m * invOneSub ^ ((3 * n - m) + 1)) =
          PowerSeries.coeff (s - m) (invOneSub ^ ((3 * n - m) + 1)) := by
        have hs_eq : s = (s - m) + m := by omega
        conv_lhs => rw [hs_eq, mul_comm, PowerSeries.coeff_mul_X_pow]
      rw [hshift, coeff_invOneSub_pow_succ]
      congr 1
      have harg1 : 3 * n - m + (s - m) = 6 * n + 1 - 2 * m - k := by omega
      have harg2 : Nat.choose (6 * n + 1 - 2 * m - k) (s - m) =
          Nat.choose (6 * n + 1 - 2 * m - k) (3 * n - m) := by
        rw [← Nat.choose_symm (by omega : s - m ≤ 6 * n + 1 - 2 * m - k)]
        congr 1
        omega
      rw [harg1, harg2]
    · simp only [hms, ↓reduceIte]
      have hzero : PowerSeries.coeff s
          (PowerSeries.X ^ m * ((1 - PowerSeries.X) ^ m * invOneSub ^ (3 * n + 1))) = 0 := by
        rw [PowerSeries.coeff_X_pow_mul']
        simp only [hms, ↓reduceIte]
      rw [hzero, mul_zero]
  rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
  have hfilt : (Finset.range (5 * n + 1)).filter (fun m => m ≤ s) =
      Finset.range (3 * n + 2 - k) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt]
  rfl

/-- **Key `2`-Adic Divisibility of `ZZ(2, 2, 3)` Polar Coefficients:**
For every `n : ℕ` and `1 ≤ k ≤ 3 * n + 1`, `2 ^ (2 * n + (n + k) / 2) ∣ zzPoleCoeff n k`. -/
theorem two_pow_dvd_zzPoleCoeff (n k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 3 * n + 1) :
    (2 : ℤ) ^ (2 * n + (n + k) / 2) ∣ zzPoleCoeff n k := by
  rw [zzPoleCoeff_eq_powerSeries_coeff n k hk1 hk2]
  have hfac : ((Polynomial.C ((4 : ℤ) ^ n) * zzPuPoly ^ n : Polynomial ℤ) : PowerSeries ℤ) =
      PowerSeries.C ((2 : ℤ) ^ (2 * n)) *
        (((szzbTwoAdicFactor ^ (2 * n) : Polynomial ℤ) : PowerSeries ℤ) *
          ((zzOtherFactor ^ n : Polynomial ℤ) : PowerSeries ℤ)) := by
    have h4 : (4 : ℤ) ^ n = (2 : ℤ) ^ (2 * n) := by
      rw [pow_mul]; norm_num
    rw [zzPuPoly_eq_mul_twoAdic, mul_pow, ← pow_mul, h4, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_mul]
  rw [hfac, mul_assoc, PowerSeries.coeff_C_mul, pow_add]
  refine mul_dvd_mul_left _ ?_
  rw [mul_assoc, PowerSeries.coeff_mul]
  refine Finset.dvd_sum fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  have hp1_le : p.1 ≤ 3 * n + 1 - k := by omega
  have he : (n + k) / 2 ≤ (2 * (2 * n) - p.1 + 1) / 2 := by omega
  have hdvd : (2 : ℤ) ^ ((2 * (2 * n) - p.1 + 1) / 2) ∣
      PowerSeries.coeff p.1 ((szzbTwoAdicFactor ^ (2 * n) : Polynomial ℤ) : PowerSeries ℤ) := by
    rw [Polynomial.coeff_coe]
    exact two_pow_dvd_coeff_twoAdicFactor_pow (2 * n) p.1
  exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow 2 he) hdvd) _

/-- For all `n : ℕ`, `2 ^ (2 * n + (n + 1) / 2) ∣ zzFourB n`. -/
theorem two_pow_dvd_zzFourB (n : ℕ) :
    (2 : ℤ) ^ (2 * n + (n + 1) / 2) ∣ zzFourB n := by
  simpa [zzFourB] using two_pow_dvd_zzPoleCoeff n 1 le_rfl (by omega)

/-- For all `n ≥ 1`, `4 ∣ zzFourB n` (so `zzB n` is an exact integer!). -/
theorem four_dvd_zzFourB (n : ℕ) (hn : 1 ≤ n) : (4 : ℤ) ∣ zzFourB n := by
  have h := two_pow_dvd_zzFourB n
  exact dvd_trans (by norm_num : (4 : ℤ) ∣ (2 : ℤ) ^ 2)
    (dvd_trans (pow_dvd_pow 2 (by omega : 2 ≤ 2 * n + (n + 1) / 2)) h)

/-- For all `n ≥ 1`, `zzB n = (zzBInt n : ℚ)`. -/
theorem zzB_eq_intCast (n : ℕ) (hn : 1 ≤ n) : zzB n = (zzBInt n : ℚ) := by
  unfold zzB zzBInt
  obtain ⟨m, hm⟩ := four_dvd_zzFourB n hn
  rw [hm]
  have hdiv : (4 * m : ℤ) / 4 = m := Int.mul_ediv_cancel_left m (by norm_num)
  rw [hdiv]
  push_cast
  ring

/-- **Exact Integrality of `zzB n`:** `(zzB n).den = 1` for all `n ≥ 1`. -/
theorem zzB_den_eq_one (n : ℕ) (hn : 1 ≤ n) : (zzB n).den = 1 := by
  rw [zzB_eq_intCast n hn, Rat.den_intCast]

/-- **`2`-Adic Divisibility of `zzBInt n`:**
For all `n ≥ 1`, `2 ^ (5 * n / 2 - 2) ∣ zzBInt n` (in fact `2 ^ (2 * n + (n + 1) / 2 - 2)`!). -/
theorem two_pow_dvd_zzBInt (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℤ) ^ (5 * n / 2 - 2) ∣ zzBInt n := by
  obtain ⟨m, hm⟩ := two_pow_dvd_zzFourB n
  have hexp : 2 * n + (n + 1) / 2 = (2 * n + (n + 1) / 2 - 2) + 2 := by omega
  have h4 : (2 : ℤ) ^ (2 * n + (n + 1) / 2) = 4 * (2 : ℤ) ^ (2 * n + (n + 1) / 2 - 2) := by
    rw [hexp, pow_add]; norm_num; ring
  have hzz : zzBInt n = (2 : ℤ) ^ (2 * n + (n + 1) / 2 - 2) * m := by
    unfold zzBInt
    rw [hm, h4, mul_assoc, Int.mul_ediv_cancel_left _ (by norm_num)]
  rw [hzz]
  exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 5 * n / 2 - 2 ≤ 2 * n + (n + 1) / 2 - 2)) m

/-- Rational phrasing of `2 ^ (5 * n / 2 - 2)` divisibility of `zzB n`. -/
theorem exists_int_zzB_eq_two_pow_mul (n : ℕ) (hn : 1 ≤ n) :
    ∃ B : ℤ, zzB n = ((2 : ℚ) ^ (5 * n / 2 - 2)) * (B : ℚ) := by
  obtain ⟨B, hB⟩ := two_pow_dvd_zzBInt n hn
  refine ⟨B, ?_⟩
  rw [zzB_eq_intCast n hn, hB]
  push_cast
  rfl

/-- `2 ^ (j / 2)` divides both components of `(3 + i)^j` (since `(3 + i)^2 = 2(4 + 3i)`). -/
theorem two_pow_dvd_giPow_three_one (j : ℕ) :
    (2 : ℤ) ^ (j / 2) ∣ (giPow 3 1 j).1 ∧ (2 : ℤ) ^ (j / 2) ∣ (giPow 3 1 j).2 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | _ | j
    · simp [giPow]
    · simp [giPow, giMul]
    · have hstep : giPow 3 1 (j + 2) = giMul (giPow 3 1 j) (giPow 3 1 2) := giPow_add 3 1 j 2
      have hsq : giPow 3 1 2 = (8, 6) := by decide
      rw [hstep, hsq]
      obtain ⟨h1, h2⟩ := ih j (by omega)
      have hexp : (j + 2) / 2 = j / 2 + 1 := by omega
      rw [hexp, pow_succ]
      simp only [giMul]
      constructor
      · have : (giPow 3 1 j).1 * 8 - (giPow 3 1 j).2 * 6 =
            ((giPow 3 1 j).1 * 4 - (giPow 3 1 j).2 * 3) * 2 := by ring
        rw [this]
        exact mul_dvd_mul_right (dvd_sub (dvd_mul_of_dvd_left h1 4) (dvd_mul_of_dvd_left h2 3)) 2
      · have : (giPow 3 1 j).1 * 6 + (giPow 3 1 j).2 * 8 =
            ((giPow 3 1 j).1 * 3 + (giPow 3 1 j).2 * 4) * 2 := by ring
        rw [this]
        exact mul_dvd_mul_right (dvd_add (dvd_mul_of_dvd_left h1 3) (dvd_mul_of_dvd_left h2 4)) 2

/-- For every `n : ℕ` and `1 ≤ j ≤ 3 * n`, `2 ^ j ∣ zzPoleCoeff n (j + 1) * (giPow 3 1 j).2`. -/
theorem two_pow_dvd_zzPoleCoeff_mul_giPow_three_one (n j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ 3 * n) :
    (2 : ℤ) ^ j ∣ zzPoleCoeff n (j + 1) * (giPow 3 1 j).2 := by
  have h1 := two_pow_dvd_zzPoleCoeff n (j + 1) (by omega) (by omega)
  have h2 := (two_pow_dvd_giPow_three_one j).2
  have h1' : (2 : ℤ) ^ ((j + 1) / 2) ∣ zzPoleCoeff n (j + 1) :=
    dvd_trans (pow_dvd_pow 2 (by omega : (j + 1) / 2 ≤ 2 * n + (n + (j + 1)) / 2)) h1
  have hmul := mul_dvd_mul h1' h2
  rw [← pow_add] at hmul
  have hexp : (j + 1) / 2 + j / 2 = j := by omega
  rwa [hexp] at hmul

/-- Helper: if `∃ A : ℤ, (A : ℚ) = (D : ℚ) * q` with `D > 0`, then `q.den ∣ D`. -/
theorem rat_den_dvd_of_exists_int_mul {q : ℚ} {D : ℕ} (h : ∃ A : ℤ, (A : ℚ) = (D : ℚ) * q) :
    q.den ∣ D := by
  obtain ⟨A, hA⟩ := h
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (A : ℚ) * (q.den : ℚ) = (D : ℚ) * (q.num : ℚ) := by
    rw [hA, mul_assoc, Rat.mul_den_eq_num]
  have hint : A * (q.den : ℤ) = (D : ℤ) * q.num := by exact_mod_cast hmul
  have hdvdZ : (q.den : ℤ) ∣ (D : ℤ) * q.num := ⟨A, by linarith⟩
  have hdvdAbs : q.den ∣ D * q.num.natAbs := by
    have h1 : (q.den : ℤ) ∣ ((D * q.num.natAbs : ℕ) : ℤ) := by
      have h2 := dvd_trans hdvdZ (Int.dvd_natAbs.mpr dvd_rfl)
      simpa [Int.natAbs_mul] using h2
    exact Int.natCast_dvd_natCast.mp h1
  exact q.reduced.symm.dvd_of_dvd_mul_right hdvdAbs

/-- **Baseline Integrality of `lcmUpto (4 * n) * zzA n`:**
For EVERY `n : ℕ`, `(lcmUpto (4 * n) : ℚ) * zzA n` is an exact integer (and `(zzA n).den ∣ lcmUpto (4 * n)`). -/
theorem exists_int_lcmUpto_mul_zzA (n : ℕ) :
    ∃ A : ℤ, (A : ℚ) = (lcmUpto (4 * n) : ℚ) * zzA n := by
  unfold zzA zzAQuot zzAPolar
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  have hQ : ∃ A₁ : ℤ, (A₁ : ℚ) = ∑ r ∈ Finset.range (4 * n),
      (lcmUpto (4 * n) : ℚ) *
        (((zzQuotPoly n).coeff r : ℚ) / ((r + 1 : ℕ) : ℚ) *
          (2 * ((giPow (-1) 2 (r + 1)).2 : ℚ))) := by
    have hterm : ∀ r ∈ Finset.range (4 * n),
        ∃ a : ℤ, (a : ℚ) = (lcmUpto (4 * n) : ℚ) *
          (((zzQuotPoly n).coeff r : ℚ) / ((r + 1 : ℕ) : ℚ) *
            (2 * ((giPow (-1) 2 (r + 1)).2 : ℚ))) := by
      intro r hr
      rw [Finset.mem_range] at hr
      obtain ⟨q, hq⟩ := dvd_lcmUpto_of_le (Nat.succ_pos r) (by omega : r + 1 ≤ 4 * n)
      refine ⟨(q : ℤ) * (zzQuotPoly n).coeff r * (2 * (giPow (-1) 2 (r + 1)).2), ?_⟩
      have hqQ : (lcmUpto (4 * n) : ℚ) = ((r + 1 : ℕ) : ℚ) * (q : ℚ) := by exact_mod_cast hq
      have hrne : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [hqQ]
      push_cast
      field_simp [hrne]
    choose f hf using hterm
    refine ⟨∑ r ∈ (Finset.range (4 * n)).attach, f r.1 r.2, ?_⟩
    push_cast
    rw [Finset.sum_congr rfl fun r _ => hf r.1 r.2,
      Finset.sum_attach (Finset.range (4 * n)) (fun r =>
        (lcmUpto (4 * n) : ℚ) *
          (((zzQuotPoly n).coeff r : ℚ) / ((r + 1 : ℕ) : ℚ) *
            (2 * ((giPow (-1) 2 (r + 1)).2 : ℚ))))]
    refine Finset.sum_congr rfl fun r _ => by push_cast; rfl
  have hP : ∃ A₂ : ℤ, (A₂ : ℚ) = ∑ j ∈ Finset.Icc 1 (3 * n),
      (lcmUpto (4 * n) : ℚ) *
        ((zzPoleCoeff n (j + 1) : ℚ) / (j : ℚ) *
          (-((giPow 2 (-1) j).2 : ℚ) + ((giPow 3 1 j).2 : ℚ) / (2 : ℚ) ^ j)) := by
    have hterm : ∀ j ∈ Finset.Icc 1 (3 * n),
        ∃ a : ℤ, (a : ℚ) = (lcmUpto (4 * n) : ℚ) *
          ((zzPoleCoeff n (j + 1) : ℚ) / (j : ℚ) *
            (-((giPow 2 (-1) j).2 : ℚ) + ((giPow 3 1 j).2 : ℚ) / (2 : ℚ) ^ j)) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      obtain ⟨q, hq⟩ := dvd_lcmUpto_of_le hj.1 (by omega : j ≤ 4 * n)
      obtain ⟨m, hm⟩ := two_pow_dvd_zzPoleCoeff_mul_giPow_three_one n j hj.1 hj.2
      refine ⟨(q : ℤ) * (-(zzPoleCoeff n (j + 1) * (giPow 2 (-1) j).2) + m), ?_⟩
      have hqQ : (lcmUpto (4 * n) : ℚ) = (j : ℚ) * (q : ℚ) := by exact_mod_cast hq
      have hmQ : (zzPoleCoeff n (j + 1) : ℚ) * ((giPow 3 1 j).2 : ℚ) = (2 : ℚ) ^ j * (m : ℚ) := by
        exact_mod_cast hm
      have hjne : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
      have h2ne : (2 : ℚ) ^ j ≠ 0 := by positivity
      rw [hqQ]
      push_cast
      calc (q : ℚ) * (-((zzPoleCoeff n (j + 1) : ℚ) * ((giPow 2 (-1) j).2 : ℚ)) + (m : ℚ))
          = (q : ℚ) * (-((zzPoleCoeff n (j + 1) : ℚ) * ((giPow 2 (-1) j).2 : ℚ)) +
              ((zzPoleCoeff n (j + 1) : ℚ) * ((giPow 3 1 j).2 : ℚ)) / (2 : ℚ) ^ j) := by
              rw [hmQ, mul_div_cancel_left₀ _ h2ne]
        _ = (j : ℚ) * (q : ℚ) * ((zzPoleCoeff n (j + 1) : ℚ) / (j : ℚ) *
              (-((giPow 2 (-1) j).2 : ℚ) + ((giPow 3 1 j).2 : ℚ) / (2 : ℚ) ^ j)) := by
              field_simp [hjne, h2ne]
    choose f hf using hterm
    refine ⟨∑ j ∈ (Finset.Icc 1 (3 * n)).attach, f j.1 j.2, ?_⟩
    push_cast
    rw [Finset.sum_congr rfl fun j _ => hf j.1 j.2]
    exact Finset.sum_attach (Finset.Icc 1 (3 * n)) (fun j =>
      (lcmUpto (4 * n) : ℚ) *
        ((zzPoleCoeff n (j + 1) : ℚ) / (j : ℚ) *
          (-((giPow 2 (-1) j).2 : ℚ) + ((giPow 3 1 j).2 : ℚ) / (2 : ℚ) ^ j)))
  obtain ⟨A₁, hA₁⟩ := hQ
  obtain ⟨A₂, hA₂⟩ := hP
  refine ⟨A₁ + A₂, ?_⟩
  rw [Int.cast_add, hA₁, hA₂]

theorem zzA_den_dvd_lcmUpto (n : ℕ) : (zzA n).den ∣ lcmUpto (4 * n) :=
  rat_den_dvd_of_exists_int_mul (exists_int_lcmUpto_mul_zzA n)

/-! ## Section 4: Exact `2`-Adic Cancellation on `zzA n` via the `v = (5 + t)/(5 - t)` Bridge -/

/-- The `v`-coordinate numerator polynomial
`P_v(v) = (v - 1)² (v² - 2v + 2)² (2v² - 2v + 1)² ∈ ℤ[X]`. -/
noncomputable def zzPvPoly : Polynomial ℤ :=
  (Polynomial.X - 1) ^ 2 * (Polynomial.X ^ 2 - 2 * Polynomial.X + 2) ^ 2 *
    (2 * Polynomial.X ^ 2 - 2 * Polynomial.X + 1) ^ 2

/-- The `2`-adic factor `2 - 2 v + v²` of `zzPvPoly`. -/
noncomputable def zzVTwoAdicFactor : Polynomial ℤ :=
  2 - 2 * Polynomial.X + Polynomial.X ^ 2

/-- The complementary factor `(v - 1)² (2v² - 2v + 1)²` of `zzPvPoly`. -/
noncomputable def zzVOtherFactor : Polynomial ℤ :=
  (Polynomial.X - 1) ^ 2 * (2 * Polynomial.X ^ 2 - 2 * Polynomial.X + 1) ^ 2

theorem zzPvPoly_eq_mul_twoAdic :
    zzPvPoly = zzVTwoAdicFactor ^ 2 * zzVOtherFactor := by
  unfold zzPvPoly zzVTwoAdicFactor zzVOtherFactor
  ring

/-- The `v = 0` (and `v = ∞`) polar coefficients `c_j^(v) = ∑_{k=j}^{3n+1} C(k - 2, k - j) * zzPoleCoeff n k`. -/
noncomputable def zzVPole0Coeff (n j : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc j (3 * n + 1),
    (Nat.choose (k - 2) (k - j) : ℤ) * zzPoleCoeff n k

/-- The `v = -1` polar coefficients `d_k` coming from `Q_n(t) * (10 / (v + 1)²)` (`2 ≤ k ≤ 4n`). -/
noncomputable def zzVPoleNeg1Coeff (n k : ℕ) : ℤ :=
  ∑ j ∈ (Finset.range (2 * n)).filter (fun j => j + 2 ≤ k ∧ k ≤ 2 * j + 2),
    (100 : ℤ) ^ (j + 1) * (zzPsPoly ^ n).coeff (3 * n + 1 + j) *
      ((-1 : ℤ) ^ (k - j - 2) * (Nat.choose j (2 * j + 2 - k) : ℤ))

/-- Algebraic re-expansion of the higher polar sum from `u = v / (v + 1)` to `v`. -/
theorem zz_polar_u_eq_v (n : ℕ) (t : ℂ) (h5m : 5 - t ≠ 0) (h5p : 5 + t ≠ 0) :
    let u : ℂ := (5 + t) / 10
    let v : ℂ := (5 + t) / (5 - t)
    (1 / 20 : ℂ) * ∑ k ∈ Finset.Icc 2 (3 * n + 1),
        (zzPoleCoeff n k : ℂ) * (1 / u ^ k + 1 / (1 - u) ^ k) =
      (1 / 2 : ℂ) * (∑ j ∈ Finset.Icc 2 (3 * n + 1),
        (zzVPole0Coeff n j : ℂ) * (1 / v ^ j + v ^ (j - 2))) * (10 / (5 - t) ^ 2) := by
  intro u v
  have hv_ne : v ≠ 0 := div_ne_zero h5p h5m
  have hv1_eq : v + 1 = 10 / (5 - t) := by
    simp only [v]; field_simp [h5m]; ring
  have hv1_ne : v + 1 ≠ 0 := by rw [hv1_eq]; exact div_ne_zero (by norm_num) h5m
  have hu_eq : u = v / (v + 1) := by
    rw [hv1_eq]; simp only [u, v]; field_simp [h5m]
  have h1u_eq : 1 - u = 1 / (v + 1) := by
    rw [hv1_eq]; simp only [u]; field_simp [h5m]; ring
  have h10_eq : (10 / (5 - t) ^ 2 : ℂ) = (v + 1) ^ 2 / 10 := by
    rw [hv1_eq]; field_simp [h5m]
  rw [h10_eq]
  have hterm : ∀ k ∈ Finset.Icc 2 (3 * n + 1),
      (zzPoleCoeff n k : ℂ) * (1 / u ^ k + 1 / (1 - u) ^ k) =
        (zzPoleCoeff n k : ℂ) * ((v + 1) ^ (k - 2) / v ^ k + (v + 1) ^ (k - 2)) * (v + 1) ^ 2 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [h1u_eq, hu_eq, div_pow, one_div_pow, one_div_div, one_div_div]
    have hpow : (v + 1) ^ k = (v + 1) ^ (k - 2) * (v + 1) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hk.1]
    rw [hpow]
    field_simp [pow_ne_zero k hv_ne]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hcomb : (∑ k ∈ Finset.Icc 2 (3 * n + 1),
        (zzPoleCoeff n k : ℂ) * ((v + 1) ^ (k - 2) / v ^ k + (v + 1) ^ (k - 2))) =
      ∑ j ∈ Finset.Icc 2 (3 * n + 1),
        (zzVPole0Coeff n j : ℂ) * (1 / v ^ j + v ^ (j - 2)) := by
    have hexp : ∀ k ∈ Finset.Icc 2 (3 * n + 1),
        (zzPoleCoeff n k : ℂ) * ((v + 1) ^ (k - 2) / v ^ k + (v + 1) ^ (k - 2)) =
        ∑ j ∈ Finset.Icc 2 (3 * n + 1),
          if j ≤ k then
            (Nat.choose (k - 2) (k - j) : ℂ) * (zzPoleCoeff n k : ℂ) * (1 / v ^ j + v ^ (j - 2))
          else 0 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [← Finset.sum_filter]
      have hfilt : (Finset.Icc 2 (3 * n + 1)).filter (fun j => j ≤ k) = Finset.Icc 2 k := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfilt]
      have hbin1 : (v + 1) ^ (k - 2) / v ^ k =
          ∑ j ∈ Finset.Icc 2 k, (Nat.choose (k - 2) (k - j) : ℂ) * (1 / v ^ j) := by
        rw [add_pow, Finset.sum_div]
        refine Finset.sum_bij (fun i _ => k - i) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
        · intro i1 hi1 i2 hi2 h; rw [Finset.mem_range] at hi1 hi2; omega
        · intro j hj; rw [Finset.mem_Icc] at hj
          exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i hi; rw [Finset.mem_range] at hi
          have hsub : k - (k - i) = i := by omega
          rw [hsub, one_pow, mul_one]
          have hvk : v ^ k = v ^ i * v ^ (k - i) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          rw [hvk]
          have hvi : v ^ i ≠ 0 := pow_ne_zero i hv_ne
          have hvki : v ^ (k - i) ≠ 0 := pow_ne_zero (k - i) hv_ne
          field_simp [hvi, hvki]
      have hbin2 : (v + 1) ^ (k - 2) =
          ∑ j ∈ Finset.Icc 2 k, (Nat.choose (k - 2) (k - j) : ℂ) * v ^ (j - 2) := by
        rw [add_pow]
        refine Finset.sum_bij (fun i _ => i + 2) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
        · intro i1 _ i2 _ h; omega
        · intro j hj; rw [Finset.mem_Icc] at hj
          exact ⟨j - 2, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i hi; rw [Finset.mem_range] at hi
          have h1 : i + 2 - 2 = i := by omega
          have h2 : Nat.choose (k - 2) (k - (i + 2)) = Nat.choose (k - 2) i := by
            rw [← Nat.choose_symm (by omega : i ≤ k - 2)]
            congr 1; omega
          rw [h1, h2, one_pow, mul_one, mul_comm]
      rw [hbin1, hbin2, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc 2 (3 * n + 1)).filter (fun k => j ≤ k) = Finset.Icc j (3 * n + 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt]
    unfold zzVPole0Coeff
    push_cast
    rw [Finset.sum_mul]
  rw [hcomb]
  ring

/-- Algebraic re-expansion of `Q_n(t)` as a pole sum at `z = 10 / (5 - t) = v + 1`. -/
theorem zz_quot_eq_v_neg1 (n : ℕ) (t : ℂ) (h5m : 5 - t ≠ 0) :
    let z : ℂ := 10 / (5 - t)
    Polynomial.aeval t (zzQuotPoly n) =
      (1 / 2 : ℂ) * (∑ k ∈ Finset.Icc 2 (4 * n),
        (zzVPoleNeg1Coeff n k : ℂ) / z ^ k) * (10 / (5 - t) ^ 2) := by
  intro z
  have hz_ne : z ≠ 0 := div_ne_zero (by norm_num) h5m
  have h25 : (25 : ℂ) - t ^ 2 = 100 * (z - 1) / z ^ 2 := by
    simp only [z]; field_simp [h5m]; ring
  have h10 : (10 / (5 - t) ^ 2 : ℂ) = z ^ 2 / 10 := by
    simp only [z]; field_simp [h5m]
  rw [h10]
  unfold zzQuotPoly
  rw [map_sum]
  have hterm : ∀ j ∈ Finset.range (2 * n),
      Polynomial.aeval t (Polynomial.C (5 * (zzPsPoly ^ n).coeff (3 * n + 1 + j)) *
        (Polynomial.C 25 - Polynomial.X ^ 2) ^ j) =
      (1 / 20 : ℂ) * z ^ 2 * ∑ k ∈ Finset.Icc 2 (4 * n),
        if j + 2 ≤ k ∧ k ≤ 2 * j + 2 then
          ((100 : ℤ) ^ (j + 1) * (zzPsPoly ^ n).coeff (3 * n + 1 + j) *
            ((-1 : ℤ) ^ (k - j - 2) * (Nat.choose j (2 * j + 2 - k) : ℤ)) : ℂ) / z ^ k
        else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have haev : Polynomial.aeval t (Polynomial.C (5 * (zzPsPoly ^ n).coeff (3 * n + 1 + j)) *
        (Polynomial.C 25 - Polynomial.X ^ 2) ^ j) =
        5 * ((zzPsPoly ^ n).coeff (3 * n + 1 + j) : ℂ) * ((25 : ℂ) - t ^ 2) ^ j := by
      simp [map_ofNat]
    rw [haev, h25, ← Finset.sum_filter]
    have hfilt : (Finset.Icc 2 (4 * n)).filter (fun k => j + 2 ≤ k ∧ k ≤ 2 * j + 2) =
        Finset.Icc (j + 2) (2 * j + 2) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt]
    have hbin : (z - 1) ^ j / z ^ (2 * j + 2) =
        ∑ k ∈ Finset.Icc (j + 2) (2 * j + 2),
          (((-1 : ℤ) ^ (k - j - 2) * (Nat.choose j (2 * j + 2 - k) : ℤ)) : ℂ) / z ^ k := by
      rw [sub_eq_add_neg, add_pow, Finset.sum_div]
      refine Finset.sum_bij (fun i _ => 2 * j + 2 - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
      · intro i1 hi1 i2 hi2 h; rw [Finset.mem_range] at hi1 hi2; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨2 * j + 2 - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi; rw [Finset.mem_range] at hi
        have h1 : 2 * j + 2 - (2 * j + 2 - i) = i := by omega
        have h2 : 2 * j + 2 - i - j - 2 = j - i := by omega
        rw [h1, h2]
        have hpow : z ^ (2 * j + 2) = z ^ i * z ^ (2 * j + 2 - i) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hpow]
        have hzi : z ^ i ≠ 0 := pow_ne_zero i hz_ne
        have hzk : z ^ (2 * j + 2 - i) ≠ 0 := pow_ne_zero (2 * j + 2 - i) hz_ne
        push_cast
        field_simp [hzi, hzk]
    have hdiv : (100 * (z - 1) / z ^ 2) ^ j =
        (100 : ℂ) ^ j * z ^ 2 * ((z - 1) ^ j / z ^ (2 * j + 2)) := by
      rw [div_pow, mul_pow, ← pow_mul, pow_add]
      have hz2j : z ^ (2 * j) ≠ 0 := pow_ne_zero _ hz_ne
      have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz_ne
      field_simp [hz2j, hz2]
    rw [hdiv, hbin, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    rw [pow_succ (100 : ℂ) j]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  have hrhs : (∑ k ∈ Finset.Icc 2 (4 * n), ∑ j ∈ Finset.range (2 * n),
        if j + 2 ≤ k ∧ k ≤ 2 * j + 2 then
          ((100 : ℤ) ^ (j + 1) * (zzPsPoly ^ n).coeff (3 * n + 1 + j) *
            ((-1 : ℤ) ^ (k - j - 2) * (Nat.choose j (2 * j + 2 - k) : ℤ)) : ℂ) / z ^ k
        else 0) =
      ∑ k ∈ Finset.Icc 2 (4 * n), (zzVPoleNeg1Coeff n k : ℂ) / z ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_filter, ← Finset.sum_div]
    congr 1
    unfold zzVPoleNeg1Coeff
    push_cast
    rfl
  rw [hrhs]
  ring

/-- **Pure-Rational Re-Expression of `zzAQuot n` in `v = -1` Pole Form (Zero `π`, Zero `log`!):** -/
theorem zzAQuot_eq_v_form (n : ℕ) :
    zzAQuot n =
      ∑ k ∈ Finset.Icc 2 (4 * n),
        -(zzVPoleNeg1Coeff n k : ℚ) * ((giPow 3 (-1) (k - 1)).2 : ℚ) /
          (((k - 1 : ℕ) : ℚ) * (5 : ℚ) ^ (k - 1)) := by
  let F₁ : ℂ → ℂ := fun t =>
    ∑ r ∈ Finset.range (4 * n),
      ((zzQuotPoly n).coeff r : ℂ) * t ^ (r + 1) / (r + 1 : ℂ)
  let F₂ : ℂ → ℂ := fun t =>
    (1 / 2 : ℂ) * ∑ k ∈ Finset.Icc 2 (4 * n),
      (zzVPoleNeg1Coeff n k : ℂ) * (-(1 / ((k - 1 : ℕ) : ℂ)) * (10 / (5 - t)) ^ (-((k - 1 : ℕ) : ℤ)))
  let γ : ℝ → ℂ := fun y => -1 + Complex.I * (y : ℂ)
  have hγ_deriv : ∀ y : ℝ, HasDerivAt γ Complex.I y := fun y => by
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
    simpa [γ] using (h1.const_mul Complex.I).const_add (-1 : ℂ)
  have h5m : ∀ y : ℝ, 5 - γ y ≠ 0 := fun y h0 => by
    have := congrArg Complex.re h0; simp [γ] at this; norm_num at this
  have hd1 : ∀ y ∈ Set.uIcc (-2 : ℝ) 2,
      HasDerivAt (fun x => F₁ (γ x)) (Polynomial.aeval (γ y) (zzQuotPoly n) * Complex.I) y := by
    intro y _
    have hF1 : HasDerivAt F₁ (Polynomial.aeval (γ y) (zzQuotPoly n)) (γ y) := by
      have hsum : HasDerivAt F₁
          (∑ r ∈ Finset.range (4 * n), ((zzQuotPoly n).coeff r : ℂ) * (γ y) ^ r) (γ y) := by
        refine HasDerivAt.fun_sum fun r _ => ?_
        have hp : HasDerivAt (fun z : ℂ => z ^ (r + 1)) (((r + 1 : ℕ) : ℂ) * (γ y) ^ r) (γ y) := by
          simpa using hasDerivAt_pow (r + 1) (γ y)
        have hm := (hp.const_mul ((zzQuotPoly n).coeff r : ℂ)).div_const (r + 1 : ℂ)
        have hrne : (r + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
        have hval : ((zzQuotPoly n).coeff r : ℂ) * (((r + 1 : ℕ) : ℂ) * (γ y) ^ r) / (r + 1 : ℂ) =
            ((zzQuotPoly n).coeff r : ℂ) * (γ y) ^ r := by
          push_cast; field_simp [hrne]
        rwa [hval] at hm
      have haeval : (∑ r ∈ Finset.range (4 * n), ((zzQuotPoly n).coeff r : ℂ) * (γ y) ^ r) =
          Polynomial.aeval (γ y) (zzQuotPoly n) := by
        by_cases hn : n = 0
        · subst hn; simp [zzQuotPoly_zero]
        · rw [Polynomial.aeval_eq_sum_range' (zzQuotPoly_natDegree_lt n (Nat.one_le_iff_ne_zero.mpr hn))]
          refine Finset.sum_congr rfl fun r _ => by simp
      rwa [haeval] at hsum
    exact hF1.comp y (hγ_deriv y)
  have hd2 : ∀ y ∈ Set.uIcc (-2 : ℝ) 2,
      HasDerivAt (fun x => F₂ (γ x)) (Polynomial.aeval (γ y) (zzQuotPoly n) * Complex.I) y := by
    intro y _
    have hdz : HasDerivAt (fun t : ℂ => (10 : ℂ) / (5 - t)) (10 / (5 - γ y) ^ 2) (γ y) := by
      have hsub : HasDerivAt (fun t : ℂ => (5 : ℂ) - t) (-1 : ℂ) (γ y) :=
        (hasDerivAt_id (γ y)).const_sub 5
      have hdiv := (hasDerivAt_const (γ y) (10 : ℂ)).div hsub (h5m y)
      convert hdiv using 1
      ring
    have hz_ne : (10 : ℂ) / (5 - γ y) ≠ 0 := div_ne_zero (by norm_num) (h5m y)
    have hF2_sum : HasDerivAt
        (fun t : ℂ => ∑ k ∈ Finset.Icc 2 (4 * n),
          (zzVPoleNeg1Coeff n k : ℂ) *
            (-(1 / ((k - 1 : ℕ) : ℂ)) * (10 / (5 - t)) ^ (-((k - 1 : ℕ) : ℤ))))
        (∑ k ∈ Finset.Icc 2 (4 * n),
          (zzVPoleNeg1Coeff n k : ℂ) / (10 / (5 - γ y)) ^ k * (10 / (5 - γ y) ^ 2)) (γ y) := by
      refine HasDerivAt.fun_sum fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      have hk1 : 1 ≤ k - 1 := by omega
      have hkne : ((k - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : k - 1 ≠ 0)
      have hzpow := hasDerivAt_zpow_neg_nat hdz hz_ne hk1
      have hcomb := (hzpow.const_mul (-(1 / ((k - 1 : ℕ) : ℂ)))).const_mul (zzVPoleNeg1Coeff n k : ℂ)
      have hk_eq : k - 1 + 1 = k := by omega
      rw [hk_eq] at hcomb
      have hval : (zzVPoleNeg1Coeff n k : ℂ) *
            (-(1 / ((k - 1 : ℕ) : ℂ)) * (-((k - 1 : ℕ) : ℂ) * (10 / (5 - γ y) ^ 2) /
              (10 / (5 - γ y)) ^ k)) =
          (zzVPoleNeg1Coeff n k : ℂ) / (10 / (5 - γ y)) ^ k * (10 / (5 - γ y) ^ 2) := by
        field_simp [hkne, pow_ne_zero k hz_ne]
      rwa [hval] at hcomb
    have hF2 : HasDerivAt F₂ (Polynomial.aeval (γ y) (zzQuotPoly n)) (γ y) := by
      have hm := hF2_sum.const_mul (1 / 2 : ℂ)
      rw [← Finset.sum_mul, ← mul_assoc] at hm
      rw [zz_quot_eq_v_neg1 n (γ y) (h5m y)]
      exact hm
    exact hF2.comp y (hγ_deriv y)
  have hcont : ContinuousOn (fun y : ℝ => Polynomial.aeval (γ y) (zzQuotPoly n) * Complex.I)
      (Set.Icc (-2 : ℝ) 2) := by
    have hγc : Continuous γ := continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
    exact ((Polynomial.continuous_aeval (zzQuotPoly n)).comp hγc |>.mul continuous_const).continuousOn
  have hint : IntervalIntegrable (fun y : ℝ => Polynomial.aeval (γ y) (zzQuotPoly n) * Complex.I)
      volume (-2) 2 := hcont.intervalIntegrable_of_Icc (by norm_num)
  have heq_int : F₁ (γ 2) - F₁ (γ (-2)) = F₂ (γ 2) - F₂ (γ (-2)) := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hint,
      ← intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hint]
  have hγ2 : γ 2 = -1 + 2 * Complex.I := by simp only [γ]; push_cast; ring
  have hγm2 : γ (-2) = -1 - 2 * Complex.I := by simp only [γ]; push_cast; ring
  rw [hγ2, hγm2] at heq_int
  have hdivI : (F₁ (-1 + 2 * Complex.I) - F₁ (-1 - 2 * Complex.I)) / Complex.I =
      (F₂ (-1 + 2 * Complex.I) - F₂ (-1 - 2 * Complex.I)) / Complex.I :=
    congrArg (· / Complex.I) heq_int
  have hLHS : (F₁ (-1 + 2 * Complex.I) - F₁ (-1 - 2 * Complex.I)) / Complex.I =
      ((zzAQuot n : ℝ) : ℂ) := by
    simp only [F₁, ← Finset.sum_sub_distrib, Finset.sum_div]
    unfold zzAQuot
    push_cast
    refine Finset.sum_congr rfl fun r _ => ?_
    have hconj : (-1 - 2 * Complex.I) ^ (r + 1) = conj ((-1 + 2 * Complex.I) ^ (r + 1)) := by
      rw [map_pow, map_add, map_neg, map_one, map_mul, map_ofNat, Complex.conj_I]; ring
    have him : ((-1 + 2 * Complex.I) ^ (r + 1)).im = ((giPow (-1) 2 (r + 1)).2 : ℝ) := by
      simpa using (giPow_mul_eq (-1) 2 (r + 1)).symm
    have hsub : (((zzQuotPoly n).coeff r : ℂ) * (-1 + 2 * Complex.I) ^ (r + 1) / (r + 1 : ℂ) -
        ((zzQuotPoly n).coeff r : ℂ) * (-1 - 2 * Complex.I) ^ (r + 1) / (r + 1 : ℂ)) / Complex.I =
        ((zzQuotPoly n).coeff r : ℂ) / (r + 1 : ℂ) *
          (((-1 + 2 * Complex.I) ^ (r + 1) - (-1 - 2 * Complex.I) ^ (r + 1)) / Complex.I) := by ring
    rw [hsub, hconj, sub_conj_div_I, him]
    push_cast; ring
  have hRHS : (F₂ (-1 + 2 * Complex.I) - F₂ (-1 - 2 * Complex.I)) / Complex.I =
      (((∑ k ∈ Finset.Icc 2 (4 * n),
        -(zzVPoleNeg1Coeff n k : ℚ) * ((giPow 3 (-1) (k - 1)).2 : ℚ) /
          (((k - 1 : ℕ) : ℚ) * (5 : ℚ) ^ (k - 1)) : ℚ) : ℝ) : ℂ) := by
    have hz1 : (10 : ℂ) / (5 - (-1 + 2 * Complex.I)) = 5 / (3 - Complex.I) := by
      have hne1 : (5 : ℂ) - (-1 + 2 * Complex.I) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; norm_num at this
      have hne2 : (3 - Complex.I : ℂ) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this
      field_simp [hne1, hne2]; ring
    have hz0 : (10 : ℂ) / (5 - (-1 - 2 * Complex.I)) = 5 / (3 + Complex.I) := by
      have hne1 : (5 : ℂ) - (-1 - 2 * Complex.I) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; norm_num at this
      have hne2 : (3 + Complex.I : ℂ) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this
      field_simp [hne1, hne2]; ring
    simp only [F₂, hz1, hz0]
    rw [← mul_sub, ← Finset.sum_sub_distrib, mul_div_assoc, Finset.sum_div, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp1 : ((5 : ℂ) / (3 - Complex.I)) ^ (-((k - 1 : ℕ) : ℤ)) =
        ((3 - Complex.I) / 5) ^ (k - 1) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, inv_div]
    have hp0 : ((5 : ℂ) / (3 + Complex.I)) ^ (-((k - 1 : ℕ) : ℤ)) =
        conj (((3 - Complex.I) / 5) ^ (k - 1)) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, inv_div]
      simp only [map_pow, map_div₀, map_sub, map_ofNat, Complex.conj_I, sub_neg_eq_add]
    have hsplit : (1 / 2 : ℂ) * (((zzVPoleNeg1Coeff n k : ℂ) *
          (-(1 / ((k - 1 : ℕ) : ℂ)) * ((5 : ℂ) / (3 - Complex.I)) ^ (-((k - 1 : ℕ) : ℤ))) -
        (zzVPoleNeg1Coeff n k : ℂ) *
          (-(1 / ((k - 1 : ℕ) : ℂ)) * ((5 : ℂ) / (3 + Complex.I)) ^ (-((k - 1 : ℕ) : ℤ)))) /
        Complex.I) =
      -(1 / 2 : ℂ) * (zzVPoleNeg1Coeff n k : ℂ) / ((k - 1 : ℕ) : ℂ) *
        ((((5 : ℂ) / (3 - Complex.I)) ^ (-((k - 1 : ℕ) : ℤ)) -
          ((5 : ℂ) / (3 + Complex.I)) ^ (-((k - 1 : ℕ) : ℤ))) / Complex.I) := by ring
    rw [hsplit, hp1, hp0, sub_conj_div_I]
    have him : (((3 - Complex.I) / 5) ^ (k - 1)).im =
        ((giPow 3 (-1) (k - 1)).2 : ℝ) / (5 : ℝ) ^ (k - 1) := by
      rw [div_pow]
      have h5c : ((5 : ℂ) ^ (k - 1)) = (((5 : ℝ) ^ (k - 1) : ℝ) : ℂ) := by push_cast; rfl
      rw [h5c, Complex.div_ofReal_im]
      congr 1
      have h := (giPow_mul_eq 3 (-1) (k - 1)).symm
      convert h using 2
      push_cast; ring
    rw [him]
    push_cast; ring
  rw [hLHS, hRHS] at hdivI
  exact_mod_cast hdivI

/-- **Pure-Rational Re-Expression of `zzAPolar n` in `v = 0, ∞` Pole Form (Zero `π`, Zero `log`!):** -/
theorem zzAPolar_eq_v_form (n : ℕ) :
    zzAPolar n =
      ∑ j ∈ Finset.Icc 1 (3 * n),
        (zzVPole0Coeff n (j + 1) : ℚ) / (j : ℚ) *
          (-((giPow 1 (-1) j).2 : ℚ) + ((giPow 1 1 j).2 : ℚ) / (2 : ℚ) ^ j) := by
  let F₁ : ℂ → ℂ := fun t =>
    (1 / 2 : ℂ) * ∑ j ∈ Finset.Icc 1 (3 * n),
      (zzPoleCoeff n (j + 1) : ℂ) *
        (-(1 / (j : ℂ)) * ((5 + t) / 10) ^ (-(j : ℤ)) +
          (1 / (j : ℂ)) * (1 - (5 + t) / 10) ^ (-(j : ℤ)))
  let F₂ : ℂ → ℂ := fun t =>
    (1 / 2 : ℂ) * ∑ j ∈ Finset.Icc 1 (3 * n),
      (zzVPole0Coeff n (j + 1) : ℂ) *
        (-(1 / (j : ℂ)) * ((5 + t) / (5 - t)) ^ (-(j : ℤ)) +
          (1 / (j : ℂ)) * ((5 + t) / (5 - t)) ^ j)
  let γ : ℝ → ℂ := fun y => -1 + Complex.I * (y : ℂ)
  let g : ℂ → ℂ := fun t =>
    (1 / 20 : ℂ) * ∑ k ∈ Finset.Icc 2 (3 * n + 1),
      (zzPoleCoeff n k : ℂ) * (1 / ((5 + t) / 10) ^ k + 1 / (1 - (5 + t) / 10) ^ k)
  have hγ_deriv : ∀ y : ℝ, HasDerivAt γ Complex.I y := fun y => by
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
    simpa [γ] using (h1.const_mul Complex.I).const_add (-1 : ℂ)
  have h5m : ∀ y : ℝ, 5 - γ y ≠ 0 := fun y h0 => by
    have := congrArg Complex.re h0; simp [γ] at this; norm_num at this
  have h5p : ∀ y : ℝ, 5 + γ y ≠ 0 := fun y h0 => by
    have := congrArg Complex.re h0; simp [γ] at this; norm_num at this
  have hshift : ∀ (f : ℕ → ℂ),
      ∑ k ∈ Finset.Icc 2 (3 * n + 1), f k = ∑ j ∈ Finset.Icc 1 (3 * n), f (j + 1) := by
    intro f
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Icc] at hk1 hk2; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro k hk; rw [Finset.mem_Icc] at hk; congr 1; omega
  have hd1 : ∀ y ∈ Set.uIcc (-2 : ℝ) 2, HasDerivAt (fun x => F₁ (γ x)) (g (γ y) * Complex.I) y := by
    intro y _
    set u : ℂ := (5 + γ y) / 10 with hu_def
    have hu_ne : u ≠ 0 := div_ne_zero (h5p y) (by norm_num)
    have hu1_ne : 1 - u ≠ 0 := by
      have : 1 - u = (5 - γ y) / 10 := by simp only [hu_def]; ring
      rw [this]; exact div_ne_zero (h5m y) (by norm_num)
    have hdu : HasDerivAt (fun z : ℂ => (5 + z) / 10) (1 / 10 : ℂ) (γ y) := by
      simpa using ((hasDerivAt_id (γ y)).const_add 5).div_const (10 : ℂ)
    have hdu1 : HasDerivAt (fun z : ℂ => 1 - (5 + z) / 10) (-(1 / 10 : ℂ)) (γ y) :=
      hdu.const_sub (1 : ℂ)
    have hsum : HasDerivAt
        (fun z : ℂ => ∑ j ∈ Finset.Icc 1 (3 * n),
          (zzPoleCoeff n (j + 1) : ℂ) *
            (-(1 / (j : ℂ)) * ((5 + z) / 10) ^ (-(j : ℤ)) +
              (1 / (j : ℂ)) * (1 - (5 + z) / 10) ^ (-(j : ℤ))))
        (∑ j ∈ Finset.Icc 1 (3 * n),
          (1 / 10 : ℂ) * (zzPoleCoeff n (j + 1) : ℂ) *
            (1 / u ^ (j + 1) + 1 / (1 - u) ^ (j + 1))) (γ y) := by
      refine HasDerivAt.fun_sum fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hjne : (j : ℂ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
      have hz1 := hasDerivAt_zpow_neg_nat hdu hu_ne hj.1
      have hz2 := hasDerivAt_zpow_neg_nat hdu1 hu1_ne hj.1
      have hcomb := ((hz1.const_mul (-(1 / (j : ℂ)))).add
        (hz2.const_mul (1 / (j : ℂ)))).const_mul (zzPoleCoeff n (j + 1) : ℂ)
      have hval : (zzPoleCoeff n (j + 1) : ℂ) *
            (-(1 / (j : ℂ)) * (-(j : ℂ) * (1 / 10 : ℂ) / u ^ (j + 1)) +
              1 / (j : ℂ) * (-(j : ℂ) * (-(1 / 10 : ℂ)) / (1 - u) ^ (j + 1))) =
          (1 / 10 : ℂ) * (zzPoleCoeff n (j + 1) : ℂ) *
            (1 / u ^ (j + 1) + 1 / (1 - u) ^ (j + 1)) := by
        field_simp [hjne, pow_ne_zero (j + 1) hu_ne, pow_ne_zero (j + 1) hu1_ne]
      rwa [hval] at hcomb
    have hF1 : HasDerivAt F₁ (g (γ y)) (γ y) := by
      have hm := hsum.const_mul (1 / 2 : ℂ)
      have hval : (1 / 2 : ℂ) * (∑ j ∈ Finset.Icc 1 (3 * n),
            (1 / 10 : ℂ) * (zzPoleCoeff n (j + 1) : ℂ) *
              (1 / u ^ (j + 1) + 1 / (1 - u) ^ (j + 1))) = g (γ y) := by
        simp only [g, hshift, hu_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rwa [hval] at hm
    exact hF1.comp y (hγ_deriv y)
  have hd2 : ∀ y ∈ Set.uIcc (-2 : ℝ) 2, HasDerivAt (fun x => F₂ (γ x)) (g (γ y) * Complex.I) y := by
    intro y _
    set v : ℂ := (5 + γ y) / (5 - γ y) with hv_def
    have hv_ne : v ≠ 0 := div_ne_zero (h5p y) (h5m y)
    have hdv : HasDerivAt (fun z : ℂ => (5 + z) / (5 - z)) (10 / (5 - γ y) ^ 2) (γ y) := by
      have h1 : HasDerivAt (fun z : ℂ => (5 : ℂ) + z) 1 (γ y) := (hasDerivAt_id (γ y)).const_add 5
      have h2 : HasDerivAt (fun z : ℂ => (5 : ℂ) - z) (-1) (γ y) := (hasDerivAt_id (γ y)).const_sub 5
      convert h1.div h2 (h5m y) using 1
      ring
    have hsum : HasDerivAt
        (fun z : ℂ => ∑ j ∈ Finset.Icc 1 (3 * n),
          (zzVPole0Coeff n (j + 1) : ℂ) *
            (-(1 / (j : ℂ)) * ((5 + z) / (5 - z)) ^ (-(j : ℤ)) +
              (1 / (j : ℂ)) * ((5 + z) / (5 - z)) ^ j))
        (∑ j ∈ Finset.Icc 1 (3 * n),
          (zzVPole0Coeff n (j + 1) : ℂ) * (1 / v ^ (j + 1) + v ^ (j - 1)) * (10 / (5 - γ y) ^ 2))
        (γ y) := by
      refine HasDerivAt.fun_sum fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hjne : (j : ℂ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
      have hz1 := hasDerivAt_zpow_neg_nat hdv hv_ne hj.1
      have hz2 := hdv.pow j
      have hcomb := ((hz1.const_mul (-(1 / (j : ℂ)))).add
        (hz2.const_mul (1 / (j : ℂ)))).const_mul (zzVPole0Coeff n (j + 1) : ℂ)
      have hval : (zzVPole0Coeff n (j + 1) : ℂ) *
            (-(1 / (j : ℂ)) * (-(j : ℂ) * (10 / (5 - γ y) ^ 2) / v ^ (j + 1)) +
              1 / (j : ℂ) * ((j : ℂ) * v ^ (j - 1) * (10 / (5 - γ y) ^ 2))) =
          (zzVPole0Coeff n (j + 1) : ℂ) * (1 / v ^ (j + 1) + v ^ (j - 1)) *
            (10 / (5 - γ y) ^ 2) := by
        field_simp [hjne, pow_ne_zero (j + 1) hv_ne]
      rwa [hval] at hcomb
    have hF2 : HasDerivAt F₂ (g (γ y)) (γ y) := by
      have hm := hsum.const_mul (1 / 2 : ℂ)
      have hval : (1 / 2 : ℂ) * (∑ j ∈ Finset.Icc 1 (3 * n),
            (zzVPole0Coeff n (j + 1) : ℂ) * (1 / v ^ (j + 1) + v ^ (j - 1)) *
              (10 / (5 - γ y) ^ 2)) = g (γ y) := by
        simp only [g]
        rw [zz_polar_u_eq_v n (γ y) (h5m y) (h5p y), ← Finset.sum_mul, ← mul_assoc, hshift]
        simp only [hv_def]
        have hsum_eq : (∑ j ∈ Finset.Icc 1 (3 * n),
              (zzVPole0Coeff n (j + 1) : ℂ) * (1 / ((5 + γ y) / (5 - γ y)) ^ (j + 1) +
                ((5 + γ y) / (5 - γ y)) ^ (j - 1))) =
            ∑ j ∈ Finset.Icc 1 (3 * n),
              (zzVPole0Coeff n (j + 1) : ℂ) * (1 / ((5 + γ y) / (5 - γ y)) ^ (j + 1) +
                ((5 + γ y) / (5 - γ y)) ^ (j + 1 - 2)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : j + 1 - 2 = j - 1 := by omega
          rw [hj]
        rw [hsum_eq]
      rwa [hval] at hm
    exact hF2.comp y (hγ_deriv y)
  have hcont : ContinuousOn (fun y : ℝ => g (γ y) * Complex.I) (Set.Icc (-2 : ℝ) 2) := by
    have hγc : ContinuousOn γ (Set.Icc (-2 : ℝ) 2) :=
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousOn
    have hcu : ContinuousOn (fun y => (5 + γ y) / 10) (Set.Icc (-2 : ℝ) 2) :=
      (continuousOn_const.add hγc).div_const 10
    have hcu1 : ContinuousOn (fun y => 1 - (5 + γ y) / 10) (Set.Icc (-2 : ℝ) 2) :=
      continuousOn_const.sub hcu
    have hterm_c : ∀ k : ℕ, ContinuousOn (fun y =>
        (zzPoleCoeff n k : ℂ) * (1 / ((5 + γ y) / 10) ^ k + 1 / (1 - (5 + γ y) / 10) ^ k))
        (Set.Icc (-2 : ℝ) 2) := by
      intro k
      refine continuousOn_const.mul ((continuousOn_const.div (hcu.pow k) fun y _ =>
        pow_ne_zero k (div_ne_zero (h5p y) (by norm_num))).add
        (continuousOn_const.div (hcu1.pow k) fun y _ => ?_))
      have : 1 - (5 + γ y) / 10 = (5 - γ y) / 10 := by ring
      rw [this]
      exact pow_ne_zero k (div_ne_zero (h5m y) (by norm_num))
    have hsumc : ∀ s : Finset ℕ, ContinuousOn (fun y => ∑ k ∈ s,
        (zzPoleCoeff n k : ℂ) * (1 / ((5 + γ y) / 10) ^ k + 1 / (1 - (5 + γ y) / 10) ^ k))
        (Set.Icc (-2 : ℝ) 2) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | insert a s ha ih =>
        have : (fun y => ∑ k ∈ insert a s,
            (zzPoleCoeff n k : ℂ) * (1 / ((5 + γ y) / 10) ^ k + 1 / (1 - (5 + γ y) / 10) ^ k)) =
            fun y => (zzPoleCoeff n a : ℂ) * (1 / ((5 + γ y) / 10) ^ a + 1 / (1 - (5 + γ y) / 10) ^ a) +
              ∑ k ∈ s, (zzPoleCoeff n k : ℂ) * (1 / ((5 + γ y) / 10) ^ k + 1 / (1 - (5 + γ y) / 10) ^ k) := by
          ext y; exact Finset.sum_insert ha
        rw [this]
        exact (hterm_c a).add ih
    exact (continuousOn_const.mul (hsumc _)).mul continuousOn_const
  have hint : IntervalIntegrable (fun y : ℝ => g (γ y) * Complex.I) volume (-2) 2 :=
    hcont.intervalIntegrable_of_Icc (by norm_num)
  have heq_int : F₁ (γ 2) - F₁ (γ (-2)) = F₂ (γ 2) - F₂ (γ (-2)) := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hint,
      ← intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hint]
  have hγ2 : γ 2 = -1 + 2 * Complex.I := by simp only [γ]; push_cast; ring
  have hγm2 : γ (-2) = -1 - 2 * Complex.I := by simp only [γ]; push_cast; ring
  rw [hγ2, hγm2] at heq_int
  have hdivI : (F₁ (-1 + 2 * Complex.I) - F₁ (-1 - 2 * Complex.I)) / Complex.I =
      (F₂ (-1 + 2 * Complex.I) - F₂ (-1 - 2 * Complex.I)) / Complex.I :=
    congrArg (· / Complex.I) heq_int
  have hLHS : (F₁ (-1 + 2 * Complex.I) - F₁ (-1 - 2 * Complex.I)) / Complex.I =
      ((zzAPolar n : ℝ) : ℂ) := by
    have hu1 : (5 + (-1 + 2 * Complex.I)) / 10 = szzbU1 := by unfold szzbU1; ring
    have hu0 : (5 + (-1 - 2 * Complex.I)) / 10 = szzbU0 := by unfold szzbU0; ring
    simp only [F₁, hu1, hu0]
    rw [← mul_sub, ← Finset.sum_sub_distrib, mul_div_assoc, Finset.sum_div, Finset.mul_sum]
    unfold zzAPolar
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    have hz1 : szzbU1 ^ (-(j : ℤ)) = (1 / szzbU1) ^ j := by rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    have hz0 : szzbU0 ^ (-(j : ℤ)) = conj ((1 / szzbU1) ^ j) := by
      rw [zpow_neg, zpow_natCast, szzbU0_eq_conj_szzbU1, map_pow, map_div₀, map_one, one_div, inv_pow]
    have hw1 : (1 - szzbU1) ^ (-(j : ℤ)) = (1 / (1 - szzbU1)) ^ j := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    have hw0 : (1 - szzbU0) ^ (-(j : ℤ)) = conj ((1 / (1 - szzbU1)) ^ j) := by
      rw [zpow_neg, zpow_natCast, one_sub_szzbU0_eq_conj, map_pow, map_div₀, map_one, one_div, inv_pow]
    have hsplit : (1 / 2 : ℂ) * (((zzPoleCoeff n (j + 1) : ℂ) *
          (-(1 / (j : ℂ)) * szzbU1 ^ (-(j : ℤ)) + 1 / (j : ℂ) * (1 - szzbU1) ^ (-(j : ℤ))) -
        (zzPoleCoeff n (j + 1) : ℂ) *
          (-(1 / (j : ℂ)) * szzbU0 ^ (-(j : ℤ)) + 1 / (j : ℂ) * (1 - szzbU0) ^ (-(j : ℤ)))) /
        Complex.I) =
      (1 / 2 : ℂ) * (zzPoleCoeff n (j + 1) : ℂ) / (j : ℂ) *
        (-((szzbU1 ^ (-(j : ℤ)) - szzbU0 ^ (-(j : ℤ))) / Complex.I) +
          (((1 - szzbU1) ^ (-(j : ℤ)) - (1 - szzbU0) ^ (-(j : ℤ))) / Complex.I)) := by ring
    rw [hsplit, hz1, hz0, hw1, hw0, sub_conj_div_I, sub_conj_div_I]
    have him1 : ((1 / szzbU1) ^ j).im = ((giPow 2 (-1) j).2 : ℝ) := by
      rw [one_div_szzbU1_eq]
      have h := (giPow_mul_eq 2 (-1) j).symm
      convert h using 2; push_cast; ring
    have him2 : ((1 / (1 - szzbU1)) ^ j).im = ((giPow 3 1 j).2 : ℝ) / (2 : ℝ) ^ j := by
      rw [one_div_one_sub_szzbU1_eq_three_add_I_div_two, div_pow]
      have h2c : ((2 : ℂ) ^ j) = (((2 : ℝ) ^ j : ℝ) : ℂ) := by push_cast; rfl
      rw [h2c, Complex.div_ofReal_im]
      congr 1
      have h := (giPow_mul_eq 3 1 j).symm
      convert h using 2; push_cast; ring
    rw [him1, him2]; push_cast; ring
  have hRHS : (F₂ (-1 + 2 * Complex.I) - F₂ (-1 - 2 * Complex.I)) / Complex.I =
      (((∑ j ∈ Finset.Icc 1 (3 * n),
        (zzVPole0Coeff n (j + 1) : ℚ) / (j : ℚ) *
          (-((giPow 1 (-1) j).2 : ℚ) + ((giPow 1 1 j).2 : ℚ) / (2 : ℚ) ^ j) : ℚ) : ℝ) : ℂ) := by
    have hv1 : (5 + (-1 + 2 * Complex.I)) / (5 - (-1 + 2 * Complex.I)) = (1 + Complex.I) / 2 := by
      have hne : (5 : ℂ) - (-1 + 2 * Complex.I) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; norm_num at this
      field_simp [hne]; apply Complex.ext <;> simp <;> ring
    have hv0 : (5 + (-1 - 2 * Complex.I)) / (5 - (-1 - 2 * Complex.I)) = (1 - Complex.I) / 2 := by
      have hne : (5 : ℂ) - (-1 - 2 * Complex.I) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; norm_num at this
      field_simp [hne]; apply Complex.ext <;> simp <;> ring
    simp only [F₂, hv1, hv0]
    rw [← mul_sub, ← Finset.sum_sub_distrib, mul_div_assoc, Finset.sum_div, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinv1 : ((1 + Complex.I) / 2 : ℂ)⁻¹ = 1 - Complex.I := by
      have hne : (1 + Complex.I : ℂ) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this
      rw [inv_div]; field_simp [hne]; ring_nf; rw [Complex.I_sq]; ring
    have hinv0 : ((1 - Complex.I) / 2 : ℂ)⁻¹ = 1 + Complex.I := by
      have hne : (1 - Complex.I : ℂ) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this
      rw [inv_div]; field_simp [hne]; ring_nf; rw [Complex.I_sq]; ring
    have hz1 : ((1 + Complex.I) / 2 : ℂ) ^ (-(j : ℤ)) = (1 - Complex.I) ^ j := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, hinv1]
    have hz0 : ((1 - Complex.I) / 2 : ℂ) ^ (-(j : ℤ)) = conj ((1 - Complex.I) ^ j) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, hinv0, map_pow, map_sub, map_one, Complex.conj_I]
      ring
    have hw0 : ((1 - Complex.I) / 2 : ℂ) ^ j = conj (((1 + Complex.I) / 2 : ℂ) ^ j) := by
      rw [map_pow, map_div₀, map_add, map_one, map_ofNat, Complex.conj_I]; ring
    have hsplit : (1 / 2 : ℂ) * (((zzVPole0Coeff n (j + 1) : ℂ) *
          (-(1 / (j : ℂ)) * ((1 + Complex.I) / 2) ^ (-(j : ℤ)) +
            1 / (j : ℂ) * ((1 + Complex.I) / 2) ^ j) -
        (zzVPole0Coeff n (j + 1) : ℂ) *
          (-(1 / (j : ℂ)) * ((1 - Complex.I) / 2) ^ (-(j : ℤ)) +
            1 / (j : ℂ) * ((1 - Complex.I) / 2) ^ j)) / Complex.I) =
      (1 / 2 : ℂ) * (zzVPole0Coeff n (j + 1) : ℂ) / (j : ℂ) *
        (-((((1 + Complex.I) / 2) ^ (-(j : ℤ)) - ((1 - Complex.I) / 2) ^ (-(j : ℤ))) / Complex.I) +
          ((((1 + Complex.I) / 2) ^ j - ((1 - Complex.I) / 2) ^ j) / Complex.I)) := by ring
    rw [hsplit, hz1, hz0, hw0, sub_conj_div_I, sub_conj_div_I]
    have him1 : ((1 - Complex.I) ^ j).im = ((giPow 1 (-1) j).2 : ℝ) := by
      have h := (giPow_mul_eq 1 (-1) j).symm
      convert h using 2; push_cast; ring
    have him2 : (((1 + Complex.I) / 2 : ℂ) ^ j).im = ((giPow 1 1 j).2 : ℝ) / (2 : ℝ) ^ j := by
      rw [div_pow]
      have h2c : ((2 : ℂ) ^ j) = (((2 : ℝ) ^ j : ℝ) : ℂ) := by push_cast; rfl
      rw [h2c, Complex.div_ofReal_im]
      congr 1
      have h := (giPow_mul_eq 1 1 j).symm
      convert h using 2; push_cast; ring
    rw [him1, him2]; push_cast; ring
  rw [hLHS, hRHS] at hdivI
  exact_mod_cast hdivI

/-- Helper: pointwise evaluation of the `v`-coordinate clearing polynomial at any `v ≠ 0, -1`. -/
theorem zz_v_poly_eval_eq (n : ℕ) (v : ℂ) (hv_ne : v ≠ 0) (hv1_ne : v + 1 ≠ 0) :
    Polynomial.aeval v (Polynomial.C ((4 : ℤ) ^ n) * zzPvPoly ^ n) =
      Polynomial.aeval v
        ((Polynomial.X + 1) ^ (4 * n) * (∑ j ∈ Finset.Icc 2 (3 * n + 1),
            Polynomial.C (zzVPole0Coeff n j) * Polynomial.X ^ (3 * n + 1 - j)) +
          Polynomial.C (zzFourB n) * Polynomial.X ^ (3 * n) * (Polynomial.X + 1) ^ (4 * n) +
          Polynomial.X ^ (3 * n + 1) * (Polynomial.X + 1) ^ (4 * n) * (∑ j ∈ Finset.Icc 2 (3 * n + 1),
            Polynomial.C (zzVPole0Coeff n j) * Polynomial.X ^ (j - 2)) +
          Polynomial.X ^ (3 * n + 1) * (∑ k ∈ Finset.Icc 2 (4 * n),
            Polynomial.C (zzVPoleNeg1Coeff n k) * (Polynomial.X + 1) ^ (4 * n - k))) := by
  set t : ℂ := 5 * (v - 1) / (v + 1)
  have h5m : 5 - t = 10 / (v + 1) := by simp only [t]; field_simp [hv1_ne]; ring
  have h5p : 5 + t = 10 * v / (v + 1) := by simp only [t]; field_simp [hv1_ne]; ring
  have h5m_ne : 5 - t ≠ 0 := by rw [h5m]; exact div_ne_zero (by norm_num) hv1_ne
  have h5p_ne : 5 + t ≠ 0 := by
    rw [h5p]; exact div_ne_zero (mul_ne_zero (by norm_num) hv_ne) hv1_ne
  have hQ_ne : szzbQ2 t ≠ 0 := by
    have : szzbQ2 t = (5 - t) * (5 + t) := by unfold szzbQ2; ring
    rw [this]; exact mul_ne_zero h5m_ne h5p_ne
  have hv_eq : (5 + t) / (5 - t) = v := by rw [h5p, h5m]; field_simp [hv1_ne]
  have hz_eq : (10 : ℂ) / (5 - t) = v + 1 := by rw [h5m]; field_simp [hv1_ne]
  have hdt_eq : (10 : ℂ) / (5 - t) ^ 2 = (v + 1) ^ 2 / 10 := by rw [h5m]; field_simp [hv1_ne]
  have hzzR_v : 2 * zzR n t * (10 / (v + 1) ^ 2) * v ^ (3 * n + 1) * (v + 1) ^ (4 * n) =
      Polynomial.aeval v (Polynomial.C ((4 : ℤ) ^ n) * zzPvPoly ^ n) := by
    set Pv : ℂ := (v - 1) ^ 2 * (v ^ 2 - 2 * v + 2) ^ 2 * (2 * v ^ 2 - 2 * v + 1) ^ 2
    have hnum : t ^ 2 * (szzbP4 t) ^ 2 = (4000000 * Pv) / (v + 1) ^ 10 := by
      unfold szzbP4; simp only [t, Pv]; field_simp [hv1_ne]; ring
    have hden : szzbQ2 t = 100 * v / (v + 1) ^ 2 := by
      unfold szzbQ2; simp only [t]; field_simp [hv1_ne]; ring
    have hL_eval : Polynomial.aeval v (Polynomial.C ((4 : ℤ) ^ n) * zzPvPoly ^ n) =
        (4 : ℂ) ^ n * Pv ^ n := by
      simp [zzPvPoly, Pv, map_ofNat]
    rw [hL_eval]
    unfold zzR
    have hnum_pow : (t ^ 2 * (szzbP4 t) ^ 2) ^ n =
        (4 : ℂ) ^ n * (100 : ℂ) ^ (3 * n) * Pv ^ n / (v + 1) ^ (10 * n) := by
      rw [hnum, div_pow, mul_pow, ← pow_mul]
      have h4m : (4000000 : ℂ) ^ n = (4 : ℂ) ^ n * (100 : ℂ) ^ (3 * n) := by
        rw [pow_mul, ← mul_pow]; norm_num
      rw [h4m]
    have hden_pow : (szzbQ2 t) ^ (3 * n + 1) =
        100 * (100 : ℂ) ^ (3 * n) * v ^ (3 * n + 1) / (v + 1) ^ (6 * n + 2) := by
      rw [hden, div_pow, mul_pow, ← pow_mul]
      have h100 : (100 : ℂ) ^ (3 * n + 1) = 100 * (100 : ℂ) ^ (3 * n) := by rw [pow_succ]; ring
      have h6n : 2 * (3 * n + 1) = 6 * n + 2 := by omega
      rw [h100, h6n]
    have hvp_mul : (v + 1) ^ (6 * n + 2) * (v + 1) ^ (4 * n) =
        (v + 1) ^ (10 * n) * (v + 1) ^ 2 := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hnum_pow, hden_pow]
    have hne1 : (v + 1) ^ (10 * n) ≠ 0 := pow_ne_zero _ hv1_ne
    have hne2 : (v + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hv1_ne
    have hne3 : (100 : ℂ) ^ (3 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hne4 : v ^ (3 * n + 1) ≠ 0 := pow_ne_zero _ hv_ne
    field_simp [hne1, hne2, hne3, hne4]
    linear_combination (100 * Pv ^ n) * hvp_mul
  rw [← hzzR_v]
  rw [zzR_eq_quot_add_polar n t hQ_ne]
  have hIcc_split : Finset.Icc 1 (3 * n + 1) = insert 1 (Finset.Icc 2 (3 * n + 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc_split, Finset.sum_insert (by simp)]
  have hdist : (1 / 20 : ℂ) * ((zzPoleCoeff n 1 : ℂ) *
      (1 / ((5 + t) / 10) ^ 1 + 1 / (1 - (5 + t) / 10) ^ 1) +
      ∑ x ∈ Finset.Icc 2 (3 * n + 1),
        (zzPoleCoeff n x : ℂ) * (1 / ((5 + t) / 10) ^ x + 1 / (1 - (5 + t) / 10) ^ x)) =
      (1 / 20 : ℂ) * ((zzPoleCoeff n 1 : ℂ) *
        (1 / ((5 + t) / 10) ^ 1 + 1 / (1 - (5 + t) / 10) ^ 1)) +
      (1 / 20 : ℂ) * ∑ x ∈ Finset.Icc 2 (3 * n + 1),
        (zzPoleCoeff n x : ℂ) * (1 / ((5 + t) / 10) ^ x + 1 / (1 - (5 + t) / 10) ^ x) :=
    mul_add _ _ _
  rw [hdist]
  have h1term : (1 / 20 : ℂ) * ((zzPoleCoeff n 1 : ℂ) *
      (1 / ((5 + t) / 10) ^ 1 + 1 / (1 - (5 + t) / 10) ^ 1)) =
      (1 / 2 : ℂ) * (zzFourB n : ℂ) * (1 / v) * (10 / (5 - t) ^ 2) := by
    unfold zzFourB
    rw [h5p, h5m, pow_one, pow_one]
    have h1u : 1 - 10 * v / (v + 1) / 10 = 1 / (v + 1) := by field_simp [hv1_ne]; ring
    rw [h1u]; field_simp [hv_ne, hv1_ne]; ring
  have h2term := zz_polar_u_eq_v n t h5m_ne h5p_ne
  simp only [hv_eq] at h2term
  have hqterm := zz_quot_eq_v_neg1 n t h5m_ne
  simp only [hz_eq] at hqterm
  rw [h1term, h2term, hqterm]
  have hdt_cancel : (10 / (5 - t) ^ 2 : ℂ) * (10 / (v + 1) ^ 2) = 1 := by
    rw [hdt_eq]; field_simp [pow_ne_zero 2 hv1_ne]
  set S_neg1 : ℂ := ∑ k ∈ Finset.Icc 2 (4 * n), (zzVPoleNeg1Coeff n k : ℂ) / (v + 1) ^ k
  set S_0 : ℂ := ∑ j ∈ Finset.Icc 2 (3 * n + 1),
    (zzVPole0Coeff n j : ℂ) * (1 / v ^ j + v ^ (j - 2))
  have hcomb :
      2 * ((1 / 2 : ℂ) * S_neg1 * (10 / (5 - t) ^ 2) +
          ((1 / 2 : ℂ) * (zzFourB n : ℂ) * (1 / v) * (10 / (5 - t) ^ 2) +
           (1 / 2 : ℂ) * S_0 * (10 / (5 - t) ^ 2))) *
        (10 / (v + 1) ^ 2) =
      S_neg1 + (zzFourB n : ℂ) * (1 / v) + S_0 := by
    calc _ = (S_neg1 + (zzFourB n : ℂ) * (1 / v) + S_0) *
          ((10 / (5 - t) ^ 2) * (10 / (v + 1) ^ 2)) := by ring
      _ = _ := by rw [hdt_cancel, mul_one]
  rw [hcomb]
  have hpart1 : S_0 * v ^ (3 * n + 1) * (v + 1) ^ (4 * n) =
      (v + 1) ^ (4 * n) * (∑ j ∈ Finset.Icc 2 (3 * n + 1),
        (zzVPole0Coeff n j : ℂ) * v ^ (3 * n + 1 - j)) +
      v ^ (3 * n + 1) * (v + 1) ^ (4 * n) * (∑ j ∈ Finset.Icc 2 (3 * n + 1),
        (zzVPole0Coeff n j : ℂ) * v ^ (j - 2)) := by
    have hsplit_j : S_0 =
        (∑ j ∈ Finset.Icc 2 (3 * n + 1), (zzVPole0Coeff n j : ℂ) * (1 / v ^ j)) +
        (∑ j ∈ Finset.Icc 2 (3 * n + 1), (zzVPole0Coeff n j : ℂ) * v ^ (j - 2)) := by
      simp only [S_0, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit_j, add_mul, add_mul]
    refine congrArg₂ (· + ·) ?_ (by ring)
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hvj : v ^ (3 * n + 1) = v ^ j * v ^ (3 * n + 1 - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj.2]
    rw [hvj]
    have hne : v ^ j ≠ 0 := pow_ne_zero j hv_ne
    field_simp [hne]
  have hpart2 : ((zzFourB n : ℂ) * (1 / v)) * v ^ (3 * n + 1) * (v + 1) ^ (4 * n) =
      (zzFourB n : ℂ) * v ^ (3 * n) * (v + 1) ^ (4 * n) := by
    rw [pow_succ]; field_simp [hv_ne]
  have hpart3 : S_neg1 * v ^ (3 * n + 1) * (v + 1) ^ (4 * n) =
      v ^ (3 * n + 1) * (∑ k ∈ Finset.Icc 2 (4 * n),
        (zzVPoleNeg1Coeff n k : ℂ) * (v + 1) ^ (4 * n - k)) := by
    simp only [S_neg1, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hvk : (v + 1) ^ (4 * n) = (v + 1) ^ k * (v + 1) ^ (4 * n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk.2]
    rw [hvk]
    have hne : (v + 1) ^ k ≠ 0 := pow_ne_zero k hv1_ne
    field_simp [hne]
  have hR_eval :
      Polynomial.aeval v
        ((Polynomial.X + 1) ^ (4 * n) * (∑ j ∈ Finset.Icc 2 (3 * n + 1),
            Polynomial.C (zzVPole0Coeff n j) * Polynomial.X ^ (3 * n + 1 - j)) +
          Polynomial.C (zzFourB n) * Polynomial.X ^ (3 * n) * (Polynomial.X + 1) ^ (4 * n) +
          Polynomial.X ^ (3 * n + 1) * (Polynomial.X + 1) ^ (4 * n) * (∑ j ∈ Finset.Icc 2 (3 * n + 1),
            Polynomial.C (zzVPole0Coeff n j) * Polynomial.X ^ (j - 2)) +
          Polynomial.X ^ (3 * n + 1) * (∑ k ∈ Finset.Icc 2 (4 * n),
            Polynomial.C (zzVPoleNeg1Coeff n k) * (Polynomial.X + 1) ^ (4 * n - k))) =
      (v + 1) ^ (4 * n) * (∑ j ∈ Finset.Icc 2 (3 * n + 1),
          (zzVPole0Coeff n j : ℂ) * v ^ (3 * n + 1 - j)) +
        (zzFourB n : ℂ) * v ^ (3 * n) * (v + 1) ^ (4 * n) +
        v ^ (3 * n + 1) * (v + 1) ^ (4 * n) * (∑ j ∈ Finset.Icc 2 (3 * n + 1),
          (zzVPole0Coeff n j : ℂ) * v ^ (j - 2)) +
        v ^ (3 * n + 1) * (∑ k ∈ Finset.Icc 2 (4 * n),
          (zzVPoleNeg1Coeff n k : ℂ) * (v + 1) ^ (4 * n - k)) := by
    simp
  rw [hR_eval]
  calc (S_neg1 + (zzFourB n : ℂ) * (1 / v) + S_0) * v ^ (3 * n + 1) * (v + 1) ^ (4 * n)
      = S_0 * v ^ (3 * n + 1) * (v + 1) ^ (4 * n) +
        ((zzFourB n : ℂ) * (1 / v)) * v ^ (3 * n + 1) * (v + 1) ^ (4 * n) +
        S_neg1 * v ^ (3 * n + 1) * (v + 1) ^ (4 * n) := by ring
    _ = _ := by rw [hpart1, hpart2, hpart3]; ring

/-- **Exact `Polynomial ℤ` Clearing Identity in `v`:**
Links `4^n * zzPvPoly ^ n` directly to `zzVPole0Coeff`, `zzFourB`, and `zzVPoleNeg1Coeff`. -/
theorem zz_v_poly_identity (n : ℕ) :
    Polynomial.C ((4 : ℤ) ^ n) * zzPvPoly ^ n =
      (Polynomial.X + 1) ^ (4 * n) * (∑ j ∈ Finset.Icc 2 (3 * n + 1),
        Polynomial.C (zzVPole0Coeff n j) * Polynomial.X ^ (3 * n + 1 - j)) +
      Polynomial.C (zzFourB n) * Polynomial.X ^ (3 * n) * (Polynomial.X + 1) ^ (4 * n) +
      Polynomial.X ^ (3 * n + 1) * (Polynomial.X + 1) ^ (4 * n) * (∑ j ∈ Finset.Icc 2 (3 * n + 1),
        Polynomial.C (zzVPole0Coeff n j) * Polynomial.X ^ (j - 2)) +
      Polynomial.X ^ (3 * n + 1) * (∑ k ∈ Finset.Icc 2 (4 * n),
        Polynomial.C (zzVPoleNeg1Coeff n k) * (Polynomial.X + 1) ^ (4 * n - k)) := by
  set L : Polynomial ℤ := Polynomial.C ((4 : ℤ) ^ n) * zzPvPoly ^ n
  set R : Polynomial ℤ :=
    (Polynomial.X + 1) ^ (4 * n) * (∑ j ∈ Finset.Icc 2 (3 * n + 1),
      Polynomial.C (zzVPole0Coeff n j) * Polynomial.X ^ (3 * n + 1 - j)) +
    Polynomial.C (zzFourB n) * Polynomial.X ^ (3 * n) * (Polynomial.X + 1) ^ (4 * n) +
    Polynomial.X ^ (3 * n + 1) * (Polynomial.X + 1) ^ (4 * n) * (∑ j ∈ Finset.Icc 2 (3 * n + 1),
      Polynomial.C (zzVPole0Coeff n j) * Polynomial.X ^ (j - 2)) +
    Polynomial.X ^ (3 * n + 1) * (∑ k ∈ Finset.Icc 2 (4 * n),
      Polynomial.C (zzVPoleNeg1Coeff n k) * (Polynomial.X + 1) ^ (4 * n - k))
  have hmap_eq : Polynomial.map (Int.castRingHom ℂ) (L - R) = 0 := by
    set P : Polynomial ℂ := Polynomial.map (Int.castRingHom ℂ) (L - R)
    by_contra hP0
    have heval : ∀ m : ℕ, P.eval ((m + 1 : ℕ) : ℂ) = 0 := by
      intro m
      set v : ℂ := ((m + 1 : ℕ) : ℂ)
      have hv_ne : v ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hv1_ne : v + 1 ≠ 0 := by
        have hpos : (0 : ℝ) < (v + 1).re := by simp [v]; positivity
        intro h0; rw [h0] at hpos; simp at hpos
      have hP_eval : P.eval v = Polynomial.aeval v L - Polynomial.aeval v R := by
        simp only [P, Polynomial.eval_map, Polynomial.eval₂_sub]; rfl
      rw [hP_eval, zz_v_poly_eval_eq n v hv_ne hv1_ne, sub_self]
    have hsub : (Finset.range (P.natDegree + 1)).image (fun m : ℕ => ((m + 1 : ℕ) : ℂ)) ⊆
        P.roots.toFinset := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨m, _, rfl⟩ := hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
      exact heval m
    have hcard1 : ((Finset.range (P.natDegree + 1)).image (fun m : ℕ => ((m + 1 : ℕ) : ℂ))).card =
        P.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => Nat.succ.inj (by exact_mod_cast h)),
        Finset.card_range]
    have hcard2 : P.roots.toFinset.card ≤ P.natDegree :=
      le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' P)
    have hle := Finset.card_le_card hsub
    omega
  have hLR : L - R = 0 :=
    Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa using hmap_eq)
  exact sub_eq_zero.mp hLR

/-- Formal inverse `(1 + X)⁻¹ = ∑_{j ≥ 0} (-1)^j X^j` in `PowerSeries ℤ`. -/
noncomputable def invOneAdd : PowerSeries ℤ :=
  PowerSeries.mk fun j => (-1 : ℤ) ^ j

@[simp] theorem coeff_invOneAdd (j : ℕ) : PowerSeries.coeff j invOneAdd = (-1 : ℤ) ^ j :=
  PowerSeries.coeff_mk j _

theorem one_add_X_mul_invOneAdd :
    (PowerSeries.X + 1) * invOneAdd = (1 : PowerSeries ℤ) := by
  ext j
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_one, coeff_invOneAdd]
  cases j with
  | zero => simp
  | succ j =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_invOneAdd, pow_succ]
    simp

theorem X_sub_one_mul_neg_invOneSub :
    (PowerSeries.X - 1) * (-invOneSub) = (1 : PowerSeries ℤ) := by
  have h : (PowerSeries.X - 1) * (-invOneSub) = (1 - PowerSeries.X) * invOneSub := by ring
  rw [h, one_sub_X_mul_invOneSub]

/-- Exact `PowerSeries ℤ` identification of `zzVPole0Coeff n j` (`2 ≤ j ≤ 3n + 1`). -/
theorem zzVPole0Coeff_eq_powerSeries_coeff (n j : ℕ) (hj1 : 2 ≤ j) (hj2 : j ≤ 3 * n + 1) :
    zzVPole0Coeff n j =
      PowerSeries.coeff (3 * n + 1 - j)
        (((Polynomial.C ((4 : ℤ) ^ n) * zzPvPoly ^ n : Polynomial ℤ) : PowerSeries ℤ) *
          invOneAdd ^ (4 * n)) := by
  have hpoly := zz_v_poly_identity n
  have hps :
      ((Polynomial.C ((4 : ℤ) ^ n) * zzPvPoly ^ n : Polynomial ℤ) : PowerSeries ℤ) *
        invOneAdd ^ (4 * n) =
      (∑ i ∈ Finset.Icc 2 (3 * n + 1),
        PowerSeries.C (zzVPole0Coeff n i) * PowerSeries.X ^ (3 * n + 1 - i)) +
      PowerSeries.C (zzFourB n) * PowerSeries.X ^ (3 * n) +
      PowerSeries.X ^ (3 * n + 1) * (∑ i ∈ Finset.Icc 2 (3 * n + 1),
        PowerSeries.C (zzVPole0Coeff n i) * PowerSeries.X ^ (i - 2)) +
      PowerSeries.X ^ (3 * n + 1) * (((∑ k ∈ Finset.Icc 2 (4 * n),
        Polynomial.C (zzVPoleNeg1Coeff n k) * (Polynomial.X + 1) ^ (4 * n - k) : Polynomial ℤ) :
          PowerSeries ℤ) * invOneAdd ^ (4 * n)) := by
    have hcoe := congrArg (fun p : Polynomial ℤ =>
      Polynomial.coeToPowerSeries.ringHom p * invOneAdd ^ (4 * n)) hpoly
    have hcancel : ((PowerSeries.X + 1) : PowerSeries ℤ) ^ (4 * n) * invOneAdd ^ (4 * n) = 1 := by
      rw [← mul_pow, one_add_X_mul_invOneAdd, one_pow]
    simp only [map_add, map_mul, map_pow, map_sum, map_one, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C, Polynomial.coe_X] at hcoe
    change (Polynomial.coeToPowerSeries.ringHom (Polynomial.C ((4 : ℤ) ^ n) * zzPvPoly ^ n)) *
        invOneAdd ^ (4 * n) = _
    simp only [map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
    rw [hcoe]
    have h1 : (PowerSeries.X + 1) ^ (4 * n) *
          (∑ i ∈ Finset.Icc 2 (3 * n + 1),
            PowerSeries.C (zzVPole0Coeff n i) * PowerSeries.X ^ (3 * n + 1 - i)) *
          invOneAdd ^ (4 * n) =
        ∑ i ∈ Finset.Icc 2 (3 * n + 1),
          PowerSeries.C (zzVPole0Coeff n i) * PowerSeries.X ^ (3 * n + 1 - i) := by
      calc _ = ((PowerSeries.X + 1) ^ (4 * n) * invOneAdd ^ (4 * n)) *
            (∑ i ∈ Finset.Icc 2 (3 * n + 1),
              PowerSeries.C (zzVPole0Coeff n i) * PowerSeries.X ^ (3 * n + 1 - i)) := by ring
        _ = _ := by rw [hcancel, one_mul]
    have h2 : PowerSeries.C (zzFourB n) * PowerSeries.X ^ (3 * n) * (PowerSeries.X + 1) ^ (4 * n) *
          invOneAdd ^ (4 * n) = PowerSeries.C (zzFourB n) * PowerSeries.X ^ (3 * n) := by
      calc _ = PowerSeries.C (zzFourB n) * PowerSeries.X ^ (3 * n) *
            ((PowerSeries.X + 1) ^ (4 * n) * invOneAdd ^ (4 * n)) := by ring
        _ = _ := by rw [hcancel, mul_one]
    have h3 : PowerSeries.X ^ (3 * n + 1) * (PowerSeries.X + 1) ^ (4 * n) *
          (∑ i ∈ Finset.Icc 2 (3 * n + 1),
            PowerSeries.C (zzVPole0Coeff n i) * PowerSeries.X ^ (i - 2)) *
          invOneAdd ^ (4 * n) =
        PowerSeries.X ^ (3 * n + 1) * (∑ i ∈ Finset.Icc 2 (3 * n + 1),
          PowerSeries.C (zzVPole0Coeff n i) * PowerSeries.X ^ (i - 2)) := by
      calc _ = PowerSeries.X ^ (3 * n + 1) *
            ((PowerSeries.X + 1) ^ (4 * n) * invOneAdd ^ (4 * n)) *
            (∑ i ∈ Finset.Icc 2 (3 * n + 1),
              PowerSeries.C (zzVPole0Coeff n i) * PowerSeries.X ^ (i - 2)) := by ring
        _ = _ := by rw [hcancel, mul_one]
    have h4 : ((∑ k ∈ Finset.Icc 2 (4 * n),
        Polynomial.C (zzVPoleNeg1Coeff n k) * (Polynomial.X + 1) ^ (4 * n - k) : Polynomial ℤ) :
          PowerSeries ℤ) =
        ∑ k ∈ Finset.Icc 2 (4 * n),
          PowerSeries.C (zzVPoleNeg1Coeff n k) * (PowerSeries.X + 1) ^ (4 * n - k) := by
      change (Polynomial.coeToPowerSeries.ringHom : Polynomial ℤ →+* PowerSeries ℤ) _ = _
      simp only [map_sum, map_mul, map_pow, map_add, map_one,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
    rw [add_mul, add_mul, add_mul, h1, h2, h3, h4, mul_assoc]
  rw [hps, map_add, map_add, map_add]
  set r := 3 * n + 1 - j with hr_def
  have hr_lt : r < 3 * n := by omega
  have hz2 : PowerSeries.coeff r (PowerSeries.C (zzFourB n) * PowerSeries.X ^ (3 * n)) = 0 := by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    have : r ≠ 3 * n := by omega
    simp [this]
  have hz3 : PowerSeries.coeff r (PowerSeries.X ^ (3 * n + 1) *
      (∑ i ∈ Finset.Icc 2 (3 * n + 1), PowerSeries.C (zzVPole0Coeff n i) * PowerSeries.X ^ (i - 2))) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    have : ¬ (3 * n + 1 ≤ r) := by omega
    simp [this]
  have hz4 : PowerSeries.coeff r (PowerSeries.X ^ (3 * n + 1) *
      (((∑ k ∈ Finset.Icc 2 (4 * n),
        Polynomial.C (zzVPoleNeg1Coeff n k) * (Polynomial.X + 1) ^ (4 * n - k) : Polynomial ℤ) :
          PowerSeries ℤ) * invOneAdd ^ (4 * n))) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    have : ¬ (3 * n + 1 ≤ r) := by omega
    simp [this]
  rw [hz2, hz3, hz4, add_zero, add_zero, add_zero, map_sum]
  rw [Finset.sum_eq_single j]
  · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    simp [hr_def]
  · intro i hi hij
    rw [Finset.mem_Icc] at hi
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    have hne : r ≠ 3 * n + 1 - i := by omega
    simp [hne]
  · intro hj_not
    exfalso; exact hj_not (Finset.mem_Icc.mpr ⟨hj1, hj2⟩)

/-- Exact `2`-adic divisibility of `((2 - 2 X + X^2)^m).coeff r`:
`2 ^ ((2 * m - r + 1) / 2) ∣ (zzVTwoAdicFactor ^ m).coeff r`. -/
theorem two_pow_dvd_coeff_zzVTwoAdicFactor_pow (m r : ℕ) :
    (2 : ℤ) ^ ((2 * m - r + 1) / 2) ∣ (zzVTwoAdicFactor ^ m).coeff r := by
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    set P : Polynomial ℤ := zzVTwoAdicFactor ^ m
    have hcoeff : (P * zzVTwoAdicFactor).coeff r =
        2 * P.coeff r -
        2 * (if 1 ≤ r then P.coeff (r - 1) else 0) +
        (if 2 ≤ r then P.coeff (r - 2) else 0) := by
      have hdef : zzVTwoAdicFactor = 2 - 2 * Polynomial.X + Polynomial.X ^ 2 := rfl
      rw [hdef]
      simp only [mul_add, mul_sub, Polynomial.coeff_add, Polynomial.coeff_sub]
      have hc2 : (P * (2 : Polynomial ℤ)).coeff r = 2 * P.coeff r := by
        rw [show (2 : Polynomial ℤ) = Polynomial.C 2 by simp, Polynomial.coeff_mul_C, mul_comm]
      have hc2x : (P * (2 * Polynomial.X)).coeff r =
          2 * (if 1 ≤ r then P.coeff (r - 1) else 0) := by
        rw [show (2 * Polynomial.X : Polynomial ℤ) = Polynomial.C 2 * Polynomial.X by simp,
          ← mul_assoc, mul_comm _ (Polynomial.C 2), mul_assoc, Polynomial.coeff_C_mul]
        cases r with
        | zero => simp
        | succ r => simp [Polynomial.coeff_mul_X]
      have hcx2 : (P * Polynomial.X ^ 2).coeff r = if 2 ≤ r then P.coeff (r - 2) else 0 := by
        rcases r with _ | _ | r
        · simp
        · simp [Polynomial.coeff_mul_X_pow']
        · simp [Polynomial.coeff_mul_X_pow']
      rw [hc2, hc2x, hcx2]
    rw [hcoeff]
    set e := (2 * (m + 1) - r + 1) / 2
    refine dvd_add (dvd_sub ?_ ?_) ?_
    · have h1 : (2 : ℤ) ^ ((2 * m - r + 1) / 2 + 1) ∣ 2 * P.coeff r := by
        rw [pow_succ']; exact mul_dvd_mul_left 2 (ih r)
      exact dvd_trans (pow_dvd_pow 2 (by omega : e ≤ (2 * m - r + 1) / 2 + 1)) h1
    · split_ifs with hr1
      · have h1 : (2 : ℤ) ^ ((2 * m - (r - 1) + 1) / 2 + 1) ∣ 2 * P.coeff (r - 1) := by
          rw [pow_succ']; exact mul_dvd_mul_left 2 (ih (r - 1))
        exact dvd_trans (pow_dvd_pow 2 (by omega : e ≤ (2 * m - (r - 1) + 1) / 2 + 1)) h1
      · simp
    · split_ifs with hr2
      · have heq : e = (2 * m - (r - 2) + 1) / 2 := by omega
        rw [heq]; exact ih (r - 2)
      · simp

/-- **`2`-Adic Divisibility of `zzVPole0Coeff n j` (`2 ≤ j ≤ 3n + 1`):**
`2 ^ (2 * n + (n + j) / 2) ∣ zzVPole0Coeff n j`. -/
theorem two_pow_dvd_zzVPole0Coeff (n j : ℕ) (hj1 : 2 ≤ j) (hj2 : j ≤ 3 * n + 1) :
    (2 : ℤ) ^ (2 * n + (n + j) / 2) ∣ zzVPole0Coeff n j := by
  rw [zzVPole0Coeff_eq_powerSeries_coeff n j hj1 hj2]
  have hfac : ((Polynomial.C ((4 : ℤ) ^ n) * zzPvPoly ^ n : Polynomial ℤ) : PowerSeries ℤ) =
      PowerSeries.C ((2 : ℤ) ^ (2 * n)) *
        (((zzVTwoAdicFactor ^ (2 * n) : Polynomial ℤ) : PowerSeries ℤ) *
          ((zzVOtherFactor ^ n : Polynomial ℤ) : PowerSeries ℤ)) := by
    have h4 : (4 : ℤ) ^ n = (2 : ℤ) ^ (2 * n) := by rw [pow_mul]; norm_num
    rw [zzPvPoly_eq_mul_twoAdic, mul_pow, ← pow_mul, h4, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_mul]
  rw [hfac, mul_assoc, PowerSeries.coeff_C_mul, pow_add]
  refine mul_dvd_mul_left _ ?_
  rw [mul_assoc, PowerSeries.coeff_mul]
  refine Finset.dvd_sum fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  have hp1_le : p.1 ≤ 3 * n + 1 - j := by omega
  have he : (n + j) / 2 ≤ (2 * (2 * n) - p.1 + 1) / 2 := by omega
  have hdvd : (2 : ℤ) ^ ((2 * (2 * n) - p.1 + 1) / 2) ∣
      PowerSeries.coeff p.1 ((zzVTwoAdicFactor ^ (2 * n) : Polynomial ℤ) : PowerSeries ℤ) := by
    rw [Polynomial.coeff_coe]
    exact two_pow_dvd_coeff_zzVTwoAdicFactor_pow (2 * n) p.1
  exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow 2 he) hdvd) _

/-- Exact `PowerSeries ℤ` identification of `zzVPoleNeg1Coeff n k` (`2 ≤ k ≤ 4n`). -/
theorem zzVPoleNeg1Coeff_eq_powerSeries_coeff (n k : ℕ) (hk1 : 2 ≤ k) (hk2 : k ≤ 4 * n) :
    zzVPoleNeg1Coeff n k =
      PowerSeries.coeff (4 * n - k)
        (((Polynomial.C ((4 : ℤ) ^ n) * (zzPvPoly.comp (Polynomial.X - 1)) ^ n : Polynomial ℤ) :
          PowerSeries ℤ) * (-invOneSub) ^ (3 * n + 1)) := by
  have hcomp := congrArg (fun p : Polynomial ℤ => p.comp (Polynomial.X - 1)) (zz_v_poly_identity n)
  have hx1 : (Polynomial.X + 1 : Polynomial ℤ).comp (Polynomial.X - 1) = Polynomial.X := by
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]; ring
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp,
    Polynomial.X_comp, Polynomial.sum_comp, hx1] at hcomp
  have hps :
      ((Polynomial.C ((4 : ℤ) ^ n) * (zzPvPoly.comp (Polynomial.X - 1)) ^ n : Polynomial ℤ) :
        PowerSeries ℤ) * (-invOneSub) ^ (3 * n + 1) =
      PowerSeries.X ^ (4 * n) * ((((∑ j ∈ Finset.Icc 2 (3 * n + 1),
          Polynomial.C (zzVPole0Coeff n j) * (Polynomial.X - 1) ^ (3 * n + 1 - j)) +
        Polynomial.C (zzFourB n) * (Polynomial.X - 1) ^ (3 * n) +
        (Polynomial.X - 1) ^ (3 * n + 1) * (∑ j ∈ Finset.Icc 2 (3 * n + 1),
          Polynomial.C (zzVPole0Coeff n j) * (Polynomial.X - 1) ^ (j - 2)) : Polynomial ℤ) :
            PowerSeries ℤ) * (-invOneSub) ^ (3 * n + 1)) +
      ∑ i ∈ Finset.Icc 2 (4 * n),
        PowerSeries.C (zzVPoleNeg1Coeff n i) * PowerSeries.X ^ (4 * n - i) := by
    have hcoe := congrArg (fun p : Polynomial ℤ =>
      Polynomial.coeToPowerSeries.ringHom p * (-invOneSub) ^ (3 * n + 1)) hcomp
    have hcancel : ((PowerSeries.X - 1) : PowerSeries ℤ) ^ (3 * n + 1) *
        (-invOneSub) ^ (3 * n + 1) = 1 := by
      rw [← mul_pow, X_sub_one_mul_neg_invOneSub, one_pow]
    simp only [map_add, map_mul, map_pow, map_sum, map_sub, map_one,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] at hcoe
    change (Polynomial.coeToPowerSeries.ringHom
        (Polynomial.C ((4 : ℤ) ^ n) * (zzPvPoly.comp (Polynomial.X - 1)) ^ n)) *
        (-invOneSub) ^ (3 * n + 1) = _
    simp only [map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
    rw [hcoe]
    have hlast : (PowerSeries.X - 1) ^ (3 * n + 1) *
          (∑ i ∈ Finset.Icc 2 (4 * n),
            PowerSeries.C (zzVPoleNeg1Coeff n i) * PowerSeries.X ^ (4 * n - i)) *
          (-invOneSub) ^ (3 * n + 1) =
        ∑ i ∈ Finset.Icc 2 (4 * n),
          PowerSeries.C (zzVPoleNeg1Coeff n i) * PowerSeries.X ^ (4 * n - i) := by
      calc _ = ((PowerSeries.X - 1) ^ (3 * n + 1) * (-invOneSub) ^ (3 * n + 1)) *
            (∑ i ∈ Finset.Icc 2 (4 * n),
              PowerSeries.C (zzVPoleNeg1Coeff n i) * PowerSeries.X ^ (4 * n - i)) := by ring
        _ = _ := by rw [hcancel, one_mul]
    have hhead : (((∑ j ∈ Finset.Icc 2 (3 * n + 1),
          Polynomial.C (zzVPole0Coeff n j) * (Polynomial.X - 1) ^ (3 * n + 1 - j)) +
        Polynomial.C (zzFourB n) * (Polynomial.X - 1) ^ (3 * n) +
        (Polynomial.X - 1) ^ (3 * n + 1) * (∑ j ∈ Finset.Icc 2 (3 * n + 1),
          Polynomial.C (zzVPole0Coeff n j) * (Polynomial.X - 1) ^ (j - 2)) : Polynomial ℤ) :
            PowerSeries ℤ) =
        (∑ j ∈ Finset.Icc 2 (3 * n + 1),
          PowerSeries.C (zzVPole0Coeff n j) * (PowerSeries.X - 1) ^ (3 * n + 1 - j)) +
        PowerSeries.C (zzFourB n) * (PowerSeries.X - 1) ^ (3 * n) +
        (PowerSeries.X - 1) ^ (3 * n + 1) * (∑ j ∈ Finset.Icc 2 (3 * n + 1),
          PowerSeries.C (zzVPole0Coeff n j) * (PowerSeries.X - 1) ^ (j - 2)) := by
      simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
        Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X]
      congr 1
      · congr 1
        · change Polynomial.coeToPowerSeries.ringHom _ = _
          simp only [map_sum, map_mul, map_pow, map_sub, map_one,
            Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
      · congr 1
        change Polynomial.coeToPowerSeries.ringHom _ = _
        simp only [map_sum, map_mul, map_pow, map_sub, map_one,
          Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
    rw [add_mul, add_mul, add_mul, hlast, hhead]
    ring
  rw [hps, map_add]
  set r := 4 * n - k with hr_def
  have hz1 : PowerSeries.coeff r (PowerSeries.X ^ (4 * n) *
      ((((∑ j ∈ Finset.Icc 2 (3 * n + 1),
          Polynomial.C (zzVPole0Coeff n j) * (Polynomial.X - 1) ^ (3 * n + 1 - j)) +
        Polynomial.C (zzFourB n) * (Polynomial.X - 1) ^ (3 * n) +
        (Polynomial.X - 1) ^ (3 * n + 1) * (∑ j ∈ Finset.Icc 2 (3 * n + 1),
          Polynomial.C (zzVPole0Coeff n j) * (Polynomial.X - 1) ^ (j - 2)) : Polynomial ℤ) :
            PowerSeries ℤ) * (-invOneSub) ^ (3 * n + 1))) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    have : ¬ (4 * n ≤ r) := by omega
    simp [this]
  rw [hz1, zero_add, map_sum]
  rw [Finset.sum_eq_single k]
  · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    simp [hr_def]
  · intro i hi hik
    rw [Finset.mem_Icc] at hi
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    have hne : r ≠ 4 * n - i := by omega
    simp [hne]
  · intro hk_not
    exfalso; exact hk_not (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)

/-- **Large-`k` `2`-Adic Bound on `zzVPoleNeg1Coeff n k`:**
For ALL `2 ≤ k ≤ 4 * n`, `2 ^ (2 * n) ∣ zzVPoleNeg1Coeff n k`. -/
theorem two_pow_two_mul_dvd_zzVPoleNeg1Coeff (n k : ℕ) (hk1 : 2 ≤ k) (hk2 : k ≤ 4 * n) :
    (2 : ℤ) ^ (2 * n) ∣ zzVPoleNeg1Coeff n k := by
  rw [zzVPoleNeg1Coeff_eq_powerSeries_coeff n k hk1 hk2]
  have h4 : (4 : ℤ) ^ n = (2 : ℤ) ^ (2 * n) := by rw [pow_mul]; norm_num
  rw [h4, Polynomial.coe_mul, Polynomial.coe_C, mul_assoc, PowerSeries.coeff_C_mul]
  exact dvd_mul_right _ _

/-- **Newton-Polygon `2`-Adic Divisibility of `zzPsPoly ^ n`:**
For all `n M : ℕ`, `2 ^ ((5 * (4 * n - M) + 1) / 2) ∣ (zzPsPoly ^ n).coeff M`. -/
theorem two_pow_dvd_zzPsPoly_pow_coeff (n M : ℕ) :
    (2 : ℤ) ^ ((5 * (4 * n - M) + 1) / 2) ∣ (zzPsPoly ^ n).coeff M := by
  induction n generalizing M with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    set P : Polynomial ℤ := zzPsPoly ^ n
    have hcoeff : (P * zzPsPoly).coeff M =
        16000000 * P.coeff M -
        2880000 * (if 1 ≤ M then P.coeff (M - 1) else 0) +
        208000 * (if 2 ≤ M then P.coeff (M - 2) else 0) -
        7536 * (if 3 ≤ M then P.coeff (M - 3) else 0) +
        137 * (if 4 ≤ M then P.coeff (M - 4) else 0) -
        (if 5 ≤ M then P.coeff (M - 5) else 0) := by
      have hdef : zzPsPoly = Polynomial.C 16000000 - Polynomial.C 2880000 * Polynomial.X +
          Polynomial.C 208000 * Polynomial.X ^ 2 - Polynomial.C 7536 * Polynomial.X ^ 3 +
          Polynomial.C 137 * Polynomial.X ^ 4 - Polynomial.X ^ 5 := rfl
      rw [hdef]
      simp only [mul_add, mul_sub, Polynomial.coeff_add, Polynomial.coeff_sub]
      have h0 : (P * Polynomial.C 16000000).coeff M = 16000000 * P.coeff M := by
        rw [Polynomial.coeff_mul_C, mul_comm]
      have h1 : (P * (Polynomial.C 2880000 * Polynomial.X)).coeff M =
          2880000 * (if 1 ≤ M then P.coeff (M - 1) else 0) := by
        rw [← mul_assoc, mul_comm P _, mul_assoc, Polynomial.coeff_C_mul]
        cases M with
        | zero => simp
        | succ M => simp [Polynomial.coeff_mul_X]
      have h2 : (P * (Polynomial.C 208000 * Polynomial.X ^ 2)).coeff M =
          208000 * (if 2 ≤ M then P.coeff (M - 2) else 0) := by
        rw [← mul_assoc, mul_comm P _, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
      have h3 : (P * (Polynomial.C 7536 * Polynomial.X ^ 3)).coeff M =
          7536 * (if 3 ≤ M then P.coeff (M - 3) else 0) := by
        rw [← mul_assoc, mul_comm P _, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
      have h4 : (P * (Polynomial.C 137 * Polynomial.X ^ 4)).coeff M =
          137 * (if 4 ≤ M then P.coeff (M - 4) else 0) := by
        rw [← mul_assoc, mul_comm P _, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
      have h5 : (P * Polynomial.X ^ 5).coeff M =
          if 5 ≤ M then P.coeff (M - 5) else 0 := by
        rw [Polynomial.coeff_mul_X_pow']
      rw [h0, h1, h2, h3, h4, h5]
    rw [hcoeff]
    set e := (5 * (4 * (n + 1) - M) + 1) / 2
    refine dvd_sub (dvd_add (dvd_sub (dvd_add (dvd_sub ?_ ?_) ?_) ?_) ?_) ?_
    · have hc : (2 : ℤ) ^ 10 ∣ 16000000 := ⟨15625, by norm_num⟩
      have hmul := mul_dvd_mul hc (ih M)
      rw [← pow_add] at hmul
      exact dvd_trans (pow_dvd_pow 2 (by omega : e ≤ 10 + (5 * (4 * n - M) + 1) / 2)) hmul
    · split_ifs with hM
      · have hc : (2 : ℤ) ^ 9 ∣ 2880000 := ⟨5625, by norm_num⟩
        have hmul := mul_dvd_mul hc (ih (M - 1))
        rw [← pow_add] at hmul
        exact dvd_trans (pow_dvd_pow 2 (by omega : e ≤ 9 + (5 * (4 * n - (M - 1)) + 1) / 2)) hmul
      · simp
    · split_ifs with hM
      · have hc : (2 : ℤ) ^ 7 ∣ 208000 := ⟨1625, by norm_num⟩
        have hmul := mul_dvd_mul hc (ih (M - 2))
        rw [← pow_add] at hmul
        exact dvd_trans (pow_dvd_pow 2 (by omega : e ≤ 7 + (5 * (4 * n - (M - 2)) + 1) / 2)) hmul
      · simp
    · split_ifs with hM
      · have hc : (2 : ℤ) ^ 4 ∣ 7536 := ⟨471, by norm_num⟩
        have hmul := mul_dvd_mul hc (ih (M - 3))
        rw [← pow_add] at hmul
        exact dvd_trans (pow_dvd_pow 2 (by omega : e ≤ 4 + (5 * (4 * n - (M - 3)) + 1) / 2)) hmul
      · simp
    · split_ifs with hM
      · exact dvd_mul_of_dvd_right (dvd_trans
          (pow_dvd_pow 2 (by omega : e ≤ (5 * (4 * n - (M - 4)) + 1) / 2)) (ih (M - 4))) 137
      · simp
    · split_ifs with hM
      · exact dvd_trans (pow_dvd_pow 2 (by omega : e ≤ (5 * (4 * n - (M - 5)) + 1) / 2)) (ih (M - 5))
      · simp

/-- **Small-`k` `2`-Adic Bound on `zzVPoleNeg1Coeff n k` (`2 ≤ k ≤ n`):**
`2 ^ ((5 * n + 2 - k) / 2) ∣ zzVPoleNeg1Coeff n k`. -/
theorem two_pow_small_k_dvd_zzVPoleNeg1Coeff (n k : ℕ) (_hk1 : 2 ≤ k) (hk2 : k ≤ n) :
    (2 : ℤ) ^ ((5 * n + 2 - k) / 2) ∣ zzVPoleNeg1Coeff n k := by
  unfold zzVPoleNeg1Coeff
  refine Finset.dvd_sum fun j hj => ?_
  rw [Finset.mem_filter, Finset.mem_range] at hj
  have h100 : (2 : ℤ) ^ (2 * (j + 1)) ∣ (100 : ℤ) ^ (j + 1) := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (⟨25, by norm_num⟩ : (2 : ℤ) ^ 2 ∣ 100) (j + 1)
  have hps := two_pow_dvd_zzPsPoly_pow_coeff n (3 * n + 1 + j)
  have hmul := mul_dvd_mul h100 hps
  rw [← pow_add] at hmul
  have he : (5 * n + 2 - k) / 2 ≤ 2 * (j + 1) + (5 * (4 * n - (3 * n + 1 + j)) + 1) / 2 := by omega
  exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow 2 he) hmul) _

/-! ### `2`-Adic Valuation Lemmas for `giPow 1 (±1)` and Lifting-the-Exponent on `giPow 3 (-1)` -/

theorem giPow_one_one_two_pow_and_four_dvd (j : ℕ) :
    ((2 : ℤ) ^ (j / 2) ∣ (giPow 1 1 j).1 ∧ (2 : ℤ) ^ (j / 2) ∣ (giPow 1 1 j).2) ∧
    (4 ∣ j → (giPow 1 1 j).2 = 0) := by
  constructor
  · induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j with _ | _ | j
      · simp [giPow]
      · simp [giPow, giMul]
      · have hstep := giPow_add 1 1 j 2
        have hsq : giPow 1 1 2 = (0, 2) := by decide
        rw [hstep, hsq]
        obtain ⟨h1, h2⟩ := ih j (by omega)
        have hexp : (j + 2) / 2 = j / 2 + 1 := by omega
        rw [hexp, pow_succ]
        simp only [giMul]
        constructor
        · have : (giPow 1 1 j).1 * 0 - (giPow 1 1 j).2 * 2 = (-(giPow 1 1 j).2) * 2 := by ring
          rw [this]; exact mul_dvd_mul_right (dvd_neg.mpr h2) 2
        · have : (giPow 1 1 j).1 * 2 + (giPow 1 1 j).2 * 0 = (giPow 1 1 j).1 * 2 := by ring
          rw [this]; exact mul_dvd_mul_right h1 2
  · rintro ⟨q, rfl⟩
    induction q with
    | zero => simp [giPow]
    | succ q ih =>
      have h4 : 4 * (q + 1) = 4 * q + 4 := by omega
      have hp4 : giPow 1 1 4 = (-4, 0) := by decide
      rw [h4, giPow_add, hp4]
      simp only [giMul, ih]
      ring

theorem giPow_one_neg_one_two_pow_and_four_dvd (j : ℕ) :
    ((2 : ℤ) ^ (j / 2) ∣ (giPow 1 (-1) j).1 ∧ (2 : ℤ) ^ (j / 2) ∣ (giPow 1 (-1) j).2) ∧
    (4 ∣ j → (giPow 1 (-1) j).2 = 0) := by
  constructor
  · induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j with _ | _ | j
      · simp [giPow]
      · simp [giPow, giMul]
      · have hstep := giPow_add 1 (-1) j 2
        have hsq : giPow 1 (-1) 2 = (0, -2) := by decide
        rw [hstep, hsq]
        obtain ⟨h1, h2⟩ := ih j (by omega)
        have hexp : (j + 2) / 2 = j / 2 + 1 := by omega
        rw [hexp, pow_succ]
        simp only [giMul]
        constructor
        · have : (giPow 1 (-1) j).1 * 0 - (giPow 1 (-1) j).2 * (-2) = (giPow 1 (-1) j).2 * 2 := by ring
          rw [this]; exact mul_dvd_mul_right h2 2
        · have : (giPow 1 (-1) j).1 * (-2) + (giPow 1 (-1) j).2 * 0 = (-(giPow 1 (-1) j).1) * 2 := by ring
          rw [this]; exact mul_dvd_mul_right (dvd_neg.mpr h1) 2
  · rintro ⟨q, rfl⟩
    induction q with
    | zero => simp [giPow]
    | succ q ih =>
      have h4 : 4 * (q + 1) = 4 * q + 4 := by omega
      have hp4 : giPow 1 (-1) 4 = (-4, 0) := by decide
      rw [h4, giPow_add, hp4]
      simp only [giMul, ih]
      ring

theorem two_pow_dvd_giPow_three_neg_one (j : ℕ) :
    (2 : ℤ) ^ (j / 2) ∣ (giPow 3 (-1) j).1 ∧ (2 : ℤ) ^ (j / 2) ∣ (giPow 3 (-1) j).2 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | _ | j
    · simp [giPow]
    · simp [giPow, giMul]
    · have hstep := giPow_add 3 (-1) j 2
      have hsq : giPow 3 (-1) 2 = (8, -6) := by decide
      rw [hstep, hsq]
      obtain ⟨h1, h2⟩ := ih j (by omega)
      have hexp : (j + 2) / 2 = j / 2 + 1 := by omega
      rw [hexp, pow_succ]
      simp only [giMul]
      constructor
      · have : (giPow 3 (-1) j).1 * 8 - (giPow 3 (-1) j).2 * (-6) =
            ((giPow 3 (-1) j).1 * 4 + (giPow 3 (-1) j).2 * 3) * 2 := by ring
        rw [this]
        exact mul_dvd_mul_right (dvd_add (dvd_mul_of_dvd_left h1 4) (dvd_mul_of_dvd_left h2 3)) 2
      · have : (giPow 3 (-1) j).1 * (-6) + (giPow 3 (-1) j).2 * 8 =
            ((giPow 3 (-1) j).2 * 4 - (giPow 3 (-1) j).1 * 3) * 2 := by ring
        rw [this]
        exact mul_dvd_mul_right (dvd_sub (dvd_mul_of_dvd_left h2 4) (dvd_mul_of_dvd_left h1 3)) 2

/-- Helper: `giPow (a * d) (b * d) k` scales both coordinates by `d ^ k`. -/
theorem giPow_scale (a b d : ℤ) (k : ℕ) :
    (giPow (a * d) (b * d) k).1 = d ^ k * (giPow a b k).1 ∧
    (giPow (a * d) (b * d) k).2 = d ^ k * (giPow a b k).2 := by
  induction k with
  | zero => simp [giPow]
  | succ k ih =>
    simp only [giPow, giMul, ih.1, ih.2, pow_succ]
    constructor <;> ring

/-- Helper: `giPow (giPow a b m).1 (giPow a b m).2 n = giPow a b (m * n)`. -/
theorem giPow_mul_exp (a b : ℤ) (m n : ℕ) :
    giPow (giPow a b m).1 (giPow a b m).2 n = giPow a b (m * n) := by
  induction n with
  | zero => simp [giPow]
  | succ n ih =>
    rw [Nat.mul_succ, giPow_add a b (m * n) m]
    simp only [giPow, ih, Prod.mk.eta]

/-- Helper: if `d ∣ b`, then `d ∣ (giPow a b u).2` for every `u : ℕ`. -/
theorem dvd_giPow_im_of_dvd {a b d : ℤ} (h : d ∣ b) (u : ℕ) : d ∣ (giPow a b u).2 := by
  induction u with
  | zero => simp [giPow]
  | succ u ih =>
    simp only [giPow, giMul]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left ih _)

/-- Lifting-the-exponent for `(4 - 3 i)^(2^a)`: for all `a ≥ 1`, `2^(a + 2) ∣ (giPow 4 (-3) (2^a)).2`. -/
theorem two_pow_dvd_giPow_four_neg_three_pow_two (a : ℕ) (ha : 1 ≤ a) :
    (2 : ℤ) ^ (a + 2) ∣ (giPow 4 (-3) (2 ^ a)).2 := by
  induction a with
  | zero => omega
  | succ a ih =>
    cases a with
    | zero =>
      have h : giPow 4 (-3) 2 = (7, -24) := by decide
      rw [pow_one, h]
      exact ⟨-3, by norm_num⟩
    | succ a =>
      have hpow : 2 ^ (a + 2) = 2 ^ (a + 1) + 2 ^ (a + 1) := by rw [pow_succ]; omega
      rw [hpow, giPow_add]
      simp only [giMul]
      have hih := ih (by omega)
      have heq : (giPow 4 (-3) (2 ^ (a + 1))).1 * (giPow 4 (-3) (2 ^ (a + 1))).2 +
          (giPow 4 (-3) (2 ^ (a + 1))).2 * (giPow 4 (-3) (2 ^ (a + 1))).1 =
          2 * ((giPow 4 (-3) (2 ^ (a + 1))).1 * (giPow 4 (-3) (2 ^ (a + 1))).2) := by ring
      rw [heq, show a + 1 + 1 + 2 = (a + 1 + 2) + 1 by omega, pow_succ']
      exact mul_dvd_mul_left 2 (dvd_mul_of_dvd_right hih _)

/-- **Lifting-the-Exponent Bound on `(3 - i)^m`:**
For EVERY `m ≥ 1`, `2 ^ (m / 2 + m.factorization 2) ∣ 2 * (giPow 3 (-1) m).2`! -/
theorem two_pow_dvd_two_mul_giPow_three_neg_one_im (m : ℕ) (hm : 1 ≤ m) :
    (2 : ℤ) ^ (m / 2 + m.factorization 2) ∣ 2 * (giPow 3 (-1) m).2 := by
  set v := m.factorization 2
  have hv_le : 2 ^ v ∣ m := Nat.ordProj_dvd m 2
  have hm0 : m ≠ 0 := by omega
  rcases v with _ | _ | v'
  · -- v = 0 (m odd)
    simp only [add_zero]
    exact dvd_mul_of_dvd_right (two_pow_dvd_giPow_three_neg_one m).2 2
  · -- v = 1 (m ≡ 2 mod 4)
    rw [pow_succ']
    exact mul_dvd_mul_left 2 (two_pow_dvd_giPow_three_neg_one m).2
  · -- v = v' + 2 ≥ 2 (4 ∣ m): write m = 2 * (2^(v'+1) * u)
    obtain ⟨u, hu⟩ := hv_le
    have hM_eq : m = 2 * (2 ^ (v' + 1) * u) := by
      calc m = 2 ^ (v' + 2) * u := hu
        _ = 2 * (2 ^ (v' + 1) * u) := by rw [pow_succ']; ring
    set M := 2 ^ (v' + 1) * u
    have hm_half : m / 2 = M := by omega
    have hgi2 : giPow 3 (-1) 2 = (4 * 2, (-3) * 2) := by decide
    have hscale : giPow 3 (-1) m = giPow (4 * 2) ((-3) * 2) M := by
      rw [hM_eq, ← giPow_mul_exp 3 (-1) 2 M, hgi2]
    have him_scale : (giPow 3 (-1) m).2 = (2 : ℤ) ^ M * (giPow 4 (-3) M).2 := by
      rw [hscale]
      exact (giPow_scale 4 (-3) 2 M).2
    have him_M : (2 : ℤ) ^ (v' + 3) ∣ (giPow 4 (-3) M).2 := by
      have hmul : giPow 4 (-3) M =
          giPow (giPow 4 (-3) (2 ^ (v' + 1))).1 (giPow 4 (-3) (2 ^ (v' + 1))).2 u :=
        (giPow_mul_exp 4 (-3) (2 ^ (v' + 1)) u).symm
      rw [hmul]
      exact dvd_giPow_im_of_dvd (two_pow_dvd_giPow_four_neg_three_pow_two (v' + 1) (by omega)) u
    rw [hm_half, him_scale]
    have h1 : (2 : ℤ) ^ (M + (v' + 3)) ∣ (2 : ℤ) ^ M * (giPow 4 (-3) M).2 := by
      rw [pow_add]; exact mul_dvd_mul_left _ him_M
    have h2 : (2 : ℤ) ^ (M + (v' + 2)) ∣ (2 : ℤ) ^ M * (giPow 4 (-3) M).2 :=
      dvd_trans (pow_dvd_pow 2 (by omega : M + (v' + 2) ≤ M + (v' + 3))) h1
    exact dvd_mul_of_dvd_right h2 2

/-! ### `2`-Adic Integrality (`TwoAdicInt`) and Proof of `¬ (2 ∣ (zzA n / 2^(5*n/2 - 2)).den)` -/

/-- A rational number `q` is `2`-adically integral if its reduced denominator is odd. -/
def TwoAdicInt (q : ℚ) : Prop := ¬ (2 ∣ q.den)

theorem twoAdicInt_zero : TwoAdicInt 0 := by simp [TwoAdicInt]

theorem twoAdicInt_intCast (a : ℤ) : TwoAdicInt (a : ℚ) := by simp [TwoAdicInt]

theorem twoAdicInt_neg {q : ℚ} (hq : TwoAdicInt q) : TwoAdicInt (-q) := by
  simpa [TwoAdicInt] using hq

theorem twoAdicInt_add {p q : ℚ} (hp : TwoAdicInt p) (hq : TwoAdicInt q) :
    TwoAdicInt (p + q) := by
  unfold TwoAdicInt at hp hq ⊢
  intro h2
  have hdvd : (p + q).den ∣ p.den * q.den := by
    refine rat_den_dvd_of_exists_int_mul ⟨p.num * (q.den : ℤ) + q.num * (p.den : ℤ), ?_⟩
    have hp_ne : (p.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.den_nz
    have hq_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    push_cast
    rw [mul_add]
    have h1 : (p.den : ℚ) * (q.den : ℚ) * p = (p.num : ℚ) * (q.den : ℚ) := by
      rw [mul_right_comm, mul_comm (p.den : ℚ) p, Rat.mul_den_eq_num]
    have h2' : (p.den : ℚ) * (q.den : ℚ) * q = (q.num : ℚ) * (p.den : ℚ) := by
      rw [mul_assoc, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num, mul_comm]
    rw [h1, h2']
  have h2mul := dvd_trans h2 hdvd
  rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp h2mul with h | h
  · exact hp h
  · exact hq h

theorem twoAdicInt_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, TwoAdicInt (f i)) : TwoAdicInt (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using twoAdicInt_zero
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact twoAdicInt_add (hf i (Finset.mem_insert_self i t))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Key `2`-adic criterion: if `b ≠ 0` and `2 ^ (b.factorization 2) ∣ a`, then `(a : ℚ) / b` is
`2`-adically integral (`¬ (2 ∣ den)`). -/
theorem twoAdicInt_div_of_dvd {a : ℤ} {b : ℕ} (hb : b ≠ 0)
    (h : (2 : ℤ) ^ (b.factorization 2) ∣ a) : TwoAdicInt ((a : ℚ) / (b : ℚ)) := by
  set v := b.factorization 2
  have hv_dvd : 2 ^ v ∣ b := Nat.ordProj_dvd b 2
  obtain ⟨b_odd, hb_eq⟩ := hv_dvd
  have hb_odd_ne : b_odd ≠ 0 := by intro h0; rw [h0, mul_zero] at hb_eq; exact hb hb_eq
  have h2_not_dvd : ¬ (2 ∣ b_odd) := by
    intro h2
    have hpow : 2 ^ (v + 1) ∣ b := by
      rw [hb_eq, pow_succ]
      exact mul_dvd_mul_left (2 ^ v) h2
    have hle : v + 1 ≤ b.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hb).mp hpow
    omega
  obtain ⟨a', ha'⟩ := h
  have hrat : (a : ℚ) / (b : ℚ) = (a' : ℚ) / (b_odd : ℚ) := by
    rw [ha', hb_eq]
    push_cast
    have h2v_ne : (2 : ℚ) ^ v ≠ 0 := by positivity
    have hbo_ne : (b_odd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_odd_ne
    field_simp [h2v_ne, hbo_ne]
  have hden_dvd : ((a : ℚ) / (b : ℚ)).den ∣ b_odd := by
    refine rat_den_dvd_of_exists_int_mul ⟨a', ?_⟩
    rw [hrat]
    have hbo_ne : (b_odd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_odd_ne
    field_simp [hbo_ne]
  intro h2
  exact h2_not_dvd (dvd_trans h2 hden_dvd)

/-- **Exact `2`-Adic Cancellation on `zzAQuot n`:**
For all `n ≥ 1`, `zzAQuot n / 2 ^ (5 * n / 2 - 2)` has strictly odd denominator! -/
theorem twoAdicInt_zzAQuot_div_two_pow (n : ℕ) (hn : 1 ≤ n) :
    TwoAdicInt (zzAQuot n / (2 : ℚ) ^ (5 * n / 2 - 2)) := by
  rw [zzAQuot_eq_v_form, Finset.sum_div]
  refine twoAdicInt_sum _ _ fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  set e := 5 * n / 2 - 2
  set m := k - 1
  have hm1 : 1 ≤ m := by omega
  have hterm_eq :
      (-(zzVPoleNeg1Coeff n k : ℚ) * ((giPow 3 (-1) m).2 : ℚ) /
          ((m : ℚ) * (5 : ℚ) ^ m)) / (2 : ℚ) ^ e =
      ((-(2 * (zzVPoleNeg1Coeff n k * (giPow 3 (-1) m).2)) : ℤ) : ℚ) /
        (((2 * 2 ^ e * (m * 5 ^ m) : ℕ) : ℚ)) := by
    push_cast
    have h2e : (2 : ℚ) ^ e ≠ 0 := by positivity
    have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have h5m : (5 : ℚ) ^ m ≠ 0 := by positivity
    field_simp [h2e, hm_ne, h5m]
  rw [hterm_eq]
  have hb_ne : 2 * 2 ^ e * (m * 5 ^ m) ≠ 0 := by positivity
  have hfac_b : (2 * 2 ^ e * (m * 5 ^ m)).factorization 2 = 1 + e + m.factorization 2 := by
    have h5ne : 5 ^ m ≠ 0 := by positivity
    have hmne : m ≠ 0 := by omega
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by norm_num) (by positivity),
      Nat.factorization_mul hmne h5ne,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two,
      Nat.Prime.factorization_pow Nat.prime_two,
      Nat.Prime.factorization_pow (by decide : Nat.Prime 5)]
    simp
  refine twoAdicInt_div_of_dvd hb_ne ?_
  rw [hfac_b]
  refine dvd_neg.mpr ?_
  have him := two_pow_dvd_two_mul_giPow_three_neg_one_im m hm1
  have hdvd_d : (2 : ℤ) ^ (1 + e - m / 2) ∣ zzVPoleNeg1Coeff n k := by
    by_cases hkn : k ≤ n
    · exact dvd_trans (pow_dvd_pow 2 (by omega : 1 + e - m / 2 ≤ (5 * n + 2 - k) / 2))
        (two_pow_small_k_dvd_zzVPoleNeg1Coeff n k hk.1 hkn)
    · exact dvd_trans (pow_dvd_pow 2 (by omega : 1 + e - m / 2 ≤ 2 * n))
        (two_pow_two_mul_dvd_zzVPoleNeg1Coeff n k hk.1 hk.2)
  have hmul := mul_dvd_mul hdvd_d him
  rw [← pow_add] at hmul
  have heq : zzVPoleNeg1Coeff n k * (2 * (giPow 3 (-1) m).2) =
      2 * (zzVPoleNeg1Coeff n k * (giPow 3 (-1) m).2) := by ring
  rw [heq] at hmul
  exact dvd_trans (pow_dvd_pow 2 (by omega : 1 + e + m.factorization 2 ≤
    1 + e - m / 2 + (m / 2 + m.factorization 2))) hmul

/-- **Exact `2`-Adic Cancellation on `zzAPolar n`:**
For all `n ≥ 1`, `zzAPolar n / 2 ^ (5 * n / 2 - 2)` has strictly odd denominator! -/
theorem twoAdicInt_zzAPolar_div_two_pow (n : ℕ) (_hn : 1 ≤ n) :
    TwoAdicInt (zzAPolar n / (2 : ℚ) ^ (5 * n / 2 - 2)) := by
  rw [zzAPolar_eq_v_form, Finset.sum_div]
  refine twoAdicInt_sum _ _ fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  set e := 5 * n / 2 - 2
  by_cases h4 : 4 ∣ j
  · have h0a : (giPow 1 (-1) j).2 = 0 := (giPow_one_neg_one_two_pow_and_four_dvd j).2 h4
    have h0b : (giPow 1 1 j).2 = 0 := (giPow_one_one_two_pow_and_four_dvd j).2 h4
    simp only [h0a, h0b, Int.cast_zero, neg_zero, zero_div, add_zero, mul_zero, zero_div]
    exact twoAdicInt_zero
  · have hvj_le : j.factorization 2 ≤ 1 := by
      by_contra hgt
      have hge : 2 ≤ j.factorization 2 := by omega
      have h4dvd : 2 ^ 2 ∣ j :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr hge
      exact h4 (by simpa using h4dvd)
    have hsplit :
        ((zzVPole0Coeff n (j + 1) : ℚ) / (j : ℚ) *
          (-((giPow 1 (-1) j).2 : ℚ) + ((giPow 1 1 j).2 : ℚ) / (2 : ℚ) ^ j)) / (2 : ℚ) ^ e =
        ((-(zzVPole0Coeff n (j + 1) * (giPow 1 (-1) j).2) : ℤ) : ℚ) /
          (((2 ^ e * j : ℕ) : ℚ)) +
        ((zzVPole0Coeff n (j + 1) * (giPow 1 1 j).2 : ℤ) : ℚ) /
          (((2 ^ (e + j) * j : ℕ) : ℚ)) := by
      push_cast
      rw [pow_add]
      have h2e : (2 : ℚ) ^ e ≠ 0 := by positivity
      have h2j : (2 : ℚ) ^ j ≠ 0 := by positivity
      have hj_ne : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
      field_simp [h2e, h2j, hj_ne]
    rw [hsplit]
    have hc := two_pow_dvd_zzVPole0Coeff n (j + 1) (by omega) (by omega)
    refine twoAdicInt_add ?_ ?_
    · have hb_ne : 2 ^ e * j ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ (by norm_num)) (by omega)
      have hfac : (2 ^ e * j).factorization 2 = e + j.factorization 2 := by
        rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two]
        simp
      refine twoAdicInt_div_of_dvd hb_ne ?_
      rw [hfac]
      refine dvd_neg.mpr ?_
      have hmul := mul_dvd_mul hc (giPow_one_neg_one_two_pow_and_four_dvd j).1.2
      rw [← pow_add] at hmul
      exact dvd_trans (pow_dvd_pow 2 (by omega : e + j.factorization 2 ≤
        2 * n + (n + (j + 1)) / 2 + j / 2)) hmul
    · have hb_ne : 2 ^ (e + j) * j ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ (by norm_num)) (by omega)
      have hfac : (2 ^ (e + j) * j).factorization 2 = e + j + j.factorization 2 := by
        rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two]
        simp
      refine twoAdicInt_div_of_dvd hb_ne ?_
      rw [hfac]
      have hmul := mul_dvd_mul hc (giPow_one_one_two_pow_and_four_dvd j).1.2
      rw [← pow_add] at hmul
      exact dvd_trans (pow_dvd_pow 2 (by omega : e + j + j.factorization 2 ≤
        2 * n + (n + (j + 1)) / 2 + j / 2)) hmul

/-- **Headline `2`-Adic Cancellation Theorem for `zzA n`:**
For EVERY `n ≥ 1`, `zzA n / 2 ^ (5 * n / 2 - 2)` has strictly ODD reduced denominator! -/
theorem zzA_div_two_pow_den_odd (n : ℕ) (hn : 1 ≤ n) :
    ¬ (2 ∣ (zzA n / (2 : ℚ) ^ (5 * n / 2 - 2)).den) := by
  have h : zzA n / (2 : ℚ) ^ (5 * n / 2 - 2) =
      zzAQuot n / (2 : ℚ) ^ (5 * n / 2 - 2) + zzAPolar n / (2 : ℚ) ^ (5 * n / 2 - 2) := by
    unfold zzA; ring
  rw [h]
  exact twoAdicInt_add (twoAdicInt_zzAQuot_div_two_pow n hn) (twoAdicInt_zzAPolar_div_two_pow n hn)

/-- For EVERY `n ≥ 1`, the reduced denominator of `zzA n / 2 ^ (5 * n / 2 - 2)` divides
`lcmUpto (4 * n)` (and is strictly odd)! -/
theorem zzA_div_two_pow_den_dvd_lcmUpto (n : ℕ) (hn : 1 ≤ n) :
    (zzA n / (2 : ℚ) ^ (5 * n / 2 - 2)).den ∣ lcmUpto (4 * n) := by
  set e := 5 * n / 2 - 2
  set q := zzA n / (2 : ℚ) ^ e
  have hodd : ¬ (2 ∣ q.den) := zzA_div_two_pow_den_odd n hn
  have hcop : Nat.Coprime q.den (2 ^ e) := by
    refine Nat.Coprime.pow_right e ?_
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd |>.symm
  have hdvd_mul : q.den ∣ 2 ^ e * lcmUpto (4 * n) := by
    obtain ⟨A, hA⟩ := exists_int_lcmUpto_mul_zzA n
    refine rat_den_dvd_of_exists_int_mul ⟨A, ?_⟩
    push_cast
    have h2e : (2 : ℚ) ^ e ≠ 0 := by positivity
    calc (A : ℚ) = (lcmUpto (4 * n) : ℚ) * zzA n := hA
      _ = (2 : ℚ) ^ e * (lcmUpto (4 * n) : ℚ) * (zzA n / (2 : ℚ) ^ e) := by field_simp [h2e]
  exact hcop.dvd_of_dvd_mul_left hdvd_mul

/-! ## Section 5: Uniform `∀ k : ℕ` Prime-Window Exclusion `(3n / (3k + 2), 2n / (2k + 1)]` via Frobenius Exact Derivative in `ZMod p` -/

/-- A polynomial over `R` is even if all its odd-degree coefficients vanish. -/
def IsEvenPoly {R : Type*} [Semiring R] (P : Polynomial R) : Prop :=
  ∀ d : ℕ, Odd d → P.coeff d = 0

/-- A polynomial over `R` is odd if all its even-degree coefficients vanish. -/
def IsOddPoly {R : Type*} [Semiring R] (P : Polynomial R) : Prop :=
  ∀ d : ℕ, Even d → P.coeff d = 0

theorem isEvenPoly_C {R : Type*} [Semiring R] (c : R) : IsEvenPoly (Polynomial.C c) := by
  intro d hd
  rw [Polynomial.coeff_C]
  have hd0 : d ≠ 0 := by rcases hd with ⟨k, rfl⟩; omega
  simp [hd0]

theorem isEvenPoly_X_sq {R : Type*} [Semiring R] : IsEvenPoly (Polynomial.X ^ 2 : Polynomial R) := by
  intro d hd
  rw [Polynomial.coeff_X_pow]
  have hd2 : d ≠ 2 := by rcases hd with ⟨k, rfl⟩; omega
  simp [hd2]

theorem isEvenPoly_add {R : Type*} [Semiring R] {P Q : Polynomial R}
    (hP : IsEvenPoly P) (hQ : IsEvenPoly Q) : IsEvenPoly (P + Q) := by
  intro d hd
  rw [Polynomial.coeff_add, hP d hd, hQ d hd, add_zero]

theorem isEvenPoly_sub {R : Type*} [Ring R] {P Q : Polynomial R}
    (hP : IsEvenPoly P) (hQ : IsEvenPoly Q) : IsEvenPoly (P - Q) := by
  intro d hd
  rw [Polynomial.coeff_sub, hP d hd, hQ d hd, sub_zero]

theorem isEvenPoly_mul {R : Type*} [Semiring R] {P Q : Polynomial R}
    (hP : IsEvenPoly P) (hQ : IsEvenPoly Q) : IsEvenPoly (P * Q) := by
  intro d hd
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  rcases Nat.even_or_odd x.1 with h1 | h1
  · have h2 : Odd x.2 := by
      rcases hd with ⟨a, ha⟩; rcases h1 with ⟨b, hb⟩
      refine ⟨a - b, ?_⟩; omega
    rw [hQ x.2 h2, mul_zero]
  · rw [hP x.1 h1, zero_mul]

theorem isEvenPoly_pow {R : Type*} [Semiring R] {P : Polynomial R}
    (hP : IsEvenPoly P) (k : ℕ) : IsEvenPoly (P ^ k) := by
  induction k with
  | zero => simpa using isEvenPoly_C (1 : R)
  | succ k ih => rw [pow_succ]; exact isEvenPoly_mul ih hP

theorem isOddPoly_X_pow_mul_even {R : Type*} [Semiring R] {m : ℕ} (hm : Odd m)
    {Q : Polynomial R} (hQ : IsEvenPoly Q) : IsOddPoly (Polynomial.X ^ m * Q) := by
  intro d hd
  rw [Polynomial.coeff_X_pow_mul']
  split_ifs with hmd
  · have hodd : Odd (d - m) := by
      rcases hd with ⟨a, ha⟩; rcases hm with ⟨b, hb⟩
      refine ⟨a - b - 1, ?_⟩; omega
    exact hQ (d - m) hodd
  · rfl

/-- The non-`p`-power polynomial `H(t) = t^{2r - p} (t⁴ + 6t² + 25)^{2r - p} (25 - t²)^{2p - 3r - 1}`
in `Polynomial (ZMod p)`. -/
noncomputable def zzFrobH (p r : ℕ) : Polynomial (ZMod p) :=
  Polynomial.X ^ (2 * r - p) *
    ((Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 + 25) ^ (2 * r - p) *
      (25 - Polynomial.X ^ 2) ^ (2 * p - 3 * r - 1))

theorem zzFrobH_isOdd (p r : ℕ) (hp_odd : Odd p) (hlo : p ≤ 2 * r) :
    IsOddPoly (zzFrobH p r) := by
  unfold zzFrobH
  have hm_odd : Odd (2 * r - p) := by
    rcases hp_odd with ⟨a, rfl⟩
    refine ⟨r - a - 1, ?_⟩; omega
  refine isOddPoly_X_pow_mul_even hm_odd (isEvenPoly_mul (isEvenPoly_pow ?_ _) (isEvenPoly_pow ?_ _))
  · have hX4 : (Polynomial.X : Polynomial (ZMod p)) ^ 4 = Polynomial.X ^ 2 * Polynomial.X ^ 2 := by ring
    have h6 : (6 : Polynomial (ZMod p)) * Polynomial.X ^ 2 = Polynomial.C 6 * Polynomial.X ^ 2 := by
      rw [map_ofNat]
    have h25 : (25 : Polynomial (ZMod p)) = Polynomial.C 25 := (map_ofNat Polynomial.C 25).symm
    rw [hX4, h6, h25]
    exact isEvenPoly_add (isEvenPoly_add (isEvenPoly_mul isEvenPoly_X_sq isEvenPoly_X_sq)
      (isEvenPoly_mul (isEvenPoly_C 6) isEvenPoly_X_sq)) (isEvenPoly_C 25)
  · have h25 : (25 : Polynomial (ZMod p)) = Polynomial.C 25 := (map_ofNat Polynomial.C 25).symm
    rw [h25]
    exact isEvenPoly_sub (isEvenPoly_C 25) isEvenPoly_X_sq

theorem zzFrobH_natDegree_le (p r : ℕ) (hlo : p ≤ 2 * r) (hhi : 3 * r < 2 * p) :
    (zzFrobH p r).natDegree ≤ 4 * r - p - 2 := by
  unfold zzFrobH
  have h1 : (Polynomial.X ^ (2 * r - p) : Polynomial (ZMod p)).natDegree ≤ 2 * r - p :=
    Polynomial.natDegree_X_pow_le (2 * r - p)
  have h2 : ((Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 + 25 : Polynomial (ZMod p)) ^ (2 * r - p)).natDegree ≤
      4 * (2 * r - p) := by
    refine le_trans Polynomial.natDegree_pow_le ?_
    have hd : (Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 + 25 : Polynomial (ZMod p)).natDegree ≤ 4 := by
      compute_degree!
    nlinarith
  have h3 : ((25 - Polynomial.X ^ 2 : Polynomial (ZMod p)) ^ (2 * p - 3 * r - 1)).natDegree ≤
      2 * (2 * p - 3 * r - 1) := by
    refine le_trans Polynomial.natDegree_pow_le ?_
    have hd : (25 - Polynomial.X ^ 2 : Polynomial (ZMod p)).natDegree ≤ 2 := by compute_degree!
    nlinarith
  have htot := le_trans (Polynomial.natDegree_mul_le)
    (Nat.add_le_add h1 (le_trans Polynomial.natDegree_mul_le (Nat.add_le_add h2 h3)))
  omega

/-- **Core Characteristic-`p` Vanishing Lemma:**
For any odd prime `p` and `r` with `p ≤ 2 * r` and `3 * r < 2 * p`, EVERY coefficient `[t^d] H(t)`
with `p ∣ (d + 1)` vanishes identically in `ZMod p`! -/
theorem zzFrobH_coeff_eq_zero_of_dvd (p r d : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hlo : p ≤ 2 * r) (hhi : 3 * r < 2 * p) (hd : p ∣ d + 1) :
    (zzFrobH p r).coeff d = 0 := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  rcases hd with ⟨m, hm⟩
  rcases m with _ | m
  · omega
  rcases m with _ | m
  · -- m = 1: d = p - 1 is EVEN while zzFrobH is strictly ODD!
    have hd_even : Even d := by
      rcases hp_odd with ⟨a, rfl⟩
      refine ⟨a, ?_⟩; omega
    exact zzFrobH_isOdd p r hp_odd hlo d hd_even
  · -- m ≥ 2: d ≥ 2 * p - 1 > 4 * r - p - 2 ≥ natDegree (zzFrobH p r)!
    have hdeg := zzFrobH_natDegree_le p r hlo hhi
    have hd2p : 2 * p ≤ d + 1 := by nlinarith
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Explicit polynomial antiderivative `A(t) ∈ 𝔽_p[t]` satisfying `A'(t) = H(t)`. -/
noncomputable def zzFrobA (p r : ℕ) : Polynomial (ZMod p) :=
  ∑ d ∈ Finset.range (2 * p),
    Polynomial.C ((zzFrobH p r).coeff d * (((d + 1 : ℕ) : ZMod p)⁻¹)) * Polynomial.X ^ (d + 1)

theorem zzFrobA_derivative (p r : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hlo : p ≤ 2 * r) (hhi : 3 * r < 2 * p) :
    Polynomial.derivative (zzFrobA p r) = zzFrobH p r := by
  have : Fact p.Prime := ⟨hp⟩
  ext d
  unfold zzFrobA
  rw [map_sum]
  change (Polynomial.lcoeff (ZMod p) d) (∑ i ∈ Finset.range (2 * p), _) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply]
  have hterm : ∀ i ∈ Finset.range (2 * p),
      (Polynomial.derivative (Polynomial.C ((zzFrobH p r).coeff i * (((i + 1 : ℕ) : ZMod p)⁻¹)) *
        Polynomial.X ^ (i + 1))).coeff d =
      if i = d then (zzFrobH p r).coeff d else 0 := by
    intro i _
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp only [Nat.add_sub_cancel]
    by_cases h : i = d
    · simp only [h, ↓reduceIte, mul_one]
      by_cases hdiv : p ∣ d + 1
      · have hz := zzFrobH_coeff_eq_zero_of_dvd p r d hp hp2 hlo hhi hdiv
        simp [hz]
      · have hne : ((d + 1 : ℕ) : ZMod p) ≠ 0 := by
          intro h0
          exact hdiv ((ZMod.natCast_eq_zero_iff (d + 1) p).mp h0)
        rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
    · simp only [h, Ne.symm h, ↓reduceIte, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hlt
  · rfl
  · have hdeg := zzFrobH_natDegree_le p r hlo hhi
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- In `Polynomial (ZMod p)`, `derivative (f ^ p) = 0`. -/
theorem polynomial_derivative_pow_char (p : ℕ) (f : Polynomial (ZMod p)) :
    Polynomial.derivative (f ^ p) = 0 := by
  rw [Polynomial.derivative_pow]
  have hp0 : Polynomial.C ((p : ℕ) : ZMod p) = 0 := by
    rw [ZMod.natCast_self, map_zero]
  rw [hp0, zero_mul, zero_mul]

/-- In `PowerSeries (ZMod p)`, `derivative (f ^ p) = 0`. -/
theorem powerSeries_derivative_pow_char (p : ℕ) (f : PowerSeries (ZMod p)) :
    PowerSeries.derivative (f ^ p) = 0 := by
  have h1 : ∀ k : ℕ, PowerSeries.derivative (f ^ k) =
      PowerSeries.C ((k : ℕ) : ZMod p) * f ^ (k - 1) * PowerSeries.derivative f := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k =>
        rw [pow_succ, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul]
        simp only [Nat.add_sub_cancel]
        rw [pow_succ f k]
        push_cast
        simp only [map_add, map_one]
        ring
  rw [h1 p, ZMod.natCast_self, map_zero, zero_mul, zero_mul]

/-- Nonlinear arithmetic helper relating `(2k + 1) p ≤ 2n` and `3n < (3k + 2) p` to `r = n - k p`. -/
theorem zz_window_rem_bounds {p n k : ℕ}
    (hlo : (2 * k + 1) * p ≤ 2 * n) (hhi : 3 * n < (3 * k + 2) * p) :
    k * p ≤ n ∧ p ≤ 2 * (n - k * p) ∧ 3 * (n - k * p) < 2 * p ∧
      2 * n = (2 * k + 1) * p + (2 * (n - k * p) - p) ∧
      (3 * k + 2) * p = (2 * p - 3 * (n - k * p) - 1) + (3 * n + 1) := by
  have ha : (2 * k + 1) * p = 2 * (k * p) + p := by ring
  have hb : (3 * k + 2) * p = 3 * (k * p) + 2 * p := by ring
  rw [ha] at hlo ⊢
  rw [hb] at hhi ⊢
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Helper: exact `Polynomial (ZMod p)` Frobenius factorization of
`X^{2n} (X⁴ + 6X² + 25)^{2n} (25 - X²)^{2p - 3r - 1}`. -/
theorem zz_frob_poly_factor (p n k : ℕ) (hlo : (2 * k + 1) * p ≤ 2 * n)
    (hhi : 3 * n < (3 * k + 2) * p) :
    let r := n - k * p
    (Polynomial.X ^ (2 * n) * (Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 + 25) ^ (2 * n) *
      (25 - Polynomial.X ^ 2) ^ (2 * p - 3 * r - 1) : Polynomial (ZMod p)) =
    (Polynomial.X ^ (2 * k + 1) * (Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 + 25) ^ (2 * k + 1)) ^ p *
      zzFrobH p r := by
  intro r
  have hb := zz_window_rem_bounds hlo hhi
  have h2n : 2 * n = (2 * k + 1) * p + (2 * r - p) := hb.2.2.2.1
  unfold zzFrobH
  set A : Polynomial (ZMod p) := Polynomial.X
  set B : Polynomial (ZMod p) := Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 + 25
  set C : Polynomial (ZMod p) := 25 - Polynomial.X ^ 2
  rw [mul_pow, ← pow_mul, ← pow_mul, h2n, pow_add, pow_add]
  ring

/-- **Theorem 5A (Uniform `∀ k : ℕ` Quotient Coefficient Divisibility Mod `p`):**
For every odd prime `p`, `n k : ℕ` with `(2k + 1) p ≤ 2n` and `3n < (3k + 2) p`, and every `d : ℕ`
with `p ∣ (d + 1)`, `(p : ℤ) ∣ (zzQuotPoly n).coeff d`. -/
theorem prime_dvd_zzQuotPoly_coeff_of_window (p n k d : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hlo : (2 * k + 1) * p ≤ 2 * n) (hhi : 3 * n < (3 * k + 2) * p) (hd : p ∣ d + 1) :
    (p : ℤ) ∣ (zzQuotPoly n).coeff d := by
  have : Fact p.Prime := ⟨hp⟩
  have hb := zz_window_rem_bounds hlo hhi
  set r := n - k * p
  have hr_lo : p ≤ 2 * r := hb.2.1
  have hr_hi : 3 * r < 2 * p := hb.2.2.1
  set G₁ : Polynomial (ZMod p) :=
    Polynomial.X ^ (2 * k + 1) * (Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 + 25) ^ (2 * k + 1)
  set D₁ : Polynomial (ZMod p) := (25 - Polynomial.X ^ 2) ^ (3 * k + 2)
  have hD1_lead : (25 - Polynomial.X ^ 2 : Polynomial (ZMod p)).natDegree = 2 ∧
      (25 - Polynomial.X ^ 2 : Polynomial (ZMod p)).leadingCoeff = -1 := by
    have hneg : (25 - Polynomial.X ^ 2 : Polynomial (ZMod p)) =
        Polynomial.C (-1) * Polynomial.X ^ 2 + Polynomial.C 25 := by
      rw [map_neg, map_one, map_ofNat]; ring
    rw [hneg]
    have hdeg1 : (Polynomial.C (-1 : ZMod p) * Polynomial.X ^ 2).natDegree = 2 :=
      Polynomial.natDegree_C_mul_X_pow 2 (-1 : ZMod p) (by simp)
    have hdeg2 : (Polynomial.C (25 : ZMod p)).natDegree < 2 := by simp
    have hdeg : (Polynomial.C (-1 : ZMod p) * Polynomial.X ^ 2 + Polynomial.C 25).natDegree = 2 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hdeg1]
    refine ⟨hdeg, ?_⟩
    rw [Polynomial.leadingCoeff, hdeg, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C]
    simp
  have hDp_deg : (D₁ ^ p).natDegree = (6 * k + 4) * p := by
    simp only [D₁, ← pow_mul]
    rw [Polynomial.natDegree_pow' (by rw [hD1_lead.2]; simp), hD1_lead.1]
    ring
  have hDp_ne : D₁ ^ p ≠ 0 := by
    intro h0
    have hdeg0 : (D₁ ^ p).natDegree = 0 := by rw [h0]; simp
    have hpos : 0 < (6 * k + 4) * p := Nat.mul_pos (by omega) hp.pos
    omega
  -- Euclidean division of `5 * G₁^p * zzFrobA p r` by `D₁^p` in `Polynomial (ZMod p)`
  set F : Polynomial (ZMod p) := 5 * G₁ ^ p * zzFrobA p r
  set Qt : Polynomial (ZMod p) := F / (D₁ ^ p)
  set Rt : Polynomial (ZMod p) := F % (D₁ ^ p)
  have hdiv_F : D₁ ^ p * Qt + Rt = F := EuclideanDomain.div_add_mod F (D₁ ^ p)
  have hRt_deg : Rt.degree < (D₁ ^ p).degree := Polynomial.degree_mod_lt F hDp_ne
  -- Differentiate `D₁^p * Qt + Rt = 5 * G₁^p * zzFrobA p r` in char p
  have hderiv_F : D₁ ^ p * Polynomial.derivative Qt + Polynomial.derivative Rt =
      5 * G₁ ^ p * zzFrobH p r := by
    have h := congrArg Polynomial.derivative hdiv_F
    simp only [map_add, Polynomial.derivative_mul, polynomial_derivative_pow_char p D₁,
      zero_mul, zero_add] at h
    have hrhs : Polynomial.derivative F = 5 * G₁ ^ p * zzFrobH p r := by
      simp only [F, Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, zero_add,
        polynomial_derivative_pow_char p G₁, mul_zero,
        zzFrobA_derivative p r hp hp2 hr_lo hr_hi]
    rwa [hrhs] at h
  -- Map `zz_poly_div_eq n` to `Polynomial (ZMod p)` and multiply by `(25 - X^2)^(2p - 3r - 1)`
  set Qp : Polynomial (ZMod p) := Polynomial.map (Int.castRingHom (ZMod p)) (zzQuotPoly n)
  set Rp : Polynomial (ZMod p) := Polynomial.map (Int.castRingHom (ZMod p)) (zzRemPoly n)
  have hdiv_Q : D₁ ^ p * Qp + Rp * (25 - Polynomial.X ^ 2) ^ (2 * p - 3 * r - 1) =
      5 * G₁ ^ p * zzFrobH p r := by
    have hmap := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) (zz_poly_div_eq n)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_ofNat, eq_intCast, Int.cast_ofNat] at hmap
    have hmul := congrArg (· * (25 - Polynomial.X ^ 2 : Polynomial (ZMod p)) ^ (2 * p - 3 * r - 1)) hmap
    have hlhs_frob : (5 * Polynomial.X ^ (2 * n) * (Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 + 25) ^ (2 * n) *
        (25 - Polynomial.X ^ 2) ^ (2 * p - 3 * r - 1) : Polynomial (ZMod p)) =
        5 * G₁ ^ p * zzFrobH p r := by
      have hf := zz_frob_poly_factor p n k hlo hhi
      calc (5 * Polynomial.X ^ (2 * n) * (Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 + 25) ^ (2 * n) *
            (25 - Polynomial.X ^ 2) ^ (2 * p - 3 * r - 1) : Polynomial (ZMod p))
          = 5 * (Polynomial.X ^ (2 * n) * (Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 + 25) ^ (2 * n) *
              (25 - Polynomial.X ^ 2) ^ (2 * p - 3 * r - 1)) := by ring
        _ = 5 * (G₁ ^ p * zzFrobH p r) := by rw [hf]
        _ = 5 * G₁ ^ p * zzFrobH p r := by ring
    have hD_pow : ((25 - Polynomial.X ^ 2 : Polynomial (ZMod p)) ^ (3 * n + 1)) *
        (25 - Polynomial.X ^ 2) ^ (2 * p - 3 * r - 1) = D₁ ^ p := by
      simp only [D₁, ← pow_add, ← pow_mul]
      congr 1; linarith [hb.2.2.2.2]
    change _ = (Qp * (25 - Polynomial.X ^ 2) ^ (3 * n + 1) + Rp) *
        (25 - Polynomial.X ^ 2) ^ (2 * p - 3 * r - 1) at hmul
    rw [hlhs_frob, add_mul, mul_assoc Qp, hD_pow, mul_comm Qp (D₁ ^ p)] at hmul
    exact hmul.symm
  -- Uniqueness of quotient by degree comparison: `Qp = Polynomial.derivative Qt`
  have hQp_eq : Qp = Polynomial.derivative Qt := by
    by_contra hne
    have hsub_ne : Qp - Polynomial.derivative Qt ≠ 0 := sub_ne_zero.mpr hne
    have heq : D₁ ^ p * (Qp - Polynomial.derivative Qt) =
        Polynomial.derivative Rt - Rp * (25 - Polynomial.X ^ 2) ^ (2 * p - 3 * r - 1) := by
      linear_combination hdiv_Q - hderiv_F
    have hprod_ne : D₁ ^ p * (Qp - Polynomial.derivative Qt) ≠ 0 := mul_ne_zero hDp_ne hsub_ne
    have hdeg_lhs : (D₁ ^ p).natDegree ≤ (D₁ ^ p * (Qp - Polynomial.derivative Qt)).natDegree := by
      rw [Polynomial.natDegree_mul hDp_ne hsub_ne]
      omega
    have hdeg_dRt : (Polynomial.derivative Rt).degree < (D₁ ^ p).degree :=
      lt_of_le_of_lt Polynomial.degree_derivative_le hRt_deg
    have hdeg_Rp : (Rp * (25 - Polynomial.X ^ 2) ^ (2 * p - 3 * r - 1)).degree < (D₁ ^ p).degree := by
      rw [Polynomial.degree_eq_natDegree hDp_ne, hDp_deg]
      refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
      rw [Nat.cast_lt]
      have hRp_nd : Rp.natDegree ≤ 6 * n :=
        le_trans Polynomial.natDegree_map_le (zzRemPoly_natDegree_le n)
      have hpow_nd : ((25 - Polynomial.X ^ 2 : Polynomial (ZMod p)) ^ (2 * p - 3 * r - 1)).natDegree ≤
          2 * (2 * p - 3 * r - 1) := by
        refine le_trans Polynomial.natDegree_pow_le ?_
        have hd2 : (25 - Polynomial.X ^ 2 : Polynomial (ZMod p)).natDegree ≤ 2 := by compute_degree!
        nlinarith
      have hmul_nd := le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hRp_nd hpow_nd)
      have hsum_eq : 6 * n + 2 * (2 * p - 3 * r - 1) + 2 = (6 * k + 4) * p := by
        linarith [hb.2.2.2.2]
      omega
    have hdeg_rhs : (Polynomial.derivative Rt - Rp * (25 - Polynomial.X ^ 2) ^ (2 * p - 3 * r - 1)).degree <
        (D₁ ^ p).degree :=
      lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hdeg_dRt hdeg_Rp)
    rw [← heq, Polynomial.degree_eq_natDegree hprod_ne, Polynomial.degree_eq_natDegree hDp_ne,
      Nat.cast_lt] at hdeg_rhs
    omega
  -- Extract coefficient `d` where `p ∣ (d + 1)`
  have hcoeff0 : ((zzQuotPoly n).coeff d : ZMod p) = 0 := by
    have h1 : Qp.coeff d = ((zzQuotPoly n).coeff d : ZMod p) := by
      simp [Qp, Polynomial.coeff_map]
    rw [← h1, hQp_eq, Polynomial.coeff_derivative]
    have hd0 : ((d : ZMod p) + 1) = 0 := by
      simpa [Nat.cast_succ] using (ZMod.natCast_eq_zero_iff (d + 1) p).mpr hd
    rw [hd0, mul_zero]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((zzQuotPoly n).coeff d) p).mp hcoeff0

/-- Formal inverse `(1 - X)⁻¹ = ∑_{j ≥ 0} X^j` in `PowerSeries (ZMod p)`. -/
noncomputable def invOneSubMod (p : ℕ) : PowerSeries (ZMod p) :=
  PowerSeries.mk fun _ => (1 : ZMod p)

@[simp] theorem coeff_invOneSubMod (p j : ℕ) : PowerSeries.coeff j (invOneSubMod p) = 1 :=
  PowerSeries.coeff_mk j _

theorem one_sub_X_mul_invOneSubMod (p : ℕ) :
    (1 - PowerSeries.X) * invOneSubMod p = (1 : PowerSeries (ZMod p)) := by
  ext j
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, coeff_invOneSubMod]
  cases j with
  | zero => simp
  | succ j => rw [PowerSeries.coeff_succ_X_mul, coeff_invOneSubMod]; simp

/-- Helper: `PowerSeries.derivative` of a coerced polynomial equals the coerced `Polynomial.derivative`. -/
theorem powerSeries_derivative_coe_poly {R : Type*} [CommRing R] (P : Polynomial R) :
    PowerSeries.derivative (P : PowerSeries R) = (Polynomial.derivative P : PowerSeries R) := by
  ext d
  rw [PowerSeries.coeff_derivative, Polynomial.coeff_coe, Polynomial.coeff_coe,
    Polynomial.coeff_derivative]

/-- **Theorem 5B (Uniform `∀ k : ℕ` Polar Coefficient Divisibility Mod `p`):**
For every prime `p > 5`, `n k : ℕ` with `(2k + 1) p ≤ 2n` and `3n < (3k + 2) p`, and every `m` with
`1 ≤ m ≤ 3n + 1` and `p ∣ (m - 1)`, `(p : ℤ) ∣ zzPoleCoeff n m`. -/
theorem prime_dvd_zzPoleCoeff_of_window (p n k m : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hlo : (2 * k + 1) * p ≤ 2 * n) (hhi : 3 * n < (3 * k + 2) * p)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 3 * n + 1) (hmd : p ∣ m - 1) :
    (p : ℤ) ∣ zzPoleCoeff n m := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 < p := by omega
  have hb := zz_window_rem_bounds hlo hhi
  set r := n - k * p
  have hr_lo : p ≤ 2 * r := hb.2.1
  have hr_hi : 3 * r < 2 * p := hb.2.2.1
  set G₁ : Polynomial (ZMod p) :=
    Polynomial.X ^ (2 * k + 1) * (Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 + 25) ^ (2 * k + 1)
  -- Compose the Frobenius identity with `10 * X - 5`
  have hcomp := congrArg (fun P : Polynomial (ZMod p) => P.comp (10 * Polynomial.X - 5))
    (zz_frob_poly_factor p n k hlo hhi)
  -- Compute LHS after composition with `10 * X - 5`
  have h25_comp : (25 - Polynomial.X ^ 2 : Polynomial (ZMod p)).comp (10 * Polynomial.X - 5) =
      Polynomial.C 100 * Polynomial.X * (1 - Polynomial.X) := by
    simp only [Polynomial.sub_comp, Polynomial.ofNat_comp, Polynomial.pow_comp, Polynomial.X_comp,
      map_ofNat]
    ring
  have hPu_comp : ((Polynomial.X ^ (2 * n) * (Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 + 25) ^ (2 * n) :
      Polynomial (ZMod p))).comp (10 * Polynomial.X - 5) =
      Polynomial.C ((100 : ZMod p) ^ (3 * n)) *
        Polynomial.map (Int.castRingHom (ZMod p)) (Polynomial.C ((4 : ℤ) ^ n) * zzPuPoly ^ n) := by
    have hbase : ((Polynomial.X ^ 2 * (Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 + 25) ^ 2 :
        Polynomial (ZMod p))).comp (10 * Polynomial.X - 5) =
        Polynomial.C (100 ^ 3 : ZMod p) *
          Polynomial.map (Int.castRingHom (ZMod p)) (Polynomial.C 4 * zzPuPoly) := by
      unfold zzPuPoly
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
        Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat,
        Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp,
        Polynomial.ofNat_comp, map_pow, map_ofNat]
      ring
    have hpow := congrArg (· ^ n) hbase
    rw [← Polynomial.pow_comp, mul_pow, ← pow_mul, ← pow_mul] at hpow
    have hrhs_pow : (Polynomial.C (100 ^ 3 : ZMod p) *
        Polynomial.map (Int.castRingHom (ZMod p)) (Polynomial.C 4 * zzPuPoly)) ^ n =
        Polynomial.C ((100 : ZMod p) ^ (3 * n)) *
          Polynomial.map (Int.castRingHom (ZMod p)) (Polynomial.C ((4 : ℤ) ^ n) * zzPuPoly ^ n) := by
      rw [mul_pow, ← map_pow, ← pow_mul, ← Polynomial.map_pow, mul_pow, ← map_pow]
    rw [← hrhs_pow]
    exact hpow
  have hG1_comp : G₁.comp (10 * Polynomial.X - 5) =
      (Polynomial.X.comp (10 * Polynomial.X - 5)) ^ (2 * k + 1) *
        ((Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 + 25).comp (10 * Polynomial.X - 5)) ^ (2 * k + 1) := by
    simp only [G₁, Polynomial.mul_comp, Polynomial.pow_comp]
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, hPu_comp, h25_comp, ← hG1_comp] at hcomp
  -- Lift to `PowerSeries (ZMod p)` and multiply by `invOneSubMod p ^ ((3 * k + 2) * p)`
  set e := 2 * p - 3 * r - 1
  set Sp : PowerSeries (ZMod p) :=
    ((Polynomial.map (Int.castRingHom (ZMod p)) (Polynomial.C ((4 : ℤ) ^ n) * zzPuPoly ^ n) :
        Polynomial (ZMod p)) : PowerSeries (ZMod p)) * invOneSubMod p ^ (3 * n + 1)
  set gp : PowerSeries (ZMod p) :=
    ((G₁.comp (10 * Polynomial.X - 5) : Polynomial (ZMod p)) : PowerSeries (ZMod p)) *
      invOneSubMod p ^ (3 * k + 2)
  set ap : PowerSeries (ZMod p) :=
    (((zzFrobA p r).comp (10 * Polynomial.X - 5) : Polynomial (ZMod p)) : PowerSeries (ZMod p))
  have hps_eq :
      PowerSeries.C ((100 : ZMod p) ^ (3 * n + e)) * PowerSeries.X ^ e * Sp =
      gp ^ p * (((zzFrobH p r).comp (10 * Polynomial.X - 5) : Polynomial (ZMod p)) :
        PowerSeries (ZMod p)) := by
    have hcoe := congrArg (fun P : Polynomial (ZMod p) =>
      Polynomial.coeToPowerSeries.ringHom P * invOneSubMod p ^ ((3 * k + 2) * p)) hcomp
    simp only [map_mul, map_pow, map_sub, map_one, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C, Polynomial.coe_X] at hcoe
    have hexp_split : (3 * k + 2) * p = e + (3 * n + 1) := hb.2.2.2.2
    have hcancel : (1 - PowerSeries.X) ^ e * invOneSubMod p ^ ((3 * k + 2) * p) =
        invOneSubMod p ^ (3 * n + 1) := by
      rw [hexp_split, pow_add, ← mul_assoc, ← mul_pow, one_sub_X_mul_invOneSubMod, one_pow, one_mul]
    have hlhs_simp :
        PowerSeries.C ((100 : ZMod p) ^ (3 * n)) *
          ((Polynomial.map (Int.castRingHom (ZMod p)) (Polynomial.C ((4 : ℤ) ^ n) * zzPuPoly ^ n) :
              Polynomial (ZMod p)) : PowerSeries (ZMod p)) *
          (PowerSeries.C (100 : ZMod p) * PowerSeries.X * (1 - PowerSeries.X)) ^ e *
          invOneSubMod p ^ ((3 * k + 2) * p) =
        PowerSeries.C ((100 : ZMod p) ^ (3 * n + e)) * PowerSeries.X ^ e * Sp := by
      rw [mul_pow, mul_pow, ← map_pow PowerSeries.C]
      calc _ = (PowerSeries.C ((100 : ZMod p) ^ (3 * n)) * PowerSeries.C ((100 : ZMod p) ^ e)) *
            PowerSeries.X ^ e *
            (((Polynomial.map (Int.castRingHom (ZMod p)) (Polynomial.C ((4 : ℤ) ^ n) * zzPuPoly ^ n) :
                Polynomial (ZMod p)) : PowerSeries (ZMod p)) *
              ((1 - PowerSeries.X) ^ e * invOneSubMod p ^ ((3 * k + 2) * p))) := by ring
        _ = PowerSeries.C ((100 : ZMod p) ^ (3 * n + e)) * PowerSeries.X ^ e * Sp := by
            rw [← map_mul, ← pow_add, hcancel]
    have hrhs_simp :
        ((G₁.comp (10 * Polynomial.X - 5) : Polynomial (ZMod p)) : PowerSeries (ZMod p)) ^ p *
          (((zzFrobH p r).comp (10 * Polynomial.X - 5) : Polynomial (ZMod p)) :
            PowerSeries (ZMod p)) * invOneSubMod p ^ ((3 * k + 2) * p) =
        gp ^ p * (((zzFrobH p r).comp (10 * Polynomial.X - 5) : Polynomial (ZMod p)) :
          PowerSeries (ZMod p)) := by
      simp only [gp, mul_pow, ← pow_mul]
      ring
    rw [← hlhs_simp, ← hrhs_simp]
    simpa only [map_pow] using hcoe
  -- Derivative identity: `C 10 * RHS = PowerSeries.derivative (gp ^ p * ap)`
  have hderiv_ap : PowerSeries.derivative ap =
      PowerSeries.C (10 : ZMod p) *
        (((zzFrobH p r).comp (10 * Polynomial.X - 5) : Polynomial (ZMod p)) :
          PowerSeries (ZMod p)) := by
    simp only [ap, powerSeries_derivative_coe_poly, Polynomial.derivative_comp,
      zzFrobA_derivative p r hp hp2 hr_lo hr_hi]
    have hd10 : Polynomial.derivative (10 * Polynomial.X - 5 : Polynomial (ZMod p)) =
        Polynomial.C 10 := by
      rw [map_sub, Polynomial.derivative_ofNat, sub_zero,
        show (10 * Polynomial.X : Polynomial (ZMod p)) = Polynomial.C 10 * Polynomial.X by
          rw [map_ofNat],
        Polynomial.derivative_C_mul_X]
    rw [hd10, Polynomial.coe_mul, Polynomial.coe_C, mul_comm]
  have hderiv_tot : PowerSeries.derivative (gp ^ p * ap) =
      PowerSeries.C (10 : ZMod p) *
        (PowerSeries.C ((100 : ZMod p) ^ (3 * n + e)) * PowerSeries.X ^ e * Sp) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, powerSeries_derivative_pow_char p gp,
      mul_zero, add_zero, hderiv_ap, mul_left_comm, ← hps_eq]
  -- Read off coefficient `M = (3 * k + 2) * p - m`
  set M := (3 * k + 2) * p - m
  have hM_eq : M = (3 * n + 1 - m) + e := by
    have hexp : (3 * k + 2) * p = e + (3 * n + 1) := hb.2.2.2.2
    omega
  have hM1_dvd : p ∣ M + 1 := by
    rcases hmd with ⟨q, hq⟩
    have hm_eq : m = p * q + 1 := by omega
    have hexp : (3 * k + 2) * p = e + (3 * n + 1) := hb.2.2.2.2
    have hq_le : q ≤ 3 * k + 2 := by nlinarith
    refine ⟨3 * k + 2 - q, ?_⟩
    have hsub : p * (3 * k + 2 - q) = p * (3 * k + 2) - p * q :=
      Nat.mul_sub_left_distrib p (3 * k + 2) q
    have hcomm : (3 * k + 2) * p = p * (3 * k + 2) := mul_comm _ _
    omega
  have hrhs_zero : PowerSeries.coeff M (PowerSeries.derivative (gp ^ p * ap)) = 0 := by
    rw [PowerSeries.coeff_derivative]
    have h0 : ((M : ZMod p) + 1) = 0 := by
      simpa [Nat.cast_succ] using (ZMod.natCast_eq_zero_iff (M + 1) p).mpr hM1_dvd
    rw [h0, mul_zero]
  have hlhs_coeff : PowerSeries.coeff M
      (PowerSeries.C (10 : ZMod p) *
        (PowerSeries.C ((100 : ZMod p) ^ (3 * n + e)) * PowerSeries.X ^ e * Sp)) =
      (10 : ZMod p) * (100 : ZMod p) ^ (3 * n + e) * PowerSeries.coeff (3 * n + 1 - m) Sp := by
    rw [PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C_mul, hM_eq, mul_comm (PowerSeries.X ^ e),
      PowerSeries.coeff_mul_X_pow]
    ring
  have hSp_coeff : PowerSeries.coeff (3 * n + 1 - m) Sp = (zzPoleCoeff n m : ZMod p) := by
    rw [zzPoleCoeff_eq_powerSeries_coeff n m hm1 hm2]
    have hmap_poly :
        ((Polynomial.map (Int.castRingHom (ZMod p)) (Polynomial.C ((4 : ℤ) ^ n) * zzPuPoly ^ n) :
            Polynomial (ZMod p)) : PowerSeries (ZMod p)) =
        PowerSeries.map (Int.castRingHom (ZMod p))
          ((Polynomial.C ((4 : ℤ) ^ n) * zzPuPoly ^ n : Polynomial ℤ) : PowerSeries ℤ) := by
      ext j
      rw [Polynomial.coeff_coe, Polynomial.coeff_map, PowerSeries.coeff_map, Polynomial.coeff_coe]
    have hmap_inv : invOneSubMod p = PowerSeries.map (Int.castRingHom (ZMod p)) invOneSub := by
      ext j
      simp [PowerSeries.coeff_map, invOneSubMod]
    have hmap_ps : Sp = PowerSeries.map (Int.castRingHom (ZMod p))
        (((Polynomial.C ((4 : ℤ) ^ n) * zzPuPoly ^ n : Polynomial ℤ) : PowerSeries ℤ) *
          invOneSub ^ (3 * n + 1)) := by
      rw [map_mul (PowerSeries.map (Int.castRingHom (ZMod p))),
        map_pow (PowerSeries.map (Int.castRingHom (ZMod p))), ← hmap_poly, ← hmap_inv]
    rw [hmap_ps, PowerSeries.coeff_map]
    rfl
  rw [hderiv_tot, hlhs_coeff, hSp_coeff] at hrhs_zero
  have h10_ne : (10 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 * 5 := (ZMod.natCast_eq_zero_iff 10 p).mp h0
    rcases hp.dvd_mul.mp hdvd with h2 | h5
    · have := Nat.le_of_dvd (by norm_num) h2; omega
    · have := Nat.le_of_dvd (by norm_num) h5; omega
  have h100_ne : (100 : ZMod p) ^ (3 * n + e) ≠ 0 := by
    refine pow_ne_zero _ ?_
    have : (100 : ZMod p) = (10 : ZMod p) * (10 : ZMod p) := by norm_num
    rw [this]; exact mul_ne_zero h10_ne h10_ne
  have hcoeff0 : (zzPoleCoeff n m : ZMod p) = 0 :=
    (mul_eq_zero.mp hrhs_zero).resolve_left (mul_ne_zero h10_ne h100_ne)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (zzPoleCoeff n m) p).mp hcoeff0

/-- **Bonus Divisibility of `zzBInt n` by Every Window Prime `p > 5` (Even Without `4n < p²`!):** -/
theorem prime_dvd_zzBInt_of_window (p n k : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hlo : (2 * k + 1) * p ≤ 2 * n) (hhi : 3 * n < (3 * k + 2) * p) :
    (p : ℤ) ∣ zzBInt n := by
  have hn1 : 1 ≤ n := by nlinarith
  have h4 := four_dvd_zzFourB n hn1
  have hdiv : (p : ℤ) ∣ zzFourB n := by
    simpa [zzFourB] using prime_dvd_zzPoleCoeff_of_window p n k 1 hp hp5 hlo hhi le_rfl (by omega)
      (by simp)
  have hzz : 4 * zzBInt n = zzFourB n := by
    unfold zzBInt
    exact Int.mul_ediv_cancel' h4
  have hcop : IsCoprime (p : ℤ) 4 := by
    have hnat : Nat.Coprime p 4 := by
      have h2 : ¬ (p ∣ 2) := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
      have hcop2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr h2
      simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hcop2.pow_right 2
    exact Nat.isCoprime_iff_coprime.mpr hnat
  rw [← hzz] at hdiv
  exact hcop.dvd_of_dvd_mul_left hdiv

/-! ### `p`-Adic Integrality & Uniform `∀ k : ℕ` Prime-Window Exclusion for `(zzA n).den` -/

/-- A rational number `q` is `p`-adically integral if `p ∤ q.den`. -/
def PadicInt (p : ℕ) (q : ℚ) : Prop := ¬ (p ∣ q.den)

theorem padicInt_zero (p : ℕ) (hp : p.Prime) : PadicInt p 0 := by
  unfold PadicInt
  simp [Nat.Prime.not_dvd_one hp]

theorem padicInt_add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : PadicInt p x) (hy : PadicInt p y) : PadicInt p (x + y) := by
  unfold PadicInt at hx hy ⊢
  intro hpd
  have hdvd : (x + y).den ∣ x.den * y.den := by
    refine rat_den_dvd_of_exists_int_mul ⟨x.num * (y.den : ℤ) + y.num * (x.den : ℤ), ?_⟩
    push_cast
    rw [mul_add]
    have h1 : (x.den : ℚ) * (y.den : ℚ) * x = (x.num : ℚ) * (y.den : ℚ) := by
      rw [mul_right_comm, mul_comm (x.den : ℚ) x, Rat.mul_den_eq_num]
    have h2 : (x.den : ℚ) * (y.den : ℚ) * y = (y.num : ℚ) * (x.den : ℚ) := by
      rw [mul_assoc, mul_comm (y.den : ℚ) y, Rat.mul_den_eq_num, mul_comm]
    rw [h1, h2]
  rcases hp.dvd_mul.mp (dvd_trans hpd hdvd) with h | h
  · exact hx h
  · exact hy h

theorem padicInt_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, PadicInt p (f i)) : PadicInt p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using padicInt_zero p hp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact padicInt_add hp (hf i (Finset.mem_insert_self i t))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Single-power `p`-adic criterion: if `b ≠ 0`, `¬ (p ^ 2 ∣ b)`, and `p ∣ b → (p : ℤ) ∣ a`,
then `¬ (p ∣ ((a : ℚ) / (b : ℚ)).den)`. -/
theorem padicInt_div_of_not_sq_dvd {p : ℕ} (hp : p.Prime) {a : ℤ} {b : ℕ}
    (hb : b ≠ 0) (hsq : ¬ (p ^ 2 ∣ b)) (hdvd : p ∣ b → (p : ℤ) ∣ a) :
    PadicInt p ((a : ℚ) / (b : ℚ)) := by
  by_cases hpb : p ∣ b
  · obtain ⟨b', hb'⟩ := hpb
    obtain ⟨a', ha'⟩ := hdvd ⟨b', hb'⟩
    have hpb'_not : ¬ (p ∣ b') := by
      intro h2
      apply hsq
      rw [hb', sq]
      exact mul_dvd_mul_left p h2
    have hb'_ne : b' ≠ 0 := by intro h0; rw [h0, mul_zero] at hb'; exact hb hb'
    have hrat : (a : ℚ) / (b : ℚ) = (a' : ℚ) / (b' : ℚ) := by
      rw [ha', hb']; push_cast
      have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hb'_q : (b' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb'_ne
      field_simp [hp_ne, hb'_q]
    have hden : ((a : ℚ) / (b : ℚ)).den ∣ b' := by
      refine rat_den_dvd_of_exists_int_mul ⟨a', ?_⟩
      rw [hrat]
      have hb'_q : (b' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb'_ne
      field_simp [hb'_q]
    intro h
    exact hpb'_not (dvd_trans h hden)
  · have hden : ((a : ℚ) / (b : ℚ)).den ∣ b := by
      refine rat_den_dvd_of_exists_int_mul ⟨a, ?_⟩
      have hb_q : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
      field_simp [hb_q]
    intro h
    exact hpb (dvd_trans h hden)

/-- **HEADLINE UNIFORM `∀ k : ℕ` PRIME-WINDOW EXCLUSION THEOREM:**
For EVERY `n ≥ 1`, EVERY `k : ℕ`, and EVERY prime `p` with `5 < p`, `4 * n < p ^ 2`,
`(2 * k + 1) * p ≤ 2 * n`, and `3 * n < (3 * k + 2) * p`:
`p` does NOT divide the reduced denominator of `zzA n` (nor of `zzA n / 2 ^ (5 * n / 2 - 2)`). -/
theorem zz_prime_window_not_dvd_den (n k p : ℕ) (_hn : 1 ≤ n) (hp : p.Prime) (hp5 : 5 < p)
    (hsq : 4 * n < p ^ 2) (hlo : (2 * k + 1) * p ≤ 2 * n) (hhi : 3 * n < (3 * k + 2) * p) :
    ¬ (p ∣ (zzA n).den) := by
  have hp2 : 2 < p := by omega
  change PadicInt p (zzA n)
  unfold zzA
  refine padicInt_add hp ?_ ?_
  · -- Quotient sum `zzAQuot n`
    unfold zzAQuot
    refine padicInt_sum hp _ _ fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hterm : ((zzQuotPoly n).coeff r : ℚ) / ((r + 1 : ℕ) : ℚ) *
        (2 * ((giPow (-1) 2 (r + 1)).2 : ℚ)) =
        (((zzQuotPoly n).coeff r * (2 * (giPow (-1) 2 (r + 1)).2) : ℤ) : ℚ) /
          ((r + 1 : ℕ) : ℚ) := by
      push_cast; ring
    rw [hterm]
    refine padicInt_div_of_not_sq_dvd hp (Nat.succ_ne_zero r) ?_ fun hdvd => ?_
    · intro h2; have hle := Nat.le_of_dvd (Nat.succ_pos r) h2; omega
    · exact dvd_mul_of_dvd_left (prime_dvd_zzQuotPoly_coeff_of_window p n k r hp hp2 hlo hhi hdvd) _
  · -- Polar sum `zzAPolar n`
    unfold zzAPolar
    refine padicInt_sum hp _ _ fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    obtain ⟨m, hm⟩ := two_pow_dvd_zzPoleCoeff_mul_giPow_three_one n j hj.1 hj.2
    have hterm : (zzPoleCoeff n (j + 1) : ℚ) / (j : ℚ) *
        (-((giPow 2 (-1) j).2 : ℚ) + ((giPow 3 1 j).2 : ℚ) / (2 : ℚ) ^ j) =
        ((-(zzPoleCoeff n (j + 1) * (giPow 2 (-1) j).2) + m : ℤ) : ℚ) / (j : ℚ) := by
      have hmQ : (zzPoleCoeff n (j + 1) : ℚ) * ((giPow 3 1 j).2 : ℚ) = (2 : ℚ) ^ j * (m : ℚ) := by
        exact_mod_cast hm
      have hjne : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
      have h2ne : (2 : ℚ) ^ j ≠ 0 := by positivity
      push_cast
      calc (zzPoleCoeff n (j + 1) : ℚ) / (j : ℚ) *
            (-((giPow 2 (-1) j).2 : ℚ) + ((giPow 3 1 j).2 : ℚ) / (2 : ℚ) ^ j)
          = (-((zzPoleCoeff n (j + 1) : ℚ) * ((giPow 2 (-1) j).2 : ℚ)) +
              ((zzPoleCoeff n (j + 1) : ℚ) * ((giPow 3 1 j).2 : ℚ)) / (2 : ℚ) ^ j) / (j : ℚ) := by
              field_simp [hjne, h2ne]
        _ = (-((zzPoleCoeff n (j + 1) : ℚ) * ((giPow 2 (-1) j).2 : ℚ)) + (m : ℚ)) / (j : ℚ) := by
              rw [hmQ, mul_div_cancel_left₀ _ h2ne]
    rw [hterm]
    refine padicInt_div_of_not_sq_dvd hp (by omega) ?_ fun hdvd => ?_
    · intro h2; have hle := Nat.le_of_dvd (by omega : 0 < j) h2; omega
    · have hpc : (p : ℤ) ∣ zzPoleCoeff n (j + 1) :=
        prime_dvd_zzPoleCoeff_of_window p n k (j + 1) hp hp5 hlo hhi (by omega) (by omega)
          (by simpa using hdvd)
      have hpm : (p : ℤ) ∣ m := by
        have hmul : (p : ℤ) ∣ (2 : ℤ) ^ j * m := by
          rw [← hm]; exact dvd_mul_of_dvd_left hpc _
        have hcop : IsCoprime (p : ℤ) ((2 : ℤ) ^ j) := by
          have h2 : ¬ (p ∣ 2) := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
          have hcop2 : Nat.Coprime p (2 ^ j) := (hp.coprime_iff_not_dvd.mpr h2).pow_right j
          simpa using Nat.isCoprime_iff_coprime.mpr hcop2
        exact hcop.dvd_of_dvd_mul_left hmul
      exact dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_left hpc _)) hpm

/-- Same prime-window exclusion holds for `zzA n / 2 ^ (5 * n / 2 - 2)`. -/
theorem zz_prime_window_not_dvd_den_div_two_pow (n k p : ℕ) (hn : 1 ≤ n) (hp : p.Prime)
    (hp5 : 5 < p) (hsq : 4 * n < p ^ 2) (hlo : (2 * k + 1) * p ≤ 2 * n)
    (hhi : 3 * n < (3 * k + 2) * p) :
    ¬ (p ∣ (zzA n / (2 : ℚ) ^ (5 * n / 2 - 2)).den) := by
  set e := 5 * n / 2 - 2
  have hnot := zz_prime_window_not_dvd_den n k p hn hp hp5 hsq hlo hhi
  have hdvd : (zzA n / (2 : ℚ) ^ e).den ∣ 2 ^ e * (zzA n).den := by
    refine rat_den_dvd_of_exists_int_mul ⟨(zzA n).num, ?_⟩
    push_cast
    have h2e : (2 : ℚ) ^ e ≠ 0 := by positivity
    calc ((zzA n).num : ℚ) = (zzA n) * ((zzA n).den : ℚ) := (Rat.mul_den_eq_num (zzA n)).symm
      _ = (2 : ℚ) ^ e * ((zzA n).den : ℚ) * (zzA n / (2 : ℚ) ^ e) := by field_simp [h2e]
  intro hpd
  rcases hp.dvd_mul.mp (dvd_trans hpd hdvd) with h2 | hA
  · have h2p : p ∣ 2 := hp.dvd_of_dvd_pow h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2p
    omega
  · exact hnot hA

/-! ### Multi-Window Prime Products & Exact Cleared Integer Linear Forms (Ready for Stage 2 `WeakPNT`) -/

/-- The `k`-th exact prime window `((3n)/(3k+2), (2n)/(2k+1)]` of `ZZ(2, 2, 3)`. -/
def zzWindowSet (k n : ℕ) : Finset ℕ :=
  (Finset.Ioc ((3 * n) / (3 * k + 2)) ((2 * n) / (2 * k + 1))).filter Nat.Prime

/-- Product of all primes in the `k`-th window `zzWindowSet k n`. -/
def zzWindowProd (k n : ℕ) : ℕ :=
  ∏ p ∈ zzWindowSet k n, p

/-- Filtered safe window restricting to primes `p > 5` with `4 * n < p ^ 2` (unconditionally excluded for ALL `n ≥ 1`). -/
def zzSafeWindowSet (k n : ℕ) : Finset ℕ :=
  (zzWindowSet k n).filter (fun p => 5 < p ∧ 4 * n < p ^ 2)

/-- Product of primes in `zzSafeWindowSet k n`. -/
def zzSafeWindowProd (k n : ℕ) : ℕ :=
  ∏ p ∈ zzSafeWindowSet k n, p

/-- Exact equivalence between `ℕ` floor endpoints of `zzWindowSet k n` and `ℝ` floor endpoints
used in `WeakPntSzzbAndPrimeWindow.primeWindowSet`. -/
theorem zzWindowSet_floor_eq_real (k n : ℕ) :
    ⌊((3 : ℝ) / ((3 * k + 2 : ℕ) : ℝ)) * (n : ℝ)⌋₊ = (3 * n) / (3 * k + 2) ∧
    ⌊((2 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) * (n : ℝ)⌋₊ = (2 * n) / (2 * k + 1) := by
  have hfloor : ∀ a b : ℕ, 0 < b → ⌊(a : ℝ) / (b : ℝ)⌋₊ = a / b := by
    intro a b hb
    rw [Nat.floor_eq_iff (by positivity)]
    have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    constructor
    · rw [le_div_iff₀ hbR]
      exact_mod_cast Nat.div_mul_le_self a b
    · rw [div_lt_iff₀ hbR]
      have hlt : a < (a / b + 1) * b := by
        have h1 := Nat.div_add_mod a b
        have h2 := Nat.mod_lt a hb
        nlinarith
      exact_mod_cast hlt
  constructor
  · have h : ((3 : ℝ) / ((3 * k + 2 : ℕ) : ℝ)) * (n : ℝ) = ((3 * n : ℕ) : ℝ) / ((3 * k + 2 : ℕ) : ℝ) := by
      push_cast; ring
    rw [h]
    exact hfloor (3 * n) (3 * k + 2) (by omega)
  · have h : ((2 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) * (n : ℝ) = ((2 * n : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [h]
    exact hfloor (2 * n) (2 * k + 1) (by omega)

/-- Exact characterization of membership in `zzWindowSet k n`. -/
theorem mem_zzWindowSet_iff (k n p : ℕ) :
    p ∈ zzWindowSet k n ↔
      p.Prime ∧ 3 * n < (3 * k + 2) * p ∧ (2 * k + 1) * p ≤ 2 * n := by
  unfold zzWindowSet
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    refine ⟨hp, ?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by omega)] at h1; linarith
    · rw [Nat.le_div_iff_mul_le (by omega)] at h2; linarith
  · rintro ⟨hp, h1, h2⟩
    refine ⟨⟨?_, ?_⟩, hp⟩
    · rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith
    · rw [Nat.le_div_iff_mul_le (by omega)]; linarith

/-- Pairwise disjointness of `zzWindowSet k₁ n` and `zzWindowSet k₂ n` for ALL `k₁ ≠ k₂`. -/
theorem disjoint_zzWindowSet {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) (n : ℕ) :
    Disjoint (zzWindowSet k₁ n) (zzWindowSet k₂ n) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rw [mem_zzWindowSet_iff] at hp1 hp2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- k₁ + 1 ≤ k₂ ⇒ 2*(3*k₁ + 2) = 6*k₁ + 4 ≤ 6*k₂ + 3 = 3*(2*k₂ + 1)
    have h1 : 6 * n < 2 * (3 * k₁ + 2) * p := by nlinarith [hp1.2.1]
    have h2 : 3 * (2 * k₂ + 1) * p ≤ 6 * n := by nlinarith [hp2.2.2]
    have h3 : 2 * (3 * k₁ + 2) ≤ 3 * (2 * k₂ + 1) := by omega
    have h4 : 2 * (3 * k₁ + 2) * p ≤ 3 * (2 * k₂ + 1) * p := Nat.mul_le_mul_right p h3
    omega
  · have h1 : 6 * n < 2 * (3 * k₂ + 2) * p := by nlinarith [hp2.2.1]
    have h2 : 3 * (2 * k₁ + 1) * p ≤ 6 * n := by nlinarith [hp1.2.2]
    have h3 : 2 * (3 * k₂ + 2) ≤ 3 * (2 * k₁ + 1) := by omega
    have h4 : 2 * (3 * k₂ + 2) * p ≤ 3 * (2 * k₁ + 1) * p := Nat.mul_le_mul_right p h3
    omega

/-- Helper: product of distinct primes `≤ M` divides `lcmUpto M`. -/
theorem prod_primes_dvd_lcmUpto_zz (S : Finset ℕ) (M : ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ M) : (∏ p ∈ S, p) ∣ lcmUpto M := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hpi := hS p (Finset.mem_insert_self p s)
    have hpd : p ∣ lcmUpto M := dvd_lcmUpto_of_le hpi.1.one_le hpi.2
    have hsd : (∏ q ∈ s, q) ∣ lcmUpto M := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hpi.1 (hS q (Finset.mem_insert_of_mem hq)).1).mpr fun h => hp (h ▸ hq)
    exact hcop.mul_dvd_of_dvd_of_dvd hpd hsd

/-- For EVERY `K n : ℕ`, `∏ k < K, zzWindowProd k n` divides `lcmUpto (4 * n)`. -/
theorem prod_zzWindowProd_dvd_lcmUpto (K n : ℕ) :
    (∏ k ∈ Finset.range K, zzWindowProd k n) ∣ lcmUpto (4 * n) := by
  have hpw : Set.PairwiseDisjoint (Finset.range K : Set ℕ) (fun k => zzWindowSet k n) :=
    fun k₁ _ k₂ _ hne => disjoint_zzWindowSet hne n
  have heq : (∏ k ∈ Finset.range K, zzWindowProd k n) =
      ∏ p ∈ (Finset.range K).biUnion (fun k => zzWindowSet k n), p := by
    unfold zzWindowProd
    exact (Finset.prod_biUnion hpw).symm
  rw [heq]
  refine prod_primes_dvd_lcmUpto_zz _ (4 * n) fun p hp => ?_
  rw [Finset.mem_biUnion] at hp
  obtain ⟨k, _, hpk⟩ := hp
  rw [mem_zzWindowSet_iff] at hpk
  refine ⟨hpk.1, ?_⟩
  have hle : p ≤ (2 * k + 1) * p := Nat.le_mul_of_pos_left p (by omega)
  omega

/-- For EVERY `K n : ℕ`, `∏ k < K, zzSafeWindowProd k n` divides `lcmUpto (4 * n)`. -/
theorem prod_zzSafeWindowProd_dvd_lcmUpto (K n : ℕ) :
    (∏ k ∈ Finset.range K, zzSafeWindowProd k n) ∣ lcmUpto (4 * n) := by
  have hpw : Set.PairwiseDisjoint (Finset.range K : Set ℕ) (fun k => zzSafeWindowSet k n) := by
    intro k₁ _ k₂ _ hne
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (disjoint_zzWindowSet hne n)
  have heq : (∏ k ∈ Finset.range K, zzSafeWindowProd k n) =
      ∏ p ∈ (Finset.range K).biUnion (fun k => zzSafeWindowSet k n), p := by
    unfold zzSafeWindowProd
    exact (Finset.prod_biUnion hpw).symm
  rw [heq]
  refine prod_primes_dvd_lcmUpto_zz _ (4 * n) fun p hp => ?_
  rw [Finset.mem_biUnion] at hp
  obtain ⟨k, _, hpk⟩ := hp
  rw [zzSafeWindowSet, Finset.mem_filter, mem_zzWindowSet_iff] at hpk
  refine ⟨hpk.1.1, ?_⟩
  have hle : p ≤ (2 * k + 1) * p := Nat.le_mul_of_pos_left p (by omega)
  omega

/-- **Unconditional Multi-Window Denominator Clearing (`∀ K : ℕ, ∀ n ≥ 1`):**
For EVERY `K : ℕ` and EVERY `n ≥ 1`, the reduced denominator of `zzA n / 2 ^ (5 * n / 2 - 2)`
divides `lcmUpto (4 * n) / ∏ k ∈ Finset.range K, zzSafeWindowProd k n`! -/
theorem zzA_div_two_pow_den_dvd_lcmUpto_div_safeWindows (K n : ℕ) (hn : 1 ≤ n) :
    (zzA n / (2 : ℚ) ^ (5 * n / 2 - 2)).den ∣
      lcmUpto (4 * n) / (∏ k ∈ Finset.range K, zzSafeWindowProd k n) := by
  set D := ∏ k ∈ Finset.range K, zzSafeWindowProd k n
  have hD_dvd : D ∣ lcmUpto (4 * n) := prod_zzSafeWindowProd_dvd_lcmUpto K n
  have hA_dvd : (zzA n / (2 : ℚ) ^ (5 * n / 2 - 2)).den ∣ lcmUpto (4 * n) :=
    zzA_div_two_pow_den_dvd_lcmUpto n hn
  have hcop : Nat.Coprime (zzA n / (2 : ℚ) ^ (5 * n / 2 - 2)).den D := by
    refine Nat.Coprime.prod_right fun k _ => ?_
    unfold zzSafeWindowProd
    refine Nat.Coprime.prod_right fun p hp => ?_
    rw [zzSafeWindowSet, Finset.mem_filter, mem_zzWindowSet_iff] at hp
    exact (hp.1.1.coprime_iff_not_dvd.mpr
      (zz_prime_window_not_dvd_den_div_two_pow n k p hn hp.1.1 hp.2.1 hp.2.2 hp.1.2.2 hp.1.2.1)).symm
  have hmul : D * (lcmUpto (4 * n) / D) = lcmUpto (4 * n) := Nat.mul_div_cancel' hD_dvd
  rw [← hmul] at hA_dvd
  exact hcop.dvd_of_dvd_mul_left hA_dvd

/-- Above the explicit threshold `4 * (3 * K + 2) ^ 2 ≤ 9 * n ∧ 5 * (3 * K + 2) ≤ 3 * n`,
`zzSafeWindowSet k n = zzWindowSet k n` for every `k < K`! -/
theorem zzSafeWindowProd_eq_zzWindowProd_of_ge (K n k : ℕ) (hk : k < K)
    (h1 : 4 * (3 * K + 2) ^ 2 ≤ 9 * n) (h2 : 5 * (3 * K + 2) ≤ 3 * n) :
    zzSafeWindowProd k n = zzWindowProd k n := by
  unfold zzSafeWindowProd zzWindowProd
  congr 1
  unfold zzSafeWindowSet
  rw [Finset.filter_eq_self]
  intro p hp
  rw [mem_zzWindowSet_iff] at hp
  have hk_le : 3 * k + 2 ≤ 3 * K + 2 := by omega
  constructor
  · have h5 : 5 * (3 * k + 2) ≤ 3 * n := le_trans (Nat.mul_le_mul_left 5 hk_le) h2
    have hlt : 5 * (3 * k + 2) < (3 * k + 2) * p := lt_of_le_of_lt h5 hp.2.1
    nlinarith
  · have hsq_le : 4 * (3 * k + 2) ^ 2 ≤ 9 * n := by
      have hsqk : (3 * k + 2) ^ 2 ≤ (3 * K + 2) ^ 2 := Nat.pow_le_pow_left hk_le 2
      exact le_trans (Nat.mul_le_mul_left 4 hsqk) h1
    have h9 : (3 * n) ^ 2 < ((3 * k + 2) * p) ^ 2 := Nat.pow_lt_pow_left hp.2.1 (by norm_num)
    nlinarith

/-- **EXACT MULTI-WINDOW CLEARED LINEAR FORM THEOREM (`∀ K : ℕ`, Stage-2 `WeakPNT` Interface!):**
For EVERY `K : ℕ` and EVERY `n ≥ 1` with `4 * (3 * K + 2) ^ 2 ≤ 9 * n` and `5 * (3 * K + 2) ≤ 3 * n`,
setting `L_{K, n} = lcmUpto (4 * n) / ∏ k ∈ Finset.range K, zzWindowProd k n`, there exist exact
integers `P, Q : ℤ` such that:
1. `(P : ℚ) = -(L_{K, n} : ℚ) * (zzA n / 2 ^ (5 * n / 2 - 2))`,
2. `(Q : ℚ) = (L_{K, n} : ℚ) * (zzB n / 2 ^ (5 * n / 2 - 2))`,
3. `(Q : ℝ) * Real.pi - (P : ℝ) = ((L_{K, n} : ℝ) / (2 : ℝ) ^ (5 * n / 2 - 2)) * zzI n`! -/
theorem exists_zz_cleared_form_multiWindow (K n : ℕ) (hn : 1 ≤ n)
    (h1 : 4 * (3 * K + 2) ^ 2 ≤ 9 * n) (h2 : 5 * (3 * K + 2) ≤ 3 * n) :
    let L : ℕ := lcmUpto (4 * n) / (∏ k ∈ Finset.range K, zzWindowProd k n)
    ∃ P Q : ℤ,
      (P : ℚ) = -((L : ℚ) * (zzA n / (2 : ℚ) ^ (5 * n / 2 - 2))) ∧
      (Q : ℚ) = (L : ℚ) * (zzB n / (2 : ℚ) ^ (5 * n / 2 - 2)) ∧
      (Q : ℝ) * Real.pi - (P : ℝ) = ((L : ℝ) / (2 : ℝ) ^ (5 * n / 2 - 2)) * zzI n := by
  intro L
  have hprod_eq : (∏ k ∈ Finset.range K, zzSafeWindowProd k n) =
      ∏ k ∈ Finset.range K, zzWindowProd k n :=
    Finset.prod_congr rfl fun k hk =>
      zzSafeWindowProd_eq_zzWindowProd_of_ge K n k (Finset.mem_range.mp hk) h1 h2
  have hdvd : (zzA n / (2 : ℚ) ^ (5 * n / 2 - 2)).den ∣ L := by
    simpa [L, hprod_eq] using zzA_div_two_pow_den_dvd_lcmUpto_div_safeWindows K n hn
  obtain ⟨mA, hmA⟩ := hdvd
  set qA := zzA n / (2 : ℚ) ^ (5 * n / 2 - 2)
  have hP_val : ((-(mA : ℤ) * qA.num : ℤ) : ℚ) = -((L : ℚ) * qA) := by
    rw [hmA]
    push_cast
    have hq : (qA.den : ℚ) * qA = (qA.num : ℚ) := by rw [mul_comm, Rat.mul_den_eq_num]
    rw [← hq]
    ring
  obtain ⟨B, hB⟩ := exists_int_zzB_eq_two_pow_mul n hn
  have hQ_val : (((L : ℤ) * B : ℤ) : ℚ) = (L : ℚ) * (zzB n / (2 : ℚ) ^ (5 * n / 2 - 2)) := by
    rw [hB, mul_div_cancel_left₀ _ (by positivity : (2 : ℚ) ^ (5 * n / 2 - 2) ≠ 0)]
    push_cast; rfl
  refine ⟨-(mA : ℤ) * qA.num, (L : ℤ) * B, hP_val, hQ_val, ?_⟩
  have hP_R : ((-(mA : ℤ) * qA.num : ℤ) : ℝ) = -((L : ℝ) * (qA : ℝ)) := by
    exact_mod_cast hP_val
  have hQ_R : (((L : ℤ) * B : ℤ) : ℝ) =
      (L : ℝ) * ((zzB n : ℝ) / (2 : ℝ) ^ (5 * n / 2 - 2)) := by
    exact_mod_cast hQ_val
  rw [hP_R, hQ_R, zzI_eq]
  dsimp only [qA]
  push_cast
  ring

/-! ## Section 6: Degree-15 `w`-Coordinate Creative Telescoping, Pure `PowerSeries ℤ` Recurrence & Non-Vanishing -/

/-- Exact primitive `ℤ[n]` coefficients of the 4-term (`d = 3`) creative-telescoping recurrence
for Zeilberger–Zudilin `ZZ(2, 2, 3)`. Every coefficient is strictly negative for all `n : ℕ`. -/
def zzRecC (n : ℕ) : Fin 4 → ℤ
  | ⟨0, _⟩ => -1024 * ((n : ℤ) + 1) * ((n : ℤ) + 2) * (2 * (n : ℤ) + 1) *
      (2 * (n : ℤ) + 3) * (2 * (n : ℤ) + 5) *
      (559455 * (n : ℤ) ^ 4 + 5637736 * (n : ℤ) ^ 3 + 21207869 * (n : ℤ) ^ 2 +
        35294652 * (n : ℤ) + 21926016)
  | ⟨1, _⟩ => -64 * ((n : ℤ) + 2) * (2 * (n : ℤ) + 3) * (2 * (n : ℤ) + 5) *
      (1208982255 * (n : ℤ) ^ 6 + 14601112006 * (n : ℤ) ^ 5 + 71554462078 * (n : ℤ) ^ 4 +
        181444545414 * (n : ℤ) ^ 3 + 250049018747 * (n : ℤ) ^ 2 + 176898555884 * (n : ℤ) +
        50159702880)
  | ⟨2, _⟩ => -6 * (2 * (n : ℤ) + 5) *
      (440102548665 * (n : ℤ) ^ 8 + 7075613606958 * (n : ℤ) ^ 7 + 49182254436312 * (n : ℤ) ^ 6 +
        192978557313766 * (n : ℤ) ^ 5 + 467319046780891 * (n : ℤ) ^ 4 +
        714892923466956 * (n : ℤ) ^ 3 + 674376299494052 * (n : ℤ) ^ 2 +
        358497976451216 * (n : ℤ) + 82191375084672)
  | ⟨3, _⟩ => -3 * ((n : ℤ) + 3) * (3 * (n : ℤ) + 7) * (3 * (n : ℤ) + 8) *
      (4 * (n : ℤ) + 9) * (4 * (n : ℤ) + 11) *
      (559455 * (n : ℤ) ^ 4 + 3399916 * (n : ℤ) ^ 3 + 7651391 * (n : ℤ) ^ 2 +
        7554302 * (n : ℤ) + 2760952)

/-- The trailing coefficient `c₀(n)` is strictly negative (hence nonzero) for every `n : ℕ`. -/
theorem zzRecC_zero_neg (n : ℕ) : zzRecC n 0 < 0 := by
  change -1024 * ((n : ℤ) + 1) * ((n : ℤ) + 2) * (2 * (n : ℤ) + 1) *
      (2 * (n : ℤ) + 3) * (2 * (n : ℤ) + 5) *
      (559455 * (n : ℤ) ^ 4 + 5637736 * (n : ℤ) ^ 3 + 21207869 * (n : ℤ) ^ 2 +
        35294652 * (n : ℤ) + 21926016) < 0
  have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  have h1 : (0 : ℤ) < (n : ℤ) + 1 := by linarith
  have h2 : (0 : ℤ) < (n : ℤ) + 2 := by linarith
  have h3 : (0 : ℤ) < 2 * (n : ℤ) + 1 := by linarith
  have h4 : (0 : ℤ) < 2 * (n : ℤ) + 3 := by linarith
  have h5 : (0 : ℤ) < 2 * (n : ℤ) + 5 := by linarith
  have h6 : (0 : ℤ) < 559455 * (n : ℤ) ^ 4 + 5637736 * (n : ℤ) ^ 3 +
      21207869 * (n : ℤ) ^ 2 + 35294652 * (n : ℤ) + 21926016 := by positivity
  have hprod : (0 : ℤ) < 1024 * ((n : ℤ) + 1) * ((n : ℤ) + 2) * (2 * (n : ℤ) + 1) *
      (2 * (n : ℤ) + 3) * (2 * (n : ℤ) + 5) *
      (559455 * (n : ℤ) ^ 4 + 5637736 * (n : ℤ) ^ 3 + 21207869 * (n : ℤ) ^ 2 +
        35294652 * (n : ℤ) + 21926016) := by positivity
  linarith

theorem zzRecC_zero_ne_zero (n : ℕ) : zzRecC n 0 ≠ 0 :=
  (zzRecC_zero_neg n).ne

/-- The leading coefficient `c₃(n)` is strictly negative (hence nonzero) for every `n : ℕ`. -/
theorem zzRecC_last_neg (n : ℕ) : zzRecC n (Fin.last 3) < 0 := by
  change -3 * ((n : ℤ) + 3) * (3 * (n : ℤ) + 7) * (3 * (n : ℤ) + 8) *
      (4 * (n : ℤ) + 9) * (4 * (n : ℤ) + 11) *
      (559455 * (n : ℤ) ^ 4 + 3399916 * (n : ℤ) ^ 3 + 7651391 * (n : ℤ) ^ 2 +
        7554302 * (n : ℤ) + 2760952) < 0
  have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  have h1 : (0 : ℤ) < (n : ℤ) + 3 := by linarith
  have h2 : (0 : ℤ) < 3 * (n : ℤ) + 7 := by linarith
  have h3 : (0 : ℤ) < 3 * (n : ℤ) + 8 := by linarith
  have h4 : (0 : ℤ) < 4 * (n : ℤ) + 9 := by linarith
  have h5 : (0 : ℤ) < 4 * (n : ℤ) + 11 := by linarith
  have h6 : (0 : ℤ) < 559455 * (n : ℤ) ^ 4 + 3399916 * (n : ℤ) ^ 3 +
      7651391 * (n : ℤ) ^ 2 + 7554302 * (n : ℤ) + 2760952 := by positivity
  have hprod : (0 : ℤ) < 3 * ((n : ℤ) + 3) * (3 * (n : ℤ) + 7) * (3 * (n : ℤ) + 8) *
      (4 * (n : ℤ) + 9) * (4 * (n : ℤ) + 11) *
      (559455 * (n : ℤ) ^ 4 + 3399916 * (n : ℤ) ^ 3 + 7651391 * (n : ℤ) ^ 2 +
        7554302 * (n : ℤ) + 2760952) := by positivity
  linarith

theorem zzRecC_last_ne_zero (n : ℕ) : zzRecC n (Fin.last 3) ≠ 0 :=
  (zzRecC_last_neg n).ne

/-- The 13 integer `w`-coefficients of the degree-12 creative-telescoping certificate `B_w(n, w)`. -/
def zzCertW (n : ℕ) : Fin 13 → ℤ
  | ⟨0, _⟩ => -2048 * (3 * (n : ℤ) + 7) * (3 * (n : ℤ) + 8) * (4 * (n : ℤ) + 9) *
      (4 * (n : ℤ) + 11) *
      (559455 * (n : ℤ) ^ 4 + 3399916 * (n : ℤ) ^ 3 + 7651391 * (n : ℤ) ^ 2 +
        7554302 * (n : ℤ) + 2760952)
  | ⟨1, _⟩ => 6144 * (3 * (n : ℤ) + 7) * (4 * (n : ℤ) + 9) * (4 * (n : ℤ) + 11) *
      (49 * (n : ℤ) + 132) *
      (559455 * (n : ℤ) ^ 4 + 3399916 * (n : ℤ) ^ 3 + 7651391 * (n : ℤ) ^ 2 +
        7554302 * (n : ℤ) + 2760952)
  | ⟨2, _⟩ => -1024 * (4 * (n : ℤ) + 9) * (4 * (n : ℤ) + 11) *
      (20181 * (n : ℤ) ^ 2 + 102233 * (n : ℤ) + 128800) *
      (559455 * (n : ℤ) ^ 4 + 3399916 * (n : ℤ) ^ 3 + 7651391 * (n : ℤ) ^ 2 +
        7554302 * (n : ℤ) + 2760952)
  | ⟨3, _⟩ => 256 *
      (9377961782670 * (n : ℤ) ^ 8 + 151581012332139 * (n : ℤ) ^ 7 +
        1059943276774372 * (n : ℤ) ^ 6 + 4185668316181612 * (n : ℤ) ^ 5 +
        10203762784586668 * (n : ℤ) ^ 4 + 15714997285262881 * (n : ℤ) ^ 3 +
        14923489105476466 * (n : ℤ) ^ 2 + 7984732172307256 * (n : ℤ) + 1841917533551424)
  | ⟨4, _⟩ => -256 *
      (74039589419250 * (n : ℤ) ^ 8 + 1196346715260125 * (n : ℤ) ^ 7 +
        8362636785253132 * (n : ℤ) ^ 6 + 33011621231270260 * (n : ℤ) ^ 5 +
        80445001457653572 * (n : ℤ) ^ 4 + 123847598369195255 * (n : ℤ) ^ 3 +
        117565270149629198 * (n : ℤ) ^ 2 + 62879366452754728 * (n : ℤ) + 14499848814357312)
  | ⟨5, _⟩ => 128 *
      (719448752109750 * (n : ℤ) ^ 8 + 11592715137772015 * (n : ℤ) ^ 7 +
        80814614934241084 * (n : ℤ) ^ 6 + 318174285075182340 * (n : ℤ) ^ 5 +
        773373920223632996 * (n : ℤ) ^ 4 + 1187733859870155557 * (n : ℤ) ^ 3 +
        1124885897699054202 * (n : ℤ) ^ 2 + 600342717888042456 * (n : ℤ) + 138160964523532608)
  | ⟨6, _⟩ => -256 *
      (991100603103000 * (n : ℤ) ^ 8 + 15822176195528950 * (n : ℤ) ^ 7 +
        109295688768397465 * (n : ℤ) ^ 6 + 426484653255813227 * (n : ℤ) ^ 5 +
        1027717555335611589 * (n : ℤ) ^ 4 + 1565305721405938455 * (n : ℤ) ^ 3 +
        1470830770841840810 * (n : ℤ) ^ 2 + 779169231345094248 * (n : ℤ) + 178082293259412864)
  | ⟨7, _⟩ => 64 *
      (3311584918638750 * (n : ℤ) ^ 8 + 49081853886394875 * (n : ℤ) ^ 7 +
        313174474416555200 * (n : ℤ) ^ 6 + 1122817918458895968 * (n : ℤ) ^ 5 +
        2472553236104729416 * (n : ℤ) ^ 4 + 3422849485227850045 * (n : ℤ) ^ 3 +
        2907985480727951850 * (n : ℤ) ^ 2 + 1386018265625610392 * (n : ℤ) + 283749888009220416)
  | ⟨8, _⟩ => 1600 *
      (643159566162750 * (n : ℤ) ^ 8 + 10991574269870675 * (n : ℤ) ^ 7 +
        80868764509192034 * (n : ℤ) ^ 6 + 334488625479685462 * (n : ℤ) ^ 5 +
        850456566490699178 * (n : ℤ) ^ 4 + 1360624961803840255 * (n : ℤ) ^ 3 +
        1337130816714161606 * (n : ℤ) ^ 2 + 737697578070898184 * (n : ℤ) + 174876208843226688)
  | ⟨9, _⟩ => -60000 *
      (67682562675390 * (n : ℤ) ^ 8 + 1126477522984203 * (n : ℤ) ^ 7 +
        8094674384410212 * (n : ℤ) ^ 6 + 32784354140911036 * (n : ℤ) ^ 5 +
        81809457620813916 * (n : ℤ) ^ 4 + 128725245280224081 * (n : ℤ) ^ 3 +
        124652829646701842 * (n : ℤ) ^ 2 + 67884021999541656 * (n : ℤ) + 15910058484476352)
  | ⟨10, _⟩ => 6000000 *
      (1079161841160 * (n : ℤ) ^ 8 + 17827920063837 * (n : ℤ) ^ 7 +
        127226958117564 * (n : ℤ) ^ 6 + 512005746585736 * (n : ℤ) ^ 5 +
        1270172488537998 * (n : ℤ) ^ 4 + 1987892109090147 * (n : ℤ) ^ 3 +
        1915648375349438 * (n : ℤ) ^ 2 + 1038663142149480 * (n : ℤ) + 242478547741248)
  | ⟨11, _⟩ => -600000000 * ((n : ℤ) + 3) * (3 * (n : ℤ) + 7) * (3 * (n : ℤ) + 8) *
      (1594 * (n : ℤ) + 3767) *
      (559455 * (n : ℤ) ^ 4 + 3399916 * (n : ℤ) ^ 3 + 7651391 * (n : ℤ) ^ 2 +
        7554302 * (n : ℤ) + 2760952)
  | ⟨12, _⟩ => 60000000000 * ((n : ℤ) + 3) * (3 * (n : ℤ) + 7) * (3 * (n : ℤ) + 8) *
      (4 * (n : ℤ) + 9) *
      (559455 * (n : ℤ) ^ 4 + 3399916 * (n : ℤ) ^ 3 + 7651391 * (n : ℤ) ^ 2 +
        7554302 * (n : ℤ) + 2760952)

/-- Polymorphic evaluation of `P̂_w(w) = 4(1 - 4w)(2 - 14w + 25w²)²`, its derivative `P̂_w'(w)`,
`B_w(n, w)`, and `B_w'(n, w)` in any commutative ring `R`. -/
def zzPwHatVal {R : Type*} [CommRing R] (w : R) : R :=
  4 * (1 - 4 * w) * (szzbQVal w) ^ 2

def zzPwHatDerivVal {R : Type*} [CommRing R] (w : R) : R :=
  4 * szzbQVal w * (-4 * szzbQVal w + 2 * (1 - 4 * w) * szzbQDerivVal w)

def zzBwVal {R : Type*} [CommRing R] (n : ℕ) (w : R) : R :=
  (zzCertW n 0 : R) + (zzCertW n 1 : R) * w + (zzCertW n 2 : R) * w ^ 2 +
    (zzCertW n 3 : R) * w ^ 3 + (zzCertW n 4 : R) * w ^ 4 + (zzCertW n 5 : R) * w ^ 5 +
    (zzCertW n 6 : R) * w ^ 6 + (zzCertW n 7 : R) * w ^ 7 + (zzCertW n 8 : R) * w ^ 8 +
    (zzCertW n 9 : R) * w ^ 9 + (zzCertW n 10 : R) * w ^ 10 + (zzCertW n 11 : R) * w ^ 11 +
    (zzCertW n 12 : R) * w ^ 12

def zzBwDerivVal {R : Type*} [CommRing R] (n : ℕ) (w : R) : R :=
  (zzCertW n 1 : R) + 2 * (zzCertW n 2 : R) * w + 3 * (zzCertW n 3 : R) * w ^ 2 +
    4 * (zzCertW n 4 : R) * w ^ 3 + 5 * (zzCertW n 5 : R) * w ^ 4 +
    6 * (zzCertW n 6 : R) * w ^ 5 + 7 * (zzCertW n 7 : R) * w ^ 6 +
    8 * (zzCertW n 8 : R) * w ^ 7 + 9 * (zzCertW n 9 : R) * w ^ 8 +
    10 * (zzCertW n 10 : R) * w ^ 9 + 11 * (zzCertW n 11 : R) * w ^ 10 +
    12 * (zzCertW n 12 : R) * w ^ 11

/-- **Master Degree-15 `w`-Coordinate Creative-Telescoping Polynomial Identity:**
Holds identically in EVERY commutative ring `R` for all `n : ℕ` and `w : R`, simultaneously powering
the complex contour derivative (`R = ℂ`) and the pure `PowerSeries ℤ` recurrence (`R = ℤ[X]`). -/
theorem zz_ct_w_identity {R : Type*} [CommRing R] (n : ℕ) (w : R) :
    (zzRecC n 0 : R) * w ^ 9 +
      (zzRecC n 1 : R) * w ^ 6 * zzPwHatVal w +
      (zzRecC n 2 : R) * w ^ 3 * (zzPwHatVal w) ^ 2 +
      (zzRecC n 3 : R) * (zzPwHatVal w) ^ 3 =
    2 * w * (szzbQVal w * zzBwVal n w) -
      w * ((1 - 4 * w) * (szzbQDerivVal w * zzBwVal n w + szzbQVal w * zzBwDerivVal n w) +
        (n : R) * zzBwVal n w * (-4 * szzbQVal w + 2 * (1 - 4 * w) * szzbQDerivVal w)) +
      ((3 * n + 9 : ℕ) : R) * (1 - 4 * w) * (szzbQVal w * zzBwVal n w) := by
  unfold zzPwHatVal szzbQVal szzbQDerivVal zzBwVal zzBwDerivVal
  simp only [zzRecC, zzCertW]
  push_cast
  ring

/-- The complex creative-telescoping certificate `S_n(t)` in `u = (5 + t)/10`, `w = u(1 - u)`. -/
noncomputable def zzCert (n : ℕ) (t : ℂ) : ℂ :=
  let u : ℂ := (5 + t) / 10
  let w : ℂ := u * (1 - u)
  (1 / 2 : ℂ) * (2 * u - 1) * szzbQVal w * zzBwVal n w * (zzPwHatVal w) ^ n / w ^ (3 * n + 9)

/-- `zzCert n` vanishes identically at both endpoints `t = -1 ± 2i` (since `Q(w) = 0` there). -/
theorem zzCert_endpoints_zero (n : ℕ) :
    zzCert n (-1 + 2 * Complex.I) = 0 ∧ zzCert n (-1 - 2 * Complex.I) = 0 := by
  constructor
  · unfold zzCert szzbQVal
    have hw1 : (5 + (-1 + 2 * Complex.I)) / 10 * (1 - (5 + (-1 + 2 * Complex.I)) / 10) =
        (7 + Complex.I) / 25 := by
      apply Complex.ext <;> simp <;> ring
    have hq : (2 : ℂ) - 14 * ((7 + Complex.I) / 25) + 25 * ((7 + Complex.I) / 25) ^ 2 = 0 := by
      apply Complex.ext <;> simp [sq] <;> ring
    simp only [hw1, hq, mul_zero, zero_mul, zero_div]
  · unfold zzCert szzbQVal
    have hw0 : (5 + (-1 - 2 * Complex.I)) / 10 * (1 - (5 + (-1 - 2 * Complex.I)) / 10) =
        (7 - Complex.I) / 25 := by
      apply Complex.ext <;> simp <;> ring
    have hq : (2 : ℂ) - 14 * ((7 - Complex.I) / 25) + 25 * ((7 - Complex.I) / 25) ^ 2 = 0 := by
      apply Complex.ext <;> simp [sq] <;> ring
    simp only [hw0, hq, mul_zero, zero_mul, zero_div]

/-- `zzR m t` written in `w = u(1-u)` coordinates (`u = (5 + t)/10`). -/
theorem zzR_eq_w_form (m : ℕ) (t : ℂ) :
    let u : ℂ := (5 + t) / 10
    let w : ℂ := u * (1 - u)
    zzR m t = (1 / 20 : ℂ) * (zzPwHatVal w) ^ m / w ^ (3 * m + 1) := by
  intro u w
  have hnum : t ^ 2 * (szzbP4 t) ^ 2 = 1000000 * zzPwHatVal w := by
    simp only [szzbP4, zzPwHatVal, szzbQVal, w, u]
    ring
  have hden : szzbQ2 t = 100 * w := by
    simp only [szzbQ2, w, u]
    ring
  unfold zzR
  rw [hnum, hden, mul_pow, mul_pow]
  have h100 : (100 : ℂ) ^ (3 * m + 1) = 100 * (1000000 : ℂ) ^ m := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  rw [h100]
  have h1000000 : (1000000 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  by_cases hw : w = 0
  · simp [hw]
  · have hwm : w ^ (3 * m + 1) ≠ 0 := pow_ne_zero _ hw
    field_simp [h1000000, hwm]
    ring

/-- On the open strip `-5 < t.re < 5`, `zzCert n` has exact derivative
`∑ k : Fin 4, (zzRecC n k : ℂ) * zzR (n + k) t`. -/
theorem hasDerivAt_zzCert (n : ℕ) {t : ℂ} (hlo : -5 < t.re) (hhi : t.re < 5) :
    HasDerivAt (zzCert n) (∑ k : Fin 4, (zzRecC n k : ℂ) * zzR (n + k) t) t := by
  set u : ℂ := (5 + t) / 10 with hu_def
  set w : ℂ := u * (1 - u) with hw_def
  have hu_ne : u ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [hu_def] at this; linarith
  have hu1_ne : 1 - u ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [hu_def] at this; linarith
  have hw_ne : w ≠ 0 := mul_ne_zero hu_ne hu1_ne
  -- Basic derivatives of u(z), 2u(z)-1, w(z)
  have hdu : HasDerivAt (fun z : ℂ => (5 + z) / 10) (1 / 10 : ℂ) t := by
    have h1 : HasDerivAt (fun z : ℂ => (5 : ℂ) + z) 1 t := (hasDerivAt_id t).const_add 5
    simpa using h1.div_const (10 : ℂ)
  have hd2u : HasDerivAt (fun z : ℂ => 2 * ((5 + z) / 10) - 1) (1 / 5 : ℂ) t := by
    have h1 := (hdu.const_mul 2).sub_const 1
    have hval : (2 : ℂ) * (1 / 10) = 1 / 5 := by ring
    rwa [hval] at h1
  have hdw : HasDerivAt (fun z : ℂ => ((5 + z) / 10) * (1 - (5 + z) / 10))
      ((1 - 2 * u) / 10) t := by
    have h1 := hdu.mul (hdu.const_sub (1 : ℂ))
    have hval : (1 / 10 : ℂ) * (1 - (5 + t) / 10) + (5 + t) / 10 * (-(1 / 10)) =
        (1 - 2 * u) / 10 := by simp [hu_def]; ring
    rwa [hval] at h1
  -- Derivatives of szzbQVal (w z), zzBwVal n (w z), zzPwHatVal (w z)
  have hdQ : HasDerivAt (fun z : ℂ => szzbQVal (((5 + z) / 10) * (1 - (5 + z) / 10)))
      (szzbQDerivVal w * ((1 - 2 * u) / 10)) t := by
    have h1 := ((hasDerivAt_const t (2 : ℂ)).sub (hdw.const_mul 14)).add
      ((hdw.pow 2).const_mul 25)
    have hval : (0 : ℂ) - 14 * ((1 - 2 * u) / 10) +
          25 * ((2 : ℂ) * w ^ (2 - 1) * ((1 - 2 * u) / 10)) =
        szzbQDerivVal w * ((1 - 2 * u) / 10) := by
      unfold szzbQDerivVal; simp [hw_def, hu_def]; ring
    have hfn : (fun z : ℂ => szzbQVal (((5 + z) / 10) * (1 - (5 + z) / 10))) =
        (fun z => (2 : ℂ) - 14 * (((5 + z) / 10) * (1 - (5 + z) / 10)) +
          25 * (((5 + z) / 10) * (1 - (5 + z) / 10)) ^ 2) := rfl
    rw [hfn]
    simpa [hw_def, hu_def] using hval ▸ h1
  have hdBw : HasDerivAt (fun z : ℂ => zzBwVal n (((5 + z) / 10) * (1 - (5 + z) / 10)))
      (zzBwDerivVal n w * ((1 - 2 * u) / 10)) t := by
    have hp1 := hdw.const_mul (zzCertW n 1 : ℂ)
    have hp2 := (hdw.pow 2).const_mul (zzCertW n 2 : ℂ)
    have hp3 := (hdw.pow 3).const_mul (zzCertW n 3 : ℂ)
    have hp4 := (hdw.pow 4).const_mul (zzCertW n 4 : ℂ)
    have hp5 := (hdw.pow 5).const_mul (zzCertW n 5 : ℂ)
    have hp6 := (hdw.pow 6).const_mul (zzCertW n 6 : ℂ)
    have hp7 := (hdw.pow 7).const_mul (zzCertW n 7 : ℂ)
    have hp8 := (hdw.pow 8).const_mul (zzCertW n 8 : ℂ)
    have hp9 := (hdw.pow 9).const_mul (zzCertW n 9 : ℂ)
    have hp10 := (hdw.pow 10).const_mul (zzCertW n 10 : ℂ)
    have hp11 := (hdw.pow 11).const_mul (zzCertW n 11 : ℂ)
    have hp12 := (hdw.pow 12).const_mul (zzCertW n 12 : ℂ)
    have htot := ((((((((((((hasDerivAt_const t (zzCertW n 0 : ℂ)).add hp1).add hp2).add hp3).add
      hp4).add hp5).add hp6).add hp7).add hp8).add hp9).add hp10).add hp11).add hp12
    have hval : 0 + (zzCertW n 1 : ℂ) * ((1 - 2 * u) / 10) +
          (zzCertW n 2 : ℂ) * ((2 : ℂ) * w ^ (2 - 1) * ((1 - 2 * u) / 10)) +
          (zzCertW n 3 : ℂ) * ((3 : ℂ) * w ^ (3 - 1) * ((1 - 2 * u) / 10)) +
          (zzCertW n 4 : ℂ) * ((4 : ℂ) * w ^ (4 - 1) * ((1 - 2 * u) / 10)) +
          (zzCertW n 5 : ℂ) * ((5 : ℂ) * w ^ (5 - 1) * ((1 - 2 * u) / 10)) +
          (zzCertW n 6 : ℂ) * ((6 : ℂ) * w ^ (6 - 1) * ((1 - 2 * u) / 10)) +
          (zzCertW n 7 : ℂ) * ((7 : ℂ) * w ^ (7 - 1) * ((1 - 2 * u) / 10)) +
          (zzCertW n 8 : ℂ) * ((8 : ℂ) * w ^ (8 - 1) * ((1 - 2 * u) / 10)) +
          (zzCertW n 9 : ℂ) * ((9 : ℂ) * w ^ (9 - 1) * ((1 - 2 * u) / 10)) +
          (zzCertW n 10 : ℂ) * ((10 : ℂ) * w ^ (10 - 1) * ((1 - 2 * u) / 10)) +
          (zzCertW n 11 : ℂ) * ((11 : ℂ) * w ^ (11 - 1) * ((1 - 2 * u) / 10)) +
          (zzCertW n 12 : ℂ) * ((12 : ℂ) * w ^ (12 - 1) * ((1 - 2 * u) / 10)) =
        zzBwDerivVal n w * ((1 - 2 * u) / 10) := by
      unfold zzBwDerivVal; simp; ring
    have hfn : (fun z : ℂ => zzBwVal n (((5 + z) / 10) * (1 - (5 + z) / 10))) = _ := rfl
    rw [hfn]
    simpa [hw_def, hu_def] using hval ▸ htot
  have hdPwHat : HasDerivAt (fun z : ℂ => zzPwHatVal (((5 + z) / 10) * (1 - (5 + z) / 10)))
      (zzPwHatDerivVal w * ((1 - 2 * u) / 10)) t := by
    have h1 := (((hasDerivAt_const t (1 : ℂ)).sub (hdw.const_mul 4)).const_mul 4).mul (hdQ.pow 2)
    have hval : 4 * (0 - 4 * ((1 - 2 * u) / 10)) * (szzbQVal w) ^ 2 +
          4 * (1 - 4 * w) * ((2 : ℂ) * (szzbQVal w) ^ (2 - 1) * (szzbQDerivVal w * ((1 - 2 * u) / 10))) =
        zzPwHatDerivVal w * ((1 - 2 * u) / 10) := by
      unfold zzPwHatDerivVal; simp; ring
    have hfn : (fun z : ℂ => zzPwHatVal (((5 + z) / 10) * (1 - (5 + z) / 10))) = _ := rfl
    rw [hfn]
    simpa [hw_def, hu_def] using hval ▸ h1
  -- Assemble numerator N(z) = (1/2)*(2u-1)*Q(w)*Bw(w)*Phat(w)^n and denominator D(z) = w^(3n+9)
  have hdPwPow : HasDerivAt
      (fun z : ℂ => (zzPwHatVal (((5 + z) / 10) * (1 - (5 + z) / 10))) ^ n)
      ((n : ℂ) * (zzPwHatVal w) ^ (n - 1) * (zzPwHatDerivVal w * ((1 - 2 * u) / 10))) t := by
    simpa [hw_def, hu_def] using HasDerivAt.fun_pow hdPwHat n
  have hdN := (((hd2u.const_mul (1 / 2 : ℂ)).fun_mul hdQ).fun_mul hdBw).fun_mul hdPwPow
  have hdD : HasDerivAt
      (fun z : ℂ => (((5 + z) / 10) * (1 - (5 + z) / 10)) ^ (3 * n + 9))
      (((3 * n + 9 : ℕ) : ℂ) * w ^ (3 * n + 8) * ((1 - 2 * u) / 10)) t := by
    simpa [hw_def, hu_def] using HasDerivAt.fun_pow hdw (3 * n + 9)
  have hdQuot := hdN.fun_div hdD (pow_ne_zero (3 * n + 9) hw_ne)
  -- Match the quotient derivative with ∑ k : Fin 4, c_k(n) * zzR (n + k) t using zz_ct_w_identity
  have hmatch :
      (((((1 / 2 : ℂ) * (1 / 5) * szzbQVal w +
              1 / 2 * (2 * u - 1) * (szzbQDerivVal w * ((1 - 2 * u) / 10))) * zzBwVal n w +
            1 / 2 * (2 * u - 1) * szzbQVal w * (zzBwDerivVal n w * ((1 - 2 * u) / 10))) *
          zzPwHatVal w ^ n +
        1 / 2 * (2 * u - 1) * szzbQVal w * zzBwVal n w *
          ((n : ℂ) * zzPwHatVal w ^ (n - 1) * (zzPwHatDerivVal w * ((1 - 2 * u) / 10)))) *
        w ^ (3 * n + 9) -
      1 / 2 * (2 * u - 1) * szzbQVal w * zzBwVal n w * zzPwHatVal w ^ n *
        (((3 * n + 9 : ℕ) : ℂ) * w ^ (3 * n + 8) * ((1 - 2 * u) / 10))) /
      (w ^ (3 * n + 9)) ^ 2 =
      ∑ k : Fin 4, (zzRecC n k : ℂ) * zzR (n + k) t := by
    rw [Fin.sum_univ_four]
    have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3, add_zero, zzR_eq_w_form]
    change _ = (zzRecC n 0 : ℂ) * ((1 / 20 : ℂ) * zzPwHatVal w ^ n / w ^ (3 * n + 1)) +
      (zzRecC n 1 : ℂ) * ((1 / 20 : ℂ) * zzPwHatVal w ^ (n + 1) / w ^ (3 * (n + 1) + 1)) +
      (zzRecC n 2 : ℂ) * ((1 / 20 : ℂ) * zzPwHatVal w ^ (n + 2) / w ^ (3 * (n + 2) + 1)) +
      (zzRecC n 3 : ℂ) * ((1 / 20 : ℂ) * zzPwHatVal w ^ (n + 3) / w ^ (3 * (n + 3) + 1))
    have h2u_sq : (2 * u - 1) * (1 - 2 * u) = -(1 - 4 * w) := by simp [hw_def]; ring
    have hPwHat_prod : (1 - 4 * w) * szzbQVal w * zzPwHatDerivVal w =
        zzPwHatVal w * (-4 * szzbQVal w + 2 * (1 - 4 * w) * szzbQDerivVal w) := by
      unfold zzPwHatVal zzPwHatDerivVal; ring
    have hn_term : (n : ℂ) * (1 - 4 * w) * szzbQVal w * zzPwHatVal w ^ (n - 1) * zzPwHatDerivVal w =
        (n : ℂ) * zzPwHatVal w ^ n * (-4 * szzbQVal w + 2 * (1 - 4 * w) * szzbQDerivVal w) := by
      cases n with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel, pow_succ]
        calc ((m + 1 : ℕ) : ℂ) * (1 - 4 * w) * szzbQVal w * zzPwHatVal w ^ m * zzPwHatDerivVal w
            = ((m + 1 : ℕ) : ℂ) * zzPwHatVal w ^ m * ((1 - 4 * w) * szzbQVal w * zzPwHatDerivVal w) := by ring
          _ = ((m + 1 : ℕ) : ℂ) * (zzPwHatVal w ^ m * zzPwHatVal w) *
                (-4 * szzbQVal w + 2 * (1 - 4 * w) * szzbQDerivVal w) := by rw [hPwHat_prod]; ring
    have hct := zz_ct_w_identity (R := ℂ) n w
    have hwp3n10 : w ^ (3 * n + 10) ≠ 0 := pow_ne_zero _ hw_ne
    have hwp3n9 : w ^ (3 * n + 9) ≠ 0 := pow_ne_zero _ hw_ne
    have hrhs_comb :
        (zzRecC n 0 : ℂ) * ((1 / 20 : ℂ) * zzPwHatVal w ^ n / w ^ (3 * n + 1)) +
        (zzRecC n 1 : ℂ) * ((1 / 20 : ℂ) * zzPwHatVal w ^ (n + 1) / w ^ (3 * (n + 1) + 1)) +
        (zzRecC n 2 : ℂ) * ((1 / 20 : ℂ) * zzPwHatVal w ^ (n + 2) / w ^ (3 * (n + 2) + 1)) +
        (zzRecC n 3 : ℂ) * ((1 / 20 : ℂ) * zzPwHatVal w ^ (n + 3) / w ^ (3 * (n + 3) + 1)) =
        (1 / 20 : ℂ) * zzPwHatVal w ^ n / w ^ (3 * n + 10) *
          ((zzRecC n 0 : ℂ) * w ^ 9 +
            (zzRecC n 1 : ℂ) * w ^ 6 * zzPwHatVal w +
            (zzRecC n 2 : ℂ) * w ^ 3 * (zzPwHatVal w) ^ 2 +
            (zzRecC n 3 : ℂ) * (zzPwHatVal w) ^ 3) := by
      have hw1 : w ^ (3 * n + 10) = w ^ (3 * n + 1) * w ^ 9 := by ring
      have hw2 : w ^ (3 * n + 10) = w ^ (3 * (n + 1) + 1) * w ^ 6 := by ring
      have hw3 : w ^ (3 * n + 10) = w ^ (3 * (n + 2) + 1) * w ^ 3 := by ring
      have hw4 : 3 * (n + 3) + 1 = 3 * n + 10 := by omega
      have ht0 : (1 / 20 : ℂ) * zzPwHatVal w ^ n / w ^ (3 * n + 1) =
          (1 / 20 : ℂ) * zzPwHatVal w ^ n * w ^ 9 / w ^ (3 * n + 10) := by
        rw [hw1, mul_div_mul_right _ _ (pow_ne_zero 9 hw_ne)]
      have ht1 : (1 / 20 : ℂ) * zzPwHatVal w ^ (n + 1) / w ^ (3 * (n + 1) + 1) =
          (1 / 20 : ℂ) * zzPwHatVal w ^ n * (w ^ 6 * zzPwHatVal w) / w ^ (3 * n + 10) := by
        rw [pow_succ, hw2]
        field_simp [pow_ne_zero _ hw_ne]
      have ht2 : (1 / 20 : ℂ) * zzPwHatVal w ^ (n + 2) / w ^ (3 * (n + 2) + 1) =
          (1 / 20 : ℂ) * zzPwHatVal w ^ n * (w ^ 3 * zzPwHatVal w ^ 2) / w ^ (3 * n + 10) := by
        rw [pow_add, hw3]
        field_simp [pow_ne_zero _ hw_ne]
      have ht3 : (1 / 20 : ℂ) * zzPwHatVal w ^ (n + 3) / w ^ (3 * (n + 3) + 1) =
          (1 / 20 : ℂ) * zzPwHatVal w ^ n * zzPwHatVal w ^ 3 / w ^ (3 * n + 10) := by
        rw [pow_add, hw4]
        ring
      rw [ht0, ht1, ht2, ht3]
      ring
    rw [hrhs_comb, hct]
    rw [div_eq_iff (pow_ne_zero 2 hwp3n9)]
    have hpow_rel1 : (w ^ (3 * n + 9)) ^ 2 = w ^ (3 * n + 10) * w ^ (3 * n + 8) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have hpow_rel2 : w ^ (3 * n + 9) = w ^ (3 * n + 8) * w := by
      rw [← pow_succ]
    rw [hpow_rel1]
    have hdiv_w : (1 / 20 : ℂ) * zzPwHatVal w ^ n / w ^ (3 * n + 10) *
        (2 * w * (szzbQVal w * zzBwVal n w) -
          w * ((1 - 4 * w) * (szzbQDerivVal w * zzBwVal n w + szzbQVal w * zzBwDerivVal n w) +
            (n : ℂ) * zzBwVal n w * (-4 * szzbQVal w + 2 * (1 - 4 * w) * szzbQDerivVal w)) +
          ((3 * n + 9 : ℕ) : ℂ) * (1 - 4 * w) * (szzbQVal w * zzBwVal n w)) *
        (w ^ (3 * n + 10) * w ^ (3 * n + 8)) =
        (1 / 20 : ℂ) * zzPwHatVal w ^ n * w ^ (3 * n + 8) *
        (2 * w * (szzbQVal w * zzBwVal n w) -
          w * ((1 - 4 * w) * (szzbQDerivVal w * zzBwVal n w + szzbQVal w * zzBwDerivVal n w) +
            (n : ℂ) * zzBwVal n w * (-4 * szzbQVal w + 2 * (1 - 4 * w) * szzbQDerivVal w)) +
          ((3 * n + 9 : ℕ) : ℂ) * (1 - 4 * w) * (szzbQVal w * zzBwVal n w)) := by
      field_simp [hwp3n10]
    rw [hdiv_w, hpow_rel2]
    linear_combination
      (1 / 20 : ℂ) * w ^ (3 * n + 8) * w * zzBwVal n w *
          (szzbQVal w * zzPwHatVal w ^ (n - 1) * zzPwHatDerivVal w * (n : ℂ) * h2u_sq - hn_term) +
      (1 / 20 : ℂ) * w ^ (3 * n + 8) * zzPwHatVal w ^ n * w *
          (szzbQDerivVal w * zzBwVal n w + szzbQVal w * zzBwDerivVal n w) * h2u_sq -
      (1 / 20 : ℂ) * w ^ (3 * n + 8) * zzPwHatVal w ^ n * szzbQVal w * zzBwVal n w *
          ((3 * n + 9 : ℕ) : ℂ) * h2u_sq
  have hfn : zzCert n = fun z : ℂ =>
      (1 / 2 : ℂ) * (2 * ((5 + z) / 10) - 1) *
        szzbQVal (((5 + z) / 10) * (1 - (5 + z) / 10)) *
        zzBwVal n (((5 + z) / 10) * (1 - (5 + z) / 10)) *
        (zzPwHatVal (((5 + z) / 10) * (1 - (5 + z) / 10))) ^ n /
      (((5 + z) / 10) * (1 - (5 + z) / 10)) ^ (3 * n + 9) := rfl
  rw [hfn, ← hmatch]
  simpa [hw_def, hu_def] using hdQuot

/-- **Exact 4-Term Recurrence for `zzI`:**
For every `n : ℕ`, `∑ k : Fin 4, (zzRecC n k : ℝ) * zzI (n + k) = 0`. -/
theorem zzI_recurrence (n : ℕ) :
    ∑ k : Fin 4, (zzRecC n k : ℝ) * zzI (n + k) = 0 := by
  let γ : ℝ → ℂ := fun y => -1 + Complex.I * (y : ℂ)
  have hγ_deriv : ∀ y : ℝ, HasDerivAt γ Complex.I y := fun y => by
    simpa [γ] using ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul Complex.I).const_add (-1 : ℂ)
  have hcomp : ∀ y ∈ Set.uIcc (-2 : ℝ) 2,
      HasDerivAt (fun x => zzCert n (γ x))
        ((∑ k : Fin 4, (zzRecC n k : ℂ) * zzR (n + k) (γ y)) * Complex.I) y := by
    intro y _
    have hre : -5 < (γ y).re ∧ (γ y).re < 5 := by simp [γ]; norm_num
    exact (hasDerivAt_zzCert n hre.1 hre.2).comp y (hγ_deriv y)
  have hcont_R : ∀ m : ℕ, ContinuousOn (fun y : ℝ => zzR m (γ y)) (Set.Icc (-2 : ℝ) 2) := by
    intro m
    have hγc : ContinuousOn γ (Set.Icc (-2 : ℝ) 2) :=
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousOn
    have hc2 : ContinuousOn (fun y => (γ y) ^ 2) (Set.Icc (-2 : ℝ) 2) := hγc.pow 2
    have hc4 : ContinuousOn (fun y => (γ y) ^ 4) (Set.Icc (-2 : ℝ) 2) := hγc.pow 4
    have hcP4 : ContinuousOn (fun y => szzbP4 (γ y)) (Set.Icc (-2 : ℝ) 2) :=
      (hc4.add (continuousOn_const.mul hc2)).add continuousOn_const
    have hcNum : ContinuousOn (fun y => 5 * ((γ y) ^ 2 * (szzbP4 (γ y)) ^ 2) ^ m) (Set.Icc (-2 : ℝ) 2) :=
      continuousOn_const.mul ((hc2.mul (hcP4.pow 2)).pow m)
    have hcDen : ContinuousOn (fun y => (szzbQ2 (γ y)) ^ (3 * m + 1)) (Set.Icc (-2 : ℝ) 2) :=
      (continuousOn_const.sub hc2).pow (3 * m + 1)
    refine hcNum.div hcDen fun y _ => ?_
    have hQne : szzbQ2 (γ y) ≠ 0 := by
      have hfac : szzbQ2 (γ y) = (5 - γ y) * (5 + γ y) := by unfold szzbQ2; ring
      rw [hfac]
      refine mul_ne_zero ?_ ?_
      · intro h0; have := congrArg Complex.re h0; simp [γ] at this; norm_num at this
      · intro h0; have := congrArg Complex.re h0; simp [γ] at this; norm_num at this
    exact pow_ne_zero _ hQne
  have hint_k : ∀ k : Fin 4,
      IntervalIntegrable (fun y : ℝ => (zzRecC n k : ℂ) * zzR (n + k) (γ y)) volume (-2) 2 :=
    fun k => (continuousOn_const.mul (hcont_R (n + k))).intervalIntegrable_of_Icc (by norm_num)
  have hint_sum : IntervalIntegrable
      (fun y : ℝ => (∑ k : Fin 4, (zzRecC n k : ℂ) * zzR (n + k) (γ y)) * Complex.I)
      volume (-2) 2 := by
    have h4 : IntervalIntegrable
        (fun y : ℝ => ∑ k : Fin 4, (zzRecC n k : ℂ) * zzR (n + k) (γ y)) volume (-2) 2 := by
      simp only [Fin.sum_univ_four]
      exact (((hint_k 0).add (hint_k 1)).add (hint_k 2)).add (hint_k 3)
    exact h4.mul_const Complex.I
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp hint_sum
  have hend := zzCert_endpoints_zero n
  have hγ2 : γ 2 = -1 + 2 * Complex.I := by simp [γ]; ring
  have hγm2 : γ (-2) = -1 - 2 * Complex.I := by simp [γ]; ring
  rw [hγ2, hγm2, hend.1, hend.2, sub_self, intervalIntegral.integral_mul_const] at hftc
  have hint0 : (∫ y in (-2 : ℝ)..2, ∑ k : Fin 4, (zzRecC n k : ℂ) * zzR (n + k) (γ y)) = 0 :=
    (mul_eq_zero.mp hftc).resolve_right Complex.I_ne_zero
  have hint_split : (∫ y in (-2 : ℝ)..2, ∑ k : Fin 4, (zzRecC n k : ℂ) * zzR (n + k) (γ y)) =
      ∑ k : Fin 4, ∫ y in (-2 : ℝ)..2, (zzRecC n k : ℂ) * zzR (n + k) (γ y) := by
    simp only [Fin.sum_univ_four]
    rw [intervalIntegral.integral_add ((hint_k 0).add (hint_k 1) |>.add (hint_k 2)) (hint_k 3),
      intervalIntegral.integral_add ((hint_k 0).add (hint_k 1)) (hint_k 2),
      intervalIntegral.integral_add (hint_k 0) (hint_k 1)]
  rw [hint_split] at hint0
  have hre0 := congrArg Complex.re hint0
  rw [Complex.re_sum, Complex.zero_re] at hre0
  rw [← hre0]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    zero_mul, sub_zero]
  rfl

/-! ### Pure `PowerSeries ℤ` Proof of the `zzFourB`, `zzB`, `zzA` Recurrences (Zero `Irrational π`!) -/

/-- **Exact `ℤ[X]` Creative-Telescoping Derivative Identity for `U_n(X)`:**
With `w = X(1 - X)` and `U_n = (2X - 1) Q(w) B_w(n, w) P̂_w(w)^n ∈ ℤ[X]`,
`w * U_n' - (3n + 9)(1 - 2X) U_n = ∑_{k=0}^3 c_k(n) w^{9 - 3k} (4 P_u)^{n+k}`. -/
theorem zz_poly_ct_identity (n : ℕ) :
    let w : Polynomial ℤ := Polynomial.X * (1 - Polynomial.X)
    let U : Polynomial ℤ :=
      (2 * Polynomial.X - 1) * szzbQVal w * zzBwVal n w * (zzPwHatVal w) ^ n
    w * Polynomial.derivative U -
        Polynomial.C ((3 * n + 9 : ℕ) : ℤ) * (1 - 2 * Polynomial.X) * U =
      ∑ k : Fin 4, Polynomial.C (zzRecC n k) * w ^ (9 - 3 * k.val) *
        (Polynomial.C 4 * zzPuPoly) ^ (n + k.val) := by
  intro w U
  have hdw : Polynomial.derivative w = 1 - 2 * Polynomial.X := by
    simp only [w, Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_sub,
      Polynomial.derivative_one]
    ring
  have hd2X : Polynomial.derivative (2 * Polynomial.X - 1 : Polynomial ℤ) = 2 := by
    simp [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X]
  have hdw_pow : ∀ k : ℕ, Polynomial.derivative (w ^ k) =
      (k : Polynomial ℤ) * w ^ (k - 1) * (1 - 2 * Polynomial.X) := fun k => by
    rw [Polynomial.derivative_pow, Polynomial.C_eq_natCast, hdw]
  have hdQ : Polynomial.derivative (szzbQVal w) = szzbQDerivVal w * (1 - 2 * Polynomial.X) := by
    unfold szzbQVal szzbQDerivVal
    simp [hdw, hdw_pow]
    ring
  have hdBw : Polynomial.derivative (zzBwVal n w) =
      zzBwDerivVal n w * (1 - 2 * Polynomial.X) := by
    unfold zzBwVal zzBwDerivVal
    simp [hdw, hdw_pow]
    ring
  have hdPwHat : Polynomial.derivative (zzPwHatVal w) =
      zzPwHatDerivVal w * (1 - 2 * Polynomial.X) := by
    unfold zzPwHatVal zzPwHatDerivVal
    simp [Polynomial.derivative_mul, Polynomial.derivative_pow, hdw, hdQ]
    ring
  have hdU : Polynomial.derivative U =
      ((2 * szzbQVal w + (2 * Polynomial.X - 1) * szzbQDerivVal w * (1 - 2 * Polynomial.X)) *
          zzBwVal n w +
        (2 * Polynomial.X - 1) * szzbQVal w * (zzBwDerivVal n w * (1 - 2 * Polynomial.X))) *
        (zzPwHatVal w) ^ n +
      (2 * Polynomial.X - 1) * szzbQVal w * zzBwVal n w *
        ((n : Polynomial ℤ) * (zzPwHatVal w) ^ (n - 1) *
          (zzPwHatDerivVal w * (1 - 2 * Polynomial.X))) := by
    simp only [U, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.C_eq_natCast,
      hd2X, hdQ, hdBw, hdPwHat]
    ring
  have hPwHat_eq_Pu : zzPwHatVal w = Polynomial.C 4 * zzPuPoly := by
    unfold zzPwHatVal szzbQVal zzPuPoly
    simp only [w, map_ofNat]
    ring
  have h2X_sq : (2 * Polynomial.X - 1) * (1 - 2 * Polynomial.X) = -(1 - 4 * w) := by
    simp only [w]; ring
  have hPwHat_prod : (1 - 4 * w) * szzbQVal w * zzPwHatDerivVal w =
      zzPwHatVal w * (-4 * szzbQVal w + 2 * (1 - 4 * w) * szzbQDerivVal w) := by
    unfold zzPwHatVal zzPwHatDerivVal; ring
  have hn_term : (n : Polynomial ℤ) * (1 - 4 * w) * szzbQVal w *
      (zzPwHatVal w) ^ (n - 1) * zzPwHatDerivVal w =
      (n : Polynomial ℤ) * (zzPwHatVal w) ^ n *
        (-4 * szzbQVal w + 2 * (1 - 4 * w) * szzbQDerivVal w) := by
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, pow_succ]
      calc ((m + 1 : ℕ) : Polynomial ℤ) * (1 - 4 * w) * szzbQVal w *
            zzPwHatVal w ^ m * zzPwHatDerivVal w
          = ((m + 1 : ℕ) : Polynomial ℤ) * zzPwHatVal w ^ m *
              ((1 - 4 * w) * szzbQVal w * zzPwHatDerivVal w) := by ring
        _ = ((m + 1 : ℕ) : Polynomial ℤ) * (zzPwHatVal w ^ m * zzPwHatVal w) *
              (-4 * szzbQVal w + 2 * (1 - 4 * w) * szzbQDerivVal w) := by rw [hPwHat_prod]; ring
  rw [Fin.sum_univ_four]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3, add_zero, ← hPwHat_eq_Pu]
  have hct := zz_ct_w_identity (R := Polynomial ℤ) n w
  have hC_int : ∀ z : ℤ, Polynomial.C z = (z : Polynomial ℤ) := fun z => by simp
  have hC_nat : Polynomial.C ((3 * n + 9 : ℕ) : ℤ) = ((3 * n + 9 : ℕ) : Polynomial ℤ) := by simp
  rw [hdU, hC_nat, hC_int, hC_int, hC_int, hC_int]
  have hRHS_eq :
      (zzRecC n 0 : Polynomial ℤ) * w ^ (9 - 3 * 0) * zzPwHatVal w ^ n +
      (zzRecC n 1 : Polynomial ℤ) * w ^ (9 - 3 * 1) * zzPwHatVal w ^ (n + 1) +
      (zzRecC n 2 : Polynomial ℤ) * w ^ (9 - 3 * 2) * zzPwHatVal w ^ (n + 2) +
      (zzRecC n 3 : Polynomial ℤ) * w ^ (9 - 3 * 3) * zzPwHatVal w ^ (n + 3) =
      zzPwHatVal w ^ n *
        ((zzRecC n 0 : Polynomial ℤ) * w ^ 9 +
         (zzRecC n 1 : Polynomial ℤ) * w ^ 6 * zzPwHatVal w +
         (zzRecC n 2 : Polynomial ℤ) * w ^ 3 * zzPwHatVal w ^ 2 +
         (zzRecC n 3 : Polynomial ℤ) * zzPwHatVal w ^ 3) := by
    have hp1 : zzPwHatVal w ^ (n + 1) = zzPwHatVal w ^ n * zzPwHatVal w := pow_succ _ _
    have hp2 : zzPwHatVal w ^ (n + 2) = zzPwHatVal w ^ n * zzPwHatVal w ^ 2 := by rw [← pow_add]
    have hp3 : zzPwHatVal w ^ (n + 3) = zzPwHatVal w ^ n * zzPwHatVal w ^ 3 := by rw [← pow_add]
    rw [hp1, hp2, hp3]
    ring
  rw [hRHS_eq, hct]
  simp only [U]
  linear_combination
    w * zzBwVal n w *
        (szzbQVal w * zzPwHatVal w ^ (n - 1) * zzPwHatDerivVal w * (n : Polynomial ℤ) * h2X_sq -
          hn_term) +
    w * zzPwHatVal w ^ n *
        (szzbQDerivVal w * zzBwVal n w + szzbQVal w * zzBwDerivVal n w) * h2X_sq -
    ((3 * n + 9 : ℕ) : Polynomial ℤ) * zzPwHatVal w ^ n * szzbQVal w * zzBwVal n w * h2X_sq

/-- **Exact 4-Term Integer Recurrence for `zzFourB` (`4 * b_n`):**
Proved purely algebraically in `PowerSeries ℤ` with ZERO use of `Irrational Real.pi`! -/
theorem zzFourB_recurrence (n : ℕ) :
    ∑ k : Fin 4, zzRecC n k * zzFourB (n + k) = 0 := by
  let w : Polynomial ℤ := Polynomial.X * (1 - Polynomial.X)
  let U : Polynomial ℤ :=
    (2 * Polynomial.X - 1) * szzbQVal w * zzBwVal n w * (zzPwHatVal w) ^ n
  let M : ℕ := 3 * n + 9
  let F : PowerSeries ℤ := (U : PowerSeries ℤ) * invOneSub ^ M
  have hpoly : w * Polynomial.derivative U -
      Polynomial.C (M : ℤ) * (1 - 2 * Polynomial.X) * U =
      ∑ k : Fin 4, Polynomial.C (zzRecC n k) * w ^ (9 - 3 * k.val) *
        (Polynomial.C 4 * zzPuPoly) ^ (n + k.val) :=
    zz_poly_ct_identity n
  -- Coerce the polynomial identity into PowerSeries ℤ and multiply by invOneSub ^ (M + 1)
  have hps :
      (PowerSeries.X * (1 - PowerSeries.X) * PowerSeries.derivative (U : PowerSeries ℤ) -
        PowerSeries.C (M : ℤ) * (1 - 2 * PowerSeries.X) * (U : PowerSeries ℤ)) *
        invOneSub ^ (M + 1) =
      ∑ k : Fin 4, PowerSeries.C (zzRecC n k) * PowerSeries.X ^ (9 - 3 * k.val) *
        (((Polynomial.C ((4 : ℤ) ^ (n + k.val)) * zzPuPoly ^ (n + k.val) : Polynomial ℤ) :
            PowerSeries ℤ) * invOneSub ^ (3 * (n + k.val) + 1)) := by
    let φ : Polynomial ℤ →+* PowerSeries ℤ := Polynomial.coeToPowerSeries.ringHom
    have hcoe : φ (w * Polynomial.derivative U - Polynomial.C (M : ℤ) * (1 - 2 * Polynomial.X) * U) =
        φ (∑ k : Fin 4, Polynomial.C (zzRecC n k) * w ^ (9 - 3 * k.val) *
            (Polynomial.C 4 * zzPuPoly) ^ (n + k.val)) :=
      congrArg φ hpoly
    have hLHS_coe : φ (w * Polynomial.derivative U - Polynomial.C (M : ℤ) * (1 - 2 * Polynomial.X) * U) =
        PowerSeries.X * (1 - PowerSeries.X) * PowerSeries.derivative (U : PowerSeries ℤ) -
        PowerSeries.C (M : ℤ) * (1 - 2 * PowerSeries.X) * (U : PowerSeries ℤ) := by
      rw [map_sub φ, map_mul φ w (Polynomial.derivative U),
        map_mul φ (Polynomial.C (M : ℤ) * (1 - 2 * Polynomial.X)) U,
        map_mul φ (Polynomial.C (M : ℤ)) (1 - 2 * Polynomial.X)]
      have hw_coe : φ w = PowerSeries.X * (1 - PowerSeries.X) := by simp [φ, w]
      have h12X_coe : φ (1 - 2 * Polynomial.X) = 1 - 2 * PowerSeries.X := by
        rw [map_sub φ, map_one φ, map_mul φ, map_ofNat φ]
        simp [φ]
      have hdU_coe : φ (Polynomial.derivative U) = PowerSeries.derivative (U : PowerSeries ℤ) :=
        (PowerSeries.derivative_coe U).symm
      have hCM_coe : φ (Polynomial.C (M : ℤ)) = PowerSeries.C (M : ℤ) := Polynomial.coe_C _
      rw [hw_coe, h12X_coe, hdU_coe, hCM_coe]
      rfl
    rw [hLHS_coe, map_sum] at hcoe
    have hcoe_mul := congrArg (· * invOneSub ^ (M + 1)) hcoe
    rw [hcoe_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : 9 - 3 * k.val + (3 * (n + k.val) + 1) = M + 1 := by
      have := k.isLt; simp only [M]; omega
    have hw_coe : φ w = PowerSeries.X * (1 - PowerSeries.X) := by simp [φ, w]
    have hpow4 : (Polynomial.C (4 : ℤ) * zzPuPoly) ^ (n + k.val) =
        Polynomial.C ((4 : ℤ) ^ (n + k.val)) * zzPuPoly ^ (n + k.val) := by
      rw [mul_pow, ← map_pow]
    have hterm_coe : φ (Polynomial.C (zzRecC n k) * w ^ (9 - 3 * k.val) *
          (Polynomial.C 4 * zzPuPoly) ^ (n + k.val)) =
        PowerSeries.C (zzRecC n k) * (PowerSeries.X * (1 - PowerSeries.X)) ^ (9 - 3 * k.val) *
          ((Polynomial.C ((4 : ℤ) ^ (n + k.val)) * zzPuPoly ^ (n + k.val) : Polynomial ℤ) :
            PowerSeries ℤ) := by
      rw [hpow4, map_mul φ, map_mul φ, map_pow φ, hw_coe]
      simp only [φ, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
    rw [hterm_coe]
    calc PowerSeries.C (zzRecC n k) * (PowerSeries.X * (1 - PowerSeries.X)) ^ (9 - 3 * k.val) *
          ((Polynomial.C ((4 : ℤ) ^ (n + k.val)) * zzPuPoly ^ (n + k.val) : Polynomial ℤ) :
            PowerSeries ℤ) * invOneSub ^ (M + 1)
        = PowerSeries.C (zzRecC n k) * PowerSeries.X ^ (9 - 3 * k.val) *
            ((1 - PowerSeries.X) * invOneSub) ^ (9 - 3 * k.val) *
            (((Polynomial.C ((4 : ℤ) ^ (n + k.val)) * zzPuPoly ^ (n + k.val) : Polynomial ℤ) :
                PowerSeries ℤ) * invOneSub ^ (3 * (n + k.val) + 1)) := by
            rw [← hk, pow_add, mul_pow, mul_pow]; ring
      _ = PowerSeries.C (zzRecC n k) * PowerSeries.X ^ (9 - 3 * k.val) *
            (((Polynomial.C ((4 : ℤ) ^ (n + k.val)) * zzPuPoly ^ (n + k.val) : Polynomial ℤ) :
                PowerSeries ℤ) * invOneSub ^ (3 * (n + k.val) + 1)) := by
            rw [one_sub_X_mul_invOneSub, one_pow, mul_one]
  -- Identify the LHS with X * d⁄dX F - C M * F
  have hLHS :
      (PowerSeries.X * (1 - PowerSeries.X) * PowerSeries.derivative (U : PowerSeries ℤ) -
        PowerSeries.C (M : ℤ) * (1 - 2 * PowerSeries.X) * (U : PowerSeries ℤ)) *
        invOneSub ^ (M + 1) =
      PowerSeries.X * PowerSeries.derivative F - PowerSeries.C (M : ℤ) * F := by
    have hdF : PowerSeries.derivative F =
        PowerSeries.derivative (U : PowerSeries ℤ) * invOneSub ^ M +
        (U : PowerSeries ℤ) * (PowerSeries.C (M : ℤ) * invOneSub ^ (M + 1)) := by
      simp only [F, Derivation.leibniz, derivative_invOneSub_pow, smul_eq_mul]
      ring
    rw [hdF]
    have h1 : (1 - PowerSeries.X) * invOneSub ^ (M + 1) = invOneSub ^ M := by
      rw [pow_succ', ← mul_assoc, one_sub_X_mul_invOneSub, one_mul]
    have h2 : (1 - 2 * PowerSeries.X) * invOneSub ^ (M + 1) =
        invOneSub ^ M - PowerSeries.X * invOneSub ^ (M + 1) := by
      have : (1 - 2 * PowerSeries.X : PowerSeries ℤ) = (1 - PowerSeries.X) - PowerSeries.X := by ring
      rw [this, sub_mul, h1]
    simp only [F]
    calc (PowerSeries.X * (1 - PowerSeries.X) * PowerSeries.derivative (U : PowerSeries ℤ) -
            PowerSeries.C (M : ℤ) * (1 - 2 * PowerSeries.X) * (U : PowerSeries ℤ)) *
            invOneSub ^ (M + 1)
        = PowerSeries.X * PowerSeries.derivative (U : PowerSeries ℤ) *
            ((1 - PowerSeries.X) * invOneSub ^ (M + 1)) -
          PowerSeries.C (M : ℤ) * (U : PowerSeries ℤ) *
            ((1 - 2 * PowerSeries.X) * invOneSub ^ (M + 1)) := by ring
      _ = PowerSeries.X * PowerSeries.derivative (U : PowerSeries ℤ) * invOneSub ^ M -
          PowerSeries.C (M : ℤ) * (U : PowerSeries ℤ) *
            (invOneSub ^ M - PowerSeries.X * invOneSub ^ (M + 1)) := by rw [h1, h2]
      _ = PowerSeries.X *
            (PowerSeries.derivative (U : PowerSeries ℤ) * invOneSub ^ M +
              (U : PowerSeries ℤ) * (PowerSeries.C (M : ℤ) * invOneSub ^ (M + 1))) -
          PowerSeries.C (M : ℤ) * ((U : PowerSeries ℤ) * invOneSub ^ M) := by ring
  -- Extract PowerSeries.coeff M on both sides!
  have hzero := coeff_X_mul_derivative_sub_C_mul F M
  rw [← hLHS, hps, map_sum] at hzero
  rw [← hzero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, PowerSeries.coeff_C_mul]
  congr 1
  have hM_eq : M = 3 * (n + k.val) + (9 - 3 * k.val) := by
    have := k.isLt; simp only [M]; omega
  have hshift : PowerSeries.coeff M
      (PowerSeries.X ^ (9 - 3 * k.val) *
        (((Polynomial.C ((4 : ℤ) ^ (n + k.val)) * zzPuPoly ^ (n + k.val) : Polynomial ℤ) :
            PowerSeries ℤ) * invOneSub ^ (3 * (n + k.val) + 1))) =
      PowerSeries.coeff (3 * (n + k.val))
        (((Polynomial.C ((4 : ℤ) ^ (n + k.val)) * zzPuPoly ^ (n + k.val) : Polynomial ℤ) :
            PowerSeries ℤ) * invOneSub ^ (3 * (n + k.val) + 1)) := by
    rw [hM_eq, mul_comm (PowerSeries.X ^ (9 - 3 * k.val)), PowerSeries.coeff_mul_X_pow]
  rw [hshift]
  have h3n : 3 * (n + k.val) = 3 * (n + k.val) + 1 - 1 := by omega
  rw [h3n]
  exact zzPoleCoeff_eq_powerSeries_coeff (n + k.val) 1 le_rfl (by omega)

/-- **Exact 4-Term Recurrence for `zzB` (in `ℚ` and `ℝ`):** -/
theorem zzB_recurrence_rat (n : ℕ) :
    ∑ k : Fin 4, (zzRecC n k : ℚ) * zzB (n + k) = 0 := by
  have h := congrArg (fun z : ℤ => (z : ℚ) / 4) (zzFourB_recurrence n)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero, zero_div, Finset.sum_div] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold zzB
  ring

theorem zzB_recurrence (n : ℕ) :
    ∑ k : Fin 4, (zzRecC n k : ℝ) * (zzB (n + k) : ℝ) = 0 := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (zzB_recurrence_rat n)
  simpa using h

/-- **Exact 4-Term Recurrence for `zzBInt` for all `n ≥ 1`:** -/
theorem zzBInt_recurrence (n : ℕ) (hn : 1 ≤ n) :
    ∑ k : Fin 4, zzRecC n k * zzBInt (n + k) = 0 := by
  have h4 : 4 * (∑ k : Fin 4, zzRecC n k * zzBInt (n + k)) = 0 := by
    rw [Finset.mul_sum, ← zzFourB_recurrence n]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdiv := four_dvd_zzFourB (n + k) (by omega)
    have hzz : 4 * zzBInt (n + k) = zzFourB (n + k) := Int.mul_ediv_cancel' hdiv
    linear_combination zzRecC n k * hzz
  omega

/-- **Exact 4-Term Recurrence for `zzA` (Zero `Irrational π` Needed!):** -/
theorem zzA_recurrence (n : ℕ) :
    ∑ k : Fin 4, (zzRecC n k : ℝ) * (zzA (n + k) : ℝ) = 0 := by
  have hI := zzI_recurrence n
  have hB := zzB_recurrence n
  have hsplit : ∑ k : Fin 4, (zzRecC n k : ℝ) * zzI (n + k) =
      (∑ k : Fin 4, (zzRecC n k : ℝ) * (zzA (n + k) : ℝ)) +
      (∑ k : Fin 4, (zzRecC n k : ℝ) * (zzB (n + k) : ℝ)) * Real.pi := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zzI_eq]
    ring
  rw [hsplit, hB, zero_mul, add_zero] at hI
  exact hI

theorem zzA_recurrence_rat (n : ℕ) :
    ∑ k : Fin 4, (zzRecC n k : ℚ) * zzA (n + k) = 0 := by
  apply Rat.cast_injective (α := ℝ)
  simpa using zzA_recurrence n

/-! ### Exact `n = 0` Evaluation & `Irrational π`-Free Non-Vanishing (`zzI_ne_zero_frequently`) -/

theorem zzFourB_zero : zzFourB 0 = 1 := by
  unfold zzFourB
  rw [zzPoleCoeff_eq_powerSeries_coeff 0 1 le_rfl (by omega)]
  simp

theorem zzB_zero : zzB 0 = 1 / 4 := by
  unfold zzB
  rw [zzFourB_zero]
  norm_num

theorem zzA_zero : zzA 0 = 0 := by
  unfold zzA zzAQuot zzAPolar
  rw [zzQuotPoly_zero]
  simp

theorem zzI_zero : zzI 0 = Real.pi / 4 := by
  rw [zzI_eq, zzA_zero, zzB_zero]
  push_cast
  ring

theorem zzI_zero_pos : 0 < zzI 0 := by
  rw [zzI_zero]
  exact div_pos Real.pi_pos (by norm_num)

/-- **Unconditional Non-Vanishing (`Irrational Real.pi`-Free, Sign-Change-Safe!):**
Even though `zzI n` oscillates in sign (`zzI 0 > 0`, `zzI 1 < 0`, `zzI 2 > 0`, ...), backward
induction via the strictly negative trailing coefficient `zzRecC n 0 < 0` and `zzI 0 = π/4 > 0`
proves that `zzI m ≠ 0` occurs for arbitrarily large `m` (in fact in EVERY block of 3 consecutive
indices `m, m + 1, m + 2`, at least one is nonzero!). -/
theorem zzI_ne_zero_in_block (n : ℕ) :
    zzI n ≠ 0 ∨ zzI (n + 1) ≠ 0 ∨ zzI (n + 2) ≠ 0 := by
  by_contra h
  push Not at h
  have hback : ∀ k : ℕ, k ≤ n →
      zzI (n - k) = 0 ∧ zzI (n - k + 1) = 0 ∧ zzI (n - k + 2) = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using h
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      set m := n - (k + 1)
      have hm1 : m + 1 = n - k := by omega
      have hm2 : m + 2 = n - k + 1 := by omega
      have hm3 : m + 3 = n - k + 2 := by omega
      have hrec := zzI_recurrence m
      rw [Fin.sum_univ_four] at hrec
      have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3, add_zero] at hrec
      rw [hm1, hm2, hm3, hprev.1, hprev.2.1, hprev.2.2] at hrec
      simp only [mul_zero, add_zero] at hrec
      have hc0 : (zzRecC m 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (zzRecC_zero_ne_zero m)
      have hm0 : zzI m = 0 := (mul_eq_zero.mp hrec).resolve_left hc0
      refine ⟨hm0, ?_, ?_⟩
      · rw [hm1]; exact hprev.1
      · rw [hm2]; exact hprev.2.1
  have h0 := (hback n le_rfl).1
  rw [Nat.sub_self] at h0
  exact zzI_zero_pos.ne' h0

theorem zzI_ne_zero_frequently : ∀ N : ℕ, ∃ m ≥ N, zzI m ≠ 0 := by
  intro N
  rcases zzI_ne_zero_in_block N with h0 | h1 | h2
  · exact ⟨N, le_rfl, h0⟩
  · exact ⟨N + 1, by omega, h1⟩
  · exact ⟨N + 2, by omega, h2⟩

/-! ## Section 7: Exact Concrete Forms (`n = 1, 2`), O3 Hypothesis-Necessity / Sharpness Witnesses & Master Package -/

/-! ### Computable List-Polynomial Engine (Pure Kernel `decide`) -/

/-- Coefficientwise addition of list-represented polynomials. -/
def zzListPolyAdd {R : Type*} [Add R] : List R → List R → List R
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: zzListPolyAdd as bs

/-- Convolution multiplication of list-represented polynomials. -/
def zzListPolyMul {R : Type*} [CommRing R] : List R → List R → List R
  | [], _ => []
  | a :: as, bs => zzListPolyAdd (bs.map (a * ·)) (0 :: zzListPolyMul as bs)

/-- Exact power of a list-represented polynomial. -/
def zzListPolyPow {R : Type*} [CommRing R] (as : List R) : ℕ → List R
  | 0 => [1]
  | k + 1 => zzListPolyMul (zzListPolyPow as k) as

/-- Horner interpretation of a list of coefficients in `Polynomial R`. -/
noncomputable def zzEvalListPoly {R : Type*} [CommRing R] : List R → Polynomial R
  | [] => 0
  | a :: as => Polynomial.C a + Polynomial.X * zzEvalListPoly as

theorem zzEvalListPoly_add {R : Type*} [CommRing R] (as bs : List R) :
    zzEvalListPoly (zzListPolyAdd as bs) = zzEvalListPoly as + zzEvalListPoly bs := by
  induction as generalizing bs with
  | nil => simp [zzListPolyAdd, zzEvalListPoly]
  | cons a as ih =>
    cases bs with
    | nil => simp [zzListPolyAdd, zzEvalListPoly]
    | cons b bs =>
      simp only [zzListPolyAdd, zzEvalListPoly, ih bs, map_add, mul_add]
      ring

theorem zzEvalListPoly_map_mul {R : Type*} [CommRing R] (a : R) (bs : List R) :
    zzEvalListPoly (bs.map (a * ·)) = Polynomial.C a * zzEvalListPoly bs := by
  induction bs with
  | nil => simp [zzEvalListPoly]
  | cons b bs ih =>
    simp only [List.map_cons, zzEvalListPoly, ih, map_mul]
    ring

theorem zzEvalListPoly_mul {R : Type*} [CommRing R] (as bs : List R) :
    zzEvalListPoly (zzListPolyMul as bs) = zzEvalListPoly as * zzEvalListPoly bs := by
  induction as with
  | nil => simp [zzListPolyMul, zzEvalListPoly]
  | cons a as ih =>
    simp only [zzListPolyMul, zzEvalListPoly_add, zzEvalListPoly_map_mul, zzEvalListPoly, ih,
      map_zero, zero_add]
    ring

theorem zzEvalListPoly_pow {R : Type*} [CommRing R] (as : List R) (k : ℕ) :
    zzEvalListPoly (zzListPolyPow as k) = (zzEvalListPoly as) ^ k := by
  induction k with
  | zero => simp [zzListPolyPow, zzEvalListPoly]
  | succ k ih =>
    simp only [zzListPolyPow, zzEvalListPoly_mul, ih, pow_succ]

theorem coeff_zzEvalListPoly {R : Type*} [CommRing R] (as : List R) (k : ℕ) :
    (zzEvalListPoly as).coeff k = as.getD k 0 := by
  induction as generalizing k with
  | nil => simp [zzEvalListPoly]
  | cons a as ih =>
    cases k with
    | zero => simp [zzEvalListPoly]
    | succ k =>
      simp only [zzEvalListPoly, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih, List.getD_cons_succ]

theorem map_zzEvalListPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (as : List R) :
    Polynomial.map f (zzEvalListPoly as) = zzEvalListPoly (as.map f) := by
  induction as with
  | nil => simp [zzEvalListPoly]
  | cons a as ih => simp [zzEvalListPoly, ih]

/-! ### Exact Concrete Evaluations at `n = 1` and `n = 2` -/

theorem zzPsPoly_eq_evalList :
    zzPsPoly = zzEvalListPoly ([16000000, -2880000, 208000, -7536, 137, -1] : List ℤ) := by
  unfold zzPsPoly
  simp only [zzEvalListPoly, map_neg, map_one, map_ofNat]
  ring

theorem zzPwHatPoly_eq_evalList :
    zzPwHatPoly = zzEvalListPoly ([16, -288, 2080, -7536, 13700, -10000] : List ℤ) := by
  rw [zzPwHatPoly_expanded]
  simp only [zzEvalListPoly, map_neg, map_ofNat]
  ring

theorem zzQuotPoly_one :
    zzQuotPoly 1 = 5 * Polynomial.X ^ 2 + 560 := by
  unfold zzQuotPoly
  simp only [Nat.mul_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one,
    zzPsPoly_eq_evalList, coeff_zzEvalListPoly]
  norm_num [List.getD]
  ring

theorem zzPoleCoeff_one :
    zzPoleCoeff 1 1 = -4784 ∧ zzPoleCoeff 1 2 = 1376 ∧
      zzPoleCoeff 1 3 = -224 ∧ zzPoleCoeff 1 4 = 16 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · unfold zzPoleCoeff
    simp only [Nat.mul_one, pow_one, zzPwHatPoly_eq_evalList, coeff_zzEvalListPoly]
    decide

theorem zzFourB_one : zzFourB 1 = -4784 := zzPoleCoeff_one.1

theorem zzB_one : zzB 1 = -1196 := by
  unfold zzB
  rw [zzFourB_one]
  norm_num

theorem zzBInt_one : zzBInt 1 = -1196 := by
  unfold zzBInt
  rw [zzFourB_one]
  decide

theorem zzA_one : zzA 1 = 11272 / 3 := by
  unfold zzA zzAQuot zzAPolar
  rw [zzQuotPoly_one]
  have hq : (∑ r ∈ Finset.range (4 * 1),
      ((5 * Polynomial.X ^ 2 + 560 : Polynomial ℤ).coeff r : ℚ) / ((r + 1 : ℕ) : ℚ) *
        (2 * ((giPow (-1) 2 (r + 1)).2 : ℚ))) = 6700 / 3 := by
    have hcoeff : ∀ r : ℕ, (5 * Polynomial.X ^ 2 + 560 : Polynomial ℤ).coeff r =
        ([560, 0, 5] : List ℤ).getD r 0 := fun r => by
      rw [← coeff_zzEvalListPoly]
      have hpoly : (5 * Polynomial.X ^ 2 + 560 : Polynomial ℤ) =
          zzEvalListPoly ([560, 0, 5] : List ℤ) := by
        simp only [zzEvalListPoly, map_zero, map_ofNat]
        ring
      rw [hpoly]
    simp only [hcoeff]
    norm_num [Finset.sum_range_succ, giPow, giMul, List.getD]
  have hp : (∑ j ∈ Finset.Icc 1 (3 * 1),
      (zzPoleCoeff 1 (j + 1) : ℚ) / (j : ℚ) *
        (-((giPow 2 (-1) j).2 : ℚ) + ((giPow 3 1 j).2 : ℚ) / (2 : ℚ) ^ j)) = 1524 := by
    have hIcc : Finset.Icc 1 (3 * 1) = ({1, 2, 3} : Finset ℕ) := by decide
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, zzPoleCoeff_one.2.1,
      zzPoleCoeff_one.2.2.1, zzPoleCoeff_one.2.2.2]
    norm_num [giPow, giMul]
  rw [hq, hp]
  norm_num

theorem zzQuotPoly_two :
    zzQuotPoly 2 =
      -5 * Polynomial.X ^ 6 - 995 * Polynomial.X ^ 4 - 110080 * Polynomial.X ^ 2 - 8952320 := by
  unfold zzQuotPoly
  have hps2 : zzPsPoly ^ 2 =
      zzEvalListPoly (zzListPolyPow ([16000000, -2880000, 208000, -7536, 137, -1] : List ℤ) 2) := by
    rw [zzEvalListPoly_pow, zzPsPoly_eq_evalList]
  rw [hps2]
  simp only [coeff_zzEvalListPoly, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hc0 : (zzListPolyPow ([16000000, -2880000, 208000, -7536, 137, -1] : List ℤ) 2).getD 7 0 =
      -2480864 := by decide
  have hc1 : (zzListPolyPow ([16000000, -2880000, 208000, -7536, 137, -1] : List ℤ) 2).getD 8 0 =
      33841 := by decide
  have hc2 : (zzListPolyPow ([16000000, -2880000, 208000, -7536, 137, -1] : List ℤ) 2).getD 9 0 =
      -274 := by decide
  have hc3 : (zzListPolyPow ([16000000, -2880000, 208000, -7536, 137, -1] : List ℤ) 2).getD 10 0 =
      1 := by decide
  simp only [hc0, hc1, hc2, hc3, map_neg, map_mul, map_one, map_ofNat]
  ring

theorem zzPoleCoeff_two :
    zzPoleCoeff 2 1 = 74649344 ∧ zzPoleCoeff 2 2 = -22446976 ∧
      zzPoleCoeff 2 3 = 5128832 ∧ zzPoleCoeff 2 4 = -863744 ∧
      zzPoleCoeff 2 5 = 101376 ∧ zzPoleCoeff 2 6 = -7424 ∧
      zzPoleCoeff 2 7 = 256 := by
  have hpw2 : zzPwHatPoly ^ 2 =
      zzEvalListPoly (zzListPolyPow ([16, -288, 2080, -7536, 13700, -10000] : List ℤ) 2) := by
    rw [zzEvalListPoly_pow, zzPwHatPoly_eq_evalList]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · unfold zzPoleCoeff
    rw [hpw2]
    simp only [coeff_zzEvalListPoly]
    decide

theorem zzFourB_two : zzFourB 2 = 74649344 := zzPoleCoeff_two.1

theorem zzB_two : zzB 2 = 18662336 := by
  unfold zzB
  rw [zzFourB_two]
  norm_num

theorem zzBInt_two : zzBInt 2 = 18662336 := by
  unfold zzBInt
  rw [zzFourB_two]
  decide

theorem zzA_two : zzA 2 = -6156093056 / 105 := by
  unfold zzA zzAQuot zzAPolar
  rw [zzQuotPoly_two]
  have hq : (∑ r ∈ Finset.range (4 * 2),
      ((-5 * Polynomial.X ^ 6 - 995 * Polynomial.X ^ 4 - 110080 * Polynomial.X ^ 2 -
          8952320 : Polynomial ℤ).coeff r : ℚ) / ((r + 1 : ℕ) : ℚ) *
        (2 * ((giPow (-1) 2 (r + 1)).2 : ℚ))) = -748603376 / 21 := by
    have hcoeff : ∀ r : ℕ,
        (-5 * Polynomial.X ^ 6 - 995 * Polynomial.X ^ 4 - 110080 * Polynomial.X ^ 2 -
          8952320 : Polynomial ℤ).coeff r =
        ([-8952320, 0, -110080, 0, -995, 0, -5] : List ℤ).getD r 0 := fun r => by
      rw [← coeff_zzEvalListPoly]
      have hpoly : (-5 * Polynomial.X ^ 6 - 995 * Polynomial.X ^ 4 - 110080 * Polynomial.X ^ 2 -
          8952320 : Polynomial ℤ) =
          zzEvalListPoly ([-8952320, 0, -110080, 0, -995, 0, -5] : List ℤ) := by
        simp only [zzEvalListPoly, map_zero, map_neg, map_ofNat]
        ring
      rw [hpoly]
    simp only [hcoeff]
    norm_num [Finset.sum_range_succ, giPow, giMul, List.getD]
  have hp : (∑ j ∈ Finset.Icc 1 (3 * 2),
      (zzPoleCoeff 2 (j + 1) : ℚ) / (j : ℚ) *
        (-((giPow 2 (-1) j).2 : ℚ) + ((giPow 3 1 j).2 : ℚ) / (2 : ℚ) ^ j)) = -344725168 / 15 := by
    have hIcc : Finset.Icc 1 (3 * 2) = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, zzPoleCoeff_two.2.1,
      zzPoleCoeff_two.2.2.1, zzPoleCoeff_two.2.2.2.1, zzPoleCoeff_two.2.2.2.2.1,
      zzPoleCoeff_two.2.2.2.2.2.1, zzPoleCoeff_two.2.2.2.2.2.2]
    norm_num [giPow, giMul]
  rw [hq, hp]
  norm_num

theorem zzA_two_den : (zzA 2).den = 105 := by
  rw [zzA_two]
  have h : (-6156093056 / 105 : ℚ) = Rat.divInt (-6156093056) 105 := by
    rw [Rat.divInt_eq_div]
    norm_num
  rw [h]
  decide

/-! ### O3 Hypothesis-Necessity & Sharpness Witnesses -/

/-- **O3 Witness 1 (Prime `p = 5` Occurs in `(zzA 2).den`):**
`(zzA 2).den = 105 = 3 · 5 · 7`, so `5 ∣ (zzA 2).den`. -/
theorem o3_zz_p5_divides_den_n2 :
    (zzA 2).den = 105 ∧ 5 ∣ (zzA 2).den := by
  rw [zzA_two_den]
  exact ⟨rfl, by decide⟩

/-- **O3 Witness 2 (Exact `2`-Adic Valuation Witnesses at `n = 1, 2`):**
`zzBInt 1 = -1196` has exact `2`-adic valuation `v₂ = 2` (`2² ∣ -1196 ∧ 2³ ∤ -1196`), and
`zzBInt 2 = 18662336` has exact `2`-adic valuation `v₂ = 6` (`2⁶ ∣ 18662336 ∧ 2⁷ ∤ 18662336`). -/
theorem o3_zz_two_adic_sharp_n1_n2 :
    (zzBInt 1 = -1196 ∧ (2 : ℤ) ^ 2 ∣ zzBInt 1 ∧ ¬ ((2 : ℤ) ^ 3 ∣ zzBInt 1)) ∧
    (zzBInt 2 = 18662336 ∧ (2 : ℤ) ^ 6 ∣ zzBInt 2 ∧ ¬ ((2 : ℤ) ^ 7 ∣ zzBInt 2)) := by
  rw [zzBInt_one, zzBInt_two]
  decide

/-- **O3 Witness 3 (Sign Oscillation — Positivity Fails, Creative-Telescoping Non-Vanishing Is Necessary):**
`zzI 0 > 0`, `zzI 1 < 0`, and `zzI 2 > 0`, proving the integral changes sign and cannot be proved
nonzero by positivity of the integrand! -/
theorem o3_zz_sign_change :
    0 < zzI 0 ∧ zzI 1 < 0 ∧ 0 < zzI 2 := by
  refine ⟨zzI_zero_pos, ?_, ?_⟩
  · rw [zzI_eq, zzA_one, zzB_one]
    have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
    push_cast
    linarith
  · rw [zzI_eq, zzA_two, zzB_two]
    have hpi : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
    push_cast
    linarith

theorem padicInt_intCast {p : ℕ} (hp : p.Prime) (z : ℤ) : PadicInt p (z : ℚ) := by
  unfold PadicInt
  simp [hp.not_dvd_one]

theorem padicInt_natCast {p : ℕ} (hp : p.Prime) (n : ℕ) : PadicInt p (n : ℚ) := by
  unfold PadicInt
  simp [hp.not_dvd_one]

theorem padicInt_neg {p : ℕ} {x : ℚ} (hx : PadicInt p x) : PadicInt p (-x) := by
  simpa [PadicInt] using hx

theorem padicInt_mul {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : PadicInt p x) (hy : PadicInt p y) : PadicInt p (x * y) := by
  unfold PadicInt at hx hy ⊢
  intro hpd
  have hdvd : (x * y).den ∣ x.den * y.den := by
    refine rat_den_dvd_of_exists_int_mul ⟨x.num * y.num, ?_⟩
    push_cast
    symm
    calc (x.den : ℚ) * (y.den : ℚ) * (x * y)
        = (x * (x.den : ℚ)) * (y * (y.den : ℚ)) := by ring
      _ = (x.num : ℚ) * (y.num : ℚ) := by rw [Rat.mul_den_eq_num, Rat.mul_den_eq_num]
  rcases hp.dvd_mul.mp (dvd_trans hpd hdvd) with h | h
  · exact hx h
  · exact hy h

theorem padicInt_div_nat {p : ℕ} (hp : p.Prime) {x : ℚ} {b : ℕ}
    (hx : PadicInt p x) (hpb : ¬ (p ∣ b)) : PadicInt p (x / (b : ℚ)) := by
  have hb0 : b ≠ 0 := fun h0 => hpb (h0 ▸ dvd_zero p)
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  unfold PadicInt at hx ⊢
  intro hpd
  have hdvd : (x / (b : ℚ)).den ∣ x.den * b := by
    refine rat_den_dvd_of_exists_int_mul ⟨x.num, ?_⟩
    push_cast
    symm
    calc (x.den : ℚ) * (b : ℚ) * (x / (b : ℚ))
        = x * (x.den : ℚ) * ((b : ℚ) / (b : ℚ)) := by ring
      _ = (x.num : ℚ) * 1 := by rw [Rat.mul_den_eq_num, div_self hbQ]
      _ = (x.num : ℚ) := mul_one _
  rcases hp.dvd_mul.mp (dvd_trans hpd hdvd) with h | h
  · exact hx h
  · exact hpb h

/-- Helper: if `PadicInt p ((N : ℚ) / p)` for prime `p`, then `(p : ℤ) ∣ N`. -/
theorem prime_dvd_of_padicInt_div_prime {p : ℕ} (hp : p.Prime) (N : ℤ)
    (h : PadicInt p ((N : ℚ) / (p : ℚ))) : (p : ℤ) ∣ N := by
  set q : ℚ := (N : ℚ) / (p : ℚ)
  have hmul : (q.num : ℚ) = q * (q.den : ℚ) := (Rat.mul_den_eq_num q).symm
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hclear : (p : ℚ) * (q.num : ℚ) = (N : ℚ) * (q.den : ℚ) := by
    rw [hmul]
    simp only [q]
    field_simp [hp0]
  have hZ : (p : ℤ) * q.num = N * (q.den : ℤ) := by exact_mod_cast hclear
  have hdvd : (p : ℤ) ∣ N * (q.den : ℤ) := ⟨q.num, hZ.symm⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpZ.dvd_or_dvd hdvd with hN | hden
  · exact hN
  · exfalso
    exact h (Int.ofNat_dvd.mp hden)

/-- Exact mod-23 computation of `((zzQuotPoly 11).coeff 22 : ZMod 23) = 8` via the pure-kernel
list-polynomial engine. -/
theorem zzQuotPoly_11_coeff_22_mod23 :
    ((zzQuotPoly 11).coeff 22 : ZMod 23) = 8 := by
  let ps1 : List (ZMod 23) := [4, 14, 11, 8, 22, 22]
  let ps2 := zzListPolyMul ps1 ps1
  let ps4 := zzListPolyMul ps2 ps2
  let ps8 := zzListPolyMul ps4 ps4
  let ps10 := zzListPolyMul ps8 ps2
  let ps11 := zzListPolyMul ps10 ps1
  have hps1 : Polynomial.map (Int.castRingHom (ZMod 23)) zzPsPoly = zzEvalListPoly ps1 := by
    rw [zzPsPoly_eq_evalList, map_zzEvalListPoly]
    rfl
  have hps11 : Polynomial.map (Int.castRingHom (ZMod 23)) (zzPsPoly ^ 11) = zzEvalListPoly ps11 := by
    simp only [ps11, ps10, ps8, ps4, ps2, zzEvalListPoly_mul, ← hps1, Polynomial.map_pow]
    ring
  have hps11_val : ps11 =
      ([1, 4, 14, 16, 15, 20, 4, 6, 7, 11, 6, 3, 9, 1, 9, 19, 19, 21, 17, 7, 17, 18, 18, 11,
        12, 8, 13, 18, 5, 2, 17, 12, 4, 20, 14, 22, 14, 4, 4, 2, 6, 16, 6, 5, 5, 14, 5, 10,
        7, 18, 9, 2, 8, 10, 12, 22] : List (ZMod 23)) := by
    decide
  have h25_coeff : ∀ j : ℕ,
      (Polynomial.map (Int.castRingHom (ZMod 23))
          ((Polynomial.C 25 - Polynomial.X ^ 2 : Polynomial ℤ) ^ j)).coeff 22 =
        if 11 ≤ j then (-1 : ZMod 23) * (2 : ZMod 23) ^ (j - 11) *
          ((j.descFactorial (j - 11) / (j - 11).factorial : ℕ) : ZMod 23) else 0 := fun j => by
    have hmap : Polynomial.map (Int.castRingHom (ZMod 23))
        ((Polynomial.C 25 - Polynomial.X ^ 2 : Polynomial ℤ) ^ j) =
        ((-Polynomial.X ^ 2 + Polynomial.C (2 : ZMod 23)) : Polynomial (ZMod 23)) ^ j := by
      rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X]
      congr 1
      have h25 : ((Int.castRingHom (ZMod 23)) 25) = (2 : ZMod 23) := by decide
      rw [h25]
      ring
    rw [hmap, add_pow]
    change (Polynomial.lcoeff (ZMod 23) 22) (∑ i ∈ Finset.range (j + 1), _) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply]
    have hterm : ∀ i ∈ Finset.range (j + 1),
        ((-Polynomial.X ^ 2 : Polynomial (ZMod 23)) ^ i * Polynomial.C (2 : ZMod 23) ^ (j - i) *
            (Nat.choose j i : Polynomial (ZMod 23))).coeff 22 =
        if i = 11 then (-1 : ZMod 23) * (2 : ZMod 23) ^ (j - 11) *
          ((Nat.choose j 11 : ℕ) : ZMod 23) else 0 := by
      intro i _
      have hrew : (-Polynomial.X ^ 2 : Polynomial (ZMod 23)) ^ i * Polynomial.C (2 : ZMod 23) ^ (j - i) *
            (Nat.choose j i : Polynomial (ZMod 23)) =
          Polynomial.C ((-1 : ZMod 23) ^ i * (2 : ZMod 23) ^ (j - i) * (Nat.choose j i : ZMod 23)) *
            Polynomial.X ^ (2 * i) := by
        rw [neg_pow, ← pow_mul, map_mul, map_mul, map_pow, map_pow, map_neg, map_one,
          Polynomial.C_eq_natCast]
        ring
      rw [hrew, Polynomial.coeff_C_mul_X_pow]
      by_cases hi : i = 11
      · subst hi
        simp only [↓reduceIte, show (-1 : ZMod 23) ^ 11 = -1 by decide]
      · have hne : (22 : ℕ) ≠ 2 * i := by omega
        simp only [hi, hne, ↓reduceIte]
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h1 h2 h2
    · rw [← Nat.choose_symm h2, Nat.choose_eq_descFactorial_div_factorial]
    · omega
    · omega
    · rfl
  have hq : ((zzQuotPoly 11).coeff 22 : ZMod 23) =
      ∑ j ∈ Finset.range 22,
        (5 : ZMod 23) * ps11.getD (34 + j) 0 *
          (if 11 ≤ j then (-1 : ZMod 23) * (2 : ZMod 23) ^ (j - 11) *
            ((j.descFactorial (j - 11) / (j - 11).factorial : ℕ) : ZMod 23) else 0) := by
    have hmap : (Polynomial.map (Int.castRingHom (ZMod 23)) (zzQuotPoly 11)).coeff 22 =
        ((zzQuotPoly 11).coeff 22 : ZMod 23) := by
      rw [Polynomial.coeff_map]; rfl
    rw [← hmap]
    unfold zzQuotPoly
    rw [Polynomial.map_sum, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.coeff_C_mul, h25_coeff j]
    have hps_c : ((zzPsPoly ^ 11).coeff (34 + j) : ZMod 23) = ps11.getD (34 + j) 0 := by
      have h := congrArg (fun P : Polynomial (ZMod 23) => P.coeff (34 + j)) hps11
      rw [Polynomial.coeff_map, coeff_zzEvalListPoly] at h
      exact h
    simp only [eq_intCast, Int.cast_mul, Int.cast_ofNat]
    rw [show 3 * 11 + 1 + j = 34 + j by omega, hps_c, mul_assoc]
  rw [hq, hps11_val]
  decide

/-- Exact mod-23 computation of `(zzPoleCoeff 11 24 : ZMod 23) = 6` via the pure-kernel
list-polynomial engine. -/
theorem zzPoleCoeff_11_24_mod23 :
    (zzPoleCoeff 11 24 : ZMod 23) = 6 := by
  let pw1 : List (ZMod 23) := [16, 11, 10, 8, 15, 5]
  let pw2 := zzListPolyMul pw1 pw1
  let pw4 := zzListPolyMul pw2 pw2
  let pw8 := zzListPolyMul pw4 pw4
  let pw10 := zzListPolyMul pw8 pw2
  let pw11 := zzListPolyMul pw10 pw1
  have hpw1 : Polynomial.map (Int.castRingHom (ZMod 23)) zzPwHatPoly = zzEvalListPoly pw1 := by
    rw [zzPwHatPoly_eq_evalList, map_zzEvalListPoly]
    rfl
  have hpw11 : Polynomial.map (Int.castRingHom (ZMod 23)) (zzPwHatPoly ^ 11) =
      zzEvalListPoly pw11 := by
    simp only [pw11, pw10, pw8, pw4, pw2, zzEvalListPoly_mul, ← hpw1, Polynomial.map_pow]
    ring
  have hp : (zzPoleCoeff 11 24 : ZMod 23) =
      ∑ m ∈ Finset.range 11,
        pw11.getD m 0 *
          (((43 - 2 * m).descFactorial (10 - m) / (10 - m).factorial : ℕ) : ZMod 23) := by
    unfold zzPoleCoeff
    rw [show 3 * 11 + 2 - 24 = 11 by omega, Int.cast_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [Int.cast_mul, Int.cast_natCast]
    have hpw_c : ((zzPwHatPoly ^ 11).coeff m : ZMod 23) = pw11.getD m 0 := by
      have h := congrArg (fun P : Polynomial (ZMod 23) => P.coeff m) hpw11
      rw [Polynomial.coeff_map, coeff_zzEvalListPoly] at h
      exact h
    have hch : Nat.choose (6 * 11 + 1 - 2 * m - 24) (3 * 11 - m) =
        (43 - 2 * m).descFactorial (10 - m) / (10 - m).factorial := by
      rw [show 6 * 11 + 1 - 2 * m - 24 = 43 - 2 * m by omega,
        show 3 * 11 - m = 33 - m by omega,
        ← Nat.choose_symm (by omega : 33 - m ≤ 43 - 2 * m),
        show 43 - 2 * m - (33 - m) = 10 - m by omega,
        Nat.choose_eq_descFactorial_div_factorial]
    rw [hpw_c, hch]
  rw [hp]
  decide

/-- **O3 Witness 4 (Sharpness of Prime-Window Upper Endpoint `2n / (2k + 1)` at `n = 11`):**
At `n = 11`, `k = 0`, the window is `(33/2, 22] = (16.5, 22]`:
1. `p = 19 ∈ (16.5, 22]` IS excluded: `¬ (19 ∣ (zzA 11).den)`.
2. The VERY NEXT prime `p = 23 > 22` is NOT excluded: `23 ∣ (zzA 11).den` (proved via exact
   mod-23 two-term residue `14 + 14 ≡ 5 ≢ 0 (mod 23)`!). -/
theorem o3_zz_n11_window_vs_outside :
    ¬ (19 ∣ (zzA 11).den) ∧ 23 ∣ (zzA 11).den := by
  constructor
  · exact zz_prime_window_not_dvd_den 11 0 19 (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · -- Prove `23 ∣ (zzA 11).den` by contradiction via exact mod-23 residue
    by_contra hnot
    have hp23 : Nat.Prime 23 := by decide
    have hpadicA : PadicInt 23 (zzA 11) := hnot
    -- Split the unique `r = 22` term out of `zzAQuot 11`
    set fQ : ℕ → ℚ := fun r =>
      ((zzQuotPoly 11).coeff r : ℚ) / ((r + 1 : ℕ) : ℚ) * (2 * ((giPow (-1) 2 (r + 1)).2 : ℚ))
    have hQ_split : zzAQuot 11 =
        fQ 22 + ∑ r ∈ (Finset.range 44).erase 22, fQ r := by
      unfold zzAQuot
      exact (Finset.add_sum_erase (Finset.range 44) fQ (by decide)).symm
    have hQ_rest : PadicInt 23 (∑ r ∈ (Finset.range 44).erase 22, fQ r) := by
      refine padicInt_sum hp23 _ _ fun r hr => ?_
      rw [Finset.mem_erase, Finset.mem_range] at hr
      have hndvd : ¬ (23 ∣ r + 1) := by omega
      have h1 : PadicInt 23 (((zzQuotPoly 11).coeff r : ℚ) / ((r + 1 : ℕ) : ℚ)) :=
        padicInt_div_nat hp23 (padicInt_intCast hp23 _) hndvd
      have h2 : PadicInt 23 (2 * ((giPow (-1) 2 (r + 1)).2 : ℚ)) :=
        padicInt_mul hp23 (padicInt_natCast hp23 2) (padicInt_intCast hp23 _)
      exact padicInt_mul hp23 h1 h2
    -- Split the unique `j = 23` term out of `zzAPolar 11`
    set fP : ℕ → ℚ := fun j =>
      (zzPoleCoeff 11 (j + 1) : ℚ) / (j : ℚ) *
        (-((giPow 2 (-1) j).2 : ℚ) + ((giPow 3 1 j).2 : ℚ) / (2 : ℚ) ^ j)
    have hP_split : zzAPolar 11 =
        fP 23 + ∑ j ∈ (Finset.Icc 1 33).erase 23, fP j := by
      unfold zzAPolar
      exact (Finset.add_sum_erase (Finset.Icc 1 33) fP (by decide)).symm
    have hP_rest : PadicInt 23 (∑ j ∈ (Finset.Icc 1 33).erase 23, fP j) := by
      refine padicInt_sum hp23 _ _ fun j hj => ?_
      rw [Finset.mem_erase, Finset.mem_Icc] at hj
      have hndvd : ¬ (23 ∣ j) := by omega
      have h1 : PadicInt 23 ((zzPoleCoeff 11 (j + 1) : ℚ) / (j : ℚ)) :=
        padicInt_div_nat hp23 (padicInt_intCast hp23 _) hndvd
      have h2j : ¬ (23 ∣ 2 ^ j) := fun hd => by
        have h2 : 23 ∣ 2 := hp23.dvd_of_dvd_pow hd
        have := Nat.le_of_dvd (by norm_num) h2; omega
      have h2 : PadicInt 23 (-((giPow 2 (-1) j).2 : ℚ) + ((giPow 3 1 j).2 : ℚ) / (2 : ℚ) ^ j) := by
        refine padicInt_add hp23 (padicInt_neg (padicInt_intCast hp23 _)) ?_
        have hpow_cast : (2 : ℚ) ^ j = ((2 ^ j : ℕ) : ℚ) := by push_cast; rfl
        rw [hpow_cast]
        exact padicInt_div_nat hp23 (padicInt_intCast hp23 _) h2j
      exact padicInt_mul hp23 h1 h2
    -- Subtract the 23-integral remainder from `zzA 11`
    have hpair : PadicInt 23 (fQ 22 + fP 23) := by
      have heq : fQ 22 + fP 23 =
          zzA 11 + -((∑ r ∈ (Finset.range 44).erase 22, fQ r) +
            (∑ j ∈ (Finset.Icc 1 33).erase 23, fP j)) := by
        unfold zzA
        rw [hQ_split, hP_split]
        ring
      rw [heq]
      exact padicInt_add hp23 hpadicA (padicInt_neg (padicInt_add hp23 hQ_rest hP_rest))
    -- Multiply by `2^23` to obtain `(N : ℚ) / 23`
    set N : ℤ :=
      (zzQuotPoly 11).coeff 22 * (2 * (giPow (-1) 2 23).2) * (2 : ℤ) ^ 23 +
        zzPoleCoeff 11 24 * (-(giPow 2 (-1) 23).2 * (2 : ℤ) ^ 23 + (giPow 3 1 23).2)
    have hN_eq : (2 : ℚ) ^ 23 * (fQ 22 + fP 23) = (N : ℚ) / (23 : ℚ) := by
      simp only [N, fQ, fP]
      push_cast
      ring
    have hN_padic : PadicInt 23 ((N : ℚ) / (23 : ℚ)) := by
      rw [← hN_eq]
      have h2pow : PadicInt 23 ((2 : ℚ) ^ 23) := by
        have : (2 : ℚ) ^ 23 = ((2 ^ 23 : ℕ) : ℚ) := by push_cast; rfl
        rw [this]
        exact padicInt_natCast hp23 _
      exact padicInt_mul hp23 h2pow hpair
    have hdvdN : (23 : ℤ) ∣ N := prime_dvd_of_padicInt_div_prime hp23 N hN_padic
    have hN0 : (N : ZMod 23) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd N 23).mpr hdvdN
    have hN10 : (N : ZMod 23) = 10 := by
      simp only [N, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_ofNat]
      rw [zzQuotPoly_11_coeff_22_mod23, zzPoleCoeff_11_24_mod23]
      decide
    rw [hN10] at hN0
    exact absurd hN0 (by decide)

/-! ### Master Stage-1 Package Theorem -/

/-- **MASTER STAGE-1 PACKAGE THEOREM (`PiTower.ZudilinZzTwoTwoThreeIntegrality`):**
Bundles all Stage-1 theorems for Zeilberger–Zudilin's `ZZ(2, 2, 3)` linear forms (100% PNT-free,
`C1`+`C2`+`C3`-clean — zero `Real.irrational_pi`, zero `hasSum_zeta_two`, zero `WeakPNT`):
1. Exact linear form `zzI n = zzA n + zzB n * Real.pi` via 1D `Complex.slitPlane` FTC.
2. Exact `2`-adic cancellation `2^{5n/2 - 2} ∣ zzBInt n` (`(zzB n).den = 1`),
   `¬ (2 ∣ (zzA n / 2^{5n/2 - 2}).den)`, and `(zzA n / 2^{5n/2 - 2}).den ∣ lcmUpto (4n)` for all `n ≥ 1`.
3. Uniform `∀ k : ℕ` prime-window exclusion: for every `n ≥ 1`, `k : ℕ`, prime `p > 5` with
   `4n < p²`, `(2k + 1) p ≤ 2n`, and `3n < (3k + 2) p`, `¬ (p ∣ (zzA n).den)`,
   `¬ (p ∣ (zzA n / 2^{5n/2 - 2}).den)`, and `(p : ℤ) ∣ zzBInt n`.
4. Stage-2 `WeakPNT`-ready multi-window integer clearing for EVERY `K : ℕ` above the explicit
   quadratic threshold `4(3K + 2)² ≤ 9n ∧ 5(3K + 2) ≤ 3n`.
5. Exact 4-term creative-telescoping recurrences for `zzI`, `zzFourB`, `zzB`, `zzA`, and
   `Irrational Real.pi`-free non-vanishing `∀ N, ∃ m ≥ N, zzI m ≠ 0`.
6. O3 hypothesis-necessity & sharpness witnesses (`5 ∣ (zzA 2).den = 105`, exact `2`-adic
   valuations at `n = 1, 2`, sign oscillation `zzI 0 > 0, zzI 1 < 0, zzI 2 > 0`, and the sharp
   `n = 11` window boundary `19 ∤ (zzA 11).den ∧ 23 ∣ (zzA 11).den`). -/
theorem zudilin_zz_two_two_three_stage1_master_package :
    (∀ n : ℕ, zzI n = (zzA n : ℝ) + (zzB n : ℝ) * Real.pi) ∧
    (∀ n : ℕ, 1 ≤ n →
      (zzB n).den = 1 ∧
      (2 : ℤ) ^ (5 * n / 2 - 2) ∣ zzBInt n ∧
      ¬ (2 ∣ (zzA n / (2 : ℚ) ^ (5 * n / 2 - 2)).den) ∧
      (zzA n / (2 : ℚ) ^ (5 * n / 2 - 2)).den ∣ lcmUpto (4 * n)) ∧
    (∀ n k p : ℕ, 1 ≤ n → p.Prime → 5 < p → 4 * n < p ^ 2 →
      (2 * k + 1) * p ≤ 2 * n → 3 * n < (3 * k + 2) * p →
      ¬ (p ∣ (zzA n).den) ∧ ¬ (p ∣ (zzA n / (2 : ℚ) ^ (5 * n / 2 - 2)).den) ∧
        (p : ℤ) ∣ zzBInt n) ∧
    (∀ K n : ℕ, 1 ≤ n → 4 * (3 * K + 2) ^ 2 ≤ 9 * n → 5 * (3 * K + 2) ≤ 3 * n →
      let L : ℕ := lcmUpto (4 * n) / (∏ k ∈ Finset.range K, zzWindowProd k n)
      ∃ P Q : ℤ,
        (P : ℚ) = -((L : ℚ) * (zzA n / (2 : ℚ) ^ (5 * n / 2 - 2))) ∧
        (Q : ℚ) = (L : ℚ) * (zzB n / (2 : ℚ) ^ (5 * n / 2 - 2)) ∧
        (Q : ℝ) * Real.pi - (P : ℝ) = ((L : ℝ) / (2 : ℝ) ^ (5 * n / 2 - 2)) * zzI n) ∧
    (∀ n : ℕ,
      (∑ k : Fin 4, (zzRecC n k : ℝ) * zzI (n + k) = 0) ∧
      (∑ k : Fin 4, zzRecC n k * zzFourB (n + k) = 0) ∧
      (∑ k : Fin 4, (zzRecC n k : ℚ) * zzA (n + k) = 0)) ∧
    (∀ N : ℕ, ∃ m ≥ N, zzI m ≠ 0) ∧
    ((zzA 2).den = 105 ∧ 5 ∣ (zzA 2).den) ∧
    (0 < zzI 0 ∧ zzI 1 < 0 ∧ 0 < zzI 2) ∧
    (¬ (19 ∣ (zzA 11).den) ∧ 23 ∣ (zzA 11).den) :=
  ⟨zzI_eq,
   fun n hn => ⟨zzB_den_eq_one n hn, two_pow_dvd_zzBInt n hn,
     zzA_div_two_pow_den_odd n hn, zzA_div_two_pow_den_dvd_lcmUpto n hn⟩,
   fun n k p hn hp hp5 hsq hlo hhi =>
     ⟨zz_prime_window_not_dvd_den n k p hn hp hp5 hsq hlo hhi,
      zz_prime_window_not_dvd_den_div_two_pow n k p hn hp hp5 hsq hlo hhi,
      prime_dvd_zzBInt_of_window p n k hp hp5 hlo hhi⟩,
   fun K n hn h1 h2 => exists_zz_cleared_form_multiWindow K n hn h1 h2,
   fun n => ⟨zzI_recurrence n, zzFourB_recurrence n, zzA_recurrence_rat n⟩,
   zzI_ne_zero_frequently,
   o3_zz_p5_divides_den_n2,
   o3_zz_sign_change,
   o3_zz_n11_window_vs_outside⟩

end PiTower.ZudilinZzTwoTwoThreeIntegrality
