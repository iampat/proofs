import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.ObstructionTheory
import PiTower.Verified.SixExponentials

/-!
# Round 8 Wave 2 (`w2_b2_twosqrt2_sixexp`): Unconditional Six Exponentials & Four Exponentials Package for the Conjugate Pair `(2^{2^{√2}}, 2^{2^{-√2}})`

Track B (`two_pow_two_sqrt2_irrational`), Niche `N6_recombination` (recombining `w1_b3` + `w1_b6`
with `PiTower.Verified.SixExponentials` and `PiTower.Verified.GelfondSchneider`).

## Summary of Main Results

1. **Conjugate-Pair Identities & Unconditional Hyperbolic Transcendence:**
   - Defines `yPlus := 2 ^ (2 ^ √2)`, `yMinus := 2 ^ (2 ^ (-√2))`,
     `yDouble := 2 ^ (4 ^ √2)`, and `yMinusDouble := 2 ^ (4 ^ (-√2))`.
   - Proves `log_yPlus_mul_log_yMinus`: `log y_+ * log y_- = (log 2)^2`.
   - Proves `yPlus_rpow_two_neg_sqrt2` (`y_+ ^ (2 ^ (-√2)) = 2`),
     `yMinus_rpow_two_sqrt2` (`y_- ^ (2 ^ √2) = 2`), and the exact cross-power law
     `yPlus_eq_yMinus_rpow_four_sqrt2` (`y_+ = y_- ^ (4 ^ √2)`).
   - Proves `yPlus_mul_yMinus_eq` (`y_+ * y_- = 2 ^ (2 * cosh(√2 * log 2))`) and
     `yPlus_div_yMinus_eq` (`y_+ / y_- = 2 ^ (2 * sinh(√2 * log 2))`).
   - Proves `transcendental_cosh_sqrt2_log2` and `transcendental_sinh_sqrt2_log2` unconditionally
     over `ℚ` from `PiTower.transcendental_two_rpow_sqrt_two` by completing the quadratic square.

2. **Unconditional Six Exponentials Triple Theorem (`exists_transcendental_yMinus_yPlus_yDouble`):**
   - Evaluates the kernel-checked `PiTower.SixExponentials.t1_4a` on the `2 × 3` grid
     `![log 2, 2^{-√2} * log 2] × ![1, 2^{√2}, 4^{√2}]`, whose six exponentials collapse to
     `{2, y_-, y_+, 2, yDouble, y_+}` because TWO diagonal/subdiagonal entries equal `2 ∈ ℚ`
     and TWO entries equal `y_+`.
   - Deduces unconditionally (zero extra hypotheses) that at least one of
     `{2^{2^{-√2}}, 2^{2^{√2}}, 2^{4^{√2}}}` is transcendental over `ℚ` (hence irrational),
     together with the conjugate twin `{y_+, y_-, 2^{4^{-√2}}}`.

3. **Four Exponentials Conjugate-Pair Reduction (`fourExp_implies_not_both_alg_yPlus_yMinus`):**
   - Unlike the naive `2 × 2` grids `(1, √2) × (log 2, √2 log 2)` and `(1, 2^{√2}) × (log 2, √2 log 2)`
     (shown unconditionally vacuous in `MoonshotFourExpAndTowerReductions`), the reciprocal grid
     `x = ![1, 2^{√2}]`, `y = ![log 2, 2^{-√2} * log 2]` has exponentials `{2, y_-, y_+, 2}` with
     rational diagonal `2`, so `FourExponentialsConjecture` yields
     `¬ (IsAlgebraic ℚ yPlus ∧ IsAlgebraic ℚ yMinus)`.
   - Evaluates the power relation `y_+ = y_- ^ (4 ^ √2)`: proves unconditionally that
     `y_+ ≠ y_- ^ α` for every algebraic `α`, and proves under `FourExponentialsConjecture` that
     `Transcendental ℚ yPlus ∨ (Transcendental ℚ yMinus ∧ Transcendental ℚ yDouble)`, plus
     joint non-algebraicity of `(y_+ * y_-, y_+ / y_-)` and of the W1-B6 Bell parity components
     `(y_+ + y_-, (y_+ - y_-) / √2)`.
-/

namespace PiTower.Staging.W2B2TwoSqrt2SixExp

open scoped Polynomial

/-! ## Section 1: Definitions & Conjugate-Reciprocal Identities -/

/-- Upper conjugate power `y_+ = 2 ^ (2 ^ √2)`. -/
noncomputable def yPlus : ℝ :=
  (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2)

/-- Lower conjugate power `y_- = 2 ^ (2 ^ (-√2))`. -/
noncomputable def yMinus : ℝ :=
  (2 : ℝ) ^ ((2 : ℝ) ^ (-Real.sqrt 2))

/-- Squared-exponent companion `yDouble = 2 ^ (4 ^ √2) = 2 ^ ((2 ^ √2) ^ 2)`. -/
noncomputable def yDouble : ℝ :=
  (2 : ℝ) ^ ((4 : ℝ) ^ Real.sqrt 2)

/-- Conjugate squared-exponent companion `yMinusDouble = 2 ^ (4 ^ (-√2))`. -/
noncomputable def yMinusDouble : ℝ :=
  (2 : ℝ) ^ ((4 : ℝ) ^ (-Real.sqrt 2))

/-- Reciprocal identity `2^{√2} * 2^{-√2} = 1`. -/
theorem two_rpow_sqrt2_mul_neg_sqrt2 :
    (2 : ℝ) ^ Real.sqrt 2 * (2 : ℝ) ^ (-Real.sqrt 2) = 1 := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]

/-- Quartic-base exponent identity `4^{√2} = (2^{√2})^2`. -/
theorem four_rpow_sqrt2_eq_sq :
    (4 : ℝ) ^ Real.sqrt 2 = ((2 : ℝ) ^ Real.sqrt 2) ^ 2 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]

/-- Conjugate quartic-base exponent identity `4^{-√2} = (2^{-√2})^2`. -/
theorem four_rpow_neg_sqrt2_eq_sq :
    (4 : ℝ) ^ (-Real.sqrt 2) = ((2 : ℝ) ^ (-Real.sqrt 2)) ^ 2 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]

/-- Positivity of `yPlus`. -/
theorem yPlus_pos : 0 < yPlus :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- Positivity of `yMinus`. -/
theorem yMinus_pos : 0 < yMinus :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- Positivity of `yDouble`. -/
theorem yDouble_pos : 0 < yDouble :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- Strict lower bound `1 < yPlus`. -/
theorem one_lt_yPlus : 1 < yPlus :=
  Real.one_lt_rpow (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)

/-- Strict lower bound `1 < yMinus`. -/
theorem one_lt_yMinus : 1 < yMinus :=
  Real.one_lt_rpow (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)

/-- Natural logarithm of `yPlus`. -/
theorem log_yPlus :
    Real.log yPlus = (2 : ℝ) ^ Real.sqrt 2 * Real.log 2 := by
  unfold yPlus
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.log_exp, mul_comm]

/-- Natural logarithm of `yMinus`. -/
theorem log_yMinus :
    Real.log yMinus = (2 : ℝ) ^ (-Real.sqrt 2) * Real.log 2 := by
  unfold yMinus
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.log_exp, mul_comm]

/-- Natural logarithm of `yDouble`. -/
theorem log_yDouble :
    Real.log yDouble = (4 : ℝ) ^ Real.sqrt 2 * Real.log 2 := by
  unfold yDouble
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.log_exp, mul_comm]

/-- **Logarithmic Invariant (`log_yPlus_mul_log_yMinus`):**
`log y_+ * log y_- = (log 2)^2`. -/
theorem log_yPlus_mul_log_yMinus :
    Real.log yPlus * Real.log yMinus = (Real.log 2) ^ 2 := by
  rw [log_yPlus, log_yMinus]
  calc ((2 : ℝ) ^ Real.sqrt 2 * Real.log 2) * ((2 : ℝ) ^ (-Real.sqrt 2) * Real.log 2)
      = ((2 : ℝ) ^ Real.sqrt 2 * (2 : ℝ) ^ (-Real.sqrt 2)) * (Real.log 2) ^ 2 := by ring
    _ = 1 * (Real.log 2) ^ 2 := by rw [two_rpow_sqrt2_mul_neg_sqrt2]
    _ = (Real.log 2) ^ 2 := one_mul _

/-- **Reciprocal Power Law (`yPlus_rpow_two_neg_sqrt2`):**
`y_+ ^ (2 ^ (-√2)) = 2`. -/
theorem yPlus_rpow_two_neg_sqrt2 :
    yPlus ^ ((2 : ℝ) ^ (-Real.sqrt 2)) = 2 := by
  unfold yPlus
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), two_rpow_sqrt2_mul_neg_sqrt2, Real.rpow_one]

/-- **Conjugate Reciprocal Power Law (`yMinus_rpow_two_sqrt2`):**
`y_- ^ (2 ^ √2) = 2`. -/
theorem yMinus_rpow_two_sqrt2 :
    yMinus ^ ((2 : ℝ) ^ Real.sqrt 2) = 2 := by
  unfold yMinus
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm, two_rpow_sqrt2_mul_neg_sqrt2,
    Real.rpow_one]

/-- Combined reciprocal power pair `y_+ ^ (2^{-√2}) = 2 ∧ y_- ^ (2^{√2}) = 2`. -/
theorem yPlus_yMinus_reciprocal_rpow :
    yPlus ^ ((2 : ℝ) ^ (-Real.sqrt 2)) = 2 ∧ yMinus ^ ((2 : ℝ) ^ Real.sqrt 2) = 2 :=
  ⟨yPlus_rpow_two_neg_sqrt2, yMinus_rpow_two_sqrt2⟩

/-- Exact cross-power relation `y_+ = y_- ^ (4 ^ √2)`. -/
theorem yPlus_eq_yMinus_rpow_four_sqrt2 :
    yPlus = yMinus ^ ((4 : ℝ) ^ Real.sqrt 2) := by
  unfold yPlus yMinus
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), four_rpow_sqrt2_eq_sq]
  congr 1
  calc (2 : ℝ) ^ Real.sqrt 2
      = 1 * (2 : ℝ) ^ Real.sqrt 2 := (one_mul _).symm
    _ = ((2 : ℝ) ^ Real.sqrt 2 * (2 : ℝ) ^ (-Real.sqrt 2)) * (2 : ℝ) ^ Real.sqrt 2 := by
        rw [two_rpow_sqrt2_mul_neg_sqrt2]
    _ = (2 : ℝ) ^ (-Real.sqrt 2) * ((2 : ℝ) ^ Real.sqrt 2) ^ 2 := by ring

/-- Exact step-up power relation `yDouble = y_+ ^ (2 ^ √2)`. -/
theorem yDouble_eq_yPlus_rpow_two_sqrt2 :
    yDouble = yPlus ^ ((2 : ℝ) ^ Real.sqrt 2) := by
  unfold yDouble yPlus
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), four_rpow_sqrt2_eq_sq, sq]

/-- Sum of `2^{√2}` and `2^{-√2}` as `2 * cosh(√2 * log 2)`. -/
theorem two_rpow_sqrt2_add_neg_eq_two_cosh :
    (2 : ℝ) ^ Real.sqrt 2 + (2 : ℝ) ^ (-Real.sqrt 2) =
      2 * Real.cosh (Real.sqrt 2 * Real.log 2) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.cosh_eq]
  have h1 : Real.log 2 * Real.sqrt 2 = Real.sqrt 2 * Real.log 2 := mul_comm _ _
  have h2 : Real.log 2 * -Real.sqrt 2 = -(Real.sqrt 2 * Real.log 2) := by ring
  rw [h1, h2]
  ring

/-- Difference of `2^{√2}` and `2^{-√2}` as `2 * sinh(√2 * log 2)`. -/
theorem two_rpow_sqrt2_sub_neg_eq_two_sinh :
    (2 : ℝ) ^ Real.sqrt 2 - (2 : ℝ) ^ (-Real.sqrt 2) =
      2 * Real.sinh (Real.sqrt 2 * Real.log 2) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.sinh_eq]
  have h1 : Real.log 2 * Real.sqrt 2 = Real.sqrt 2 * Real.log 2 := mul_comm _ _
  have h2 : Real.log 2 * -Real.sqrt 2 = -(Real.sqrt 2 * Real.log 2) := by ring
  rw [h1, h2]
  ring

/-- **Hyperbolic Product Identity (`yPlus_mul_yMinus_eq`):**
`y_+ * y_- = 2 ^ (2 * cosh(√2 * log 2))`. -/
theorem yPlus_mul_yMinus_eq :
    yPlus * yMinus = (2 : ℝ) ^ (2 * Real.cosh (Real.sqrt 2 * Real.log 2)) := by
  unfold yPlus yMinus
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), two_rpow_sqrt2_add_neg_eq_two_cosh]

/-- **Hyperbolic Quotient Identity (`yPlus_div_yMinus_eq`):**
`y_+ / y_- = 2 ^ (2 * sinh(√2 * log 2))`. -/
theorem yPlus_div_yMinus_eq :
    yPlus / yMinus = (2 : ℝ) ^ (2 * Real.sinh (Real.sqrt 2 * Real.log 2)) := by
  unfold yPlus yMinus
  rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2), two_rpow_sqrt2_sub_neg_eq_two_sinh]

/-! ## Section 2: Unconditional Transcendence of `2^{-√2}`, `4^{√2}`, `cosh(√2 log 2)`, and `sinh(√2 log 2)` -/

/-- `2 ^ (-√2)` is unconditionally transcendental over `ℚ`. -/
theorem transcendental_two_rpow_neg_sqrt_two :
    Transcendental ℚ ((2 : ℝ) ^ (-Real.sqrt 2)) := by
  intro halg
  apply PiTower.transcendental_two_rpow_sqrt_two
  have hinv : ((2 : ℝ) ^ (-Real.sqrt 2))⁻¹ = (2 : ℝ) ^ Real.sqrt 2 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
  rw [← hinv]
  exact halg.inv

/-- `2 ^ (-√2)` is unconditionally irrational. -/
theorem irrational_two_rpow_neg_sqrt_two :
    Irrational ((2 : ℝ) ^ (-Real.sqrt 2)) :=
  transcendental_two_rpow_neg_sqrt_two.irrational

/-- `4 ^ √2 = (2 ^ √2)^2` is unconditionally transcendental over `ℚ`. -/
theorem transcendental_four_rpow_sqrt_two :
    Transcendental ℚ ((4 : ℝ) ^ Real.sqrt 2) := by
  intro halg
  rw [four_rpow_sqrt2_eq_sq] at halg
  exact PiTower.transcendental_two_rpow_sqrt_two (IsAlgebraic.of_pow (by norm_num : 0 < 2) halg)

/-- `4 ^ (-√2) = (2 ^ (-√2))^2` is unconditionally transcendental over `ℚ`. -/
theorem transcendental_four_rpow_neg_sqrt_two :
    Transcendental ℚ ((4 : ℝ) ^ (-Real.sqrt 2)) := by
  intro halg
  rw [four_rpow_neg_sqrt2_eq_sq] at halg
  exact transcendental_two_rpow_neg_sqrt_two (IsAlgebraic.of_pow (by norm_num : 0 < 2) halg)

/-- **Unconditional Transcendence of `cosh(√2 * log 2)` (`transcendental_cosh_sqrt2_log2`):**
Since `u = 2^{√2}` satisfies `(u - cosh(√2 log 2))^2 = cosh(√2 log 2)^2 - 1`, algebraicity of
`cosh(√2 log 2)` would force algebraicity of `2^{√2}`, contradicting Gelfond–Schneider. -/
theorem transcendental_cosh_sqrt2_log2 :
    Transcendental ℚ (Real.cosh (Real.sqrt 2 * Real.log 2)) := by
  intro hc
  let u : ℝ := (2 : ℝ) ^ Real.sqrt 2
  let v : ℝ := (2 : ℝ) ^ (-Real.sqrt 2)
  let c : ℝ := Real.cosh (Real.sqrt 2 * Real.log 2)
  have hsum : u + v = 2 * c := two_rpow_sqrt2_add_neg_eq_two_cosh
  have hprod : u * v = 1 := two_rpow_sqrt2_mul_neg_sqrt2
  have hsq : (u - c) ^ 2 = c ^ 2 - 1 := by
    linear_combination u * hsum - hprod
  have h1 : IsAlgebraic ℚ (1 : ℝ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) 1)
  have hc2_sub : IsAlgebraic ℚ (c ^ 2 - 1) :=
    (((hc.pow 2).isIntegral).sub h1.isIntegral).isAlgebraic
  have huc : IsAlgebraic ℚ (u - c) :=
    IsAlgebraic.of_pow (n := 2) (by norm_num) (by rwa [hsq])
  have hu : IsAlgebraic ℚ u := by
    have hadd := (huc.isIntegral.add hc.isIntegral).isAlgebraic
    have heq : (u - c) + c = u := sub_add_cancel u c
    rwa [heq] at hadd
  exact PiTower.transcendental_two_rpow_sqrt_two hu

/-- **Unconditional Transcendence of `sinh(√2 * log 2)` (`transcendental_sinh_sqrt2_log2`):**
Since `u = 2^{√2}` satisfies `(u - sinh(√2 log 2))^2 = sinh(√2 log 2)^2 + 1`, algebraicity of
`sinh(√2 log 2)` would force algebraicity of `2^{√2}`, contradicting Gelfond–Schneider. -/
theorem transcendental_sinh_sqrt2_log2 :
    Transcendental ℚ (Real.sinh (Real.sqrt 2 * Real.log 2)) := by
  intro hs
  let u : ℝ := (2 : ℝ) ^ Real.sqrt 2
  let v : ℝ := (2 : ℝ) ^ (-Real.sqrt 2)
  let s : ℝ := Real.sinh (Real.sqrt 2 * Real.log 2)
  have hdiff : u - v = 2 * s := two_rpow_sqrt2_sub_neg_eq_two_sinh
  have hprod : u * v = 1 := two_rpow_sqrt2_mul_neg_sqrt2
  have hsq : (u - s) ^ 2 = s ^ 2 + 1 := by
    linear_combination u * hdiff + hprod
  have h1 : IsAlgebraic ℚ (1 : ℝ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) 1)
  have hs2_add : IsAlgebraic ℚ (s ^ 2 + 1) :=
    (((hs.pow 2).isIntegral).add h1.isIntegral).isAlgebraic
  have hus : IsAlgebraic ℚ (u - s) :=
    IsAlgebraic.of_pow (n := 2) (by norm_num) (by rwa [hsq])
  have hu : IsAlgebraic ℚ u := by
    have hadd := (hus.isIntegral.add hs.isIntegral).isAlgebraic
    have heq : (u - s) + s = u := sub_add_cancel u s
    rwa [heq] at hadd
  exact PiTower.transcendental_two_rpow_sqrt_two hu

/-! ## Section 3: Unconditional Six Exponentials Triple Theorem -/

/-- `ℚ`-linear independence of `![1, u, u^2]` in `ℂ` for any real `u` transcendental over `ℚ`. -/
private theorem linIndep_one_sq_of_transcendental {u : ℝ} (hu : Transcendental ℚ u) :
    LinearIndependent ℚ ![(1 : ℂ), (u : ℂ), ((u ^ 2 : ℝ) : ℂ)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum_C : (((g 0 : ℝ) + (g 1 : ℝ) * u + (g 2 : ℝ) * u ^ 2 : ℝ) : ℂ) = 0 := by
    simpa [Fin.sum_univ_three, Rat.smul_def, add_assoc] using hg
  have hquad : (g 0 : ℝ) + (g 1 : ℝ) * u + (g 2 : ℝ) * u ^ 2 = 0 :=
    Complex.ofReal_eq_zero.mp hsum_C
  let P : ℚ[X] :=
    Polynomial.C (g 0) + Polynomial.C (g 1) * Polynomial.X + Polynomial.C (g 2) * Polynomial.X ^ 2
  have hP_eval : Polynomial.aeval u P = 0 := by
    simpa [P, eq_ratCast] using hquad
  have hP_zero : P = 0 := by
    by_contra hP_ne
    exact hu ⟨P, hP_ne, hP_eval⟩
  have hg0 : g 0 = 0 := by
    have hc := congrArg (fun p : ℚ[X] => p.coeff 0) hP_zero
    simp [P, Polynomial.coeff_X_pow] at hc
    exact hc
  have hg1 : g 1 = 0 := by
    have hc := congrArg (fun p : ℚ[X] => p.coeff 1) hP_zero
    simp [P, Polynomial.coeff_X_pow] at hc
    exact hc
  have hg2 : g 2 = 0 := by
    have hc := congrArg (fun p : ℚ[X] => p.coeff 2) hP_zero
    simp [P, Polynomial.coeff_X_pow] at hc
    exact hc
  intro i
  fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2

/-- `ℚ`-linear independence of `![c, w * c]` in `ℂ` for nonzero real `c` and irrational real `w`. -/
private theorem linIndep_mul_pair_of_irrational {c w : ℝ} (hc : c ≠ 0) (hw : Irrational w) :
    LinearIndependent ℚ ![(c : ℂ), ((w * c : ℝ) : ℂ)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum_C : (((g 0 : ℝ) * c + (g 1 : ℝ) * (w * c) : ℝ) : ℂ) = 0 := by
    simpa [Fin.sum_univ_two, Rat.smul_def] using hg
  have hsum_R : ((g 0 : ℝ) + (g 1 : ℝ) * w) * c = 0 := by
    have h1 := Complex.ofReal_eq_zero.mp hsum_C
    linarith
  have hlin : (g 0 : ℝ) + (g 1 : ℝ) * w = 0 :=
    (mul_eq_zero.mp hsum_R).resolve_right hc
  have hg1 : g 1 = 0 := by
    by_contra hg1_ne
    apply hw
    refine ⟨-(g 0 / g 1), ?_⟩
    have hg1_R : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hg1_ne
    push_cast
    field_simp [hg1_R]
    linarith
  have hg0 : g 0 = 0 := by
    rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hlin
    exact Rat.cast_eq_zero.mp hlin
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

/-- Unconditional `ℚ`-linear independence of the row triple `![1, 2^{√2}, (2^{√2})^2]`. -/
theorem linIndep_one_twoSqrt2_sq_C :
    LinearIndependent ℚ
      ![(1 : ℂ), (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ), ((((2 : ℝ) ^ Real.sqrt 2) ^ 2 : ℝ) : ℂ)] :=
  linIndep_one_sq_of_transcendental PiTower.transcendental_two_rpow_sqrt_two

/-- Unconditional `ℚ`-linear independence of the column pair `![log 2, 2^{-√2} * log 2]`. -/
theorem linIndep_log2_twoNegSqrt2Log2_C :
    LinearIndependent ℚ
      ![((Real.log 2 : ℝ) : ℂ), (((2 : ℝ) ^ (-Real.sqrt 2) * Real.log 2 : ℝ) : ℂ)] :=
  linIndep_mul_pair_of_irrational (Real.log_pos (by norm_num)).ne'
    irrational_two_rpow_neg_sqrt_two

/-- `(2 : ℂ)` is algebraic over `ℚ`, hence not transcendental over `ℚ`. -/
private theorem not_transcendental_two_C : ¬ Transcendental ℚ (2 : ℂ) := by
  intro htr
  exact htr (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (2 : ℚ)))

/-- Complex exponential bridge `exp ((log 2 * t : ℝ) : ℂ) = ((2 ^ t : ℝ) : ℂ)`. -/
private theorem cexp_log2_mul_eq_two_rpow (t : ℝ) :
    Complex.exp (((Real.log 2 * t : ℝ) : ℂ)) = (((2 : ℝ) ^ t : ℝ) : ℂ) := by
  rw [← Complex.ofReal_exp, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- **Unconditional Six Exponentials Triple Theorem (`exists_transcendental_yMinus_yPlus_yDouble`):**
Applying the kernel-checked `SixExponentials` theorem (`PiTower.SixExponentials.t1_4a`) to
`y = ![log 2, 2^{-√2} * log 2]` and `x = ![1, 2^{√2}, (2^{√2})^2]` produces the six exponentials
`{2, y_-, y_+, 2, yDouble, y_+}`. Since `2` is rational, at least one of
`y_- = 2^{2^{-√2}}`, `y_+ = 2^{2^{√2}}`, and `yDouble = 2^{4^{√2}}` is unconditionally
transcendental over `ℚ`. -/
theorem exists_transcendental_yMinus_yPlus_yDouble :
    Transcendental ℚ yMinus ∨ Transcendental ℚ yPlus ∨ Transcendental ℚ yDouble := by
  let col : Fin 2 → ℂ :=
    ![((Real.log 2 : ℝ) : ℂ), (((2 : ℝ) ^ (-Real.sqrt 2) * Real.log 2 : ℝ) : ℂ)]
  let row : Fin 3 → ℂ :=
    ![(1 : ℂ), (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ), ((((2 : ℝ) ^ Real.sqrt 2) ^ 2 : ℝ) : ℂ)]
  obtain ⟨j, i, htrans⟩ :=
    PiTower.SixExponentials.t1_4a col row
      linIndep_log2_twoNegSqrt2Log2_C linIndep_one_twoSqrt2_sq_C
  have hprod_pos : (2 : ℝ) ^ Real.sqrt 2 * (2 : ℝ) ^ (-Real.sqrt 2) = 1 :=
    two_rpow_sqrt2_mul_neg_sqrt2
  fin_cases j <;> fin_cases i
  · -- `(0, 0)`: `exp(log 2 * 1) = 2` (algebraic contradiction)
    exfalso
    change Transcendental ℚ (Complex.exp (col 0 * row 0)) at htrans
    have harg : col 0 * row 0 = ((Real.log 2 * 1 : ℝ) : ℂ) := by
      simp only [col, row, Matrix.cons_val_zero]; push_cast; ring
    rw [harg, cexp_log2_mul_eq_two_rpow, Real.rpow_one] at htrans
    exact not_transcendental_two_C (by simpa using htrans)
  · -- `(0, 1)`: `exp(log 2 * 2^{√2}) = yPlus`
    right; left
    change Transcendental ℚ (Complex.exp (col 0 * row 1)) at htrans
    have harg : col 0 * row 1 = ((Real.log 2 * (2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) := by
      simp only [col, row, Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring
    rw [harg, cexp_log2_mul_eq_two_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · -- `(0, 2)`: `exp(log 2 * (2^{√2})^2) = yDouble`
    right; right
    change Transcendental ℚ (Complex.exp (col 0 * row 2)) at htrans
    have harg : col 0 * row 2 = ((Real.log 2 * (4 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) := by
      simp only [col, row, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      rw [← four_rpow_sqrt2_eq_sq]
      push_cast; ring
    rw [harg, cexp_log2_mul_eq_two_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · -- `(1, 0)`: `exp((2^{-√2} * log 2) * 1) = yMinus`
    left
    change Transcendental ℚ (Complex.exp (col 1 * row 0)) at htrans
    have harg : col 1 * row 0 = ((Real.log 2 * (2 : ℝ) ^ (-Real.sqrt 2) : ℝ) : ℂ) := by
      simp only [col, row, Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring
    rw [harg, cexp_log2_mul_eq_two_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · -- `(1, 1)`: `exp((2^{-√2} * log 2) * 2^{√2}) = 2` (algebraic contradiction)
    exfalso
    change Transcendental ℚ (Complex.exp (col 1 * row 1)) at htrans
    have harg : col 1 * row 1 = ((Real.log 2 * 1 : ℝ) : ℂ) := by
      simp only [col, row, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [← Complex.ofReal_mul]
      congr 1
      linear_combination Real.log 2 * hprod_pos
    rw [harg, cexp_log2_mul_eq_two_rpow, Real.rpow_one] at htrans
    exact not_transcendental_two_C (by simpa using htrans)
  · -- `(1, 2)`: `exp((2^{-√2} * log 2) * (2^{√2})^2) = yPlus`
    right; left
    change Transcendental ℚ (Complex.exp (col 1 * row 2)) at htrans
    have harg : col 1 * row 2 = ((Real.log 2 * (2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) := by
      simp only [col, row, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [← Complex.ofReal_mul]
      congr 1
      linear_combination (Real.log 2 * (2 : ℝ) ^ Real.sqrt 2) * hprod_pos
    rw [harg, cexp_log2_mul_eq_two_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans

/-- Unconditional irrationality disjunction: at least one of `{y_-, y_+, yDouble}` is irrational. -/
theorem exists_irrational_yMinus_yPlus_yDouble :
    Irrational yMinus ∨ Irrational yPlus ∨ Irrational yDouble := by
  rcases exists_transcendental_yMinus_yPlus_yDouble with h | h | h
  · exact Or.inl h.irrational
  · exact Or.inr (Or.inl h.irrational)
  · exact Or.inr (Or.inr h.irrational)

/-- Conjugate-symmetric Six Exponentials triple theorem on
`![log 2, 2^{√2} * log 2] × ![1, 2^{-√2}, (2^{-√2})^2]`:
at least one of `y_+`, `y_-`, and `yMinusDouble = 2^{4^{-√2}}` is unconditionally transcendental. -/
theorem exists_transcendental_yPlus_yMinus_yMinusDouble :
    Transcendental ℚ yPlus ∨ Transcendental ℚ yMinus ∨ Transcendental ℚ yMinusDouble := by
  let col : Fin 2 → ℂ :=
    ![((Real.log 2 : ℝ) : ℂ), (((2 : ℝ) ^ Real.sqrt 2 * Real.log 2 : ℝ) : ℂ)]
  let row : Fin 3 → ℂ :=
    ![(1 : ℂ), (((2 : ℝ) ^ (-Real.sqrt 2) : ℝ) : ℂ),
      ((((2 : ℝ) ^ (-Real.sqrt 2)) ^ 2 : ℝ) : ℂ)]
  have hcol : LinearIndependent ℚ col :=
    linIndep_mul_pair_of_irrational (Real.log_pos (by norm_num)).ne'
      PiTower.transcendental_two_rpow_sqrt_two.irrational
  have hrow : LinearIndependent ℚ row :=
    linIndep_one_sq_of_transcendental transcendental_two_rpow_neg_sqrt_two
  obtain ⟨j, i, htrans⟩ := PiTower.SixExponentials.t1_4a col row hcol hrow
  have hprod_pos : (2 : ℝ) ^ Real.sqrt 2 * (2 : ℝ) ^ (-Real.sqrt 2) = 1 :=
    two_rpow_sqrt2_mul_neg_sqrt2
  fin_cases j <;> fin_cases i
  · exfalso
    change Transcendental ℚ (Complex.exp (col 0 * row 0)) at htrans
    have harg : col 0 * row 0 = ((Real.log 2 * 1 : ℝ) : ℂ) := by
      simp only [col, row, Matrix.cons_val_zero]; push_cast; ring
    rw [harg, cexp_log2_mul_eq_two_rpow, Real.rpow_one] at htrans
    exact not_transcendental_two_C (by simpa using htrans)
  · right; left
    change Transcendental ℚ (Complex.exp (col 0 * row 1)) at htrans
    have harg : col 0 * row 1 = ((Real.log 2 * (2 : ℝ) ^ (-Real.sqrt 2) : ℝ) : ℂ) := by
      simp only [col, row, Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring
    rw [harg, cexp_log2_mul_eq_two_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · right; right
    change Transcendental ℚ (Complex.exp (col 0 * row 2)) at htrans
    have harg : col 0 * row 2 = ((Real.log 2 * (4 : ℝ) ^ (-Real.sqrt 2) : ℝ) : ℂ) := by
      simp only [col, row, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      rw [← four_rpow_neg_sqrt2_eq_sq]
      push_cast; ring
    rw [harg, cexp_log2_mul_eq_two_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · left
    change Transcendental ℚ (Complex.exp (col 1 * row 0)) at htrans
    have harg : col 1 * row 0 = ((Real.log 2 * (2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) := by
      simp only [col, row, Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring
    rw [harg, cexp_log2_mul_eq_two_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · exfalso
    change Transcendental ℚ (Complex.exp (col 1 * row 1)) at htrans
    have harg : col 1 * row 1 = ((Real.log 2 * 1 : ℝ) : ℂ) := by
      simp only [col, row, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [← Complex.ofReal_mul]
      congr 1
      linear_combination Real.log 2 * hprod_pos
    rw [harg, cexp_log2_mul_eq_two_rpow, Real.rpow_one] at htrans
    exact not_transcendental_two_C (by simpa using htrans)
  · right; left
    change Transcendental ℚ (Complex.exp (col 1 * row 2)) at htrans
    have harg : col 1 * row 2 = ((Real.log 2 * (2 : ℝ) ^ (-Real.sqrt 2) : ℝ) : ℂ) := by
      simp only [col, row, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [← Complex.ofReal_mul]
      congr 1
      linear_combination (Real.log 2 * (2 : ℝ) ^ (-Real.sqrt 2)) * hprod_pos
    rw [harg, cexp_log2_mul_eq_two_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans

/-- Unconditional Bidirectional Six Exponentials Dichotomy:
either at least one of `(y_+, y_-)` is transcendental over `ℚ`, or BOTH quartic companions
`2^{4^{√2}}` and `2^{4^{-√2}}` are simultaneously transcendental over `ℚ`. -/
theorem yPlus_or_yMinus_transcendental_or_both_quartic_transcendental :
    (Transcendental ℚ yPlus ∨ Transcendental ℚ yMinus) ∨
      (Transcendental ℚ yDouble ∧ Transcendental ℚ yMinusDouble) := by
  rcases exists_transcendental_yMinus_yPlus_yDouble with hm | hp | hd
  · exact Or.inl (Or.inr hm)
  · exact Or.inl (Or.inl hp)
  · rcases exists_transcendental_yPlus_yMinus_yMinusDouble with hp | hm | hmd
    · exact Or.inl (Or.inl hp)
    · exact Or.inl (Or.inr hm)
    · exact Or.inr ⟨hd, hmd⟩

/-! ## Section 4: Four Exponentials Conjugate-Pair Reduction & Tighter Corollaries -/

/-- Unconditional `ℚ`-linear independence of `![1, 2^{√2}]` in `ℂ`. -/
theorem linIndep_one_twoSqrt2_C :
    LinearIndependent ℚ ![(1 : ℂ), (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)] := by
  simpa [mul_one] using
    linIndep_mul_pair_of_irrational (c := 1) one_ne_zero
      PiTower.transcendental_two_rpow_sqrt_two.irrational

/-- **Four Exponentials Conjugate-Pair Disjunction (`fourExp_implies_transcendental_yPlus_or_yMinus`):**
Applying `PiTower.FourExponentialsConjecture` to `x = ![1, 2^{√2}]` and
`y = ![log 2, 2^{-√2} * log 2]` (exponentials `{2, y_-, y_+, 2}`) implies that at least one
of `y_+` and `y_-` is transcendental over `ℚ`. -/
theorem fourExp_implies_transcendental_yPlus_or_yMinus
    (h4E : PiTower.FourExponentialsConjecture) :
    Transcendental ℚ yPlus ∨ Transcendental ℚ yMinus := by
  let x : Fin 2 → ℂ := ![(1 : ℂ), (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)]
  let y : Fin 2 → ℂ :=
    ![((Real.log 2 : ℝ) : ℂ), (((2 : ℝ) ^ (-Real.sqrt 2) * Real.log 2 : ℝ) : ℂ)]
  obtain ⟨i, j, htrans⟩ := h4E x y linIndep_one_twoSqrt2_C linIndep_log2_twoNegSqrt2Log2_C
  have hprod_pos : (2 : ℝ) ^ Real.sqrt 2 * (2 : ℝ) ^ (-Real.sqrt 2) = 1 :=
    two_rpow_sqrt2_mul_neg_sqrt2
  fin_cases i <;> fin_cases j
  · -- `(0, 0)`: `exp(1 * log 2) = 2`
    exfalso
    change Transcendental ℚ (Complex.exp (x 0 * y 0)) at htrans
    have harg : x 0 * y 0 = ((Real.log 2 * 1 : ℝ) : ℂ) := by
      simp only [x, y, Matrix.cons_val_zero]; push_cast; ring
    rw [harg, cexp_log2_mul_eq_two_rpow, Real.rpow_one] at htrans
    exact not_transcendental_two_C (by simpa using htrans)
  · -- `(0, 1)`: `exp(1 * (2^{-√2} * log 2)) = yMinus`
    right
    change Transcendental ℚ (Complex.exp (x 0 * y 1)) at htrans
    have harg : x 0 * y 1 = ((Real.log 2 * (2 : ℝ) ^ (-Real.sqrt 2) : ℝ) : ℂ) := by
      simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring
    rw [harg, cexp_log2_mul_eq_two_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · -- `(1, 0)`: `exp(2^{√2} * log 2) = yPlus`
    left
    change Transcendental ℚ (Complex.exp (x 1 * y 0)) at htrans
    have harg : x 1 * y 0 = ((Real.log 2 * (2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) := by
      simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring
    rw [harg, cexp_log2_mul_eq_two_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · -- `(1, 1)`: `exp(2^{√2} * (2^{-√2} * log 2)) = 2`
    exfalso
    change Transcendental ℚ (Complex.exp (x 1 * y 1)) at htrans
    have harg : x 1 * y 1 = ((Real.log 2 * 1 : ℝ) : ℂ) := by
      simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [← Complex.ofReal_mul]
      congr 1
      linear_combination Real.log 2 * hprod_pos
    rw [harg, cexp_log2_mul_eq_two_rpow, Real.rpow_one] at htrans
    exact not_transcendental_two_C (by simpa using htrans)

/-- **Four Exponentials Conjugate-Pair Reduction (`fourExp_implies_not_both_alg_yPlus_yMinus`):**
Under `PiTower.FourExponentialsConjecture`, `y_+` and `y_-` cannot both be algebraic over `ℚ`. -/
theorem fourExp_implies_not_both_alg_yPlus_yMinus
    (h4E : PiTower.FourExponentialsConjecture) :
    ¬ (IsAlgebraic ℚ yPlus ∧ IsAlgebraic ℚ yMinus) := by
  rintro ⟨hp, hm⟩
  rcases fourExp_implies_transcendental_yPlus_or_yMinus h4E with htr | htr
  · exact htr hp
  · exact htr hm

/-- Under `PiTower.FourExponentialsConjecture`, `y_+` and `y_-` cannot both be rational:
at least one of `y_+` and `y_-` is irrational. -/
theorem fourExp_implies_irrational_yPlus_or_yMinus
    (h4E : PiTower.FourExponentialsConjecture) :
    Irrational yPlus ∨ Irrational yMinus := by
  rcases fourExp_implies_transcendental_yPlus_or_yMinus h4E with htr | htr
  · exact Or.inl htr.irrational
  · exact Or.inr htr.irrational

/-- **Unconditional Cross-Power Exclusion (`yPlus_ne_yMinus_rpow_of_isAlgebraic`):**
Because `y_+ = y_- ^ (4 ^ √2)` with `1 < y_-` and `4 ^ √2` unconditionally transcendental,
`y_+ ≠ y_- ^ α` holds unconditionally for every algebraic real exponent `α`. -/
theorem yPlus_ne_yMinus_rpow_of_isAlgebraic {α : ℝ} (hα : IsAlgebraic ℚ α) :
    yPlus ≠ yMinus ^ α := by
  intro heq
  apply transcendental_four_rpow_sqrt_two
  have hlog_ne : Real.log yMinus ≠ 0 := (Real.log_pos one_lt_yMinus).ne'
  have h1 := congrArg Real.log heq
  rw [yPlus_eq_yMinus_rpow_four_sqrt2,
    Real.rpow_def_of_pos yMinus_pos, Real.rpow_def_of_pos yMinus_pos,
    Real.log_exp, Real.log_exp] at h1
  have hα_eq : (4 : ℝ) ^ Real.sqrt 2 = α := mul_left_cancel₀ hlog_ne h1
  rwa [hα_eq]

/-- Companion Four Exponentials grid `x = ![1, 2^{√2}]`, `y = ![log 2, 2^{√2} * log 2]`
(exponentials `{2, y_+, y_+, yDouble}`): under `FourExponentialsConjecture`, at least one of
`y_+` and `yDouble = y_+ ^ (2^{√2})` is transcendental over `ℚ`. -/
theorem fourExp_implies_transcendental_yPlus_or_yDouble
    (h4E : PiTower.FourExponentialsConjecture) :
    Transcendental ℚ yPlus ∨ Transcendental ℚ yDouble := by
  let x : Fin 2 → ℂ := ![(1 : ℂ), (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)]
  let y : Fin 2 → ℂ :=
    ![((Real.log 2 : ℝ) : ℂ), (((2 : ℝ) ^ Real.sqrt 2 * Real.log 2 : ℝ) : ℂ)]
  have hy : LinearIndependent ℚ y :=
    linIndep_mul_pair_of_irrational (Real.log_pos (by norm_num)).ne'
      PiTower.transcendental_two_rpow_sqrt_two.irrational
  obtain ⟨i, j, htrans⟩ := h4E x y linIndep_one_twoSqrt2_C hy
  fin_cases i <;> fin_cases j
  · exfalso
    change Transcendental ℚ (Complex.exp (x 0 * y 0)) at htrans
    have harg : x 0 * y 0 = ((Real.log 2 * 1 : ℝ) : ℂ) := by
      simp only [x, y, Matrix.cons_val_zero]; push_cast; ring
    rw [harg, cexp_log2_mul_eq_two_rpow, Real.rpow_one] at htrans
    exact not_transcendental_two_C (by simpa using htrans)
  · left
    change Transcendental ℚ (Complex.exp (x 0 * y 1)) at htrans
    have harg : x 0 * y 1 = ((Real.log 2 * (2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) := by
      simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring
    rw [harg, cexp_log2_mul_eq_two_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · left
    change Transcendental ℚ (Complex.exp (x 1 * y 0)) at htrans
    have harg : x 1 * y 0 = ((Real.log 2 * (2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) := by
      simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring
    rw [harg, cexp_log2_mul_eq_two_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans
  · right
    change Transcendental ℚ (Complex.exp (x 1 * y 1)) at htrans
    have harg : x 1 * y 1 = ((Real.log 2 * (4 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) := by
      simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [← Complex.ofReal_mul]
      congr 1
      rw [four_rpow_sqrt2_eq_sq]
      ring
    rw [harg, cexp_log2_mul_eq_two_rpow] at htrans
    exact PiTower.transcendental_real_of_ofReal htrans

/-- **Tightened Four Exponentials Dichotomy (`fourExp_implies_transcendental_yPlus_or_both_companions`):**
Combining the reciprocal and step-up `2 × 2` grids under `FourExponentialsConjecture`, either
`y_+` itself is transcendental over `ℚ`, or BOTH power companions `y_- = y_+ ^ (4^{-√2})` and
`yDouble = y_+ ^ (2^{√2})` are simultaneously transcendental over `ℚ`. -/
theorem fourExp_implies_transcendental_yPlus_or_both_companions
    (h4E : PiTower.FourExponentialsConjecture) :
    Transcendental ℚ yPlus ∨ (Transcendental ℚ yMinus ∧ Transcendental ℚ yDouble) := by
  rcases fourExp_implies_transcendental_yPlus_or_yMinus h4E with hp | hm
  · exact Or.inl hp
  · rcases fourExp_implies_transcendental_yPlus_or_yDouble h4E with hp | hd
    · exact Or.inl hp
    · exact Or.inr ⟨hm, hd⟩

/-- **Hyperbolic Product/Quotient Corollary under Four Exponentials:**
Under `PiTower.FourExponentialsConjecture`, `y_+ * y_- = 2^{2 cosh(√2 log 2)}` and
`y_+ / y_- = 2^{2 sinh(√2 log 2)}` cannot both be algebraic over `ℚ`. -/
theorem fourExp_implies_not_both_alg_mul_and_div
    (h4E : PiTower.FourExponentialsConjecture) :
    ¬ (IsAlgebraic ℚ (yPlus * yMinus) ∧ IsAlgebraic ℚ (yPlus / yMinus)) := by
  rintro ⟨hmul, hdiv⟩
  have hynz : yMinus ≠ 0 := yMinus_pos.ne'
  have hp_sq : yPlus ^ 2 = (yPlus * yMinus) * (yPlus / yMinus) := by
    field_simp [hynz]
  have hm_sq : yMinus ^ 2 = (yPlus * yMinus) * (yPlus / yMinus)⁻¹ := by
    have hpnz : yPlus ≠ 0 := yPlus_pos.ne'
    field_simp [hynz, hpnz]
  have hp_alg : IsAlgebraic ℚ yPlus := by
    refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
    rw [hp_sq]
    exact (hmul.isIntegral.mul hdiv.isIntegral).isAlgebraic
  have hm_alg : IsAlgebraic ℚ yMinus := by
    refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
    rw [hm_sq]
    exact (hmul.isIntegral.mul hdiv.inv.isIntegral).isAlgebraic
  exact fourExp_implies_not_both_alg_yPlus_yMinus h4E ⟨hp_alg, hm_alg⟩

/-- **Bell-Parity Split Corollary under Four Exponentials:**
Under `PiTower.FourExponentialsConjecture`, the even and odd Bell-series parity components
`S_even = y_+ + y_-` and `S_odd = (y_+ - y_-) / √2` from `w1_b6` cannot both be algebraic over `ℚ`. -/
theorem fourExp_implies_not_both_alg_bell_parity
    (h4E : PiTower.FourExponentialsConjecture) :
    ¬ (IsAlgebraic ℚ (yPlus + yMinus) ∧ IsAlgebraic ℚ ((yPlus - yMinus) / Real.sqrt 2)) := by
  rintro ⟨heven, hodd⟩
  have hsqrt2_alg : IsAlgebraic ℚ (Real.sqrt 2) := by
    refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ))
  have hdiff_alg : IsAlgebraic ℚ (yPlus - yMinus) := by
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have heq : yPlus - yMinus = ((yPlus - yMinus) / Real.sqrt 2) * Real.sqrt 2 :=
      (div_mul_cancel₀ _ hsqrt2_ne).symm
    rw [heq]
    exact (hodd.isIntegral.mul hsqrt2_alg.isIntegral).isAlgebraic
  have hhalf_alg : IsAlgebraic ℚ ((1 / 2 : ℝ)) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (1 / 2 : ℚ))
  have hp_alg : IsAlgebraic ℚ yPlus := by
    have heq : yPlus = (1 / 2 : ℝ) * ((yPlus + yMinus) + (yPlus - yMinus)) := by ring
    rw [heq]
    exact (hhalf_alg.isIntegral.mul (heven.isIntegral.add hdiff_alg.isIntegral)).isAlgebraic
  have hm_alg : IsAlgebraic ℚ yMinus := by
    have heq : yMinus = (1 / 2 : ℝ) * ((yPlus + yMinus) - (yPlus - yMinus)) := by ring
    rw [heq]
    exact (hhalf_alg.isIntegral.mul (heven.isIntegral.sub hdiff_alg.isIntegral)).isAlgebraic
  exact fourExp_implies_not_both_alg_yPlus_yMinus h4E ⟨hp_alg, hm_alg⟩

end PiTower.Staging.W2B2TwoSqrt2SixExp
