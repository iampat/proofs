import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import PiTower.Verified.FunctionalTowerAndModularDenom
import PiTower.Verified.GelfondSchneiderCorollaries
import PiTower.Verified.HermiteLindemann
import PiTower.Verified.MoonshotFourExpAndTowerReductions
import PiTower.Verified.PiTowerTrdegTwo
import PiTower.Verified.SixExponentials

/-!
# Round 8 Wave 5 (`w5_b3_pipi_func_indep_and_nonholonomic`): Unconditional Functional Algebraic Independence of `(x, e^x, x^x, sin x)`, Non-Holonomicity of `x^x`, and General Transcendental-Base Six-Exponentials Quadruple

Track B (`pi_pow_pi_irrational`), Niche `N5_hybrid_transcendence`.

This module formalizes four self-contained results in `PiTower.Staging.W5B3PiPiFuncIndep`:

1. **Unconditional Functional Algebraic Independence of `(x, e^x, x^x, sin x)` and `(x, e^{ix}, e^x, x^x)` (`Section 1`):**
   - Defines `selfPow (x : ℝ) : ℝ := x ^ x`.
   - Proves the super-polynomial asymptotic scale hierarchy as `x → +∞`:
     `tendsto_pow_div_exp` (`∀ M : ℕ, x ^ M / Real.exp x → 0`) and
     `tendsto_exp_pow_div_rpow_self` / `tendsto_exp_pow_div_selfPow`
     (`∀ M : ℕ, (Real.exp x) ^ M / (x ^ x) → 0`).
   - Using `2π`-periodic sampling `x_n = x₀ + 2π n` (`sin x_n = sin x₀` and `e^{i x_n} = e^{i x₀}`),
     proves unconditionally:
     - `algIndep_complex_id_expI_exp_selfPow_Ioi` & `algIndep_complex_id_expI_exp_selfPow`
     - `algIndep_complex_id_exp_selfPow_sin_Ioi` & `algIndep_Ioi_id_exp_selfPow_sin`
     - `algIndep_real_id_exp_selfPow_sin : AlgebraicIndependent ℝ ![id, Real.exp, selfPow, Real.sin]`
   - Deduces `transcendental_selfPow_over_id_exp_sin` and
     `transcendental_selfPow_over_id_exp_sin_Ioi`: `x ↦ x ^ x` is transcendental over
     `ℝ[x, e^x, sin x]`.

2. **Unconditional Non-Holonomicity of `x ↦ x ^ x` on `(0, ∞)` (`Section 2`):**
   - Defines the inductive subleading remainder class `IsSubleadingLogInvPoly n` (finite sums of
     `p(x⁻¹) (log x + 1)^k` with `p ∈ ℝ[X]` and `k < n`) and proves closure under `d/dx` on
     `(0, ∞)`, multiplication by `log x + 1`, and asymptotic vanishing `R(x) / (log x)^n → 0`.
   - Proves `exists_iteratedDeriv_selfPow_decomp` and
     `tendsto_iteratedDeriv_selfPow_div_log_pow_mul_selfPow`: for all `n : ℕ` and `x > 0`,
     `iteratedDeriv n selfPow x = ((Real.log x + 1) ^ n + R_n x) * x ^ x` with
     `R_n x / (Real.log x) ^ n → 0` and
     `iteratedDeriv n selfPow x / ((Real.log x) ^ n * selfPow x) → 1` as `x → +∞`.
   - Using the lexicographic maximum `(d_max, j_max)` (maximizing `deg P_j` first, then the
     derivative order `j` among indices achieving `d_max`), proves
     `selfPow_nonholonomic_eventually`, `selfPow_nonholonomic_Ioi`, and
     `not_satisfiesPolynomialLinearODEOnIoi_selfPow`: `selfPow` satisfies no nontrivial polynomial
     linear ODE on `(0, ∞)`.

3. **General Transcendental-Base Six-Exponentials 4-Element Theorem (`Section 3`):**
   - Proves `exists_transcendental_selfPowShift_quadruple_of_transcendental` and
     `exists_transcendental_selfPow_quadruple_of_transcendental`: for every real `b > 1` with
     `Transcendental ℚ b`, at least one of `{b^b, b^(b^2), b^(b^3), b^(b^4)}` is transcendental
     over `ℚ`.
   - Instantiates for `b = Real.pi`, `b = Real.exp 1`, `b = Real.exp Real.pi`, and
     `b = (2 : ℝ) ^ Real.sqrt 2`.

4. **O3 Negative & Positive Controls (`Section 4`):**
   - `o3_base_two_selfPow_quadruple_integers` & `o3_base_two_selfPow_quadruple_not_transcendental`:
     at `b = 2`, `{2^2, 2^4, 2^8, 2^16} = {4, 16, 256, 65536} ⊂ ℤ`.
   - `o3_exp_deriv_sub_self` & `o3_exp_satisfiesPolynomialLinearODEOnIoi`: `Real.exp` satisfies
     the first-order holonomic equation `y' - y = 0`.
-/

namespace PiTower.Staging.W5B3PiPiFuncIndep

open Filter Topology
open scoped Polynomial
open PiTower.FunctionalTowerAndModularDenom

/-! ## Section 1: Unconditional Functional Algebraic Independence of `(x, e^x, x^x, sin x)` and `(x, e^{ix}, e^x, x^x)` -/

/-- The real self-power function `selfPow x = x ^ x`. -/
noncomputable def selfPow (x : ℝ) : ℝ :=
  x ^ x

theorem selfPow_apply (x : ℝ) : selfPow x = x ^ x := rfl

/-- Positivity of `selfPow x = x ^ x` on `(0, ∞)`. -/
theorem selfPow_pos {x : ℝ} (hx : 0 < x) : 0 < selfPow x :=
  Real.rpow_pos_of_pos hx x

/-- Non-vanishing of `selfPow x = x ^ x` on `(0, ∞)`. -/
theorem selfPow_ne_zero {x : ℝ} (hx : 0 < x) : selfPow x ≠ 0 :=
  (selfPow_pos hx).ne'

/-- Exponential-logarithmic representation `selfPow x = Real.exp (Real.log x * x)` for `x > 0`. -/
theorem selfPow_eq_exp_log_mul {x : ℝ} (hx : 0 < x) :
    selfPow x = Real.exp (Real.log x * x) :=
  Real.rpow_def_of_pos hx x

/-- Lower bound `1 ≤ selfPow x` for `x ≥ 1`. -/
theorem one_le_selfPow {x : ℝ} (hx : 1 ≤ x) : 1 ≤ selfPow x :=
  Real.one_le_rpow hx (by linarith)

/-- Eventual lower bound `1 ≤ selfPow x` as `x → +∞`. -/
theorem selfPow_eventually_ge_one : ∀ᶠ x in atTop, 1 ≤ selfPow x := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact one_le_selfPow hx

/-- Eventual comparison `Real.exp x ≤ selfPow x` for `x ≥ e`. -/
theorem exp_eventually_le_selfPow : ∀ᶠ x in atTop, Real.exp x ≤ selfPow x := by
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hlog : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hx
  rw [selfPow_eq_exp_log_mul hx_pos]
  exact Real.exp_le_exp.mpr (le_mul_of_one_le_left hx_pos.le hlog)

/-- **Asymptotic Dominance 1 (`x^M / e^x → 0`):**
For every `M : ℕ`, `x ^ M / Real.exp x → 0` as `x → +∞`. -/
theorem tendsto_pow_div_exp (M : ℕ) :
    Tendsto (fun x : ℝ => x ^ M / Real.exp x) atTop (nhds 0) := by
  refine (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero M).congr fun x => ?_
  rw [Real.exp_neg, div_eq_mul_inv]

/-- **Asymptotic Dominance 2 (`(e^x)^M / x^x → 0`):**
For every `M : ℕ`, `(Real.exp x) ^ M / (x ^ x) → 0` as `x → +∞`
(since `x * log x - M * x = x * (log x - M) → +∞`). -/
theorem tendsto_exp_pow_div_rpow_self (M : ℕ) :
    Tendsto (fun x : ℝ => (Real.exp x) ^ M / (x ^ x)) atTop (nhds 0) := by
  have hexp_neg : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  refine squeeze_zero' ?_ ?_ hexp_neg
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_nonneg (pow_nonneg (Real.exp_pos x).le M) (Real.rpow_pos_of_pos hx x).le
  · filter_upwards [eventually_ge_atTop (Real.exp ((M : ℝ) + 1))] with x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
    have hlog : (M : ℝ) + 1 ≤ Real.log x := by
      rw [← Real.log_exp ((M : ℝ) + 1)]
      exact Real.log_le_log (Real.exp_pos _) hx
    have hpow : Real.exp (((M : ℝ) + 1) * x) ≤ x ^ x := by
      rw [Real.rpow_def_of_pos hx_pos]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlog hx_pos.le)
    calc (Real.exp x) ^ M / (x ^ x)
        ≤ (Real.exp x) ^ M / Real.exp (((M : ℝ) + 1) * x) :=
          div_le_div_of_nonneg_left (pow_nonneg (Real.exp_pos x).le M) (Real.exp_pos _) hpow
      _ = Real.exp ((M : ℝ) * x) / Real.exp (((M : ℝ) + 1) * x) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp (-x) := by
          rw [← Real.exp_sub]
          congr 1
          ring

/-- Equivalent form with `selfPow`: `∀ M : ℕ, (Real.exp x) ^ M / selfPow x → 0` as `x → +∞`. -/
theorem tendsto_exp_pow_div_selfPow (M : ℕ) :
    Tendsto (fun x : ℝ => (Real.exp x) ^ M / selfPow x) atTop (nhds 0) :=
  tendsto_exp_pow_div_rpow_self M

/-- Descending 3-tuple of complexified real scales `![selfPow x, Real.exp x, x]`. -/
noncomputable def expSelfPowDesc : Fin 3 → ℝ → ℂ :=
  ![fun x => (selfPow x : ℂ), fun x => (Real.exp x : ℂ), fun x => (x : ℂ)]

/-- Along any sequence `a : ℕ → ℝ` tending to `+∞`, the singleton scale `![a k]` satisfies
`TendstoZeroImpliesZero`. -/
theorem tendstoZeroImpliesZero_id {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    TendstoZeroImpliesZero (![fun k => (a k : ℂ)] : Fin 1 → ℕ → ℂ) := by
  have hcons : (![fun k => (a k : ℂ)] : Fin 1 → ℕ → ℂ) =
      Fin.cons (α := fun _ => ℕ → ℂ) (fun k => (a k : ℂ)) (fun i : Fin 0 => fun _ => 0) := by
    ext i k
    fin_cases i
    rfl
  rw [hcons]
  refine tendstoZeroImpliesZero_cons _ _ (tendstoZeroImpliesZero_fin_zero _) ?_ ?_
  · filter_upwards [ha.eventually_ge_atTop (1 : ℝ)] with k hk
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact hk
  · intro q
    have hqC : q = MvPolynomial.C (MvPolynomial.constantCoeff q) := by
      ext m
      rw [Subsingleton.elim m 0, MvPolynomial.coeff_C]
      simp [MvPolynomial.constantCoeff]
    rw [hqC]
    simp only [MvPolynomial.eval_C]
    have hinv : Tendsto (fun k => (a k)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp ha
    have h0 : Tendsto (fun k => ‖MvPolynomial.constantCoeff q‖ * (a k)⁻¹) atTop (nhds 0) := by
      simpa using hinv.const_mul ‖MvPolynomial.constantCoeff q‖
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [ha.eventually_ge_atTop (1 : ℝ)] with k hk
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith), div_eq_mul_inv]

/-- Along any sequence `a : ℕ → ℝ` tending to `+∞`, the pair `![Real.exp (a k), a k]` satisfies
`TendstoZeroImpliesZero`. -/
theorem tendstoZeroImpliesZero_exp_id {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    TendstoZeroImpliesZero (![fun k => (Real.exp (a k) : ℂ), fun k => (a k : ℂ)] : Fin 2 → ℕ → ℂ) := by
  have hcons : (![fun k => (Real.exp (a k) : ℂ), fun k => (a k : ℂ)] : Fin 2 → ℕ → ℂ) =
      Fin.cons (α := fun _ => ℕ → ℂ) (fun k => (Real.exp (a k) : ℂ))
        (![fun k => (a k : ℂ)] : Fin 1 → ℕ → ℂ) := by
    ext i k
    fin_cases i <;> rfl
  rw [hcons]
  refine tendstoZeroImpliesZero_cons _ _ (tendstoZeroImpliesZero_id ha) ?_ ?_
  · filter_upwards [ha.eventually_ge_atTop (0 : ℝ)] with k hk
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.one_le_exp hk
  · intro q
    obtain ⟨C, _hC, d, hbound⟩ := mvPoly_eventually_norm_le
      (![fun k => (a k : ℂ)] : Fin 1 → ℕ → ℂ)
      a
      (ha.eventually_ge_atTop (1 : ℝ))
      (fun i => by
        fin_cases i
        filter_upwards [ha.eventually_ge_atTop (1 : ℝ)] with k hk
        simp [Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ a k)])
      q
    have hdiv0 := ((tendsto_pow_div_exp d).comp ha).const_mul C
    rw [mul_zero] at hdiv0
    refine squeeze_zero_norm' ?_ hdiv0
    filter_upwards [hbound] with k hbk
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    dsimp [Function.comp]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hbk (Real.exp_pos _).le

/-- Along any sequence `a : ℕ → ℝ` tending to `+∞`, the triple `expSelfPowDesc = ![selfPow, exp, id]`
satisfies `TendstoZeroImpliesZero`. -/
theorem tendstoZeroImpliesZero_expSelfPowDesc {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    TendstoZeroImpliesZero (fun i k => expSelfPowDesc i (a k)) := by
  have hcons : (fun i k => expSelfPowDesc i (a k)) =
      Fin.cons (α := fun _ => ℕ → ℂ) (fun k => (selfPow (a k) : ℂ))
        (![fun k => (Real.exp (a k) : ℂ), fun k => (a k : ℂ)] : Fin 2 → ℕ → ℂ) := by
    ext i k
    fin_cases i <;> rfl
  rw [hcons]
  refine tendstoZeroImpliesZero_cons _ _ (tendstoZeroImpliesZero_exp_id ha) ?_ ?_
  · filter_upwards [ha.eventually selfPow_eventually_ge_one] with k hk
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact hk
  · intro q
    obtain ⟨C, _hC, d, hbound⟩ := mvPoly_eventually_norm_le
      (![fun k => (Real.exp (a k) : ℂ), fun k => (a k : ℂ)] : Fin 2 → ℕ → ℂ)
      (fun k => Real.exp (a k))
      ((ha.eventually_ge_atTop (0 : ℝ)).mono fun k hk => Real.one_le_exp hk)
      (fun i => by
        fin_cases i
        · exact Eventually.of_forall fun k => by
            change ‖(Real.exp (a k) : ℂ)‖ ≤ Real.exp (a k)
            rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        · filter_upwards [ha.eventually_ge_atTop (0 : ℝ)] with k hk
          change ‖(a k : ℂ)‖ ≤ Real.exp (a k)
          rw [Complex.norm_real, Real.norm_of_nonneg hk]
          linarith [Real.add_one_le_exp (a k)])
      q
    have hdiv0 := ((tendsto_exp_pow_div_selfPow d).comp ha).const_mul C
    rw [mul_zero] at hdiv0
    refine squeeze_zero_norm' ?_ hdiv0
    filter_upwards [hbound, ha.eventually selfPow_eventually_ge_one] with k hbk hk1
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    dsimp [Function.comp]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hbk (by linarith)

/-- `2π`-periodicity of `Real.sin` along `x₀ + 2π k` (`k : ℕ`). -/
theorem sin_add_two_pi_nat (x₀ : ℝ) (k : ℕ) :
    Real.sin (x₀ + 2 * Real.pi * (k : ℝ)) = Real.sin x₀ := by
  have h := Real.sin_periodic.nat_mul k x₀
  simpa [mul_comm] using h

/-- **Periodic-Plus-Asymptotic Multivariate Polynomial Vanishing for `Real.sin`:**
If `s : Fin r → ℝ → ℂ` satisfies `TendstoZeroImpliesZero` along every progression
`x_k = x₀ + 2π k` (`x₀ > 1`), then any polynomial `P ∈ ℂ[X_0, ..., X_r]` vanishing on
`(sin x, s_0(x), ..., s_{r-1}(x))` for all `x > 1` is identically zero. -/
theorem mvPoly_eq_zero_of_sin_periodic_and_asymptotic {r : ℕ} (s : Fin r → ℝ → ℂ)
    (hs : ∀ x₀ : ℝ, 1 < x₀ →
      TendstoZeroImpliesZero (fun i k => s i (x₀ + 2 * Real.pi * (k : ℝ))))
    (P : MvPolynomial (Fin (r + 1)) ℂ)
    (hP : ∀ x : ℝ, 1 < x →
      MvPolynomial.eval (Fin.cons (Real.sin x : ℂ) (fun i => s i x)) P = 0) :
    P = 0 := by
  let Q : Polynomial (MvPolynomial (Fin r) ℂ) := MvPolynomial.finSuccEquiv ℂ r P
  have hQ_eval_zero : ∀ x₀ : ℝ, 1 < x₀ →
      Polynomial.eval (MvPolynomial.C (Real.sin x₀ : ℂ)) Q = 0 := by
    intro x₀ hx₀
    let ζ : ℂ := (Real.sin x₀ : ℂ)
    apply hs x₀ hx₀ (Polynomial.eval (MvPolynomial.C ζ) Q)
    have hzero : (fun k : ℕ => MvPolynomial.eval
        (fun i => s i (x₀ + 2 * Real.pi * (k : ℝ))) (Polynomial.eval (MvPolynomial.C ζ) Q)) =
        fun _ => 0 := by
      ext k
      have hk_gt1 : 1 < x₀ + 2 * Real.pi * (k : ℝ) := by
        have : 0 ≤ 2 * Real.pi * (k : ℝ) := by positivity
        linarith
      have hhom := Polynomial.hom_eval₂ Q (RingHom.id (MvPolynomial (Fin r) ℂ))
        (MvPolynomial.eval (fun i => s i (x₀ + 2 * Real.pi * (k : ℝ)))) (MvPolynomial.C ζ)
      simp only [RingHom.comp_id, MvPolynomial.eval_C] at hhom
      change (MvPolynomial.eval (fun i => s i (x₀ + 2 * Real.pi * (k : ℝ))))
        (Polynomial.eval₂ (RingHom.id _) (MvPolynomial.C ζ) Q) = 0
      rw [hhom, ← Polynomial.eval_map, ← MvPolynomial.eval_eq_eval_mv_eval']
      dsimp only [ζ]
      rw [← sin_add_two_pi_nat x₀ k]
      exact hP (x₀ + 2 * Real.pi * (k : ℝ)) hk_gt1
    rw [hzero]
    exact tendsto_const_nhds
  let xSeq : Fin (Q.natDegree + 1) → ℝ := fun n => 1 + 1 / ((n.1 : ℝ) + 2)
  let f : Fin (Q.natDegree + 1) → MvPolynomial (Fin r) ℂ :=
    fun n => MvPolynomial.C (Real.sin (xSeq n) : ℂ)
  have hx_gt1 : ∀ n, 1 < xSeq n := by
    intro n
    dsimp [xSeq]
    have : 0 < 1 / ((n.1 : ℝ) + 2) := by positivity
    linarith
  have hx_mem : ∀ n, xSeq n ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    intro n
    refine ⟨by linarith [hx_gt1 n, Real.pi_gt_three], ?_⟩
    dsimp [xSeq]
    have h1 : 1 / ((n.1 : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n.1])
    linarith [Real.pi_gt_three]
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hC : (Real.sin (xSeq a) : ℂ) = (Real.sin (xSeq b) : ℂ) :=
      MvPolynomial.C_injective (Fin r) ℂ hab
    have hsin : Real.sin (xSeq a) = Real.sin (xSeq b) :=
      Complex.ofReal_injective hC
    have hx_eq : xSeq a = xSeq b :=
      Real.strictMonoOn_sin.injOn (hx_mem a) (hx_mem b) hsin
    dsimp [xSeq] at hx_eq
    have hdiv : ((a.1 : ℝ) + 2)⁻¹ = ((b.1 : ℝ) + 2)⁻¹ := by
      have : (1 : ℝ) / ((a.1 : ℝ) + 2) = 1 / ((b.1 : ℝ) + 2) := by linarith
      simpa only [one_div] using this
    have hab_real : (a.1 : ℝ) + 2 = (b.1 : ℝ) + 2 := inv_injective hdiv
    ext
    exact_mod_cast (by linarith : (a.1 : ℝ) = (b.1 : ℝ))
  have hQ_zero : Q = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hf_inj
      (fun n => hQ_eval_zero (xSeq n) (hx_gt1 n)) (by simp)
  exact (MvPolynomial.finSuccEquiv ℂ r).injective (by simpa [Q] using hQ_zero)

/-- Pointwise evaluation of `MvPolynomial.aeval` in a real function algebra `X → ℝ`. -/
theorem aeval_fun_apply_real {ι X : Type*} (f : ι → X → ℝ) (P : MvPolynomial ι ℝ) (x : X) :
    (MvPolynomial.aeval f P) x = MvPolynomial.eval (fun i => f i x) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]
    rfl
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp [map_mul, hp]

/-- Evaluation of `MvPolynomial.map (algebraMap ℝ ℂ) P` on real inputs cast to `ℂ`. -/
theorem eval_map_ofReal {ι : Type*} (v : ι → ℝ) (P : MvPolynomial ι ℝ) :
    MvPolynomial.eval (fun i => (v i : ℂ)) (MvPolynomial.map (algebraMap ℝ ℂ) P) =
      (MvPolynomial.eval v P : ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

/-- **Unconditional Functional Algebraic Independence of `(x, e^{ix}, e^x, x^x)` over `ℂ` on `(0, ∞)`:** -/
theorem algIndep_complex_id_expI_exp_selfPow_Ioi :
    AlgebraicIndependent ℂ
      (![fun x : Set.Ioi (0 : ℝ) => (x.1 : ℂ),
         fun x : Set.Ioi (0 : ℝ) => Complex.exp (Complex.I * (x.1 : ℂ)),
         fun x : Set.Ioi (0 : ℝ) => (Real.exp x.1 : ℂ),
         fun x : Set.Ioi (0 : ℝ) => (selfPow x.1 : ℂ)] : Fin 4 → Set.Ioi (0 : ℝ) → ℂ) := by
  have hdesc : AlgebraicIndependent ℂ
      (Fin.cons (α := fun _ => Set.Ioi (0 : ℝ) → ℂ)
        (fun x : Set.Ioi (0 : ℝ) => Complex.exp (Complex.I * (x.1 : ℂ)))
        (fun i (x : Set.Ioi (0 : ℝ)) => expSelfPowDesc i x.1)) := by
    rw [algebraicIndependent_iff]
    intro P hP
    apply mvPoly_eq_zero_of_periodic_and_asymptotic expSelfPowDesc
      (fun x₀ _ => tendstoZeroImpliesZero_expSelfPowDesc (tendsto_add_two_pi_mul_nat_atTop x₀)) P
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one hx
    have hPx := congrFun hP ⟨x, hx0⟩
    rw [aeval_fun_apply] at hPx
    have hcons :
        (fun i : Fin 4 =>
          Fin.cons (α := fun _ => Set.Ioi (0 : ℝ) → ℂ)
            (fun y : Set.Ioi (0 : ℝ) => Complex.exp (Complex.I * (y.1 : ℂ)))
            (fun j (y : Set.Ioi (0 : ℝ)) => expSelfPowDesc j y.1) i ⟨x, hx0⟩) =
        Fin.cons (Complex.exp (Complex.I * (x : ℂ))) (fun j => expSelfPowDesc j x) := by
      ext i
      refine Fin.cases rfl (fun j => rfl) i
    rwa [hcons] at hPx
  let τ : Fin 4 → Fin 4 := ![3, 0, 2, 1]
  have hτ_inj : Function.Injective τ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> revert hab <;> decide
  have hcomp := hdesc.comp τ hτ_inj
  have heq :
      (Fin.cons (α := fun _ => Set.Ioi (0 : ℝ) → ℂ)
        (fun x : Set.Ioi (0 : ℝ) => Complex.exp (Complex.I * (x.1 : ℂ)))
        (fun i (x : Set.Ioi (0 : ℝ)) => expSelfPowDesc i x.1) ∘ τ) =
      ![fun x : Set.Ioi (0 : ℝ) => (x.1 : ℂ),
        fun x : Set.Ioi (0 : ℝ) => Complex.exp (Complex.I * (x.1 : ℂ)),
        fun x : Set.Ioi (0 : ℝ) => (Real.exp x.1 : ℂ),
        fun x : Set.Ioi (0 : ℝ) => (selfPow x.1 : ℂ)] := by
    ext i x
    fin_cases i <;> rfl
  rwa [heq] at hcomp

/-- **Unconditional Functional Algebraic Independence of `(x, e^{ix}, e^x, x^x)` over `ℂ` on `ℝ`:** -/
theorem algIndep_complex_id_expI_exp_selfPow :
    AlgebraicIndependent ℂ
      (![fun x : ℝ => (x : ℂ),
         fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)),
         fun x : ℝ => (Real.exp x : ℂ),
         fun x : ℝ => (selfPow x : ℂ)] : Fin 4 → ℝ → ℂ) := by
  rw [algebraicIndependent_iff]
  intro P hP
  apply (algebraicIndependent_iff.mp algIndep_complex_id_expI_exp_selfPow_Ioi) P
  ext x
  have hPx := congrFun hP x.1
  rw [aeval_fun_apply, Pi.zero_apply] at hPx ⊢
  have hv :
      (fun i : Fin 4 =>
        (![fun y : Set.Ioi (0 : ℝ) => (y.1 : ℂ),
           fun y : Set.Ioi (0 : ℝ) => Complex.exp (Complex.I * (y.1 : ℂ)),
           fun y : Set.Ioi (0 : ℝ) => (Real.exp y.1 : ℂ),
           fun y : Set.Ioi (0 : ℝ) => (selfPow y.1 : ℂ)] :
          Fin 4 → Set.Ioi (0 : ℝ) → ℂ) i x) =
      (fun i : Fin 4 =>
        (![fun y : ℝ => (y : ℂ),
           fun y : ℝ => Complex.exp (Complex.I * (y : ℂ)),
           fun y : ℝ => (Real.exp y : ℂ),
           fun y : ℝ => (selfPow y : ℂ)] : Fin 4 → ℝ → ℂ) i x.1) := by
    ext i
    fin_cases i <;> rfl
  rw [hv, hPx]

/-- **Unconditional Functional Algebraic Independence of `(x, e^x, x^x, sin x)` over `ℂ` on `(0, ∞)`:** -/
theorem algIndep_complex_id_exp_selfPow_sin_Ioi :
    AlgebraicIndependent ℂ
      (![fun x : Set.Ioi (0 : ℝ) => (x.1 : ℂ),
         fun x : Set.Ioi (0 : ℝ) => (Real.exp x.1 : ℂ),
         fun x : Set.Ioi (0 : ℝ) => (selfPow x.1 : ℂ),
         fun x : Set.Ioi (0 : ℝ) => (Real.sin x.1 : ℂ)] : Fin 4 → Set.Ioi (0 : ℝ) → ℂ) := by
  have hdesc : AlgebraicIndependent ℂ
      (Fin.cons (α := fun _ => Set.Ioi (0 : ℝ) → ℂ)
        (fun x : Set.Ioi (0 : ℝ) => (Real.sin x.1 : ℂ))
        (fun i (x : Set.Ioi (0 : ℝ)) => expSelfPowDesc i x.1)) := by
    rw [algebraicIndependent_iff]
    intro P hP
    apply mvPoly_eq_zero_of_sin_periodic_and_asymptotic expSelfPowDesc
      (fun x₀ _ => tendstoZeroImpliesZero_expSelfPowDesc (tendsto_add_two_pi_mul_nat_atTop x₀)) P
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one hx
    have hPx := congrFun hP ⟨x, hx0⟩
    rw [aeval_fun_apply] at hPx
    have hcons :
        (fun i : Fin 4 =>
          Fin.cons (α := fun _ => Set.Ioi (0 : ℝ) → ℂ)
            (fun y : Set.Ioi (0 : ℝ) => (Real.sin y.1 : ℂ))
            (fun j (y : Set.Ioi (0 : ℝ)) => expSelfPowDesc j y.1) i ⟨x, hx0⟩) =
        Fin.cons (Real.sin x : ℂ) (fun j => expSelfPowDesc j x) := by
      ext i
      refine Fin.cases rfl (fun j => rfl) i
    rwa [hcons] at hPx
  let τ : Fin 4 → Fin 4 := ![3, 2, 1, 0]
  have hτ_inj : Function.Injective τ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> revert hab <;> decide
  have hcomp := hdesc.comp τ hτ_inj
  have heq :
      (Fin.cons (α := fun _ => Set.Ioi (0 : ℝ) → ℂ)
        (fun x : Set.Ioi (0 : ℝ) => (Real.sin x.1 : ℂ))
        (fun i (x : Set.Ioi (0 : ℝ)) => expSelfPowDesc i x.1) ∘ τ) =
      ![fun x : Set.Ioi (0 : ℝ) => (x.1 : ℂ),
        fun x : Set.Ioi (0 : ℝ) => (Real.exp x.1 : ℂ),
        fun x : Set.Ioi (0 : ℝ) => (selfPow x.1 : ℂ),
        fun x : Set.Ioi (0 : ℝ) => (Real.sin x.1 : ℂ)] := by
    ext i x
    fin_cases i <;> rfl
  rwa [heq] at hcomp

/-- **Unconditional Functional Algebraic Independence of `(x, e^x, x^x, sin x)` over `ℝ` on `(0, ∞)`:** -/
theorem algIndep_Ioi_id_exp_selfPow_sin :
    AlgebraicIndependent ℝ
      (![fun x : Set.Ioi (0 : ℝ) => x.1,
         fun x : Set.Ioi (0 : ℝ) => Real.exp x.1,
         fun x : Set.Ioi (0 : ℝ) => selfPow x.1,
         fun x : Set.Ioi (0 : ℝ) => Real.sin x.1] : Fin 4 → Set.Ioi (0 : ℝ) → ℝ) := by
  rw [algebraicIndependent_iff]
  intro P hP
  have hmap : MvPolynomial.map (algebraMap ℝ ℂ) P = 0 := by
    apply (algebraicIndependent_iff.mp algIndep_complex_id_exp_selfPow_sin_Ioi)
    ext x
    have hPx := congrFun hP x
    rw [aeval_fun_apply_real, Pi.zero_apply] at hPx
    rw [aeval_fun_apply, Pi.zero_apply]
    have hv :
        (fun i : Fin 4 =>
          (![fun y : Set.Ioi (0 : ℝ) => (y.1 : ℂ),
             fun y : Set.Ioi (0 : ℝ) => (Real.exp y.1 : ℂ),
             fun y : Set.Ioi (0 : ℝ) => (selfPow y.1 : ℂ),
             fun y : Set.Ioi (0 : ℝ) => (Real.sin y.1 : ℂ)] :
            Fin 4 → Set.Ioi (0 : ℝ) → ℂ) i x) =
        fun i : Fin 4 =>
          (((![fun y : Set.Ioi (0 : ℝ) => y.1,
               fun y : Set.Ioi (0 : ℝ) => Real.exp y.1,
               fun y : Set.Ioi (0 : ℝ) => selfPow y.1,
               fun y : Set.Ioi (0 : ℝ) => Real.sin y.1] :
             Fin 4 → Set.Ioi (0 : ℝ) → ℝ) i x : ℝ) : ℂ) := by
      ext i
      fin_cases i <;> rfl
    rw [hv, eval_map_ofReal, hPx, Complex.ofReal_zero]
  exact MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
    (by simpa using hmap)

/-- **Unconditional Functional Algebraic Independence of `(x, e^x, x^x, sin x)` over `ℝ` in `ℝ → ℝ`
(`algIndep_real_id_exp_selfPow_sin`):** -/
theorem algIndep_real_id_exp_selfPow_sin :
    AlgebraicIndependent ℝ (![id, Real.exp, selfPow, Real.sin] : Fin 4 → ℝ → ℝ) := by
  rw [algebraicIndependent_iff]
  intro P hP
  apply (algebraicIndependent_iff.mp algIndep_Ioi_id_exp_selfPow_sin) P
  ext x
  have hPx := congrFun hP x.1
  rw [aeval_fun_apply_real, Pi.zero_apply] at hPx ⊢
  have hv :
      (fun i : Fin 4 =>
        (![fun y : Set.Ioi (0 : ℝ) => y.1,
           fun y : Set.Ioi (0 : ℝ) => Real.exp y.1,
           fun y : Set.Ioi (0 : ℝ) => selfPow y.1,
           fun y : Set.Ioi (0 : ℝ) => Real.sin y.1] :
          Fin 4 → Set.Ioi (0 : ℝ) → ℝ) i x) =
      fun i : Fin 4 => (![id, Real.exp, selfPow, Real.sin] : Fin 4 → ℝ → ℝ) i x.1 := by
    ext i
    fin_cases i <;> rfl
  rw [hv, hPx]

/-- **Transcendence of `x ↦ x ^ x` over `ℝ[x, e^x, sin x]` in `ℝ → ℝ`:**
`selfPow` is transcendental over `Algebra.adjoin ℝ {id, Real.exp, Real.sin}`. -/
theorem transcendental_selfPow_over_id_exp_sin :
    Transcendental (Algebra.adjoin ℝ ({id, Real.exp, Real.sin} : Set (ℝ → ℝ))) selfPow := by
  let s : Set (Fin 4) := {0, 1, 3}
  have hi : (2 : Fin 4) ∉ s := by
    simp [s]
  have htrans := algIndep_real_id_exp_selfPow_sin.transcendental_adjoin (s := s) (i := 2) hi
  have himg : (![id, Real.exp, selfPow, Real.sin] : Fin 4 → ℝ → ℝ) '' s =
      ({id, Real.exp, Real.sin} : Set (ℝ → ℝ)) := by
    ext f
    simp only [s, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl | rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, Or.inl rfl, rfl⟩
      · exact ⟨1, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨3, Or.inr (Or.inr rfl), rfl⟩
  change Transcendental (Algebra.adjoin ℝ ((![id, Real.exp, selfPow, Real.sin] : Fin 4 → ℝ → ℝ) '' s))
    selfPow at htrans
  rw [himg] at htrans
  exact htrans

/-- **Transcendence of `x ↦ x ^ x` over `ℝ[x, e^x, sin x]` on `(0, ∞)`:** -/
theorem transcendental_selfPow_over_id_exp_sin_Ioi :
    Transcendental
      (Algebra.adjoin ℝ
        ({fun x : Set.Ioi (0 : ℝ) => x.1,
          fun x : Set.Ioi (0 : ℝ) => Real.exp x.1,
          fun x : Set.Ioi (0 : ℝ) => Real.sin x.1} : Set (Set.Ioi (0 : ℝ) → ℝ)))
      (fun x : Set.Ioi (0 : ℝ) => selfPow x.1) := by
  let F : Fin 4 → Set.Ioi (0 : ℝ) → ℝ :=
    ![fun x : Set.Ioi (0 : ℝ) => x.1,
      fun x : Set.Ioi (0 : ℝ) => Real.exp x.1,
      fun x : Set.Ioi (0 : ℝ) => selfPow x.1,
      fun x : Set.Ioi (0 : ℝ) => Real.sin x.1]
  let s : Set (Fin 4) := {0, 1, 3}
  have hi : (2 : Fin 4) ∉ s := by
    simp [s]
  have htrans := algIndep_Ioi_id_exp_selfPow_sin.transcendental_adjoin (s := s) (i := 2) hi
  have himg : F '' s =
      ({fun x : Set.Ioi (0 : ℝ) => x.1,
        fun x : Set.Ioi (0 : ℝ) => Real.exp x.1,
        fun x : Set.Ioi (0 : ℝ) => Real.sin x.1} : Set (Set.Ioi (0 : ℝ) → ℝ)) := by
    ext f
    simp only [s, F, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl | rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, Or.inl rfl, rfl⟩
      · exact ⟨1, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨3, Or.inr (Or.inr rfl), rfl⟩
  change Transcendental (Algebra.adjoin ℝ (F '' s)) (fun x : Set.Ioi (0 : ℝ) => selfPow x.1) at htrans
  rw [himg] at htrans
  exact htrans

/-! ## Section 2: Unconditional Non-Holonomicity of `x ↦ x ^ x` on `(0, ∞)` -/

/-- Exact derivative of `selfPow x = x ^ x` on `(0, ∞)`:
`HasDerivAt selfPow ((Real.log x + 1) * selfPow x) x`. -/
theorem hasDerivAt_selfPow {x : ℝ} (hx : 0 < x) :
    HasDerivAt selfPow ((Real.log x + 1) * selfPow x) x := by
  have hlog : HasDerivAt (fun y : ℝ => Real.log y * y) (Real.log x + 1) x := by
    have h1 := (Real.hasDerivAt_log hx.ne').mul (hasDerivAt_id' x)
    convert h1 using 1
    rw [inv_mul_cancel₀ hx.ne', mul_one, add_comm]
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (Real.log y * y))
      ((Real.log x + 1) * selfPow x) x := by
    have h2 := hlog.exp
    convert h2 using 1
    rw [selfPow_eq_exp_log_mul hx, mul_comm]
  refine hexp.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with y hy
  exact selfPow_eq_exp_log_mul hy

/-- `deriv selfPow x = (Real.log x + 1) * selfPow x` for all `x > 0`. -/
theorem deriv_selfPow {x : ℝ} (hx : 0 < x) :
    deriv selfPow x = (Real.log x + 1) * selfPow x :=
  (hasDerivAt_selfPow hx).deriv

/-- Derivative of `y ↦ p.eval (y⁻¹)` on `(0, ∞)` for any `p : ℝ[X]`. -/
theorem hasDerivAt_poly_eval_inv (p : Polynomial ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => p.eval (y⁻¹))
      ((-Polynomial.X ^ 2 * p.derivative).eval (x⁻¹)) x := by
  have hcomp : HasDerivAt (fun y : ℝ => p.eval (y⁻¹))
      (p.derivative.eval (x⁻¹) * -(x ^ 2)⁻¹) x :=
    (p.hasDerivAt (x⁻¹)).comp x (hasDerivAt_inv hx.ne')
  convert hcomp using 1
  rw [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_X, inv_pow]
  ring

/-- Derivative of `y ↦ (Real.log y + 1) ^ k` on `(0, ∞)`. -/
theorem hasDerivAt_log_add_one_pow (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (Real.log y + 1) ^ k)
      ((k : ℝ) * x⁻¹ * (Real.log x + 1) ^ (k - 1)) x := by
  have hlog1 : HasDerivAt (fun y : ℝ => Real.log y + 1) (x⁻¹) x := by
    simpa using (Real.hasDerivAt_log hx.ne').add_const (1 : ℝ)
  have hpow := hlog1.pow k
  convert hpow using 1
  ring

/-- Inductive class of subleading logarithmic-inverse-polynomial remainders of degree `< n`
in `Real.log x + 1` with coefficients in `ℝ[x⁻¹]`. -/
inductive IsSubleadingLogInvPoly (n : ℕ) : (ℝ → ℝ) → Prop
  | zero : IsSubleadingLogInvPoly n (fun _ => 0)
  | term (p : Polynomial ℝ) (k : ℕ) (hk : k < n) :
      IsSubleadingLogInvPoly n (fun x => p.eval (x⁻¹) * (Real.log x + 1) ^ k)
  | add {f g : ℝ → ℝ} :
      IsSubleadingLogInvPoly n f → IsSubleadingLogInvPoly n g →
      IsSubleadingLogInvPoly n (fun x => f x + g x)

/-- Monotonicity of `IsSubleadingLogInvPoly` in the degree bound `n ≤ m`. -/
theorem IsSubleadingLogInvPoly.mono {n m : ℕ} {f : ℝ → ℝ}
    (hf : IsSubleadingLogInvPoly n f) (hnm : n ≤ m) :
    IsSubleadingLogInvPoly m f := by
  induction hf with
  | zero => exact .zero
  | term p k hk => exact .term p k (lt_of_lt_of_le hk hnm)
  | add _ _ ih1 ih2 => exact .add ih1 ih2

/-- Multiplication by `Real.log x + 1` maps `IsSubleadingLogInvPoly n` into
`IsSubleadingLogInvPoly (n + 1)`. -/
theorem IsSubleadingLogInvPoly.mul_log_add_one {n : ℕ} {f : ℝ → ℝ}
    (hf : IsSubleadingLogInvPoly n f) :
    IsSubleadingLogInvPoly (n + 1) (fun x => f x * (Real.log x + 1)) := by
  induction hf with
  | zero =>
    have h0 : (fun x : ℝ => (0 : ℝ) * (Real.log x + 1)) = fun _ => 0 := by
      ext x; ring
    rw [h0]
    exact .zero
  | term p k hk =>
    have hterm :
        (fun x : ℝ => p.eval (x⁻¹) * (Real.log x + 1) ^ k * (Real.log x + 1)) =
        fun x : ℝ => p.eval (x⁻¹) * (Real.log x + 1) ^ (k + 1) := by
      ext x; rw [pow_succ, mul_assoc]
    rw [hterm]
    exact .term p (k + 1) (Nat.succ_lt_succ hk)
  | @add f1 f2 _ _ ih1 ih2 =>
    have hadd :
        (fun x : ℝ => (f1 x + f2 x) * (Real.log x + 1)) =
        fun x : ℝ => f1 x * (Real.log x + 1) + f2 x * (Real.log x + 1) := by
      ext x; exact add_mul _ _ _
    rw [hadd]
    exact .add ih1 ih2

/-- Closure of `IsSubleadingLogInvPoly n` under differentiation on `(0, ∞)`. -/
theorem IsSubleadingLogInvPoly.exists_hasDerivAt {n : ℕ} {f : ℝ → ℝ}
    (hf : IsSubleadingLogInvPoly n f) :
    ∃ f' : ℝ → ℝ, IsSubleadingLogInvPoly n f' ∧ ∀ x > 0, HasDerivAt f (f' x) x := by
  induction hf with
  | zero =>
    refine ⟨fun _ => 0, .zero, fun x _ => hasDerivAt_const x 0⟩
  | term p k hk =>
    cases k with
    | zero =>
      refine ⟨fun x => (-Polynomial.X ^ 2 * p.derivative).eval (x⁻¹) * (Real.log x + 1) ^ 0,
        .term (-Polynomial.X ^ 2 * p.derivative) 0 hk, fun x hx => ?_⟩
      have h1 := (hasDerivAt_poly_eval_inv p hx).mul_const ((Real.log x + 1) ^ 0)
      simpa using h1
    | succ k =>
      let p1 : Polynomial ℝ := -Polynomial.X ^ 2 * p.derivative
      let p2 : Polynomial ℝ := Polynomial.C ((k + 1 : ℕ) : ℝ) * Polynomial.X * p
      refine ⟨fun x => p1.eval (x⁻¹) * (Real.log x + 1) ^ (k + 1) +
          p2.eval (x⁻¹) * (Real.log x + 1) ^ k,
        .add (.term p1 (k + 1) hk) (.term p2 k (Nat.lt_of_succ_lt hk)), fun x hx => ?_⟩
      have h1 := hasDerivAt_poly_eval_inv p hx
      have h2 := hasDerivAt_log_add_one_pow (k + 1) hx
      have hmul := h1.mul h2
      convert hmul using 1
      dsimp [p1, p2]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
  | add _ _ ih1 ih2 =>
    rcases ih1 with ⟨f1', hf1', hderiv1⟩
    rcases ih2 with ⟨f2', hf2', hderiv2⟩
    refine ⟨fun x => f1' x + f2' x, .add hf1' hf2', fun x hx => (hderiv1 x hx).add (hderiv2 x hx)⟩

/-- Ratio `(Real.log x + 1) / Real.log x → 1` as `x → +∞`. -/
theorem tendsto_log_add_one_div_log :
    Tendsto (fun x : ℝ => (Real.log x + 1) / Real.log x) atTop (nhds 1) := by
  have hinv : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have h1 : Tendsto (fun x : ℝ => 1 + (Real.log x)⁻¹) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add hinv
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  rw [add_div, div_self hlog, one_div]

/-- Every subleading remainder `R` satisfying `IsSubleadingLogInvPoly n R` is `o((Real.log x)^n)`
as `x → +∞`: `R x / (Real.log x) ^ n → 0`. -/
theorem IsSubleadingLogInvPoly.tendsto_div_log_pow_zero {n : ℕ} {f : ℝ → ℝ}
    (hf : IsSubleadingLogInvPoly n f) :
    Tendsto (fun x : ℝ => f x / (Real.log x) ^ n) atTop (nhds 0) := by
  induction hf with
  | zero =>
    have h0 : (fun x : ℝ => (0 : ℝ) / (Real.log x) ^ n) = fun _ => 0 := by
      ext x; simp
    rw [h0]
    exact tendsto_const_nhds
  | term p k hk =>
    have hp : Tendsto (fun x : ℝ => p.eval (x⁻¹)) atTop (nhds (p.eval 0)) :=
      (p.continuous.tendsto 0).comp tendsto_inv_atTop_zero
    have hrat : Tendsto (fun x : ℝ => ((Real.log x + 1) / Real.log x) ^ k) atTop (nhds (1 ^ k)) :=
      tendsto_log_add_one_div_log.pow k
    have hlog_pow : Tendsto (fun x : ℝ => ((Real.log x) ^ (n - k))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hk)).comp Real.tendsto_log_atTop)
    have hprod := (hp.mul hrat).mul hlog_pow
    rw [one_pow, mul_one, mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    have hpow_split : (Real.log x) ^ n = (Real.log x) ^ k * (Real.log x) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk.le]
    rw [div_pow, hpow_split]
    field_simp [hlog]
  | add _ _ ih1 ih2 =>
    have hsum := ih1.add ih2
    rw [add_zero] at hsum
    refine hsum.congr fun x => ?_
    rw [← add_div]

/-- **Inductive `n`-th Derivative Expansion for `selfPow` on `(0, ∞)`:**
For every `n : ℕ`, there exists `R_n` in `IsSubleadingLogInvPoly n` such that for all `x > 0`,
`iteratedDeriv n selfPow x = ((Real.log x + 1) ^ n + R_n x) * selfPow x`. -/
theorem exists_iteratedDeriv_selfPow_subleading (n : ℕ) :
    ∃ R : ℝ → ℝ, IsSubleadingLogInvPoly n R ∧
      ∀ x > 0, iteratedDeriv n selfPow x = ((Real.log x + 1) ^ n + R x) * selfPow x := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, .zero, fun x _ => ?_⟩
    simp [iteratedDeriv_zero]
  | succ n ih =>
    rcases ih with ⟨R, hR_sub, hR_eq⟩
    rcases hR_sub.exists_hasDerivAt with ⟨R', hR'_sub, hR'_deriv⟩
    let Lderiv : ℝ → ℝ :=
      fun x => (Polynomial.C (n : ℝ) * Polynomial.X).eval (x⁻¹) * (Real.log x + 1) ^ (n - 1)
    have hLderiv_sub : IsSubleadingLogInvPoly (n + 1) Lderiv := by
      refine .term (Polynomial.C (n : ℝ) * Polynomial.X) (n - 1) ?_
      omega
    have hLderiv_hasDeriv : ∀ x > 0,
        HasDerivAt (fun y : ℝ => (Real.log y + 1) ^ n) (Lderiv x) x := by
      intro x hx
      have h := hasDerivAt_log_add_one_pow n hx
      convert h using 1
      dsimp [Lderiv]
      simp [Polynomial.eval_mul, Polynomial.eval_X]
    let R_next : ℝ → ℝ := fun x => (Lderiv x + R' x) + R x * (Real.log x + 1)
    have hR_next_sub : IsSubleadingLogInvPoly (n + 1) R_next :=
      .add (.add hLderiv_sub (hR'_sub.mono (Nat.le_succ n))) hR_sub.mul_log_add_one
    refine ⟨R_next, hR_next_sub, fun x hx => ?_⟩
    rw [iteratedDeriv_succ]
    have hA_deriv : HasDerivAt (fun y : ℝ => (Real.log y + 1) ^ n + R y)
        (Lderiv x + R' x) x :=
      (hLderiv_hasDeriv x hx).add (hR'_deriv x hx)
    have hprod_deriv : HasDerivAt (fun y : ℝ => ((Real.log y + 1) ^ n + R y) * selfPow y)
        (((Real.log x + 1) ^ (n + 1) + R_next x) * selfPow x) x := by
      have hm := hA_deriv.mul (hasDerivAt_selfPow hx)
      convert hm using 1
      dsimp [R_next]
      rw [pow_succ]
      ring
    have hcongr : HasDerivAt (iteratedDeriv n selfPow)
        (((Real.log x + 1) ^ (n + 1) + R_next x) * selfPow x) x := by
      refine hprod_deriv.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hx] with y hy
      exact hR_eq y hy
    exact hcongr.deriv

/-- **Explicit Asymptotic Decomposition of `iteratedDeriv n selfPow` on `(0, ∞)`:**
For every `n : ℕ`, there exists `R : ℝ → ℝ` with `R x / (Real.log x) ^ n → 0` as `x → +∞`
such that `iteratedDeriv n selfPow x = ((Real.log x + 1) ^ n + R x) * (x ^ x)` for all `x > 0`. -/
theorem exists_iteratedDeriv_selfPow_decomp (n : ℕ) :
    ∃ R : ℝ → ℝ,
      Tendsto (fun x : ℝ => R x / (Real.log x) ^ n) atTop (nhds 0) ∧
      ∀ x > 0, iteratedDeriv n selfPow x = ((Real.log x + 1) ^ n + R x) * (x ^ x) := by
  rcases exists_iteratedDeriv_selfPow_subleading n with ⟨R, hR_sub, hR_eq⟩
  exact ⟨R, hR_sub.tendsto_div_log_pow_zero, hR_eq⟩

/-- **Principal Asymptotic Equivalent of `iteratedDeriv n selfPow` as `x → +∞`:**
For every `n : ℕ`, `iteratedDeriv n selfPow x / ((Real.log x) ^ n * selfPow x) → 1` as `x → +∞`. -/
theorem tendsto_iteratedDeriv_selfPow_div_log_pow_mul_selfPow (n : ℕ) :
    Tendsto (fun x : ℝ => iteratedDeriv n selfPow x / ((Real.log x) ^ n * selfPow x))
      atTop (nhds 1) := by
  rcases exists_iteratedDeriv_selfPow_decomp n with ⟨R, hR_tendsto, hR_eq⟩
  have hmain : Tendsto (fun x : ℝ => ((Real.log x + 1) / Real.log x) ^ n + R x / (Real.log x) ^ n)
      atTop (nhds (1 ^ n + 0)) :=
    (tendsto_log_add_one_div_log.pow n).add hR_tendsto
  rw [one_pow, add_zero] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hsp : selfPow x ≠ 0 := selfPow_ne_zero hx0
  rw [hR_eq x hx0, ← selfPow_apply, mul_div_mul_right _ _ hsp, div_pow, add_div]

/-- Finite sum of real functions tending to `0` at `atTop` tends to `0`. -/
theorem tendsto_finset_sum_zero_real {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (nhds 0)) :
    Tendsto (fun x => ∑ a ∈ s, f a x) atTop (nhds 0) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- For any polynomial `Q : ℝ[X]`, `Q.eval x / x ^ Q.natDegree → Q.leadingCoeff` as `x → +∞`. -/
theorem tendsto_poly_eval_div_pow_natDegree (Q : Polynomial ℝ) :
    Tendsto (fun x : ℝ => Q.eval x / x ^ Q.natDegree) atTop (nhds Q.leadingCoeff) := by
  let D := Q.natDegree
  have hlow : ∀ k ∈ Finset.range D,
      Tendsto (fun x : ℝ => Q.coeff k * x ^ k / x ^ D) atTop (nhds 0) := by
    intro k hk
    have hkD : k < D := Finset.mem_range.mp hk
    have hinv : Tendsto (fun x : ℝ => (x ^ (D - k))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hkD))
    have hmul := hinv.const_mul (Q.coeff k)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx_ne : x ≠ 0 := hx.ne'
    have hpow : x ^ D = x ^ k * x ^ (D - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkD.le]
    rw [hpow]
    field_simp [hx_ne]
  have hsum := (tendsto_finset_sum_zero_real (Finset.range D) _ hlow).add
    (tendsto_const_nhds (x := Q.leadingCoeff))
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hx_ne : x ≠ 0 := hx.ne'
  have hpow_ne : x ^ D ≠ 0 := pow_ne_zero D hx_ne
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_div, Finset.sum_div,
    Polynomial.coeff_natDegree, mul_div_cancel_right₀ _ hpow_ne]

/-- **Lexicographic `(deg(P_j), j)` Asymptotic Dominance & Unconditional Non-Holonomicity of `selfPow`:**
If `P : ℕ → ℝ[X]` satisfies `∑ j ∈ Finset.range r, (P j).eval x * iteratedDeriv j selfPow x = 0`
eventually as `x → +∞` (in particular, if it holds for all `x > 0`), then `P j = 0` for all `j < r`. -/
theorem selfPow_nonholonomic_eventually (r : ℕ) (P : ℕ → Polynomial ℝ)
    (hODE : ∀ᶠ x in atTop, ∑ j ∈ Finset.range r, (P j).eval x * iteratedDeriv j selfPow x = 0) :
    ∀ j < r, P j = 0 := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨j₀, hj₀_lt, hPj₀_ne⟩
  let S : Finset ℕ := (Finset.range r).filter (fun j => P j ≠ 0)
  have hj₀_S : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj₀_lt, hPj₀_ne⟩
  have hS_nonempty : S.Nonempty := ⟨j₀, hj₀_S⟩
  let d_max : ℕ := S.sup (fun j => (P j).natDegree)
  obtain ⟨j₁, hj₁_S, hdeg₁⟩ := Finset.exists_mem_eq_sup S hS_nonempty (fun j => (P j).natDegree)
  let S_top : Finset ℕ := S.filter (fun j => (P j).natDegree = d_max)
  have hj₁_top : j₁ ∈ S_top := Finset.mem_filter.mpr ⟨hj₁_S, hdeg₁.symm⟩
  have hS_top_nonempty : S_top.Nonempty := ⟨j₁, hj₁_top⟩
  let j_max : ℕ := S_top.max' hS_top_nonempty
  have hj_max_top : j_max ∈ S_top := Finset.max'_mem S_top hS_top_nonempty
  have hj_max_S : j_max ∈ S := (Finset.mem_filter.mp hj_max_top).1
  have hdeg_jmax : (P j_max).natDegree = d_max := (Finset.mem_filter.mp hj_max_top).2
  have hj_max_range : j_max ∈ Finset.range r := (Finset.mem_filter.mp hj_max_S).1
  have hP_jmax_ne : P j_max ≠ 0 := (Finset.mem_filter.mp hj_max_S).2
  let W : ℝ → ℝ := fun x => x ^ d_max * (Real.log x) ^ j_max * selfPow x
  let term : ℕ → ℝ → ℝ := fun j x => (P j).eval x * iteratedDeriv j selfPow x / W x
  have hterm_jmax : Tendsto (term j_max) atTop (nhds (P j_max).leadingCoeff) := by
    have h1 := tendsto_poly_eval_div_pow_natDegree (P j_max)
    rw [hdeg_jmax] at h1
    have h2 := tendsto_iteratedDeriv_selfPow_div_log_pow_mul_selfPow j_max
    have hmul := h1.mul h2
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    dsimp [term, W]
    ring
  have hterm_other : ∀ j ∈ (Finset.range r).erase j_max,
      Tendsto (term j) atTop (nhds 0) := by
    intro j hj_erase
    have hj_ne : j ≠ j_max := (Finset.mem_erase.mp hj_erase).1
    have hj_range : j ∈ Finset.range r := (Finset.mem_erase.mp hj_erase).2
    by_cases hPj : P j = 0
    · have h0 : term j = fun _ => 0 := by
        ext x; simp [term, hPj]
      rw [h0]
      exact tendsto_const_nhds
    · have hj_S : j ∈ S := Finset.mem_filter.mpr ⟨hj_range, hPj⟩
      by_cases hdeg_eq : (P j).natDegree = d_max
      · have hj_top : j ∈ S_top := Finset.mem_filter.mpr ⟨hj_S, hdeg_eq⟩
        have hj_le : j ≤ j_max := Finset.le_max' S_top j hj_top
        have hj_lt : j < j_max := lt_of_le_of_ne hj_le hj_ne
        have h1 := tendsto_poly_eval_div_pow_natDegree (P j)
        rw [hdeg_eq] at h1
        have h2 := tendsto_iteratedDeriv_selfPow_div_log_pow_mul_selfPow j
        have h3 : Tendsto (fun x : ℝ => ((Real.log x) ^ (j_max - j))⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp
            ((tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hj_lt)).comp Real.tendsto_log_atTop)
        have hmul := (h1.mul h2).mul h3
        rw [mul_one, mul_zero] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
        have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
        have hpow : (Real.log x) ^ j_max = (Real.log x) ^ j * (Real.log x) ^ (j_max - j) := by
          rw [← pow_add, Nat.add_sub_of_le hj_lt.le]
        dsimp [term, W]
        rw [hpow]
        field_simp [hlog]
      · have hdeg_le' : (P j).natDegree ≤ d_max :=
          Finset.le_sup (f := fun k => (P k).natDegree) hj_S
        have hdeg_lt : (P j).natDegree < d_max := lt_of_le_of_ne hdeg_le' hdeg_eq
        have h1 := tendsto_poly_eval_div_pow_natDegree (P j)
        have h2 := tendsto_iteratedDeriv_selfPow_div_log_pow_mul_selfPow j
        have h3 : Tendsto (fun x : ℝ =>
            (Real.log x) ^ j / (x ^ (d_max - (P j).natDegree) * (Real.log x) ^ j_max))
            atTop (nhds 0) := by
          refine squeeze_zero' ?_ ?_ (tendsto_log_pow_div_id j)
          · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
            have hx0 : 0 ≤ x := by linarith
            have hlog0 : 0 ≤ Real.log x := (Real.log_pos hx).le
            positivity
          · filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
            have hx1 : 1 ≤ x := le_trans (Real.one_le_exp zero_le_one) hx
            have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
            have hlog1 : 1 ≤ Real.log x := by
              rw [← Real.log_exp 1]
              exact Real.log_le_log (Real.exp_pos 1) hx
            have hpow_x : x ≤ x ^ (d_max - (P j).natDegree) := by
              simpa using pow_le_pow_right₀ hx1 (Nat.sub_pos_of_lt hdeg_lt)
            have hpow_log : 1 ≤ (Real.log x) ^ j_max := one_le_pow₀ hlog1
            have hden : x ≤ x ^ (d_max - (P j).natDegree) * (Real.log x) ^ j_max :=
              le_trans hpow_x (le_mul_of_one_le_right (by positivity) hpow_log)
            exact div_le_div_of_nonneg_left (pow_nonneg (by linarith) j) hx_pos hden
        have hmul := (h1.mul h2).mul h3
        rw [mul_one, mul_zero] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
        have hx_ne : x ≠ 0 := (lt_trans zero_lt_one hx).ne'
        have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
        have hpow_x : x ^ d_max = x ^ (P j).natDegree * x ^ (d_max - (P j).natDegree) := by
          rw [← pow_add, Nat.add_sub_of_le hdeg_lt.le]
        dsimp [term, W]
        rw [hpow_x]
        field_simp [hx_ne, hlog]
  have hsum_tendsto :
      Tendsto (fun x : ℝ => ∑ j ∈ Finset.range r, term j x) atTop
        (nhds (P j_max).leadingCoeff) := by
    have hsplit := hterm_jmax.add
      (tendsto_finset_sum_zero_real ((Finset.range r).erase j_max) term hterm_other)
    rw [add_zero] at hsplit
    refine hsplit.congr fun x => ?_
    exact Finset.add_sum_erase (Finset.range r) (fun j => term j x) hj_max_range
  have hsum_zero :
      Tendsto (fun x : ℝ => ∑ j ∈ Finset.range r, term j x) atTop (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hODE] with x hx
    dsimp [term]
    rw [← Finset.sum_div, hx, zero_div]
  have hlead_zero : (P j_max).leadingCoeff = 0 :=
    tendsto_nhds_unique hsum_tendsto hsum_zero
  exact hP_jmax_ne (Polynomial.leadingCoeff_eq_zero.mp hlead_zero)

/-- **Unconditional Non-Holonomicity of `selfPow (x) = x ^ x` on `(0, ∞)` (`selfPow_nonholonomic_Ioi`):**
`selfPow` satisfies NO nontrivial linear ODE `∑_{j=0}^{r-1} P_j(x) (selfPow)^{(j)}(x) = 0`
on `(0, ∞)` with polynomial coefficients `P_j ∈ ℝ[X]`. -/
theorem selfPow_nonholonomic_Ioi (r : ℕ) (P : ℕ → Polynomial ℝ)
    (hODE : ∀ x > 0, ∑ j ∈ Finset.range r, (P j).eval x * iteratedDeriv j selfPow x = 0) :
    ∀ j < r, P j = 0 := by
  refine selfPow_nonholonomic_eventually r P ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact hODE x hx

/-- Predicate stating that `f : ℝ → ℝ` satisfies a nontrivial linear ODE of order `≤ r`
with polynomial coefficients `P_0, ..., P_r ∈ ℝ[X]` on `(0, ∞)`. -/
def SatisfiesPolynomialLinearODEOnIoi (f : ℝ → ℝ) : Prop :=
  ∃ (r : ℕ) (P : ℕ → Polynomial ℝ),
    (∃ j ≤ r, P j ≠ 0) ∧
    ∀ x > 0, ∑ j ∈ Finset.range (r + 1), (P j).eval x * iteratedDeriv j f x = 0

/-- **Unconditional Non-Holonomicity Theorem (`not_satisfiesPolynomialLinearODEOnIoi_selfPow`):**
`selfPow (x) = x ^ x` is non-holonomic on `(0, ∞)`. -/
theorem not_satisfiesPolynomialLinearODEOnIoi_selfPow :
    ¬ SatisfiesPolynomialLinearODEOnIoi selfPow := by
  rintro ⟨r, P, ⟨j, hj_le, hPj_ne⟩, hODE⟩
  exact hPj_ne (selfPow_nonholonomic_Ioi (r + 1) P hODE j (Nat.lt_succ_of_le hj_le))

/-! ## Section 3: General Transcendental-Base Six-Exponentials 4-Element Theorem (`∀ Transcendental ℚ b, 1 < b`) -/

/-- Lifting `Transcendental ℚ b` from `ℝ` to `ℂ`. -/
theorem transcendental_ofReal_of_transcendental {b : ℝ} (hb : Transcendental ℚ b) :
    Transcendental ℚ (b : ℂ) := by
  intro ⟨p, hp_ne, hp_eval⟩
  apply hb
  refine ⟨p, hp_ne, ?_⟩
  have h : ((Polynomial.aeval b p : ℝ) : ℂ) = Polynomial.aeval (b : ℂ) p :=
    (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) b p).symm
  exact Complex.ofReal_eq_zero.mp (h.trans hp_eval)

/-- Shifted self-power family `selfPowShift b m = b ^ (b ^ m)` (`m : ℤ`). -/
noncomputable def selfPowShift (b : ℝ) (m : ℤ) : ℝ :=
  b ^ (b ^ m)

/-- At `m = 1`, `selfPowShift b 1 = b ^ b`. -/
theorem selfPowShift_one (b : ℝ) : selfPowShift b 1 = b ^ b := by
  unfold selfPowShift
  rw [zpow_one]

/-- For natural `k : ℕ`, `selfPowShift b (k : ℤ) = b ^ (b ^ k)`. -/
theorem selfPowShift_natCast (b : ℝ) (k : ℕ) :
    selfPowShift b (k : ℤ) = b ^ (b ^ k) := by
  unfold selfPowShift
  rw [zpow_natCast]

/-- Row triple `![1, b, b^2]` in `ℂ` for any real base `b`. -/
noncomputable def rowBaseSq (b : ℝ) : Fin 3 → ℂ :=
  ![(1 : ℂ), (b : ℂ), ((b ^ (2 : ℕ) : ℝ) : ℂ)]

/-- Shifted column pair `![b^m * log b, b^(m+1) * log b]` in `ℂ`. -/
noncomputable def colBaseShift (b : ℝ) (m : ℤ) : Fin 2 → ℂ :=
  ![((b ^ m * Real.log b : ℝ) : ℂ),
    ((b ^ (m + 1) * Real.log b : ℝ) : ℂ)]

/-- `ℚ`-linear independence of `rowBaseSq b = ![1, b, b^2]` for any transcendental real `b`. -/
theorem linIndep_rowBaseSq {b : ℝ} (hb : Transcendental ℚ b) :
    LinearIndependent ℚ (rowBaseSq b) := by
  have h3 := PiTower.PiTowerTrdegTwo.linearIndependent_pow_of_transcendental
    (transcendental_ofReal_of_transcendental hb) 3
  convert h3 using 1
  ext j
  fin_cases j
  · simp [rowBaseSq]
  · simp [rowBaseSq]
  · simp [rowBaseSq, Complex.ofReal_pow]

/-- `ℚ`-linear independence of `colBaseShift b m = ![b^m log b, b^(m+1) log b]` for any
transcendental real `b > 1` and `m : ℤ`. -/
theorem linIndep_colBaseShift {b : ℝ} (hb1 : 1 < b) (hb : Transcendental ℚ b) (m : ℤ) :
    LinearIndependent ℚ (colBaseShift b m) := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb1
  have hb_ne : b ≠ 0 := hb0.ne'
  have hlog_ne : Real.log b ≠ 0 := (Real.log_pos hb1).ne'
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum_C : (((g 0 : ℝ) * (b ^ m * Real.log b) +
      (g 1 : ℝ) * (b ^ (m + 1) * Real.log b) : ℝ) : ℂ) = 0 := by
    simpa [colBaseShift, Fin.sum_univ_two, Rat.smul_def] using hg
  have hsum_R : ((g 0 : ℝ) + (g 1 : ℝ) * b) * (b ^ m * Real.log b) = 0 := by
    have h1 := Complex.ofReal_eq_zero.mp hsum_C
    have hz : b ^ (m + 1) = b ^ m * b := zpow_add_one₀ hb_ne m
    rw [hz] at h1
    linarith
  have hfac_ne : b ^ m * Real.log b ≠ 0 :=
    mul_ne_zero (zpow_ne_zero m hb_ne) hlog_ne
  have hlin : (g 0 : ℝ) + (g 1 : ℝ) * b = 0 :=
    (mul_eq_zero.mp hsum_R).resolve_right hfac_ne
  have hg1 : g 1 = 0 := by
    by_contra hg1_ne
    apply hb.irrational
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

/-- Complex exponential bridge `exp ((log b * t : ℝ) : ℂ) = ((b ^ t : ℝ) : ℂ)` for `b > 0`. -/
private theorem cexp_log_mul_eq_rpow {b : ℝ} (hb0 : 0 < b) (t : ℝ) :
    Complex.exp (((Real.log b * t : ℝ) : ℂ)) = ((b ^ t : ℝ) : ℂ) := by
  rw [← Complex.ofReal_exp, ← Real.rpow_def_of_pos hb0]

/-- Explicit 6-to-4 collapse on `colBaseShift b m × rowBaseSq b` for `b > 0`:
`exp (colBaseShift b m i * rowBaseSq b j) = selfPowShift b (m + i + j)`. -/
theorem cexp_colBaseShift_mul_rowBaseSq {b : ℝ} (hb0 : 0 < b) (m : ℤ) (i : Fin 2) (j : Fin 3) :
    Complex.exp (colBaseShift b m i * rowBaseSq b j) =
      ((selfPowShift b (m + (i : ℤ) + (j : ℤ)) : ℝ) : ℂ) := by
  unfold selfPowShift
  rw [← cexp_log_mul_eq_rpow hb0]
  congr 1
  have hb_ne : b ≠ 0 := hb0.ne'
  fin_cases i <;> fin_cases j
  · dsimp only [colBaseShift, rowBaseSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    simp only [CharP.cast_eq_zero, add_zero]
    push_cast; ring
  · dsimp only [colBaseShift, rowBaseSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    simp only [CharP.cast_eq_zero, Nat.cast_one, add_zero]
    rw [zpow_add_one₀ hb_ne]
    push_cast; ring
  · dsimp only [colBaseShift, rowBaseSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    simp only [CharP.cast_eq_zero, Nat.cast_ofNat, add_zero]
    have hz : b ^ (m + 2) = b ^ m * b ^ (2 : ℕ) := by
      rw [zpow_add₀ hb_ne, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    rw [hz]
    push_cast; ring
  · dsimp only [colBaseShift, rowBaseSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    simp only [CharP.cast_eq_zero, Nat.cast_one, add_zero]
    push_cast; ring
  · dsimp only [colBaseShift, rowBaseSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    simp only [Nat.cast_one]
    have hz : b ^ (m + 1 + 1) = b ^ (m + 1) * b := zpow_add_one₀ hb_ne (m + 1)
    rw [hz]
    push_cast; ring
  · dsimp only [colBaseShift, rowBaseSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    simp only [Nat.cast_one, Nat.cast_ofNat]
    have hz : b ^ (m + 1 + 2) = b ^ (m + 1) * b ^ (2 : ℕ) := by
      rw [zpow_add₀ hb_ne, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    rw [hz]
    push_cast; ring

/-- **General Transcendental-Base Shifted Six-Exponentials 4-Element Theorem:**
For every real `b > 1` with `Transcendental ℚ b` and every integer shift `m : ℤ`, at least one of
`selfPowShift b m`, `selfPowShift b (m + 1)`, `selfPowShift b (m + 2)`, `selfPowShift b (m + 3)`
is transcendental over `ℚ`. -/
theorem exists_transcendental_selfPowShift_quadruple_of_transcendental {b : ℝ}
    (hb1 : 1 < b) (hb : Transcendental ℚ b) (m : ℤ) :
    Transcendental ℚ (selfPowShift b m) ∨
    Transcendental ℚ (selfPowShift b (m + 1)) ∨
    Transcendental ℚ (selfPowShift b (m + 2)) ∨
    Transcendental ℚ (selfPowShift b (m + 3)) := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb1
  obtain ⟨i, j, htrans⟩ :=
    PiTower.SixExponentials.t1_4a (colBaseShift b m) (rowBaseSq b)
      (linIndep_colBaseShift hb1 hb m) (linIndep_rowBaseSq hb)
  rw [cexp_colBaseShift_mul_rowBaseSq hb0] at htrans
  have hreal := PiTower.transcendental_real_of_ofReal htrans
  fin_cases i <;> fin_cases j
  · left
    simpa using hreal
  · right; left
    simpa using hreal
  · right; right; left
    simpa using hreal
  · right; left
    simpa using hreal
  · right; right; left
    have hidx : m + (1 : ℤ) + (1 : ℤ) = m + 2 := by ring
    simpa [hidx] using hreal
  · right; right; right
    have hidx : m + (1 : ℤ) + (2 : ℤ) = m + 3 := by ring
    simpa [hidx] using hreal

/-- **General Transcendental-Base Six-Exponentials 4-Element Theorem
(`exists_transcendental_selfPow_quadruple_of_transcendental`):**
For ANY real `b > 1` with `Transcendental ℚ b`, at least one of
`{b^b, b^(b^2), b^(b^3), b^(b^4)}` is transcendental over `ℚ`. -/
theorem exists_transcendental_selfPow_quadruple_of_transcendental {b : ℝ}
    (hb1 : 1 < b) (hb : Transcendental ℚ b) :
    Transcendental ℚ (b ^ b) ∨
    Transcendental ℚ (b ^ (b ^ (2 : ℕ))) ∨
    Transcendental ℚ (b ^ (b ^ (3 : ℕ))) ∨
    Transcendental ℚ (b ^ (b ^ (4 : ℕ))) := by
  have h := exists_transcendental_selfPowShift_quadruple_of_transcendental hb1 hb 1
  have h1 : selfPowShift b 1 = b ^ b := selfPowShift_one b
  have h2 : selfPowShift b (1 + 1) = b ^ (b ^ (2 : ℕ)) := by
    simpa using selfPowShift_natCast b 2
  have h3 : selfPowShift b (1 + 2) = b ^ (b ^ (3 : ℕ)) := by
    simpa using selfPowShift_natCast b 3
  have h4 : selfPowShift b (1 + 3) = b ^ (b ^ (4 : ℕ)) := by
    simpa using selfPowShift_natCast b 4
  rwa [h1, h2, h3, h4] at h

/-- Irrationality corollary for `{b^b, b^(b^2), b^(b^3), b^(b^4)}` for any transcendental `b > 1`. -/
theorem exists_irrational_selfPow_quadruple_of_transcendental {b : ℝ}
    (hb1 : 1 < b) (hb : Transcendental ℚ b) :
    Irrational (b ^ b) ∨
    Irrational (b ^ (b ^ (2 : ℕ))) ∨
    Irrational (b ^ (b ^ (3 : ℕ))) ∨
    Irrational (b ^ (b ^ (4 : ℕ))) := by
  rcases exists_transcendental_selfPow_quadruple_of_transcendental hb1 hb with h | h | h | h
  · exact Or.inl h.irrational
  · exact Or.inr (Or.inl h.irrational)
  · exact Or.inr (Or.inr (Or.inl h.irrational))
  · exact Or.inr (Or.inr (Or.inr h.irrational))

/-- **Instantiation 1 (`b = Real.pi`):**
At least one of `{π^π, π^(π^2), π^(π^3), π^(π^4)}` is transcendental over `ℚ`. -/
theorem exists_transcendental_selfPow_quadruple_pi :
    Transcendental ℚ (Real.pi ^ Real.pi) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi ^ (2 : ℕ))) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi ^ (3 : ℕ))) ∨
    Transcendental ℚ (Real.pi ^ (Real.pi ^ (4 : ℕ))) :=
  exists_transcendental_selfPow_quadruple_of_transcendental
    PiTower.one_lt_pi PiTower.transcendental_pi

/-- **Instantiation 2 (`b = Real.exp 1 = e`):**
At least one of `{e^e, e^(e^2), e^(e^3), e^(e^4)}` is transcendental over `ℚ`. -/
theorem exists_transcendental_selfPow_quadruple_exp_one :
    Transcendental ℚ (Real.exp 1 ^ Real.exp 1) ∨
    Transcendental ℚ (Real.exp 1 ^ (Real.exp 1 ^ (2 : ℕ))) ∨
    Transcendental ℚ (Real.exp 1 ^ (Real.exp 1 ^ (3 : ℕ))) ∨
    Transcendental ℚ (Real.exp 1 ^ (Real.exp 1 ^ (4 : ℕ))) :=
  exists_transcendental_selfPow_quadruple_of_transcendental
    (Real.one_lt_exp_iff.mpr one_pos) PiTower.transcendental_exp_one

/-- **Instantiation 3 (`b = Real.exp Real.pi = e^π`):**
At least one of `{(e^π)^(e^π), (e^π)^((e^π)^2), (e^π)^((e^π)^3), (e^π)^((e^π)^4)}`
is transcendental over `ℚ`. -/
theorem exists_transcendental_selfPow_quadruple_exp_pi :
    Transcendental ℚ (Real.exp Real.pi ^ Real.exp Real.pi) ∨
    Transcendental ℚ (Real.exp Real.pi ^ (Real.exp Real.pi ^ (2 : ℕ))) ∨
    Transcendental ℚ (Real.exp Real.pi ^ (Real.exp Real.pi ^ (3 : ℕ))) ∨
    Transcendental ℚ (Real.exp Real.pi ^ (Real.exp Real.pi ^ (4 : ℕ))) :=
  exists_transcendental_selfPow_quadruple_of_transcendental
    (Real.one_lt_exp_iff.mpr Real.pi_pos) PiTower.transcendental_exp_pi

/-- **Instantiation 4 (`b = (2 : ℝ) ^ Real.sqrt 2`, Gelfond–Schneider constant):**
For `b = 2^(√2)`, at least one of `{b^b, b^(b^2), b^(b^3), b^(b^4)}` is transcendental over `ℚ`. -/
theorem exists_transcendental_selfPow_quadruple_two_rpow_sqrt_two :
    Transcendental ℚ (((2 : ℝ) ^ Real.sqrt 2) ^ ((2 : ℝ) ^ Real.sqrt 2)) ∨
    Transcendental ℚ (((2 : ℝ) ^ Real.sqrt 2) ^ (((2 : ℝ) ^ Real.sqrt 2) ^ (2 : ℕ))) ∨
    Transcendental ℚ (((2 : ℝ) ^ Real.sqrt 2) ^ (((2 : ℝ) ^ Real.sqrt 2) ^ (3 : ℕ))) ∨
    Transcendental ℚ (((2 : ℝ) ^ Real.sqrt 2) ^ (((2 : ℝ) ^ Real.sqrt 2) ^ (4 : ℕ))) :=
  exists_transcendental_selfPow_quadruple_of_transcendental
    (Real.one_lt_rpow (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))
    PiTower.MoonshotFourExpAndTowerReductions.transcendental_two_rpow_sqrt_two

/-! ## Section 4: O3 True-Negative & Positive Controls -/

/-- **O3 Control 1a (Algebraic Base `b = 2` Collapse to Integers):**
At the integer base `b = 2 > 1`, the quadruple `{b^b, b^(b^2), b^(b^3), b^(b^4)}`
collapses to the four integers `{2^2, 2^4, 2^8, 2^16} = {4, 16, 256, 65536}`. -/
theorem o3_base_two_selfPow_quadruple_integers :
    (2 : ℝ) ^ (2 : ℝ) = ((4 : ℤ) : ℝ) ∧
    (2 : ℝ) ^ ((2 : ℝ) ^ (2 : ℕ)) = ((16 : ℤ) : ℝ) ∧
    (2 : ℝ) ^ ((2 : ℝ) ^ (3 : ℕ)) = ((256 : ℤ) : ℝ) ∧
    (2 : ℝ) ^ ((2 : ℝ) ^ (4 : ℕ)) = ((65536 : ℤ) : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **O3 Control 1b (Necessity of `Transcendental ℚ b` in `exists_transcendental_selfPow_quadruple_of_transcendental`):**
At `b = 2`, none of `{2^2, 2^(2^2), 2^(2^3), 2^(2^4)}` is transcendental over `ℚ`. -/
theorem o3_base_two_selfPow_quadruple_not_transcendental :
    ¬ (Transcendental ℚ ((2 : ℝ) ^ (2 : ℝ)) ∨
       Transcendental ℚ ((2 : ℝ) ^ ((2 : ℝ) ^ (2 : ℕ))) ∨
       Transcendental ℚ ((2 : ℝ) ^ ((2 : ℝ) ^ (3 : ℕ))) ∨
       Transcendental ℚ ((2 : ℝ) ^ ((2 : ℝ) ^ (4 : ℕ)))) := by
  rcases o3_base_two_selfPow_quadruple_integers with ⟨h1, h2, h3, h4⟩
  rw [h1, h2, h3, h4]
  rintro (ht | ht | ht | ht)
  · exact ht (isAlgebraic_algebraMap (4 : ℚ))
  · exact ht (isAlgebraic_algebraMap (16 : ℚ))
  · exact ht (isAlgebraic_algebraMap (256 : ℚ))
  · exact ht (isAlgebraic_algebraMap (65536 : ℚ))

/-- **O3 Control 2a (`Real.exp` satisfies `y' - y = 0`):**
Unlike `selfPow`, `Real.exp` satisfies the constant-coefficient linear ODE
`deriv Real.exp x - Real.exp x = 0` for all `x : ℝ`. -/
theorem o3_exp_deriv_sub_self (x : ℝ) :
    deriv Real.exp x - Real.exp x = 0 := by
  rw [Real.deriv_exp, sub_self]

/-- **O3 Control 2b (`Real.exp` IS holonomic on `(0, ∞)`):**
`Real.exp` satisfies `SatisfiesPolynomialLinearODEOnIoi Real.exp` via `y' - y = 0`. -/
theorem o3_exp_satisfiesPolynomialLinearODEOnIoi :
    SatisfiesPolynomialLinearODEOnIoi Real.exp := by
  let P : ℕ → Polynomial ℝ := fun j => if j = 0 then -1 else if j = 1 then 1 else 0
  refine ⟨1, P, ⟨1, le_rfl, ?_⟩, fun x _ => ?_⟩
  · dsimp [P]
    exact one_ne_zero
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    dsimp [P]
    simp [iteratedDeriv_zero, iteratedDeriv_one, Real.deriv_exp]

end PiTower.Staging.W5B3PiPiFuncIndep
