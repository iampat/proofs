import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.RingTheory.PowerSeries.Derivative
import PiTower.Verified.ArcsinDenominatorAndS6
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.Real.Irrational
import PiTower.Verified.HolonomyMonodromyIndependence
import PiTower.Verified.HadamardDeterminantBound

/-!
# Formal↔Analytic Taylor Bridge for `cdtComplexH` & Hankel–Gram Determinant Machinery
(`PiTower.Verified.HolonomyTaylorAndHankelBridge`)

Clean-room Lean 4 module connecting the formal power series `Aser`, `Bser`
(`ArcsinDenominatorAndS6`) with the analytic Calegari–Dimitrov–Tang function
`cdtComplexH c w = -(2 * complexArcsin (2 * w) + c) / (1 - 4 * w ^ 2) ^ (1 / 2)`
(`HolonomyMonodromyIndependence`), plus reusable Hankel moment-determinant tools.
No theorem here uses `irrational_pi`, `transcendental_pi` or any other irrationality result on `π`
(checked by a transitive constant-closure scan).

1. **Taylor-series operator** `taylorSeries f = ∑ (iteratedDeriv n f 0 / n!) Xⁿ`: additive,
   multiplicative (Leibniz ⇒ Cauchy product), compatible with powers, finite sums, constants,
   `X`, polynomial evaluation (`taylorSeries_polynomial_eval`) and `deriv`
   (`taylorSeries_deriv`), for germs analytic at `0`.
2. **Formal↔Analytic bridge:**
   - `cdtComplexH_ode_eventually`: `(1 - 4 w²) H_c'(w) = 4 w H_c(w) - 4` near `0`, obtained by
     differentiating the pullback `cos z * H_c (sin z / 2) = -2 z - c` and substituting
     `z = complexArcsin (2 w)`.
   - `ode_homogeneous_unique`: formal ODE uniqueness via the two-step recurrence
     `(n + 1) g_{n+1} = 4 n g_{n-1}`.
   - `cdtComplexH_taylor`: for all `c : ℂ`, `n : ℕ`,
     `iteratedDeriv n (cdtComplexH c) 0 / n! = coeff n Bser - c * coeff n Aser`.
3. **Rational-`c` integrality (`cdtComplexH_pow_taylor_integrality`):** for `c = p / q`, the
   explicit nonzero natural number `q^k * ∏_{i<k} lcm[1..⌊n/(i+1)⌋]` clears the `n`-th Taylor
   coefficient of `∑_{j ≤ k} P_j(w) H_c(w)^j` (`P_j ∈ ℤ[X]`) into `ℤ`, for every `n`.
4. **Hankel–Gram positivity:** `hankel_det_pos_of_continuous_pos_weight`: for a continuous weight
   positive on `[a, b]`, `a < b`, the moment matrix `M i j = ∫ w t^(i+j)` is positive definite
   and `0 < det M`.
5. **Monic column operations & Hadamard:** `hankel_det_eq_monic_poly_gram` (`det` of the Gram
   matrix of `Q_i` monic of degree `i` equals `det M`), `hankel_det_le_hadamard_monic` and
   `hankel_det_abs_le_hadamard_monic_uniform` (bounds via `sup_{[a,b]} |Q_i|`).
6. **O3 witnesses:** `o3_dirac_weight_hankel_det_zero` (support on fewer than `n + 1` points),
   `o3_degenerate_interval_hankel_det_zero`, `o3_zero_weight_hankel_det_zero`,
   `o3_monic_needed_for_gram_det`, `o3_nonrational_c_breaks_int_clearing` (`c = i`) and
   `o3_irrational_real_c_breaks_int_clearing` (`c = √2`).
-/

namespace PiTower.HolonomyTaylorAndHankelBridge

open PiTower.ArcsinDenominatorAndS6 PiTower.HolonomyMonodromyIndependence
open Filter Topology

/-! ## Section 1: The Taylor-series operator at `0` -/

/-- Taylor series at `0` of a function `f : ℂ → ℂ`, as a formal power series. -/
noncomputable def taylorSeries (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / (n.factorial : ℂ)

theorem coeff_taylorSeries (f : ℂ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (taylorSeries f) = iteratedDeriv n f 0 / (n.factorial : ℂ) := by
  simp [taylorSeries]

theorem taylorSeries_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) : taylorSeries f = taylorSeries g := by
  ext n
  rw [coeff_taylorSeries, coeff_taylorSeries, h.iteratedDeriv_eq n]

theorem taylorSeries_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries (fun w => f w + g w) = taylorSeries f + taylorSeries g := by
  ext n
  rw [map_add, coeff_taylorSeries, coeff_taylorSeries, coeff_taylorSeries,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

theorem taylorSeries_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries (fun w => f w - g w) = taylorSeries f - taylorSeries g := by
  ext n
  rw [map_sub, coeff_taylorSeries, coeff_taylorSeries, coeff_taylorSeries,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

theorem taylorSeries_const (a : ℂ) : taylorSeries (fun _ => a) = PowerSeries.C a := by
  ext n
  rw [coeff_taylorSeries, PowerSeries.coeff_C]
  rcases n with _ | n
  · simp
  · simp [iteratedDeriv_const]

theorem taylorSeries_id : taylorSeries (fun w => w) = PowerSeries.X := by
  ext n
  rw [coeff_taylorSeries, PowerSeries.coeff_X, iteratedDeriv_fun_id_zero]
  split_ifs with h
  · subst h; simp
  · simp

theorem taylorSeries_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries (fun w => f w * g w) = taylorSeries f * taylorSeries g := by
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_taylorSeries, coeff_taylorSeries]
  have hfac : ((n.factorial : ℕ) : ℂ) =
      ((n.choose i : ℕ) : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hin).symm
  have h1 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : ((n.choose i : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hin).ne'
  rw [hfac]
  field_simp

theorem taylorSeries_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (j : ℕ) :
    taylorSeries (fun w => f w ^ j) = taylorSeries f ^ j := by
  induction j with
  | zero => simpa using taylorSeries_const 1
  | succ j ih =>
    have hfun : (fun w => f w ^ (j + 1)) = fun w => f w ^ j * f w := by
      funext w; ring
    rw [hfun, taylorSeries_mul (f := fun w => f w ^ j) (g := f) (hf.pow j) hf, ih, pow_succ]

theorem taylorSeries_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ}
    (hF : ∀ i ∈ s, AnalyticAt ℂ (F i) 0) :
    taylorSeries (fun w => ∑ i ∈ s, F i w) = ∑ i ∈ s, taylorSeries (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using taylorSeries_const 0
  | insert a s has ih =>
    have hs : ∀ i ∈ s, AnalyticAt ℂ (F i) 0 := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hfun : (fun w => ∑ i ∈ insert a s, F i w) = fun w => F a w + ∑ i ∈ s, F i w := by
      funext w; rw [Finset.sum_insert has]
    rw [hfun, taylorSeries_add (hF a (Finset.mem_insert_self a s))
      (Finset.analyticAt_fun_sum s hs), ih hs, Finset.sum_insert has]

theorem taylorSeries_deriv (f : ℂ → ℂ) :
    taylorSeries (deriv f) = PowerSeries.derivative (taylorSeries f) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_taylorSeries, coeff_taylorSeries, ← iteratedDeriv_succ']
  have h1 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac : ((n + 1).factorial : ℂ) = ((n : ℂ) + 1) * (n.factorial : ℂ) := by
    push_cast [Nat.factorial_succ]; ring
  have h2 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [hfac]
  field_simp

theorem polynomial_analyticAt (P : Polynomial ℂ) (z : ℂ) :
    AnalyticAt ℂ (fun w => P.eval w) z :=
  polynomial_eval_analyticOnNhd P z (Set.mem_univ z)

theorem taylorSeries_polynomial_eval (P : Polynomial ℂ) :
    taylorSeries (fun w => P.eval w) = (P : PowerSeries ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hfun : (fun w : ℂ => (p + q).eval w) = fun w => p.eval w + q.eval w := by
      funext w; exact Polynomial.eval_add
    rw [hfun, taylorSeries_add (polynomial_analyticAt p 0) (polynomial_analyticAt q 0), hp, hq,
      Polynomial.coe_add]
  | monomial n a =>
    have hfun : (fun w : ℂ => (Polynomial.monomial n a).eval w) = fun w => a * w ^ n := by
      funext w; exact Polynomial.eval_monomial
    rw [hfun, taylorSeries_mul (f := fun _ => a) (g := fun w => w ^ n) analyticAt_const
      (analyticAt_id.pow n), taylorSeries_const,
      taylorSeries_pow (f := fun w => w) analyticAt_id, taylorSeries_id, Polynomial.coe_monomial,
      ← PowerSeries.monomial_zero_eq_C_apply, PowerSeries.X_pow_eq, PowerSeries.monomial_mul_monomial]
    simp

/-! ## Section 2: The analytic ODE of `cdtComplexH` and the formal↔analytic Taylor bridge -/

/-- The analytic ODE `(1 - 4 w^2) H_c'(w) = 4 w H_c(w) - 4` near `0`, obtained by differentiating
the pole-cleared pullback `cos z * H_c (sin z / 2) = -2 z - c` and substituting
`z = complexArcsin (2 w)`. -/
theorem cdtComplexH_ode_eventually (c : ℂ) :
    ∀ᶠ w in 𝓝 (0 : ℂ),
      (1 - 4 * w ^ 2) * deriv (cdtComplexH c) w = 4 * w * cdtComplexH c w - 4 := by
  set H := cdtComplexH c with hHdef
  have hHan := cdtComplexH_analyticOnNhd c
  -- the pullback identity holds near `z = 0`
  have hpull := cos_mul_cdtComplexH_comp_sin_div_two_eventually c
  -- the inner map stays in the disc of analyticity near `z = 0`
  have hφcont : Continuous fun z : ℂ => Complex.sin z / 2 := Complex.continuous_sin.div_const 2
  have hφball : ∀ᶠ z in 𝓝 (0 : ℂ), Complex.sin z / 2 ∈ Metric.ball (0 : ℂ) (1 / 2) := by
    have h0 : Complex.sin 0 / 2 ∈ Metric.ball (0 : ℂ) (1 / 2) := by simp
    exact hφcont.continuousAt.eventually (Metric.isOpen_ball.mem_nhds h0)
  -- derivative of the left-hand side, eventually
  have hderivEq : ∀ᶠ z in 𝓝 (0 : ℂ),
      deriv (fun z => Complex.cos z * H (Complex.sin z / 2)) z = -2 := by
    have hev := hpull.eventually_nhds
    filter_upwards [hev] with z hz
    rw [Filter.EventuallyEq.deriv_eq (f := fun z : ℂ => (-2 : ℂ) * z + -c) hz]
    have : HasDerivAt (fun z : ℂ => (-2 : ℂ) * z + -c) (-2) z := by
      simpa using ((hasDerivAt_id z).const_mul (-2 : ℂ)).add_const (-c)
    exact this.deriv
  have hstep : ∀ᶠ z in 𝓝 (0 : ℂ),
      -Complex.sin z * H (Complex.sin z / 2) +
        Complex.cos z * (deriv H (Complex.sin z / 2) * (Complex.cos z / 2)) = -2 := by
    filter_upwards [hderivEq, hφball] with z hz hzb
    have hHd : HasDerivAt H (deriv H (Complex.sin z / 2)) (Complex.sin z / 2) :=
      ((hHan _ hzb).differentiableAt).hasDerivAt
    have hφd : HasDerivAt (fun z : ℂ => Complex.sin z / 2) (Complex.cos z / 2) z :=
      (Complex.hasDerivAt_sin z).div_const 2
    have hcomp := hHd.comp z hφd
    have hprod := (Complex.hasDerivAt_cos z).mul hcomp
    have hfun : (fun z => Complex.cos z * H (Complex.sin z / 2)) =
        (Complex.cos * H ∘ fun z => Complex.sin z / 2) := rfl
    rw [← hz, hfun, hprod.deriv]
    rfl
  -- pull back along `w ↦ complexArcsin (2 * w)`
  have hψcont : ContinuousAt (fun w : ℂ => complexArcsin (2 * w)) 0 := by
    have hA : ContinuousAt complexArcsin (2 * 0) := by
      have := (complexArcsin_analyticOnNhd 0 (by simp)).continuousAt
      simpa using this
    exact hA.comp (continuous_const.mul continuous_id).continuousAt
  have hψ0 : complexArcsin (2 * 0) = 0 := by simpa using complexArcsin_zero
  have hψtend : Tendsto (fun w : ℂ => complexArcsin (2 * w)) (𝓝 0) (𝓝 0) := by
    have := hψcont.tendsto
    rwa [hψ0] at this
  have hsmall : ∀ᶠ w in 𝓝 (0 : ℂ), ‖2 * w‖ < 1 := by
    have hc : Continuous fun w : ℂ => ‖2 * w‖ := (continuous_const.mul continuous_id).norm
    have h0 : ‖2 * (0 : ℂ)‖ < 1 := by simp
    exact hc.continuousAt.eventually (isOpen_Iio.mem_nhds h0)
  filter_upwards [hψtend.eventually hstep, hsmall] with w hw hw1
  set z := complexArcsin (2 * w) with hz
  have hsin : Complex.sin z = 2 * w := sin_complexArcsin hw1
  have hcs := Complex.sin_sq_add_cos_sq z
  rw [hsin] at hw hcs
  have hw2 : 2 * w / 2 = w := by ring
  rw [hw2] at hw
  linear_combination 2 * hw - deriv H w * hcs

/-- `PowerSeries.derivative` commutes with coefficient maps. -/
theorem derivative_map_ratCast (F : PowerSeries ℚ) :
    PowerSeries.derivative (PowerSeries.map (algebraMap ℚ ℂ) F) =
      PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.derivative F) := by
  ext n
  simp [PowerSeries.coeff_derivative, PowerSeries.coeff_map]

/-- The complex formal power series `B - c A` (the formal Taylor series predicted by CDT). -/
noncomputable def formalH (c : ℂ) : PowerSeries ℂ :=
  PowerSeries.map (algebraMap ℚ ℂ) Bser - PowerSeries.C c * PowerSeries.map (algebraMap ℚ ℂ) Aser

theorem coeff_formalH (c : ℂ) (n : ℕ) :
    PowerSeries.coeff n (formalH c) =
      ((PowerSeries.coeff n Bser : ℚ) : ℂ) - c * ((PowerSeries.coeff n Aser : ℚ) : ℂ) := by
  simp [formalH, PowerSeries.coeff_map, PowerSeries.coeff_C_mul]

/-- `B - c A` satisfies the same formal inhomogeneous ODE as `B`. -/
theorem ode_formalH (c : ℂ) :
    (1 - 4 * PowerSeries.X ^ 2) * PowerSeries.derivative (formalH c) -
      4 * PowerSeries.X * formalH c = -4 := by
  have hB := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) ode_Bser
  have hA := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) ode_Aser
  simp only [map_sub, map_mul, map_neg, map_one, map_pow, map_ofNat, PowerSeries.map_X,
    ← derivative_map_ratCast] at hB hA
  have hdC : PowerSeries.derivative (PowerSeries.C c) = 0 := PowerSeries.derivative_C
  unfold formalH
  rw [map_sub, Derivation.leibniz, hdC]
  simp only [smul_eq_mul, mul_zero, add_zero]
  linear_combination hB - PowerSeries.C c * hA

/-- Coefficient recurrence of any solution of `(1 - 4X^2) G' - 4 X G = C r`. -/
theorem coeff_ode_recurrence {G : PowerSeries ℂ} {r : ℂ}
    (hG : (1 - 4 * PowerSeries.X ^ 2) * PowerSeries.derivative G - 4 * PowerSeries.X * G =
      PowerSeries.C r) :
    PowerSeries.coeff 1 G = r ∧
      ∀ n : ℕ, 1 ≤ n → ((n : ℂ) + 1) * PowerSeries.coeff (n + 1) G =
        4 * (n : ℂ) * PowerSeries.coeff (n - 1) G := by
  have h4 : (4 : PowerSeries ℂ) = PowerSeries.C 4 := (map_ofNat PowerSeries.C 4).symm
  have hcoeff : ∀ n : ℕ, PowerSeries.coeff n
      ((1 - 4 * PowerSeries.X ^ 2) * PowerSeries.derivative G - 4 * PowerSeries.X * G) =
      PowerSeries.coeff n (PowerSeries.derivative G) -
        4 * (if 2 ≤ n then PowerSeries.coeff (n - 2) (PowerSeries.derivative G) else 0) -
        4 * (if 1 ≤ n then PowerSeries.coeff (n - 1) G else 0) := by
    intro n
    rw [map_sub, sub_mul, one_mul, map_sub, mul_assoc, mul_assoc, h4, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', ← pow_one PowerSeries.X,
      PowerSeries.coeff_X_pow_mul']
  refine ⟨?_, ?_⟩
  · have h := hcoeff 0
    rw [hG, PowerSeries.coeff_C] at h
    simp only [↓reduceIte, PowerSeries.coeff_derivative, zero_add, Nat.cast_zero] at h
    simpa using h.symm
  · intro n hn
    have h := hcoeff n
    rw [hG, PowerSeries.coeff_C] at h
    simp only [show n ≠ 0 by omega, hn, ↓reduceIte] at h
    rw [PowerSeries.coeff_derivative] at h
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · have hn1 : n = 1 := by omega
      subst hn1
      simp only [Nat.reduceLeDiff, ↓reduceIte, mul_zero, sub_zero, Nat.cast_one] at h ⊢
      linear_combination -h
    · simp only [h2, ↓reduceIte] at h
      rw [PowerSeries.coeff_derivative] at h
      have hsub : n - 2 + 1 = n - 1 := by omega
      have hcast : ((n - 2 : ℕ) : ℂ) + 1 = (n : ℂ) - 1 := by
        rw [show ((n - 2 : ℕ) : ℂ) = (n : ℂ) - 2 by push_cast [Nat.cast_sub h2]; ring]
        ring
      rw [hsub, hcast] at h
      linear_combination -h

/-- **Formal ODE uniqueness:** a solution of the homogeneous ODE `(1 - 4X^2) G' = 4 X G`
with `G(0) = 0` vanishes identically. -/
theorem ode_homogeneous_unique {G : PowerSeries ℂ}
    (hG : (1 - 4 * PowerSeries.X ^ 2) * PowerSeries.derivative G - 4 * PowerSeries.X * G = 0)
    (h0 : PowerSeries.coeff 0 G = 0) : G = 0 := by
  have hG' : (1 - 4 * PowerSeries.X ^ 2) * PowerSeries.derivative G - 4 * PowerSeries.X * G =
      PowerSeries.C 0 := by rw [hG, map_zero]
  obtain ⟨h1, hrec⟩ := coeff_ode_recurrence hG'
  have key : ∀ n : ℕ, PowerSeries.coeff n G = 0 ∧ PowerSeries.coeff (n + 1) G = 0 := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := hrec (n + 1) (by omega)
      rw [show n + 1 - 1 = n by omega, ih.1, mul_zero] at h
      have hne : ((n + 1 : ℕ) : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
      exact (mul_eq_zero.mp h).resolve_left hne
  ext n
  simpa using (key n).1

/-- The Taylor series of `cdtComplexH c` at `0` satisfies the formal ODE of `Bser`. -/
theorem ode_taylorSeries_cdtComplexH (c : ℂ) :
    (1 - 4 * PowerSeries.X ^ 2) * PowerSeries.derivative (taylorSeries (cdtComplexH c)) -
      4 * PowerSeries.X * taylorSeries (cdtComplexH c) = -4 := by
  set H := cdtComplexH c
  have hH : AnalyticAt ℂ H 0 := cdtComplexH_analyticOnNhd c 0 (by simp)
  have hD : AnalyticAt ℂ (deriv H) 0 := hH.deriv
  have hev : deriv H =ᶠ[𝓝 0] fun w => (4 * w ^ 2) * deriv H w + (4 * w) * H w - 4 := by
    filter_upwards [cdtComplexH_ode_eventually c] with w hw
    linear_combination hw
  have hT := taylorSeries_congr hev
  have hp2 : AnalyticAt ℂ (fun w : ℂ => 4 * w ^ 2) 0 := analyticAt_const.mul (analyticAt_id.pow 2)
  have hp1 : AnalyticAt ℂ (fun w : ℂ => 4 * w) 0 := analyticAt_const.mul analyticAt_id
  have hT2 : taylorSeries (fun w : ℂ => 4 * w ^ 2) = 4 * PowerSeries.X ^ 2 := by
    rw [taylorSeries_mul (f := fun _ => (4 : ℂ)) (g := fun w => w ^ 2) analyticAt_const
      (analyticAt_id.pow 2), taylorSeries_const, taylorSeries_pow (f := fun w => w) analyticAt_id,
      taylorSeries_id, map_ofNat]
  have hT1 : taylorSeries (fun w : ℂ => 4 * w) = 4 * PowerSeries.X := by
    rw [taylorSeries_mul (f := fun _ => (4 : ℂ)) (g := fun w => w) analyticAt_const analyticAt_id,
      taylorSeries_const, taylorSeries_id, map_ofNat]
  rw [taylorSeries_sub (f := fun w => (4 * w ^ 2) * deriv H w + (4 * w) * H w) (g := fun _ => 4)
      ((hp2.mul hD).add (hp1.mul hH)) analyticAt_const,
    taylorSeries_add (f := fun w => (4 * w ^ 2) * deriv H w) (g := fun w => (4 * w) * H w)
      (hp2.mul hD) (hp1.mul hH),
    taylorSeries_mul (f := fun w : ℂ => 4 * w ^ 2) (g := deriv H) hp2 hD,
    taylorSeries_mul (f := fun w : ℂ => 4 * w) (g := H) hp1 hH,
    hT2, hT1, taylorSeries_const, map_ofNat, taylorSeries_deriv] at hT
  linear_combination hT

/-- **Formal↔Analytic Taylor Bridge (`cdtComplexH_taylor`):** for every `c : ℂ` and `n : ℕ`,
the `n`-th Taylor coefficient of `cdtComplexH c` at `0` equals `coeff n Bser - c * coeff n Aser`. -/
theorem cdtComplexH_taylor (c : ℂ) (n : ℕ) :
    iteratedDeriv n (cdtComplexH c) 0 / (n.factorial : ℂ) =
      ((PowerSeries.coeff n Bser : ℚ) : ℂ) - c * ((PowerSeries.coeff n Aser : ℚ) : ℂ) := by
  have hdiff : taylorSeries (cdtComplexH c) - formalH c = 0 := by
    apply ode_homogeneous_unique
    · have h1 := ode_taylorSeries_cdtComplexH c
      have h2 := ode_formalH c
      rw [map_sub]
      linear_combination h1 - h2
    · rw [map_sub, coeff_taylorSeries, coeff_formalH, iteratedDeriv_zero, cdtComplexH_zero,
        coeff_Bser_zero]
      simp [Aser]
  have h := congrArg (PowerSeries.coeff n) (sub_eq_zero.mp hdiff)
  rw [coeff_taylorSeries, coeff_formalH] at h
  exact h

/-- Power-series form of the bridge: `taylorSeries (cdtComplexH c) = B - c A`. -/
theorem taylorSeries_cdtComplexH (c : ℂ) : taylorSeries (cdtComplexH c) = formalH c := by
  ext n
  rw [coeff_taylorSeries, coeff_formalH, cdtComplexH_taylor]

/-! ## Section 3: Unconditional rational-`c` Taylor integrality -/

/-- A finite sum of `D`-cleared rationals is `D`-cleared. -/
theorem exists_int_mul_sum {ι : Type*} (s : Finset ι) {D : ℚ} {x : ι → ℚ}
    (hx : ∀ i ∈ s, ∃ z : ℤ, D * x i = (z : ℚ)) : ∃ z : ℤ, D * ∑ i ∈ s, x i = (z : ℚ) := by
  choose zf hzf using hx
  refine ⟨∑ i ∈ s.attach, zf i.1 i.2, ?_⟩
  rw [Finset.mul_sum, Int.cast_sum, ← Finset.sum_attach s]
  exact Finset.sum_congr rfl fun i _ => hzf i.1 i.2

/-- `q B - p A` has `lcmUpto`-type denominators. -/
theorem coeff_qB_sub_pA_denom (p : ℤ) (q : ℕ) (m : ℕ) :
    ∃ z : ℤ, (lcmUpto m : ℚ) *
      PowerSeries.coeff m (PowerSeries.C (q : ℚ) * Bser - PowerSeries.C (p : ℚ) * Aser) =
        (z : ℚ) := by
  obtain ⟨zb, hzb⟩ := coeff_Bser_denom m
  obtain ⟨za, hza⟩ := coeff_Aser_int m
  refine ⟨q * zb - p * (lcmUpto m * za), ?_⟩
  rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hza]
  push_cast
  linear_combination (q : ℚ) * hzb

/-- The divisibility-monotone denominator sequence `m ↦ ∏_{i<j} lcm[1..⌊m/(i+1)⌋]`. -/
theorem prod_lcmUpto_div_dvd_of_le (j : ℕ) {a b : ℕ} (hab : a ≤ b) :
    (∏ i ∈ Finset.range j, lcmUpto (a / (i + 1))) ∣ ∏ i ∈ Finset.range j, lcmUpto (b / (i + 1)) :=
  Finset.prod_dvd_prod_of_dvd _ _ fun _ _ => lcmUpto_dvd_of_le (Nat.div_le_div_right hab)

/-- **Rational core of the integrality theorem.** For `c = p / q`, the `n`-th coefficient of
`∑_{j ≤ k} P_j(X) (B - c A)^j` is cleared by `q^k * ∏_{i<k} lcm[1..⌊n/(i+1)⌋]`. -/
theorem rat_poly_pow_taylor_integrality (p : ℤ) (q : ℕ) (hq : 0 < q) (k : ℕ)
    (P : Fin (k + 1) → Polynomial ℤ) (n : ℕ) :
    ∃ z : ℤ, ((q ^ k * ∏ i ∈ Finset.range k, lcmUpto (n / (i + 1)) : ℕ) : ℚ) *
      PowerSeries.coeff n (∑ j : Fin (k + 1),
        ((P j).map (Int.castRingHom ℚ) : PowerSeries ℚ) *
          (Bser - PowerSeries.C ((p : ℚ) / (q : ℚ)) * Aser) ^ (j : ℕ)) = (z : ℚ) := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  set F : PowerSeries ℚ := PowerSeries.C (q : ℚ) * Bser - PowerSeries.C (p : ℚ) * Aser with hFdef
  have hF : Bser - PowerSeries.C ((p : ℚ) / (q : ℚ)) * Aser = PowerSeries.C ((q : ℚ)⁻¹) * F := by
    rw [hFdef, mul_sub, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ hq0,
      map_one, one_mul, div_eq_inv_mul]
  rw [map_sum]
  refine exists_int_mul_sum _ fun j _ => ?_
  have hjk : (j : ℕ) ≤ k := Nat.lt_succ_iff.mp j.2
  rw [hF, mul_pow, ← map_pow, mul_left_comm, PowerSeries.coeff_C_mul]
  -- denominators of `P_j * F^j`
  obtain ⟨z, hz⟩ := cauchy_mul_denominator_type
    (u := ((P j).map (Int.castRingHom ℚ) : PowerSeries ℚ)) (v := F ^ (j : ℕ))
    (D_u := fun _ => 1) (D_v := fun m => ∏ i ∈ Finset.range j, lcmUpto (m / (i + 1)))
    (fun _ => dvd_refl 1) (fun h => prod_lcmUpto_div_dvd_of_le j h)
    (fun m => ⟨(P j).coeff m, by simp [Polynomial.coeff_coe]⟩)
    (fun m => lcm_pow_denominator_type (coeff_qB_sub_pA_denom p q) j m) n
  have hdvd : (1 * ∏ i ∈ Finset.range j, lcmUpto (n / (i + 1))) ∣
      q ^ (k - j) * ∏ i ∈ Finset.range k, lcmUpto (n / (i + 1)) := by
    rw [one_mul]
    exact Dvd.dvd.mul_left (Finset.prod_dvd_prod_of_subset _ _ _
      (Finset.range_subset_range.mpr hjk)) _
  obtain ⟨z', hz'⟩ := exists_int_of_dvd hdvd ⟨z, hz⟩
  refine ⟨z', ?_⟩
  rw [← hz']
  have hpow : (q : ℚ) ^ k = (q : ℚ) ^ (k - j) * (q : ℚ) ^ (j : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel hjk]
  push_cast
  rw [hpow, inv_pow]
  have hqj : (q : ℚ) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ hq0
  field_simp

/-- Coefficient maps send the polynomial coercion to the polynomial coercion. -/
theorem map_coe_polynomial_int (P : Polynomial ℤ) :
    PowerSeries.map (algebraMap ℚ ℂ) ((P.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) =
      ((P.map (Int.castRingHom ℂ) : Polynomial ℂ) : PowerSeries ℂ) := by
  ext m
  simp [PowerSeries.coeff_map, Polynomial.coeff_coe]

/-- **Unconditional Rational-`c` Taylor Integrality (`cdtComplexH_pow_taylor_integrality`):**
for every `p : ℤ`, `q : ℕ` with `0 < q`, `k : ℕ`, integer polynomials `P : Fin (k + 1) → ℤ[X]`
and every `n : ℕ`, the explicit nonzero natural number
`q ^ k * ∏_{i<k} lcm[1..⌊n/(i+1)⌋]` clears the `n`-th Taylor coefficient at `0` of
`∑_j P_j(w) * cdtComplexH (p / q) w ^ j` into `ℤ`. -/
theorem cdtComplexH_pow_taylor_integrality (p : ℤ) (q : ℕ) (hq : 0 < q) (k : ℕ)
    (P : Fin (k + 1) → Polynomial ℤ) (n : ℕ) :
    ∃ z : ℤ, ((q ^ k * ∏ i ∈ Finset.range k, lcmUpto (n / (i + 1)) : ℕ) : ℂ) *
      (iteratedDeriv n (fun w => ∑ j : Fin (k + 1),
          ((P j).map (Int.castRingHom ℂ)).eval w * cdtComplexH ((p : ℂ) / (q : ℂ)) w ^ (j : ℕ)) 0 /
        (n.factorial : ℂ)) = (z : ℂ) := by
  set c : ℂ := (p : ℂ) / (q : ℂ)
  have hcq : c = (((p : ℚ) / (q : ℚ) : ℚ) : ℂ) := by simp [c]
  have hH : AnalyticAt ℂ (cdtComplexH c) 0 := cdtComplexH_analyticOnNhd c 0 (by simp)
  have hterm : ∀ j : Fin (k + 1), AnalyticAt ℂ (fun w =>
      ((P j).map (Int.castRingHom ℂ)).eval w * cdtComplexH c w ^ (j : ℕ)) 0 :=
    fun j => (polynomial_analyticAt _ 0).mul (hH.pow _)
  have hT : taylorSeries (fun w => ∑ j : Fin (k + 1),
      ((P j).map (Int.castRingHom ℂ)).eval w * cdtComplexH c w ^ (j : ℕ)) =
      PowerSeries.map (algebraMap ℚ ℂ) (∑ j : Fin (k + 1),
        ((P j).map (Int.castRingHom ℚ) : PowerSeries ℚ) *
          (Bser - PowerSeries.C ((p : ℚ) / (q : ℚ)) * Aser) ^ (j : ℕ)) := by
    rw [taylorSeries_sum _ fun j _ => hterm j, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [taylorSeries_mul (f := fun w => ((P j).map (Int.castRingHom ℂ)).eval w)
      (g := fun w => cdtComplexH c w ^ (j : ℕ)) (polynomial_analyticAt _ 0) (hH.pow _),
      taylorSeries_polynomial_eval, taylorSeries_pow hH, taylorSeries_cdtComplexH, map_mul,
      map_pow, map_coe_polynomial_int, hcq]
    congr 2
    simp [formalH, PowerSeries.map_C]
  obtain ⟨z, hz⟩ := rat_poly_pow_taylor_integrality p q hq k P n
  refine ⟨z, ?_⟩
  rw [← coeff_taylorSeries, hT, PowerSeries.coeff_map]
  have := congrArg (fun x : ℚ => (x : ℂ)) hz
  simpa using this

/-! ## Section 4: Hankel moment matrices, Gram positivity and determinant positivity -/

section Hankel

open MeasureTheory intervalIntegral Matrix

/-- Hankel moment matrix `M i j = ∫ t in a..b, w t * t ^ (i + j)` of size `(n + 1) × (n + 1)`. -/
noncomputable def hankelMoment (w : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => ∫ t in a..b, w t * t ^ ((i : ℕ) + (j : ℕ))

/-- Gram matrix `G i j = ∫ t in a..b, w t * Q_i(t) * Q_j(t)` of a polynomial family. -/
noncomputable def polyGram (w : ℝ → ℝ) (a b : ℝ) (n : ℕ) (Q : Fin (n + 1) → Polynomial ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => ∫ t in a..b, w t * (Q i).eval t * (Q j).eval t

theorem intervalIntegrable_weight_mul {w g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : ContinuousOn w (Set.Icc a b)) (hg : Continuous g) :
    IntervalIntegrable (fun t => w t * g t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact hw.mul hg.continuousOn

/-- **Bilinear moment identity:** `∑_k ∑_l u_k M_{kl} v_l = ∫ w (∑ u_k t^k) (∑ v_l t^l)`. -/
theorem hankel_bilinear_eq_integral {w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : ContinuousOn w (Set.Icc a b)) (n : ℕ) (u v : Fin (n + 1) → ℝ) :
    ∑ k, ∑ l, u k * hankelMoment w a b n k l * v l =
      ∫ t in a..b, w t * (∑ k, u k * t ^ (k : ℕ)) * (∑ l, v l * t ^ (l : ℕ)) := by
  have hint : ∀ (k l : Fin (n + 1)),
      IntervalIntegrable (fun t => w t * t ^ ((k : ℕ) + (l : ℕ))) volume a b :=
    fun k l => intervalIntegrable_weight_mul hab hw (continuous_pow _)
  have hpt : (fun t => w t * (∑ k, u k * t ^ (k : ℕ)) * (∑ l, v l * t ^ (l : ℕ))) =
      fun t => ∑ k, ∑ l, u k * v l * (w t * t ^ ((k : ℕ) + (l : ℕ))) := by
    funext t
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pow_add]
    ring
  rw [hpt, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [intervalIntegral.integral_const_mul]
      simp only [hankelMoment, Matrix.of_apply]
      ring
    · exact fun l _ => (hint k l).const_mul _
  · intro k _
    have : (fun t => ∑ l, u k * v l * (w t * t ^ ((k : ℕ) + (l : ℕ)))) =
        ∑ l, fun t => u k * v l * (w t * t ^ ((k : ℕ) + (l : ℕ))) := by
      funext t; simp
    rw [this]
    exact IntervalIntegrable.sum _ fun l _ => (hint k l).const_mul _

/-- Quadratic-form identity `vᵀ M v = ∫ w (∑ v_i t^i)^2`. -/
theorem hankel_quadratic_form_eq_integral {w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : ContinuousOn w (Set.Icc a b)) (n : ℕ) (v : Fin (n + 1) → ℝ) :
    v ⬝ᵥ (hankelMoment w a b n *ᵥ v) = ∫ t in a..b, w t * (∑ i, v i * t ^ (i : ℕ)) ^ 2 := by
  have h := hankel_bilinear_eq_integral hab hw n v v
  have hl : v ⬝ᵥ (hankelMoment w a b n *ᵥ v) = ∑ k, ∑ l, v k * hankelMoment w a b n k l * v l := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hl, h]
  congr 1
  funext t
  ring

/-- The polynomial `∑ v_i X^i` with coefficient vector `v`. -/
noncomputable def vecPoly {n : ℕ} (v : Fin (n + 1) → ℝ) : Polynomial ℝ :=
  ∑ i, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)

theorem coeff_vecPoly {n : ℕ} (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (vecPoly v).coeff i = v i := by
  simp only [vecPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h).symm
    simp only [this, ↓reduceIte]
  · simp

theorem eval_vecPoly {n : ℕ} (v : Fin (n + 1) → ℝ) (t : ℝ) :
    (vecPoly v).eval t = ∑ i, v i * t ^ (i : ℕ) := by
  simp [vecPoly, Polynomial.eval_finsetSum]

theorem vecPoly_ne_zero {n : ℕ} {v : Fin (n + 1) → ℝ} (hv : v ≠ 0) : vecPoly v ≠ 0 := by
  intro h
  apply hv
  funext i
  rw [← coeff_vecPoly v i, h, Polynomial.coeff_zero, Pi.zero_apply]

/-- **Strict positivity of the Hankel quadratic form** for a continuous weight that is positive on
`[a, b]`, `a < b`: `0 < vᵀ M v` for every nonzero `v`. -/
theorem hankel_quadratic_form_pos {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw : ContinuousOn w (Set.Icc a b)) (hpos : ∀ t ∈ Set.Icc a b, 0 < w t) (n : ℕ)
    {v : Fin (n + 1) → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ (hankelMoment w a b n *ᵥ v) := by
  rw [hankel_quadratic_form_eq_integral hab.le hw]
  set p := vecPoly v
  have hp : p ≠ 0 := vecPoly_ne_zero hv
  set f : ℝ → ℝ := fun t => w t * (∑ i, v i * t ^ (i : ℕ)) ^ 2 with hf
  have hfi : IntervalIntegrable f volume a b :=
    intervalIntegrable_weight_mul hab.le hw ((continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_pow _)).pow 2)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.uIoc a b)] f := by
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => ?_
    rw [Set.uIoc_of_le hab.le] at ht
    exact mul_nonneg (hpos t (Set.Ioc_subset_Icc_self ht)).le (sq_nonneg _)
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnonneg hfi]
  refine ⟨hab, ?_⟩
  have hfin : Set.Finite {t : ℝ | p.IsRoot t} := Polynomial.finite_setOfPred_isRoot hp
  have hsub : Set.Ioo a b \ {t : ℝ | p.IsRoot t} ⊆ Function.support f ∩ Set.Ioc a b := by
    rintro t ⟨ht, hroot⟩
    refine ⟨?_, Set.Ioo_subset_Ioc_self ht⟩
    rw [Function.mem_support]
    have hwt := hpos t (Set.Ioo_subset_Icc_self ht)
    have hpt : p.eval t ≠ 0 := hroot
    rw [eval_vecPoly] at hpt
    exact mul_ne_zero hwt.ne' (pow_ne_zero 2 hpt)
  calc (0 : ENNReal) < volume (Set.Ioo a b) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    _ = volume (Set.Ioo a b \ {t : ℝ | p.IsRoot t}) :=
        (measure_sdiff_null (hfin.measure_zero volume)).symm
    _ ≤ volume (Function.support f ∩ Set.Ioc a b) := measure_mono hsub

theorem hankelMoment_isHermitian (w : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    (hankelMoment w a b n).IsHermitian := by
  ext i j
  simp [hankelMoment, Matrix.conjTranspose_apply, add_comm]

/-- The Hankel moment matrix of a continuous weight positive on `[a, b]`, `a < b`,
is positive definite. -/
theorem hankelMoment_posDef {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw : ContinuousOn w (Set.Icc a b)) (hpos : ∀ t ∈ Set.Icc a b, 0 < w t) (n : ℕ) :
    (hankelMoment w a b n).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hankelMoment_isHermitian w a b n, fun v hv => ?_⟩
  simpa using hankel_quadratic_form_pos hab hw hpos n hv

/-- **Hankel–Gram determinant positivity (`hankel_det_pos_of_continuous_pos_weight`):**
for every continuous weight `w` positive on `[a, b]` with `a < b`, the `(n + 1) × (n + 1)` Hankel
moment matrix `M i j = ∫ t in a..b, w t * t ^ (i + j)` has `0 < M.det`. -/
theorem hankel_det_pos_of_continuous_pos_weight {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw : ContinuousOn w (Set.Icc a b)) (hpos : ∀ t ∈ Set.Icc a b, 0 < w t) (n : ℕ) :
    0 < (hankelMoment w a b n).det :=
  (hankelMoment_posDef hab hw hpos n).det_pos

/-! ## Section 5: Monic column operations and the Hadamard bound -/

/-- Lower-unitriangular coefficient matrix `C i k = coeff k (Q i)` of a monic family. -/
noncomputable def coeffMatrix {n : ℕ} (Q : Fin (n + 1) → Polynomial ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i k => (Q i).coeff k

theorem eval_eq_sum_coeffMatrix {n : ℕ} {Q : Fin (n + 1) → Polynomial ℝ}
    (hdeg : ∀ i, (Q i).natDegree = i) (i : Fin (n + 1)) (t : ℝ) :
    (Q i).eval t = ∑ k, coeffMatrix Q i k * t ^ (k : ℕ) := by
  have hlt : (Q i).natDegree < n + 1 := by rw [hdeg i]; exact i.2
  rw [Polynomial.eval_eq_sum_range' hlt,
    ← Fin.sum_univ_eq_sum_range (fun k => (Q i).coeff k * t ^ k)]
  rfl

theorem det_coeffMatrix {n : ℕ} {Q : Fin (n + 1) → Polynomial ℝ} (hQ : ∀ i, (Q i).Monic)
    (hdeg : ∀ i, (Q i).natDegree = i) : (coeffMatrix Q).det = 1 := by
  have hlow : (coeffMatrix Q).IsLowerTriangular := by
    intro i j hij
    have hlt : (i : ℕ) < j := by simpa using hij
    simp only [coeffMatrix, Matrix.of_apply]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg i]; exact hlt)
  rw [Matrix.det_of_isLowerTriangular _ hlow]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [coeffMatrix, Matrix.of_apply]
  have h := (hQ i).coeff_natDegree
  rwa [hdeg i] at h

/-- Gram matrix of a polynomial family as a congruence of the Hankel matrix:
`G = C M Cᵀ` with `C i k = coeff k (Q i)` (valid whenever `deg Q_i = i`). -/
theorem polyGram_eq_mul {w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hw : ContinuousOn w (Set.Icc a b))
    {n : ℕ} {Q : Fin (n + 1) → Polynomial ℝ} (hdeg : ∀ i, (Q i).natDegree = i) :
    polyGram w a b n Q = coeffMatrix Q * hankelMoment w a b n * (coeffMatrix Q).transpose := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm, hankel_bilinear_eq_integral hab hw n]
  simp only [polyGram, Matrix.of_apply, eval_eq_sum_coeffMatrix hdeg]

/-- **Monic polynomial column-operation identity (`hankel_det_eq_monic_poly_gram`):**
for a family `Q` with `Q k` monic of degree `k`, the Gram determinant equals the Hankel
determinant. -/
theorem hankel_det_eq_monic_poly_gram {w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : ContinuousOn w (Set.Icc a b)) {n : ℕ} (Q : Fin (n + 1) → Polynomial ℝ)
    (hQ : ∀ i, (Q i).Monic) (hdeg : ∀ i, (Q i).natDegree = i) :
    (polyGram w a b n Q).det = (hankelMoment w a b n).det := by
  rw [polyGram_eq_mul hab hw hdeg, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_coeffMatrix hQ hdeg, one_mul, mul_one]

/-- Entry bound for the Gram matrix: `|G i j| ≤ (∫ w) * S_i * S_j`. -/
theorem abs_polyGram_le {w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hw : ContinuousOn w (Set.Icc a b))
    (hwnn : ∀ t ∈ Set.Icc a b, 0 ≤ w t) {n : ℕ} (Q : Fin (n + 1) → Polynomial ℝ)
    (S : Fin (n + 1) → ℝ) (hS : ∀ i, ∀ t ∈ Set.Icc a b, |(Q i).eval t| ≤ S i) (i j : Fin (n + 1)) :
    |polyGram w a b n Q i j| ≤ (∫ t in a..b, w t) * S i * S j := by
  have hSnn : ∀ i, 0 ≤ S i := fun i => (abs_nonneg _).trans (hS i a ⟨le_rfl, hab⟩)
  have hint : IntervalIntegrable (fun t => w t * ((Q i).eval t * (Q j).eval t)) volume a b :=
    intervalIntegrable_weight_mul hab hw ((Polynomial.continuous _).mul (Polynomial.continuous _))
  have hint2 : IntervalIntegrable (fun t => w t * (S i * S j)) volume a b :=
    intervalIntegrable_weight_mul hab hw continuous_const
  simp only [polyGram, Matrix.of_apply, mul_assoc]
  calc |∫ t in a..b, w t * ((Q i).eval t * (Q j).eval t)|
      ≤ ∫ t in a..b, |w t * ((Q i).eval t * (Q j).eval t)| :=
        intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b, w t * (S i * S j) := by
        refine intervalIntegral.integral_mono_on hab hint.abs hint2 fun t ht => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hwnn t ht)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hS i t ht) (hS j t ht) (abs_nonneg _) (hSnn i)) (hwnn t ht)
    _ = (∫ t in a..b, w t) * (S i * S j) := intervalIntegral.integral_mul_const _ _

/-- **Hadamard bound through a monic family (`hankel_det_le_hadamard_monic`):**
if `|Q_i(t)| ≤ S_i` on `[a, b]` for a family `Q` with `Q i` monic of degree `i`, then
`(det M)^2 ≤ ∏_i ∑_j ((∫ w) * S_i * S_j)^2`. -/
theorem hankel_det_le_hadamard_monic {w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : ContinuousOn w (Set.Icc a b)) (hwnn : ∀ t ∈ Set.Icc a b, 0 ≤ w t) {n : ℕ}
    (Q : Fin (n + 1) → Polynomial ℝ) (hQ : ∀ i, (Q i).Monic) (hdeg : ∀ i, (Q i).natDegree = i)
    (S : Fin (n + 1) → ℝ) (hS : ∀ i, ∀ t ∈ Set.Icc a b, |(Q i).eval t| ≤ S i) :
    (hankelMoment w a b n).det ^ 2 ≤
      ∏ i : Fin (n + 1), ∑ j : Fin (n + 1), ((∫ t in a..b, w t) * S i * S j) ^ 2 := by
  rw [← hankel_det_eq_monic_poly_gram hab hw Q hQ hdeg]
  refine (PiTower.HadamardDeterminantBound.hadamard_det_sq_le_prod_row_sum_sq_real _).trans ?_
  refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) fun i _ => ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← sq_abs (polyGram w a b n Q i j)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_polyGram_le hab hw hwnn Q S hS i j) 2

/-- Uniform corollary: if `|Q_i(t)| ≤ S` for all `i` on `[a, b]`, then
`|det M| ≤ √((n + 1)^(n + 1)) * ((∫ w) * S^2)^(n + 1)`. -/
theorem hankel_det_abs_le_hadamard_monic_uniform {w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : ContinuousOn w (Set.Icc a b)) (hwnn : ∀ t ∈ Set.Icc a b, 0 ≤ w t) {n : ℕ}
    (Q : Fin (n + 1) → Polynomial ℝ) (hQ : ∀ i, (Q i).Monic) (hdeg : ∀ i, (Q i).natDegree = i)
    (S : ℝ) (hS : ∀ i, ∀ t ∈ Set.Icc a b, |(Q i).eval t| ≤ S) :
    |(hankelMoment w a b n).det| ≤
      Real.sqrt (((n + 1 : ℕ) : ℝ) ^ (n + 1)) * ((∫ t in a..b, w t) * S ^ 2) ^ (n + 1) := by
  rw [← hankel_det_eq_monic_poly_gram hab hw Q hQ hdeg]
  refine PiTower.HadamardDeterminantBound.hadamard_det_abs_le_entry_bound_real _ fun i j => ?_
  have h := abs_polyGram_le hab hw hwnn Q (fun _ => S) hS i j
  calc |polyGram w a b n Q i j| ≤ (∫ t in a..b, w t) * S * S := h
    _ = (∫ t in a..b, w t) * S ^ 2 := by ring

/-! ## Section 6: O3 hypothesis-necessity witnesses -/

/-- **O3 (finite support kills positivity, `o3_dirac_weight_hankel_det_zero`):** a discrete moment
matrix `M i j = ∑_s m_s x_s^(i + j)` supported on `k ≤ n` points (fewer than `n + 1`) is singular.
The kernel vector is the coefficient vector of `∏_s (X - x_s)`. -/
theorem o3_dirac_weight_hankel_det_zero {n k : ℕ} (hk : k ≤ n) (x m : Fin k → ℝ) :
    (Matrix.of fun i j : Fin (n + 1) => ∑ s, m s * x s ^ ((i : ℕ) + (j : ℕ))).det = 0 := by
  set p : Polynomial ℝ := ∏ s, (Polynomial.X - Polynomial.C (x s)) with hp
  have hmonic : p.Monic := Polynomial.monic_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C _
  have hdeg : p.natDegree = k := by
    rw [hp, Polynomial.natDegree_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C _]
    simp
  have hlt : p.natDegree < n + 1 := by omega
  let v : Fin (n + 1) → ℝ := fun j => p.coeff j
  have hv : v ≠ 0 := by
    intro h
    have h1 := congrFun h ⟨k, by omega⟩
    simp only [v, Pi.zero_apply] at h1
    rw [← hdeg, hmonic.coeff_natDegree] at h1
    exact one_ne_zero h1
  have heval : ∀ y : ℝ, ∑ j : Fin (n + 1), v j * y ^ (j : ℕ) = p.eval y := by
    intro y
    rw [Polynomial.eval_eq_sum_range' hlt, ← Fin.sum_univ_eq_sum_range (fun j => p.coeff j * y ^ j)]
  have hroot : ∀ s, p.eval (x s) = 0 := by
    intro s
    rw [hp, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp)
  refine (Matrix.exists_mulVec_eq_zero_iff).mp ⟨v, hv, ?_⟩
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ => ?_
  have : ∑ j : Fin (n + 1), m s * x s ^ ((i : ℕ) + (j : ℕ)) * v j =
      m s * x s ^ (i : ℕ) * ∑ j : Fin (n + 1), v j * x s ^ (j : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  rw [this, heval, hroot, mul_zero]

/-- **O3 (`a < b` needed):** on a degenerate interval the Hankel matrix vanishes. -/
theorem o3_degenerate_interval_hankel_det_zero (w : ℝ → ℝ) (a : ℝ) (n : ℕ) :
    (hankelMoment w a a n).det = 0 := by
  have h0 : hankelMoment w a a n = 0 := by
    ext i j; simp [hankelMoment]
  rw [h0, Matrix.det_zero]

/-- **O3 (positivity of the weight needed):** the zero weight gives a singular Hankel matrix. -/
theorem o3_zero_weight_hankel_det_zero (a b : ℝ) (n : ℕ) :
    (hankelMoment (fun _ => 0) a b n).det = 0 := by
  have h0 : hankelMoment (fun _ => 0) a b n = 0 := by
    ext i j; simp [hankelMoment]
  rw [h0, Matrix.det_zero]

/-- **O3 (monicity needed in the column-operation identity):** for `n = 0` and the non-monic
degree-`0` family `Q 0 = 2`, the Gram determinant is `4` times the Hankel determinant, hence
different from it for every continuous weight positive on `[a, b]`, `a < b`. -/
theorem o3_monic_needed_for_gram_det {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw : ContinuousOn w (Set.Icc a b)) (hpos : ∀ t ∈ Set.Icc a b, 0 < w t) :
    (polyGram w a b 0 fun _ => Polynomial.C 2).det ≠ (hankelMoment w a b 0).det := by
  have hpos' := hankel_det_pos_of_continuous_pos_weight hab hw hpos 0
  have h4 : (polyGram w a b 0 fun _ => Polynomial.C 2).det = 4 * (hankelMoment w a b 0).det := by
    rw [Matrix.det_fin_one, Matrix.det_fin_one]
    simp only [polyGram, hankelMoment, Matrix.of_apply, Polynomial.eval_C, Fin.val_zero, add_zero,
      pow_zero, mul_one]
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    ring
  rw [h4]
  intro h
  linarith

/-- **O3 (rational `c` needed, `o3_nonrational_c_breaks_int_clearing`):** for `c = i`, no
nonzero natural number clears even the `0`-th Taylor coefficient `-i` of `cdtComplexH i`. -/
theorem o3_nonrational_c_breaks_int_clearing :
    ¬ ∃ D : ℕ, 0 < D ∧ ∃ z : ℤ,
      (D : ℂ) * (iteratedDeriv 0 (cdtComplexH Complex.I) 0 / ((Nat.factorial 0 : ℕ) : ℂ)) =
        (z : ℂ) := by
  rintro ⟨D, hD, z, hz⟩
  rw [iteratedDeriv_zero, cdtComplexH_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hz
  have him := congrArg Complex.im hz
  simp at him
  omega

/-- **O3 (irrational real `c` also breaks clearing):** for `c = √2`, no nonzero natural number
clears the `0`-th Taylor coefficient `-√2` of `cdtComplexH √2`. -/
theorem o3_irrational_real_c_breaks_int_clearing :
    ¬ ∃ D : ℕ, 0 < D ∧ ∃ z : ℤ,
      (D : ℂ) * (iteratedDeriv 0 (cdtComplexH (Real.sqrt 2 : ℂ)) 0 /
        ((Nat.factorial 0 : ℕ) : ℂ)) = (z : ℂ) := by
  rintro ⟨D, hD, z, hz⟩
  rw [iteratedDeriv_zero, cdtComplexH_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hz
  have hre := congrArg Complex.re hz
  simp at hre
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  apply irrational_sqrt_two
  refine ⟨(-(z : ℚ) / (D : ℚ)), ?_⟩
  push_cast
  field_simp
  linarith

end Hankel

end PiTower.HolonomyTaylorAndHankelBridge
