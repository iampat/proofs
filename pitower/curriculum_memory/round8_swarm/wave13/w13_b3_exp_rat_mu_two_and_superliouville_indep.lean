import Mathlib
import PiTower.Verified.Round8BivariateGelfondResultant
import PiTower.Verified.Round8ScaleSteppingTrdegThree
import PiTower.Verified.Round8EffectiveTwoSqrt2MeasureAndTrdegThree
import PiTower.Verified.Round8CijsouwSharpEMeasure
import PiTower.Verified.Round8EffectivePiAndLogTwoMeasures

/-!
# Wave 13 Slot 6 (`W13-B3`): Exact Sharp `μ(e^{a/b}) = 2` & Super-Liouville Independence

1. **Part 1:** Using the 3-term Hermite-Pade recurrence for `exp(a / b)` (`a, b ≥ 1`):
   - `sharp_exp_inv_nat_rat_approx_log`: sharp `c / (q^2 * log(q + 2))` lower bound for `exp(1 / k)`.
   - `not_liouvilleWith_exp_rat_of_two_lt`: exact irrationality exponent `μ(exp r) = 2` for every
     nonzero rational `r : ℚ`.
2. **Part 2:** Parametric `IsSuperLiouville` algebraic independence (`IsSuperLiouville`,
   `superLiouvilleConst`, `algIndep_of_poly_measure_gen_and_superLiouville`, and
   `algIndep_classical_constants_and_superLiouville`).
3. **Part 3:** `O3` controls (`o3_exp_zero_is_rational`, `o3_superLiouville_pair_fails_for_self`).
-/

namespace PiTower.Staging.W13B3ExpRatMuTwoAndSuperLiouvilleIndep

noncomputable section

open PiTower.Round8BivariateGelfondResultant
open PiTower.Round8ScaleSteppingTrdegThree
open PiTower.Round8EffectiveTwoSqrt2MeasureAndTrdegThree
open MeasureTheory

/-! ## Part 1: Exact Sharp `μ(e^{a/b}) = 2` for All Nonzero Rationals `r = a / b` -/

section PadeRecurrenceAndIntegral

def padeA (a b : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => a - 2 * b
  | n + 2 => -2 * (2 * (n : ℤ) + 3) * b * padeA a b (n + 1) + a ^ 2 * padeA a b n

def padeB (a b : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => -a - 2 * b
  | n + 2 => -2 * (2 * (n : ℤ) + 3) * b * padeB a b (n + 1) + a ^ 2 * padeB a b n

theorem pade_det (a b : ℤ) (n : ℕ) :
    padeA a b n * padeB a b (n + 1) - padeA a b (n + 1) * padeB a b n =
      (-1 : ℤ) ^ (n + 1) * 2 * a ^ (2 * n + 1) := by
  induction n with
  | zero => simp [padeA, padeB]; ring
  | succ n ih =>
    have hstep : padeA a b (n + 1) * padeB a b (n + 2) - padeA a b (n + 2) * padeB a b (n + 1) =
        -(a ^ 2) * (padeA a b n * padeB a b (n + 1) - padeA a b (n + 1) * padeB a b n) := by
      simp only [padeA, padeB]; ring
    rw [hstep, ih, show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add, pow_succ (-1 : ℤ)]; ring

def padeJ (r : ℝ) (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n * Real.exp (r * x)

def padeI (a b : ℕ) (n : ℕ) : ℝ :=
  (a : ℝ) ^ (2 * n + 1) / ((Nat.factorial n : ℝ) * (b : ℝ) ^ (n + 1)) * padeJ ((a : ℝ) / (b : ℝ)) n

private lemma hasDerivAt_exp_mul (r x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (r * t)) (Real.exp (r * x) * r) x :=
  ((Real.hasDerivAt_exp (r * x)).comp x ((hasDerivAt_id' x).const_mul r)).congr_deriv (by ring)

private lemma hasDerivAt_one_sub (x : ℝ) : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (-1) x :=
  ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)

private lemma hasDerivAt_one_sub_pow (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (1 - t) ^ m) (-((m : ℝ) * (1 - x) ^ (m - 1))) x :=
  ((hasDerivAt_pow m (1 - x)).comp x (hasDerivAt_one_sub x)).congr_deriv (by ring)

private lemma padeJ_zero {r : ℝ} (hr : r ≠ 0) : padeJ r 0 = (Real.exp r - 1) / r := by
  unfold padeJ
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Real.exp (r * t) / r) (x ^ 0 * (1 - x) ^ 0 * Real.exp (r * x)) x :=
    fun x _ => ((hasDerivAt_exp_mul r x).div_const r).congr_deriv (by field_simp [hr])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by continuity) 0 1)]
  simp [sub_div]

private lemma padeJ_one {r : ℝ} (hr : r ≠ 0) :
    padeJ r 1 = (1 / r ^ 2 - 2 / r ^ 3) * Real.exp r + (1 / r ^ 2 + 2 / r ^ 3) := by
  unfold padeJ
  let F : ℝ → ℝ := fun t => (t * (1 - t) / r - (1 - 2 * t) / r ^ 2 - 2 / r ^ 3) * Real.exp (r * t)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (x ^ 1 * (1 - x) ^ 1 * Real.exp (r * x)) x := fun x _ => by
    have h1 : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * x) x :=
      ((hasDerivAt_id' x).fun_mul (hasDerivAt_one_sub x)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) x :=
      ((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).const_mul 2)).congr_deriv (by ring)
    have hpoly : HasDerivAt (fun t : ℝ => t * (1 - t) / r - (1 - 2 * t) / r ^ 2 - 2 / r ^ 3)
        ((1 - 2 * x) / r + 2 / r ^ 2) x :=
      (((h1.div_const r).fun_sub (h2.div_const (r ^ 2))).fun_sub (hasDerivAt_const x (2 / r ^ 3))).congr_deriv (by ring)
    exact (hpoly.fun_mul (hasDerivAt_exp_mul r x)).congr_deriv (by field_simp [hr]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by continuity) 0 1)]
  dsimp [F]; simp only [mul_one, mul_zero, Real.exp_zero]; ring

private lemma padeJ_recurrence {r : ℝ} (hr : r ≠ 0) (n : ℕ) :
    padeJ r (n + 2) = (((n + 2 : ℝ) * (n + 1 : ℝ)) * padeJ r n -
      2 * (n + 2 : ℝ) * (2 * (n : ℝ) + 3) * padeJ r (n + 1)) / r ^ 2 := by
  let u : ℝ → ℝ := fun t => t ^ (n + 2) * (1 - t) ^ (n + 2)
  let u1 : ℝ → ℝ := fun t => (n + 2 : ℝ) * t ^ (n + 1) * (1 - t) ^ (n + 1) * (1 - 2 * t)
  let u2 : ℝ → ℝ := fun t => (n + 2 : ℝ) * (n + 1 : ℝ) * t ^ n * (1 - t) ^ n -
    2 * (n + 2 : ℝ) * (2 * (n : ℝ) + 3) * t ^ (n + 1) * (1 - t) ^ (n + 1)
  have hu1 : ∀ x : ℝ, HasDerivAt u (u1 x) x := fun x =>
    ((hasDerivAt_pow (n + 2) x).fun_mul (hasDerivAt_one_sub_pow (n + 2) x)).congr_deriv (by dsimp [u1]; push_cast; simp; ring)
  have hu2 : ∀ x : ℝ, HasDerivAt u1 (u2 x) x := fun x => by
    have hlin : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) x :=
      ((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).const_mul 2)).congr_deriv (by ring)
    exact ((((hasDerivAt_pow (n + 1) x).const_mul (n + 2 : ℝ)).fun_mul
      (hasDerivAt_one_sub_pow (n + 1) x)).fun_mul hlin).congr_deriv (by dsimp [u2]; push_cast; simp; ring)
  let G : ℝ → ℝ := fun t => (u t / r - u1 t / r ^ 2) * Real.exp (r * t)
  have hG : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G ((u x - u2 x / r ^ 2) * Real.exp (r * x)) x := fun x _ =>
    ((((hu1 x).div_const r).fun_sub ((hu2 x).div_const (r ^ 2))).fun_mul (hasDerivAt_exp_mul r x)).congr_deriv (by field_simp [hr]; ring)
  have hint_u : IntervalIntegrable (fun x : ℝ => u x * Real.exp (r * x)) volume 0 1 := Continuous.intervalIntegrable (by dsimp [u]; continuity) 0 1
  have hint_n : IntervalIntegrable (fun x : ℝ => x ^ n * (1 - x) ^ n * Real.exp (r * x)) volume 0 1 := Continuous.intervalIntegrable (by continuity) 0 1
  have hint_n1 : IntervalIntegrable (fun x : ℝ => x ^ (n + 1) * (1 - x) ^ (n + 1) * Real.exp (r * x)) volume 0 1 := Continuous.intervalIntegrable (by continuity) 0 1
  have hzero : ∫ x in (0 : ℝ)..1, (u x - u2 x / r ^ 2) * Real.exp (r * x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (Continuous.intervalIntegrable (by dsimp [u, u2]; continuity) 0 1)]
    dsimp [G, u, u1]; simp [zero_pow (by omega : n + 2 ≠ 0), zero_pow (by omega : n + 1 ≠ 0)]
  have hfun : (fun x : ℝ => (u x - u2 x / r ^ 2) * Real.exp (r * x)) = fun x : ℝ => u x * Real.exp (r * x) -
      (((n + 2 : ℝ) * (n + 1 : ℝ) / r ^ 2) * (x ^ n * (1 - x) ^ n * Real.exp (r * x)) -
        (2 * (n + 2 : ℝ) * (2 * (n : ℝ) + 3) / r ^ 2) * (x ^ (n + 1) * (1 - x) ^ (n + 1) * Real.exp (r * x))) := by
    ext x; dsimp [u, u2]; ring
  rw [hfun, intervalIntegral.integral_sub hint_u ((hint_n.const_mul _).sub (hint_n1.const_mul _)),
    intervalIntegral.integral_sub (hint_n.const_mul _) (hint_n1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hzero
  change padeJ r (n + 2) - (((n + 2 : ℝ) * (n + 1 : ℝ) / r ^ 2) * padeJ r n -
    (2 * (n + 2 : ℝ) * (2 * (n : ℝ) + 3) / r ^ 2) * padeJ r (n + 1)) = 0 at hzero
  linarith [show (((n + 2 : ℝ) * (n + 1 : ℝ) / r ^ 2) * padeJ r n -
      (2 * (n + 2 : ℝ) * (2 * (n : ℝ) + 3) / r ^ 2) * padeJ r (n + 1)) =
      (((n + 2 : ℝ) * (n + 1 : ℝ)) * padeJ r n - 2 * (n + 2 : ℝ) * (2 * (n : ℝ) + 3) * padeJ r (n + 1)) / r ^ 2 by ring]

theorem padeI_eq_linear_form {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    padeI a b n = (padeA a b n : ℝ) * Real.exp ((a : ℝ) / (b : ℝ)) - (padeB a b n : ℝ) := by
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr0 : (a : ℝ) / (b : ℝ) ≠ 0 := div_ne_zero ha0 hb0
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => unfold padeI; rw [padeJ_zero hr0]; simp [padeA, padeB]; field_simp [ha0, hb0]
    | 1 =>
      unfold padeI; rw [padeJ_one hr0]
      simp only [padeA, padeB, Nat.factorial_one, Nat.cast_one, mul_one, show 2 * 1 + 1 = 3 by decide, show 1 + 1 = 2 by decide]
      push_cast; field_simp [ha0, hb0]; ring
    | m + 2 =>
      have hm_fact : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hI_rec : padeI a b (m + 2) = -2 * (2 * (m : ℝ) + 3) * (b : ℝ) * padeI a b (m + 1) + (a : ℝ) ^ 2 * padeI a b m := by
        unfold padeI
        rw [padeJ_recurrence hr0 m,
          show (Nat.factorial (m + 2) : ℝ) = (m + 2 : ℝ) * (m + 1 : ℝ) * (Nat.factorial m : ℝ) by rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring,
          show (Nat.factorial (m + 1) : ℝ) = (m + 1 : ℝ) * (Nat.factorial m : ℝ) by rw [Nat.factorial_succ]; push_cast; ring,
          show (a : ℝ) ^ (2 * (m + 2) + 1) = (a : ℝ) ^ 4 * (a : ℝ) ^ (2 * m + 1) by rw [show 2 * (m + 2) + 1 = (2 * m + 1) + 4 by omega, pow_add]; ring,
          show (a : ℝ) ^ (2 * (m + 1) + 1) = (a : ℝ) ^ 2 * (a : ℝ) ^ (2 * m + 1) by rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]; ring,
          show (b : ℝ) ^ (m + 2 + 1) = (b : ℝ) ^ 2 * (b : ℝ) ^ (m + 1) by rw [show m + 2 + 1 = (m + 1) + 2 by omega, pow_add]; ring,
          show (b : ℝ) ^ (m + 1 + 1) = (b : ℝ) * (b : ℝ) ^ (m + 1) by rw [show m + 1 + 1 = (m + 1) + 1 by omega, pow_add]; ring]
        field_simp [ha0, hb0, hm_fact, show (m + 1 : ℝ) ≠ 0 by positivity, show (m + 2 : ℝ) ≠ 0 by positivity]; ring
      rw [hI_rec, ih m (by omega), ih (m + 1) (by omega)]; simp only [padeA, padeB]; push_cast; ring

private lemma padeI_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) : 0 < padeI a b n := by
  unfold padeI padeJ
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  refine mul_pos (by positivity) (intervalIntegral.integral_pos zero_lt_one
    (Continuous.continuousOn (by fun_prop)) ?_ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by positivity⟩)
  intro x hx; have := hx.1.le; have := sub_nonneg.mpr hx.2; positivity

private lemma padeI_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    padeI a b n ≤ (a : ℝ) ^ (2 * n + 1) * Real.exp ((a : ℝ) / (b : ℝ)) /
      ((4 : ℝ) ^ n * (Nat.factorial n : ℝ) * (b : ℝ) ^ (n + 1)) := by
  unfold padeI padeJ
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hmono : (∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n * Real.exp ((a : ℝ) / (b : ℝ) * x)) ≤
      ∫ _x in (0 : ℝ)..1, (1 / 4 : ℝ) ^ n * Real.exp ((a : ℝ) / (b : ℝ)) := by
    refine intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) 0 1) (by simp) fun x hx => ?_
    have hpow_le : x ^ n * (1 - x) ^ n ≤ (1 / 4 : ℝ) ^ n := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (by nlinarith [sq_nonneg (x - 1 / 2)]) n
    have hexp_le : Real.exp ((a : ℝ) / (b : ℝ) * x) ≤ Real.exp ((a : ℝ) / (b : ℝ)) :=
      Real.exp_le_exp.mpr (by simpa using mul_le_mul_of_nonneg_left hx.2 (by positivity : 0 ≤ (a : ℝ) / (b : ℝ)))
    exact mul_le_mul hpow_le hexp_le (Real.exp_pos _).le (by positivity)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hmono
  calc (a : ℝ) ^ (2 * n + 1) / ((Nat.factorial n : ℝ) * (b : ℝ) ^ (n + 1)) *
          ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n * Real.exp ((a : ℝ) / (b : ℝ) * x)
      ≤ (a : ℝ) ^ (2 * n + 1) / ((Nat.factorial n : ℝ) * (b : ℝ) ^ (n + 1)) * ((1 / 4 : ℝ) ^ n * Real.exp ((a : ℝ) / (b : ℝ))) := by gcongr
    _ = (a : ℝ) ^ (2 * n + 1) * Real.exp ((a : ℝ) / (b : ℝ)) / ((4 : ℝ) ^ n * (Nat.factorial n : ℝ) * (b : ℝ) ^ (n + 1)) := by rw [one_div, inv_pow]; ring

private lemma pade_rat_lower_of_nz {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {p : ℤ} {q m : ℕ} (hq : 1 ≤ q) (hqI : (q : ℝ) * padeI a b m ≤ 1 / 2)
    (hnz : p * padeA a b m - (q : ℤ) * padeB a b m ≠ 0) :
    0 < ((padeA a b m).natAbs : ℝ) ∧
      1 / (2 * (q : ℝ) * ((padeA a b m).natAbs : ℝ)) ≤ |Real.exp ((a : ℝ) / (b : ℝ)) - (p : ℝ) / (q : ℝ)| := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hnz_real : (1 : ℝ) ≤ |(p : ℝ) * (padeA a b m : ℝ) - (q : ℝ) * (padeB a b m : ℝ)| := by
    have hcast : ((p * padeA a b m - (q : ℤ) * padeB a b m : ℤ) : ℝ) =
        (p : ℝ) * (padeA a b m : ℝ) - (q : ℝ) * (padeB a b m : ℝ) := by push_cast; ring
    rw [← hcast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast (by omega : 1 ≤ (p * padeA a b m - (q : ℤ) * padeB a b m).natAbs)
  have hid : (padeA a b m : ℝ) * ((q : ℝ) * Real.exp ((a : ℝ) / (b : ℝ)) - (p : ℝ)) =
      (q : ℝ) * padeI a b m - ((p : ℝ) * (padeA a b m : ℝ) - (q : ℝ) * (padeB a b m : ℝ)) := by
    rw [padeI_eq_linear_form ha hb m]; ring
  have htri : (1 : ℝ) / 2 ≤ ((padeA a b m).natAbs : ℝ) * |(q : ℝ) * Real.exp ((a : ℝ) / (b : ℝ)) - (p : ℝ)| := by
    have habs_id : ((padeA a b m).natAbs : ℝ) * |(q : ℝ) * Real.exp ((a : ℝ) / (b : ℝ)) - (p : ℝ)| =
        |(q : ℝ) * padeI a b m - ((p : ℝ) * (padeA a b m : ℝ) - (q : ℝ) * (padeB a b m : ℝ))| := by
      rw [← hid, abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs_id, abs_sub_comm]
    have h1 := abs_sub_abs_le_abs_sub ((p : ℝ) * (padeA a b m : ℝ) - (q : ℝ) * (padeB a b m : ℝ)) ((q : ℝ) * padeI a b m)
    have h2 : |(q : ℝ) * padeI a b m| ≤ 1 / 2 := by rwa [abs_of_nonneg (mul_nonneg hq_pos.le (padeI_pos ha hb m).le)]
    linarith
  have hAm_pos : (0 : ℝ) < ((padeA a b m).natAbs : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : ((padeA a b m).natAbs : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, zero_mul] at htri; linarith
  have hq_eq : |Real.exp ((a : ℝ) / (b : ℝ)) - (p : ℝ) / (q : ℝ)| =
      |(q : ℝ) * Real.exp ((a : ℝ) / (b : ℝ)) - (p : ℝ)| / (q : ℝ) := by
    rw [show Real.exp ((a : ℝ) / (b : ℝ)) - (p : ℝ) / (q : ℝ) =
      ((q : ℝ) * Real.exp ((a : ℝ) / (b : ℝ)) - (p : ℝ)) / (q : ℝ) by field_simp [hq_pos.ne'],
      abs_div, abs_of_pos hq_pos]
  refine ⟨hAm_pos, ?_⟩
  rw [hq_eq, div_le_div_iff₀ (by positivity) hq_pos]; rw [div_le_iff₀ (by norm_num)] at htri; nlinarith

end PadeRecurrenceAndIntegral

section UnitFractionSharpLog

private lemma padeA_unit_mono_and_bound {k : ℕ} (hk : 1 ≤ k) :
    ∀ n : ℕ, (padeA 1 k n).natAbs ≤ (padeA 1 k (n + 1)).natAbs ∧
      (padeA 1 k (n + 1)).natAbs ≤ 4 * k * (n + 1) * (padeA 1 k n).natAbs := by
  intro n
  induction n with
  | zero =>
    simp only [padeA, Nat.zero_add, mul_one]
    have hk1 : (1 - 2 * (k : ℤ)).natAbs = 2 * k - 1 := by omega
    rw [show (1 : ℤ).natAbs = 1 by decide, hk1]; omega
  | succ m ih =>
    have hA_rec : padeA 1 (k : ℤ) (m + 2) =
        -2 * (2 * (m : ℤ) + 3) * (k : ℤ) * padeA 1 (k : ℤ) (m + 1) + padeA 1 (k : ℤ) m := by simp [padeA]
    have hmul : (-2 * (2 * (m : ℤ) + 3) * (k : ℤ) * padeA 1 (k : ℤ) (m + 1)).natAbs =
        2 * (2 * m + 3) * k * (padeA 1 (k : ℤ) (m + 1)).natAbs := by
      simp only [Int.natAbs_mul]
      rw [show (-2 : ℤ).natAbs = 2 by decide,
        show (2 * (m : ℤ) + 3).natAbs = 2 * m + 3 by exact_mod_cast Int.natAbs_natCast (2 * m + 3), Int.natAbs_natCast]
    have hupper : (padeA 1 (k : ℤ) (m + 2)).natAbs ≤
        2 * (2 * m + 3) * k * (padeA 1 (k : ℤ) (m + 1)).natAbs + (padeA 1 (k : ℤ) m).natAbs := by
      rw [hA_rec]; exact (Int.natAbs_add_le _ _).trans (by rw [hmul])
    have hlower : 2 * (2 * m + 3) * k * (padeA 1 (k : ℤ) (m + 1)).natAbs ≤
        (padeA 1 (k : ℤ) (m + 2)).natAbs + (padeA 1 (k : ℤ) m).natAbs := by
      have h1 : (-2 * (2 * (m : ℤ) + 3) * (k : ℤ) * padeA 1 (k : ℤ) (m + 1)).natAbs ≤
          (padeA 1 (k : ℤ) (m + 2)).natAbs + (-padeA 1 (k : ℤ) m).natAbs := by
        rw [show -2 * (2 * (m : ℤ) + 3) * (k : ℤ) * padeA 1 (k : ℤ) (m + 1) =
          padeA 1 (k : ℤ) (m + 2) + (-padeA 1 (k : ℤ) m) by rw [hA_rec]; ring]
        exact Int.natAbs_add_le _ _
      rwa [hmul, Int.natAbs_neg] at h1
    have hmono : (padeA 1 (k : ℤ) (m + 1)).natAbs ≤ (padeA 1 (k : ℤ) (m + 2)).natAbs := by
      have h6 := Nat.mul_le_mul_right (padeA 1 (k : ℤ) (m + 1)).natAbs (by nlinarith : 6 ≤ 2 * (2 * m + 3) * k)
      omega
    have hbd : (padeA 1 (k : ℤ) (m + 2)).natAbs ≤ 4 * k * (m + 2) * (padeA 1 (k : ℤ) (m + 1)).natAbs :=
      calc (padeA 1 (k : ℤ) (m + 2)).natAbs ≤ 2 * (2 * m + 3) * k * (padeA 1 (k : ℤ) (m + 1)).natAbs + (padeA 1 (k : ℤ) m).natAbs := hupper
        _ ≤ 2 * (2 * m + 3) * k * (padeA 1 (k : ℤ) (m + 1)).natAbs + (padeA 1 (k : ℤ) (m + 1)).natAbs := Nat.add_le_add_left ih.1 _
        _ = (2 * (2 * m + 3) * k + 1) * (padeA 1 (k : ℤ) (m + 1)).natAbs := by ring
        _ ≤ 4 * k * (m + 2) * (padeA 1 (k : ℤ) (m + 1)).natAbs := Nat.mul_le_mul_right _ (by nlinarith)
    exact ⟨hmono, hbd⟩

private lemma padeA_unit_le_factorial {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (padeA 1 k n).natAbs ≤ (4 * k) ^ n * Nat.factorial n := by
  induction n with
  | zero => simp [padeA]
  | succ m ih =>
    calc (padeA 1 (k : ℤ) (m + 1)).natAbs ≤ 4 * k * (m + 1) * (padeA 1 (k : ℤ) m).natAbs := (padeA_unit_mono_and_bound hk m).2
      _ ≤ 4 * k * (m + 1) * ((4 * k) ^ m * Nat.factorial m) := Nat.mul_le_mul_left _ ih
      _ = (4 * k) ^ (m + 1) * Nat.factorial (m + 1) := by rw [pow_succ', Nat.factorial_succ]; ring

private lemma padeI_unit_upper {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    padeI 1 k n ≤ 3 / ((4 : ℝ) ^ n * (Nat.factorial n : ℝ) * (k : ℝ) ^ (n + 1)) := by
  have hexp_le3 : Real.exp ((1 : ℝ) / (k : ℝ)) ≤ 3 :=
    (Real.exp_le_exp.mpr (div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity))).trans
      (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
  have h := padeI_le (a := 1) (b := k) le_rfl hk n
  simp only [Nat.cast_one, one_pow, one_mul] at h; exact h.trans (div_le_div_of_nonneg_right hexp_le3 (by positivity))

private lemma padeI_unit_lower {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ ((padeA 1 k (n + 1)).natAbs : ℝ) * padeI 1 k n := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have heq : (padeA 1 k (n + 1) : ℝ) * padeI 1 k n - (padeA 1 k n : ℝ) * padeI 1 k (n + 1) =
      (padeA 1 k n * padeB 1 k (n + 1) - padeA 1 k (n + 1) * padeB 1 k n : ℤ) := by
    rw [padeI_eq_linear_form le_rfl hk n, padeI_eq_linear_form le_rfl hk (n + 1)]; push_cast; ring
  rw [pade_det] at heq
  have habs_det : |(((-1 : ℤ) ^ (n + 1) * 2 * (1 : ℤ) ^ (2 * n + 1) : ℤ) : ℝ)| = 2 := by push_cast; simp [abs_mul]
  have htri : (2 : ℝ) ≤ ((padeA 1 k (n + 1)).natAbs : ℝ) * padeI 1 k n + ((padeA 1 k n).natAbs : ℝ) * padeI 1 k (n + 1) := by
    calc (2 : ℝ) = |(padeA 1 k (n + 1) : ℝ) * padeI 1 k n - (padeA 1 k n : ℝ) * padeI 1 k (n + 1)| := by rw [heq, habs_det]
      _ ≤ |(padeA 1 k (n + 1) : ℝ) * padeI 1 k n| + |(padeA 1 k n : ℝ) * padeI 1 k (n + 1)| := abs_sub _ _
      _ = ((padeA 1 k (n + 1)).natAbs : ℝ) * padeI 1 k n + ((padeA 1 k n).natAbs : ℝ) * padeI 1 k (n + 1) := by
          rw [abs_mul, abs_mul, abs_of_pos (padeI_pos le_rfl hk n), abs_of_pos (padeI_pos le_rfl hk (n + 1))]
          simp only [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hprod_le : ((padeA 1 k n).natAbs : ℝ) * padeI 1 k (n + 1) ≤ 1 := by
    have hAn_bd : ((padeA 1 k n).natAbs : ℝ) ≤ (4 * (k : ℝ)) ^ n * (Nat.factorial n : ℝ) := by exact_mod_cast padeA_unit_le_factorial hk n
    have hmul := mul_le_mul hAn_bd (padeI_unit_upper hk (n + 1)) (padeI_pos le_rfl hk (n + 1)).le (by positivity)
    have hfact : (Nat.factorial (n + 1) : ℝ) = (n + 1 : ℝ) * (Nat.factorial n : ℝ) := by rw [Nat.factorial_succ]; push_cast; ring
    have hn_fact_ne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hsimpl : ((4 * (k : ℝ)) ^ n * (Nat.factorial n : ℝ)) *
          (3 / ((4 : ℝ) ^ (n + 1) * (Nat.factorial (n + 1) : ℝ) * (k : ℝ) ^ (n + 2))) = 3 / (4 * (n + 1 : ℝ) * (k : ℝ) ^ 2) := by
      rw [hfact, mul_pow, pow_succ (4 : ℝ) n, show (k : ℝ) ^ (n + 2) = (k : ℝ) ^ n * (k : ℝ) ^ 2 by rw [← pow_add]]
      field_simp [hkpos.ne', hn_fact_ne]
    rw [hsimpl] at hmul
    have hden : (3 : ℝ) ≤ 4 * (n + 1 : ℝ) * (k : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1)
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith [sq_nonneg ((k : ℝ) - 1)]
    exact hmul.trans (div_le_one_of_le₀ hden (by positivity))
  linarith

/-- **Part 1.1: Exact Sharp `q^2 log(q + 2)` Lower Bound for `exp (1 / k)` (`1 ≤ k`).** -/
theorem sharp_exp_inv_nat_rat_approx_log {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℤ) (q : ℕ), 2 ≤ q →
        c / ((q : ℝ) ^ 2 * Real.log ((q : ℝ) + 2)) ≤ |Real.exp (1 / (k : ℝ)) - (p : ℝ) / (q : ℝ)| := by
  refine ⟨1 / (192 * (k : ℝ)), by positivity, fun p q hq => ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let U : ℕ → ℝ := fun n => 3 / ((4 : ℝ) ^ n * (Nat.factorial n : ℝ) * (k : ℝ) ^ (n + 1))
  have hexists : ∃ n : ℕ, 1 ≤ n ∧ (q : ℝ) * U n ≤ 1 / 2 := by
    refine ⟨6 * q + 1, by omega, ?_⟩
    have hnat4 : ∀ m : ℕ, m ≤ 4 ^ m := fun m => by
      induction m with | zero => simp | succ m ih => have := Nat.one_le_pow m 4 (by omega); rw [pow_succ]; omega
    have h4_ge : 6 * (q : ℝ) ≤ (4 : ℝ) ^ (6 * q + 1) := by have := hnat4 (6 * q + 1); exact_mod_cast (by omega : 6 * q ≤ 4 ^ (6 * q + 1))
    have hden_ge : 6 * (q : ℝ) ≤ (4 : ℝ) ^ (6 * q + 1) * (Nat.factorial (6 * q + 1) : ℝ) * (k : ℝ) ^ (6 * q + 2) := by
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ (6 * q + 2) := one_le_pow₀ (by exact_mod_cast hk)
      have hf_ge1 : (1 : ℝ) ≤ (Nat.factorial (6 * q + 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (6 * q + 1)
      calc 6 * (q : ℝ) = (6 * (q : ℝ)) * 1 * 1 := by ring
        _ ≤ (4 : ℝ) ^ (6 * q + 1) * (Nat.factorial (6 * q + 1) : ℝ) * (k : ℝ) ^ (6 * q + 2) := by gcongr
    dsimp [U]; rw [show (6 * q + 1) + 1 = 6 * q + 2 by omega]
    calc (q : ℝ) * (3 / ((4 : ℝ) ^ (6 * q + 1) * (Nat.factorial (6 * q + 1) : ℝ) * (k : ℝ) ^ (6 * q + 2)))
        ≤ (q : ℝ) * (3 / (6 * (q : ℝ))) := by gcongr
      _ = 1 / 2 := by field_simp [hq_pos.ne']; ring
  generalize hn_def : Nat.find hexists = n
  have hn_spec : 1 ≤ n ∧ (q : ℝ) * U n ≤ 1 / 2 := hn_def ▸ Nat.find_spec hexists
  have hn1 : 1 ≤ n := hn_spec.1
  have hqIn : (q : ℝ) * padeI 1 k n ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (padeI_unit_upper hk n) hq_pos.le).trans hn_spec.2
  have hlog_ge1 : 1 ≤ Real.log ((q : ℝ) + 2) := by
    have : (4 : ℝ) ≤ (q : ℝ) + 2 := by exact_mod_cast (by omega : 4 ≤ q + 2)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hAn_pos : 0 < (padeA 1 k n).natAbs := by
    have hmono : ∀ m : ℕ, 1 ≤ (padeA 1 k m).natAbs := fun m => by
      induction m with | zero => simp [padeA] | succ m ih => exact ih.trans (padeA_unit_mono_and_bound hk m).1
    exact hmono n
  have hAn_posR : (0 : ℝ) < ((padeA 1 k n).natAbs : ℝ) := by exact_mod_cast hAn_pos
  have hprev_prod : ∀ (_ : 2 ≤ n), (4 : ℝ) ^ (n - 1) * (Nat.factorial (n - 1) : ℝ) * (k : ℝ) ^ n < 6 * (q : ℝ) := by
    intro _
    have hprev_gt : 1 / 2 < (q : ℝ) * U (n - 1) := by
      by_contra hle; push Not at hle; exact Nat.find_min hexists (by rw [hn_def]; omega) ⟨by omega, hle⟩
    dsimp [U] at hprev_gt; rw [show n - 1 + 1 = n by omega, mul_div_assoc', lt_div_iff₀ (by positivity)] at hprev_gt; linarith
  have hn_le_log : (n : ℝ) ≤ 4 * Real.log ((q : ℝ) + 2) := by
    by_cases hn_eq1 : n = 1
    · rw [hn_eq1]; simp; linarith
    · have hprod_lt := hprev_prod (by omega)
      have h4_lt : (4 : ℝ) ^ (n - 1) < 6 * (q : ℝ) := by
        have h1 : (1 : ℝ) ≤ (Nat.factorial (n - 1) : ℝ) * (k : ℝ) ^ n :=
          one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos (n - 1)) (one_le_pow₀ (by exact_mod_cast hk))
        exact (le_mul_of_one_le_right (by positivity) h1).trans_lt (by linarith)
      have hexp_lt : Real.exp (n : ℝ) < ((q : ℝ) + 2) ^ 4 := by
        have he1_le3 : Real.exp 1 ≤ 3 := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
        have hexp_n : Real.exp (n : ℝ) = Real.exp 1 * Real.exp ((n - 1 : ℕ) : ℝ) := by
          rw [← Real.exp_add]; congr 1; rw [Nat.cast_sub hn1]; simp
        have hexp_pow : Real.exp ((n - 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (n - 1) := by
          calc Real.exp ((n - 1 : ℕ) : ℝ) = Real.exp ((n - 1 : ℕ) * (1 : ℝ)) := by rw [mul_one]
            _ = (Real.exp 1) ^ (n - 1) := Real.exp_nat_mul 1 (n - 1)
            _ ≤ (4 : ℝ) ^ (n - 1) := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) (n - 1)
        have hq4 : (4 : ℝ) ≤ (q : ℝ) + 2 := by exact_mod_cast (by omega : 4 ≤ q + 2)
        have hq3 : (18 : ℝ) ≤ ((q : ℝ) + 2) ^ 3 := (by norm_num : (18 : ℝ) ≤ 4 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hq4 3)
        calc Real.exp (n : ℝ) = Real.exp 1 * Real.exp ((n - 1 : ℕ) : ℝ) := hexp_n
          _ ≤ 3 * (4 : ℝ) ^ (n - 1) := mul_le_mul he1_le3 hexp_pow (Real.exp_pos _).le (by norm_num)
          _ < 3 * (6 * (q : ℝ)) := by gcongr
          _ ≤ 18 * ((q : ℝ) + 2) := by linarith
          _ ≤ ((q : ℝ) + 2) ^ 3 * ((q : ℝ) + 2) := by gcongr
          _ = ((q : ℝ) + 2) ^ 4 := by ring
      have hlog_lt := Real.log_lt_log (Real.exp_pos (n : ℝ)) hexp_lt
      rw [Real.log_exp, Real.log_pow] at hlog_lt; exact hlog_lt.le
  by_cases hnum0 : p * padeA 1 k n - (q : ℤ) * padeB 1 k n = 0
  · have hdvd_A : (padeA 1 k n).natAbs ∣ 2 * q := by
      have hmul : (padeA 1 k n) * ((q : ℤ) * padeB 1 k (n + 1) - p * padeA 1 k (n + 1)) =
          (q : ℤ) * (padeA 1 k n * padeB 1 k (n + 1) - padeA 1 k (n + 1) * padeB 1 k n) := by
        linear_combination -(padeA 1 k (n + 1)) * hnum0
      rw [pade_det] at hmul
      have hdvdN := Int.natAbs_dvd_natAbs.mpr ⟨_, hmul.symm⟩
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow,
        show (-1 : ℤ).natAbs = 1 by decide, one_pow, one_mul,
        show (2 : ℤ).natAbs = 2 by decide, show (1 : ℤ) ^ (2 * n + 1) = 1 by ring,
        show (1 : ℤ).natAbs = 1 by decide, mul_one] at hdvdN
      simpa [mul_comm] using hdvdN
    have hAn_le_2q : ((padeA 1 k n).natAbs : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) hdvd_A
    have hA_ne : (padeA 1 k n : ℝ) ≠ 0 := fun h0 => by
      have : (padeA 1 k n).natAbs = 0 := Int.natAbs_eq_zero.mpr (by exact_mod_cast h0); omega
    have heq_diff : |Real.exp (1 / (k : ℝ)) - (p : ℝ) / (q : ℝ)| = padeI 1 k n / ((padeA 1 k n).natAbs : ℝ) := by
      have hB_eq : (p : ℝ) / (q : ℝ) = (padeB 1 k n : ℝ) / (padeA 1 k n : ℝ) := by
        have hpq : (p : ℝ) * (padeA 1 k n : ℝ) = (q : ℝ) * (padeB 1 k n : ℝ) := by exact_mod_cast sub_eq_zero.mp hnum0
        field_simp [hq_pos.ne', hA_ne]; linarith
      have hlin : Real.exp (1 / (k : ℝ)) - (padeB 1 k n : ℝ) / (padeA 1 k n : ℝ) = padeI 1 k n / (padeA 1 k n : ℝ) := by
        have hI := padeI_eq_linear_form le_rfl hk n; simp only [Nat.cast_one] at hI; field_simp [hA_ne]; linarith
      rw [hB_eq, hlin, abs_div, abs_of_pos (padeI_pos le_rfl hk n), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hAn1_bd : ((padeA 1 k (n + 1)).natAbs : ℝ) ≤ 4 * (k : ℝ) * ((n : ℝ) + 1) * ((padeA 1 k n).natAbs : ℝ) := by
      exact_mod_cast (padeA_unit_mono_and_bound hk n).2
    have hI_ge : 1 / (4 * (k : ℝ) * ((n : ℝ) + 1) * ((padeA 1 k n).natAbs : ℝ)) ≤ padeI 1 k n := by
      rw [div_le_iff₀ (by positivity)]
      calc (1 : ℝ) ≤ ((padeA 1 k (n + 1)).natAbs : ℝ) * padeI 1 k n := padeI_unit_lower hk hn1
        _ ≤ (4 * (k : ℝ) * ((n : ℝ) + 1) * ((padeA 1 k n).natAbs : ℝ)) * padeI 1 k n :=
            mul_le_mul_of_nonneg_right hAn1_bd (padeI_pos le_rfl hk n).le
        _ = padeI 1 k n * (4 * (k : ℝ) * ((n : ℝ) + 1) * ((padeA 1 k n).natAbs : ℝ)) := by ring
    have hden_le : 4 * (k : ℝ) * ((n : ℝ) + 1) * ((padeA 1 k n).natAbs : ℝ) ^ 2 ≤
        192 * (k : ℝ) * (q : ℝ) ^ 2 * Real.log ((q : ℝ) + 2) := by
      have hn1_le : (n : ℝ) + 1 ≤ 8 * Real.log ((q : ℝ) + 2) := by linarith
      have hsq : ((padeA 1 k n).natAbs : ℝ) ^ 2 ≤ 4 * (q : ℝ) ^ 2 := by nlinarith
      calc 4 * (k : ℝ) * ((n : ℝ) + 1) * ((padeA 1 k n).natAbs : ℝ) ^ 2
          ≤ 4 * (k : ℝ) * (8 * Real.log ((q : ℝ) + 2)) * (4 * (q : ℝ) ^ 2) := by gcongr
        _ ≤ 192 * (k : ℝ) * (q : ℝ) ^ 2 * Real.log ((q : ℝ) + 2) := by
            nlinarith [show 0 ≤ (k : ℝ) * (q : ℝ) ^ 2 * Real.log ((q : ℝ) + 2) by positivity]
    rw [heq_diff]
    calc 1 / (192 * (k : ℝ)) / ((q : ℝ) ^ 2 * Real.log ((q : ℝ) + 2))
        = 1 / (192 * (k : ℝ) * (q : ℝ) ^ 2 * Real.log ((q : ℝ) + 2)) := by ring
      _ ≤ 1 / (4 * (k : ℝ) * ((n : ℝ) + 1) * ((padeA 1 k n).natAbs : ℝ) ^ 2) := by gcongr
      _ = (1 / (4 * (k : ℝ) * ((n : ℝ) + 1) * ((padeA 1 k n).natAbs : ℝ))) / ((padeA 1 k n).natAbs : ℝ) := by
          field_simp [hk_pos.ne', hAn_posR.ne']
      _ ≤ padeI 1 k n / ((padeA 1 k n).natAbs : ℝ) := by gcongr
  · have hAn_le_bd : ((padeA 1 k n).natAbs : ℝ) ≤ 96 * (k : ℝ) * (q : ℝ) * Real.log ((q : ℝ) + 2) := by
      by_cases hn_eq1 : n = 1
      · rw [hn_eq1]
        have hA1 : ((padeA 1 k 1).natAbs : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by simp [padeA]; omega : (padeA 1 (k : ℤ) 1).natAbs ≤ 2 * k)
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
        nlinarith [mul_nonneg hk_pos.le (sub_nonneg.mpr hq1), mul_nonneg (mul_nonneg hk_pos.le hq_pos.le) (sub_nonneg.mpr hlog_ge1)]
      · have hprod_lt := hprev_prod (by omega)
        have hAn_fact : ((padeA 1 k n).natAbs : ℝ) ≤ (4 * (k : ℝ)) ^ n * (Nat.factorial n : ℝ) := by exact_mod_cast padeA_unit_le_factorial hk n
        obtain ⟨m, hm_eq⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have h4k_n : (4 * (k : ℝ)) ^ n * (Nat.factorial n : ℝ) =
            4 * (n : ℝ) * ((4 : ℝ) ^ (n - 1) * (Nat.factorial (n - 1) : ℝ) * (k : ℝ) ^ n) := by
          rw [hm_eq, show m + 1 - 1 = m by omega, Nat.factorial_succ, mul_pow, pow_succ (4 : ℝ) m]; push_cast; ring
        have hAn_le_24 : ((padeA 1 k n).natAbs : ℝ) ≤ 24 * (n : ℝ) * (q : ℝ) := by
          rw [h4k_n] at hAn_fact; nlinarith [show (0 : ℝ) ≤ 4 * (n : ℝ) by positivity]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        calc ((padeA 1 k n).natAbs : ℝ) ≤ 24 * (n : ℝ) * (q : ℝ) := hAn_le_24
          _ ≤ 24 * (4 * Real.log ((q : ℝ) + 2)) * (q : ℝ) := by gcongr
          _ ≤ 96 * (k : ℝ) * (q : ℝ) * Real.log ((q : ℝ) + 2) := by
              nlinarith [show 0 ≤ 96 * Real.log ((q : ℝ) + 2) * (q : ℝ) by positivity]
    have hdiff := (pade_rat_lower_of_nz le_rfl hk (by omega : 1 ≤ q) hqIn hnum0).2
    simp only [Nat.cast_one] at hdiff
    have hden_le : 2 * (q : ℝ) * ((padeA 1 k n).natAbs : ℝ) ≤ 192 * (k : ℝ) * (q : ℝ) ^ 2 * Real.log ((q : ℝ) + 2) :=
      calc 2 * (q : ℝ) * ((padeA 1 k n).natAbs : ℝ) ≤ 2 * (q : ℝ) * (96 * (k : ℝ) * (q : ℝ) * Real.log ((q : ℝ) + 2)) := by gcongr
        _ = 192 * (k : ℝ) * (q : ℝ) ^ 2 * Real.log ((q : ℝ) + 2) := by ring
    calc 1 / (192 * (k : ℝ)) / ((q : ℝ) ^ 2 * Real.log ((q : ℝ) + 2))
        = 1 / (192 * (k : ℝ) * (q : ℝ) ^ 2 * Real.log ((q : ℝ) + 2)) := by ring
      _ ≤ 1 / (2 * (q : ℝ) * ((padeA 1 k n).natAbs : ℝ)) := by gcongr
      _ ≤ |Real.exp (1 / (k : ℝ)) - (p : ℝ) / (q : ℝ)| := hdiff

end UnitFractionSharpLog

section GeneralRationalMuTwo

private lemma padeA_gen_le_factorial {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    (padeA a b n).natAbs ≤ (4 * b + a ^ 2) ^ n * Nat.factorial n := by
  let M : ℕ := 4 * b + a ^ 2
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [padeA]
    | 1 =>
      simp only [padeA, pow_one, Nat.factorial_one, mul_one]
      have ha2 : a ≤ a ^ 2 := by nlinarith
      have h1 : ((a : ℤ) - 2 * (b : ℤ)).natAbs ≤ a + 2 * b := by omega
      omega
    | m + 2 =>
      have hrec : padeA (a : ℤ) (b : ℤ) (m + 2) =
          -2 * (2 * (m : ℤ) + 3) * (b : ℤ) * padeA (a : ℤ) (b : ℤ) (m + 1) + (a : ℤ) ^ 2 * padeA (a : ℤ) (b : ℤ) m := by simp [padeA]
      have htri : (padeA (a : ℤ) (b : ℤ) (m + 2)).natAbs ≤
          2 * (2 * m + 3) * b * (padeA (a : ℤ) (b : ℤ) (m + 1)).natAbs + a ^ 2 * (padeA (a : ℤ) (b : ℤ) m).natAbs := by
        rw [hrec]; refine (Int.natAbs_add_le _ _).trans ?_
        have h1 : (-2 * (2 * (m : ℤ) + 3) * (b : ℤ) * padeA (a : ℤ) (b : ℤ) (m + 1)).natAbs =
            2 * (2 * m + 3) * b * (padeA (a : ℤ) (b : ℤ) (m + 1)).natAbs := by
          simp only [Int.natAbs_mul]
          rw [show (-2 : ℤ).natAbs = 2 by decide,
            show (2 * (m : ℤ) + 3).natAbs = 2 * m + 3 by exact_mod_cast Int.natAbs_natCast (2 * m + 3), Int.natAbs_natCast]
        rw [h1, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      have hM1 : 1 ≤ M := by dsimp [M]; omega
      have h4b : 2 * (2 * m + 3) * b ≤ 4 * b * (m + 2) := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_right b (by omega : 2 * (2 * m + 3) ≤ 4 * (m + 2))
      have hpoly : 2 * (2 * m + 3) * b * M * (m + 1) + a ^ 2 ≤ M ^ 2 * (m + 2) * (m + 1) := by
        have h1 : 2 * (2 * m + 3) * b * M * (m + 1) ≤ 4 * b * (m + 2) * M * (m + 1) := by
          simpa [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_right (M * (m + 1)) h4b
        have ha2_le : a ^ 2 ≤ a ^ 2 * M * (m + 2) * (m + 1) :=
          calc a ^ 2 = a ^ 2 * 1 * 1 * 1 := by ring
            _ ≤ a ^ 2 * M * (m + 2) * (m + 1) := by gcongr <;> omega
        exact (Nat.add_le_add h1 ha2_le).trans_eq (by dsimp [M]; ring)
      calc (padeA (a : ℤ) (b : ℤ) (m + 2)).natAbs
          ≤ 2 * (2 * m + 3) * b * (padeA (a : ℤ) (b : ℤ) (m + 1)).natAbs + a ^ 2 * (padeA (a : ℤ) (b : ℤ) m).natAbs := htri
        _ ≤ 2 * (2 * m + 3) * b * (M ^ (m + 1) * Nat.factorial (m + 1)) + a ^ 2 * (M ^ m * Nat.factorial m) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (ih (m + 1) (by omega))) (Nat.mul_le_mul_left _ (ih m (by omega)))
        _ = (2 * (2 * m + 3) * b * M * (m + 1) + a ^ 2) * (M ^ m * Nat.factorial m) := by rw [Nat.factorial_succ m, pow_succ']; ring
        _ ≤ (M ^ 2 * (m + 2) * (m + 1)) * (M ^ m * Nat.factorial m) := Nat.mul_le_mul_right _ hpoly
        _ = M ^ (m + 2) * Nat.factorial (m + 2) := by
            rw [Nat.factorial_succ, Nat.factorial_succ m, show M ^ (m + 2) = M ^ 2 * M ^ m by rw [← pow_add]; ring_nf]; ring

private lemma pow_le_pow_mul_factorial {T : ℝ} (hT : 1 ≤ T) (n : ℕ) :
    T ^ n ≤ T ^ ⌈T⌉₊ * (Nat.factorial n : ℝ) := by
  induction n with
  | zero => simp [one_le_pow₀ hT]
  | succ m ih =>
    by_cases hm : m < ⌈T⌉₊
    · exact (pow_le_pow_right₀ hT hm).trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.factorial_pos (m + 1)))
    · have hm_ge : (⌈T⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast not_lt.mp hm
      have hT_le_m1 : T ≤ (m + 1 : ℝ) := (Nat.le_ceil T).trans (by linarith)
      rw [pow_succ', Nat.factorial_succ]; push_cast
      calc T * T ^ m ≤ (m + 1 : ℝ) * (T ^ ⌈T⌉₊ * (Nat.factorial m : ℝ)) := mul_le_mul hT_le_m1 ih (by positivity) (by positivity)
        _ = T ^ ⌈T⌉₊ * ((m + 1 : ℝ) * (Nat.factorial m : ℝ)) := by ring

private lemma exp_pos_rat_approx_eps {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℤ) (q : ℕ), 1 ≤ q → c / (q : ℝ) ^ ((2 : ℝ) + ε) ≤ |Real.exp ((a : ℝ) / (b : ℝ)) - (p : ℝ) / (q : ℝ)| := by
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  let E₀ : ℝ := (a : ℝ) * Real.exp ((a : ℝ) / (b : ℝ)) / (b : ℝ)
  let R : ℝ := (a : ℝ) ^ 2 / (4 * (b : ℝ))
  have hE₀_pos : 0 < E₀ := by positivity
  have hR_pos : 0 < R := by positivity
  let U : ℕ → ℝ := fun n => E₀ * R ^ n / (Nat.factorial n : ℝ)
  have hI_le_U : ∀ n : ℕ, padeI a b n ≤ U n := fun n => (padeI_le ha hb n).trans_eq (by
    dsimp [U, E₀, R]
    rw [show (a : ℝ) ^ (2 * n + 1) = (a : ℝ) * ((a : ℝ) ^ 2) ^ n by rw [← pow_mul, mul_comm 2 n, pow_succ'],
      pow_succ' (b : ℝ) n, div_pow]; ring)
  let N₀ : ℕ := max 1 ⌈R⌉₊
  have hU_anti : ∀ m : ℕ, N₀ ≤ m → U (m + 1) ≤ U m := fun m hm => by
    dsimp [U]
    have hm1 : R ≤ (m + 1 : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast (le_trans (le_max_right 1 ⌈R⌉₊) hm).trans (Nat.le_succ m))
    have hfac : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by rw [Nat.factorial_succ]; push_cast; ring
    have hfac_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    calc E₀ * R ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)
        = (E₀ * R ^ m / (Nat.factorial m : ℝ)) * (R / ((m : ℝ) + 1)) := by rw [pow_succ, hfac]; field_simp [hfac_ne]
      _ ≤ (E₀ * R ^ m / (Nat.factorial m : ℝ)) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hm1) (by positivity)
      _ = E₀ * R ^ m / (Nat.factorial m : ℝ) := mul_one _
  let M : ℕ := 4 * b + a ^ 2
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by dsimp [M]; omega : 1 ≤ M)
  let K : ℝ := 2 * (M : ℝ) * R
  let T : ℝ := max 1 ((K * R ^ ε) ^ (1 / ε))
  have hT1 : 1 ≤ T := le_max_left 1 _
  let A_N0 : ℝ := (M : ℝ) ^ (N₀ + 1) * (Nat.factorial (N₀ + 1) : ℝ)
  let C_pow : ℝ := 16 * (M : ℝ) ^ 2 * E₀ * T ^ (ε * (⌈T⌉₊ : ℝ)) * (2 * E₀) ^ ε
  let C_eff : ℝ := max A_N0 C_pow
  have hC_pos : 0 < C_eff := lt_of_lt_of_le (by positivity : 0 < A_N0) (le_max_left _ _)
  refine ⟨1 / (2 * C_eff), by positivity, fun p q hq => ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hexists : ∃ n : ℕ, N₀ ≤ n ∧ (q : ℝ) * U n ≤ 1 / 2 := by
    let T₀ : ℝ := max 1 (2 * R); let B₀ : ℕ := ⌈2 * (q : ℝ) * E₀ * T₀ ^ ⌈T₀⌉₊⌉₊
    refine ⟨max N₀ B₀, le_max_left _ _, ?_⟩; set n := max N₀ B₀
    have h2_pow : 2 * (q : ℝ) * E₀ * T₀ ^ ⌈T₀⌉₊ ≤ (2 : ℝ) ^ n := by
      have h1 : ∀ m : ℕ, m ≤ 2 ^ m := fun m => by
        induction m with | zero => norm_num | succ m ih => rw [pow_succ]; nlinarith [Nat.one_le_pow m 2 (by norm_num)]
      have hBn : (B₀ : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (le_max_right N₀ B₀).trans (h1 n)
      exact (Nat.le_ceil _).trans hBn
    have hRn : (2 * R) ^ n ≤ T₀ ^ ⌈T₀⌉₊ * (Nat.factorial n : ℝ) :=
      (pow_le_pow_left₀ (by positivity) (le_max_right 1 (2 * R)) n).trans (pow_le_pow_mul_factorial (le_max_left 1 _) n)
    have hU_le : U n ≤ E₀ * T₀ ^ ⌈T₀⌉₊ / (2 : ℝ) ^ n := by
      dsimp [U]; rw [div_le_div_iff₀ (by exact_mod_cast Nat.factorial_pos n) (by positivity)]
      calc E₀ * R ^ n * (2 : ℝ) ^ n = E₀ * (2 * R) ^ n := by rw [mul_assoc, ← mul_pow, mul_comm R 2]
        _ ≤ E₀ * (T₀ ^ ⌈T₀⌉₊ * (Nat.factorial n : ℝ)) := mul_le_mul_of_nonneg_left hRn hE₀_pos.le
        _ = E₀ * T₀ ^ ⌈T₀⌉₊ * (Nat.factorial n : ℝ) := by ring
    calc (q : ℝ) * U n ≤ (q : ℝ) * (E₀ * T₀ ^ ⌈T₀⌉₊ / (2 : ℝ) ^ n) := by gcongr
      _ = ((q : ℝ) * E₀ * T₀ ^ ⌈T₀⌉₊) / (2 : ℝ) ^ n := by ring
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  generalize hn_def : Nat.find hexists = n
  have hn_spec : N₀ ≤ n ∧ (q : ℝ) * U n ≤ 1 / 2 := hn_def ▸ Nat.find_spec hexists
  have hn_N0 : N₀ ≤ n := hn_spec.1
  have hqIn : (q : ℝ) * padeI a b n ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (hI_le_U n) hq_pos.le).trans hn_spec.2
  have hqIn1 : (q : ℝ) * padeI a b (n + 1) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (hI_le_U (n + 1)) hq_pos.le).trans ((mul_le_mul_of_nonneg_left (hU_anti n hn_N0) hq_pos.le).trans hn_spec.2)
  have hM_bound : (M : ℝ) ^ (n + 1) * (Nat.factorial (n + 1) : ℝ) ≤ C_eff * (q : ℝ) ^ ((1 : ℝ) + ε) := by
    by_cases hn_eq : n = N₀
    · rw [hn_eq]; exact le_trans (le_max_left _ _) (le_mul_of_one_le_right hC_pos.le (Real.one_le_rpow (by exact_mod_cast hq) (by positivity)))
    · have hn1 : 1 ≤ n := le_trans (le_max_left 1 ⌈R⌉₊) hn_N0
      have hprev_gt : 1 / 2 < (q : ℝ) * U (n - 1) := by
        by_contra hle; push Not at hle; exact Nat.find_min hexists (by rw [hn_def]; omega) ⟨by omega, hle⟩
      have hfac_lt : (Nat.factorial (n - 1) : ℝ) / R ^ (n - 1) < 2 * E₀ * (q : ℝ) := by
        dsimp [U] at hprev_gt; rw [mul_div_assoc', lt_div_iff₀ (by exact_mod_cast Nat.factorial_pos (n - 1))] at hprev_gt
        rw [div_lt_iff₀ (by positivity)]; linarith
      have hsq_pow : ∀ m : ℕ, (m + 1 : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ m := fun m => by
        induction m with
        | zero => norm_num
        | succ m ih =>
          by_cases hm0 : m = 0
          · subst hm0; norm_num
          · by_cases hm1 : m = 1
            · subst hm1; norm_num
            · have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
              calc (((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 2 * (m + 1 : ℝ) ^ 2 := by push_cast; nlinarith [sq_nonneg ((m : ℝ) - 2)]
                _ ≤ 2 * (4 * (2 : ℝ) ^ m) := by gcongr
                _ = 4 * (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
      have hn_mul_le : (n : ℝ) * ((n : ℝ) + 1) ≤ 4 * (2 : ℝ) ^ n :=
        (by nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity] : (n : ℝ) * ((n : ℝ) + 1) ≤ (n + 1 : ℝ) ^ 2).trans (hsq_pow n)
      obtain ⟨m, hm_eq⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hAn1_expand : (M : ℝ) ^ (n + 1) * (Nat.factorial (n + 1) : ℝ) =
          (M : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) + 1)) * (M : ℝ) ^ (n - 1) * (Nat.factorial (n - 1) : ℝ) := by
        rw [hm_eq, show m + 1 - 1 = m by omega, Nat.factorial_succ, Nat.factorial_succ]; push_cast; rw [show m + 1 + 1 = m + 2 by omega, pow_add]; ring
      have hK_eps : K ^ (n - 1) ≤ T ^ (ε * (⌈T⌉₊ : ℝ)) * (2 * E₀ * (q : ℝ)) ^ ε := by
        have hT_pow : K * R ^ ε ≤ T ^ ε := by
          have h1 : ((K * R ^ ε) ^ (1 / ε)) ^ ε ≤ T ^ ε := Real.rpow_le_rpow (by positivity) (le_max_right 1 _) hε.le
          rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one] at h1
        have hK_pow_bd : (K * R ^ ε) ^ (n - 1) ≤ T ^ (ε * (⌈T⌉₊ : ℝ)) * (Nat.factorial (n - 1) : ℝ) ^ ε :=
          calc (K * R ^ ε) ^ (n - 1) ≤ (T ^ ε) ^ (n - 1) := pow_le_pow_left₀ (by positivity) hT_pow _
            _ = (T ^ (n - 1)) ^ ε := by
                rw [← Real.rpow_natCast T (n - 1), ← Real.rpow_natCast (T ^ ε) (n - 1),
                  ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]
            _ ≤ (T ^ (⌈T⌉₊ : ℕ) * (Nat.factorial (n - 1) : ℝ)) ^ ε := Real.rpow_le_rpow (by positivity) (pow_le_pow_mul_factorial hT1 (n - 1)) hε.le
            _ = T ^ (ε * (⌈T⌉₊ : ℝ)) * (Nat.factorial (n - 1) : ℝ) ^ ε := by
                rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast T ⌈T⌉₊, ← Real.rpow_mul (by positivity), mul_comm (⌈T⌉₊ : ℝ) ε]
        have hR_eps_eq : (R ^ ε) ^ (n - 1) = (R ^ (n - 1)) ^ ε := by
          rw [← Real.rpow_natCast R (n - 1), ← Real.rpow_natCast (R ^ ε) (n - 1), ← Real.rpow_mul hR_pos.le, ← Real.rpow_mul hR_pos.le, mul_comm]
        have hdiv : K ^ (n - 1) ≤ T ^ (ε * (⌈T⌉₊ : ℝ)) * ((Nat.factorial (n - 1) : ℝ) / R ^ (n - 1)) ^ ε := by
          rw [Real.div_rpow (by positivity) (by positivity), mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos (pow_pos hR_pos _) _),
            ← hR_eps_eq, ← mul_pow]; exact hK_pow_bd
        exact hdiv.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hfac_lt.le hε.le) (by positivity))
      have hAn1_final : (M : ℝ) ^ (n + 1) * (Nat.factorial (n + 1) : ℝ) ≤ C_pow * (q : ℝ) ^ ((1 : ℝ) + ε) := by
        have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by rw [hm_eq, show m + 1 - 1 = m by omega, pow_succ']
        have hfac_q : (Nat.factorial (n - 1) : ℝ) ≤ 2 * E₀ * (q : ℝ) * R ^ (n - 1) := by rw [← div_le_iff₀ (by positivity)]; exact hfac_lt.le
        calc (M : ℝ) ^ (n + 1) * (Nat.factorial (n + 1) : ℝ)
            = (M : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) + 1)) * (M : ℝ) ^ (n - 1) * (Nat.factorial (n - 1) : ℝ) := hAn1_expand
          _ ≤ (M : ℝ) ^ 2 * (4 * (2 : ℝ) ^ n) * (M : ℝ) ^ (n - 1) * (2 * E₀ * (q : ℝ) * R ^ (n - 1)) := by gcongr
          _ = 16 * (M : ℝ) ^ 2 * E₀ * K ^ (n - 1) * (q : ℝ) := by rw [h2n]; dsimp [K]; rw [mul_pow, mul_pow]; ring
          _ ≤ 16 * (M : ℝ) ^ 2 * E₀ * (T ^ (ε * (⌈T⌉₊ : ℝ)) * (2 * E₀ * (q : ℝ)) ^ ε) * (q : ℝ) := by gcongr
          _ = C_pow * (q : ℝ) ^ ((1 : ℝ) + ε) := by rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_add hq_pos, Real.rpow_one]; dsimp [C_pow]; ring
      exact hAn1_final.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hdet_ne : (q : ℤ) * (padeA a b n * padeB a b (n + 1) - padeA a b (n + 1) * padeB a b n) ≠ 0 := by
    rw [pade_det]; exact mul_ne_zero (by exact_mod_cast (by omega : q ≠ 0))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) (by decide)) (pow_ne_zero _ (by exact_mod_cast (by omega : a ≠ 0))))
  have hpair_ne : p * padeA a b n - (q : ℤ) * padeB a b n ≠ 0 ∨ p * padeA a b (n + 1) - (q : ℤ) * padeB a b (n + 1) ≠ 0 := by
    by_contra hboth; push Not at hboth
    have hid : (q : ℤ) * (padeA a b n * padeB a b (n + 1) - padeA a b (n + 1) * padeB a b n) =
        padeA a b (n + 1) * (p * padeA a b n - (q : ℤ) * padeB a b n) - padeA a b n * (p * padeA a b (n + 1) - (q : ℤ) * padeB a b (n + 1)) := by ring
    rw [hboth.1, hboth.2, mul_zero, mul_zero, sub_self] at hid; exact hdet_ne hid
  have hstep_m : ∀ m : ℕ, m ≤ n + 1 → (q : ℝ) * padeI a b m ≤ 1 / 2 → p * padeA a b m - (q : ℤ) * padeB a b m ≠ 0 →
      (1 / (2 * C_eff)) / (q : ℝ) ^ ((2 : ℝ) + ε) ≤ |Real.exp ((a : ℝ) / (b : ℝ)) - (p : ℝ) / (q : ℝ)| := by
    intro m hm hqIm hnz
    have hAm_le_bd : ((padeA a b m).natAbs : ℝ) ≤ C_eff * (q : ℝ) ^ ((1 : ℝ) + ε) :=
      ((by exact_mod_cast padeA_gen_le_factorial ha hb m : ((padeA a b m).natAbs : ℝ) ≤ (M : ℝ) ^ m * (Nat.factorial m : ℝ)).trans
        (mul_le_mul (pow_le_pow_right₀ hM1 hm) (by exact_mod_cast Nat.factorial_le hm) (by positivity) (by positivity))).trans hM_bound
    obtain ⟨hAm_pos, hdiff⟩ := pade_rat_lower_of_nz ha hb hq hqIm hnz
    have hden_le : 2 * (q : ℝ) * ((padeA a b m).natAbs : ℝ) ≤ 2 * C_eff * (q : ℝ) ^ ((2 : ℝ) + ε) :=
      calc 2 * (q : ℝ) * ((padeA a b m).natAbs : ℝ) ≤ 2 * (q : ℝ) * (C_eff * (q : ℝ) ^ ((1 : ℝ) + ε)) := by gcongr
        _ = 2 * C_eff * ((q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ ((1 : ℝ) + ε)) := by rw [Real.rpow_one]; ring
        _ = 2 * C_eff * (q : ℝ) ^ ((2 : ℝ) + ε) := by rw [← Real.rpow_add hq_pos, show (1 : ℝ) + ((1 : ℝ) + ε) = 2 + ε by ring]
    calc (1 / (2 * C_eff)) / (q : ℝ) ^ ((2 : ℝ) + ε) = 1 / (2 * C_eff * (q : ℝ) ^ ((2 : ℝ) + ε)) := by ring
      _ ≤ 1 / (2 * (q : ℝ) * ((padeA a b m).natAbs : ℝ)) := by gcongr
      _ ≤ |Real.exp ((a : ℝ) / (b : ℝ)) - (p : ℝ) / (q : ℝ)| := hdiff
  rcases hpair_ne with hne_n | hne_n1
  · exact hstep_m n (Nat.le_succ n) hqIn hne_n
  · exact hstep_m (n + 1) le_rfl hqIn1 hne_n1

private lemma rpow_lower_contradict {c C q ε : ℝ} (hc : 0 < c) (hq : 0 < q) (hbig : C * c⁻¹ < q ^ ε) :
    C * q ^ (-(2 + 2 * ε)) < c / q ^ (2 + ε) := by
  have h1 : q ^ (-(2 + ε)) = q ^ (-(2 + 2 * ε)) * q ^ ε := by rw [← Real.rpow_add hq]; congr 1; ring
  have h2 : c⁻¹ * (C * q ^ (-(2 + 2 * ε))) < q ^ ε * q ^ (-(2 + 2 * ε)) := by
    rw [← mul_assoc, mul_comm c⁻¹ C]; exact mul_lt_mul_of_pos_right hbig (Real.rpow_pos_of_pos hq _)
  have h3 : C * q ^ (-(2 + 2 * ε)) < c * (q ^ (-(2 + 2 * ε)) * q ^ ε) := by
    rw [mul_comm (q ^ (-(2 + 2 * ε))) (q ^ ε)]; exact (inv_mul_lt_iff₀ hc).mp h2
  calc C * q ^ (-(2 + 2 * ε)) < c * q ^ (-(2 + ε)) := by rwa [h1]
    _ = c / q ^ (2 + ε) := by rw [Real.rpow_neg hq.le, div_eq_mul_inv]

private lemma not_liouvilleWith_pos_exp_rat {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {μ : ℝ} (hμ : 2 < μ) :
    ¬ LiouvilleWith μ (Real.exp ((a : ℝ) / (b : ℝ))) := by
  intro hL; let ε : ℝ := (μ - 2) / 4; have hε : 0 < ε := by dsimp [ε]; linarith
  have hq_mid_lt : 2 + 2 * ε < μ := by dsimp [ε]; linarith
  obtain ⟨c, hc_pos, hbd⟩ := exp_pos_rat_approx_eps ha hb hε
  have hev : ∀ᶠ q : ℕ in Filter.atTop, 1 ≤ q ∧ c⁻¹ < (q : ℝ) ^ ε :=
    (Filter.eventually_ge_atTop 1).and (((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_gt_atTop (c⁻¹)))
  obtain ⟨q, ⟨hq1, hq_big⟩, p, _, hlt⟩ := (hev.and_frequently (hL.frequently_lt_rpow_neg hq_mid_lt)).exists
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hlow := hbd p q hq1
  have hC := rpow_lower_contradict hc_pos hq_pos (by simpa using hq_big : 1 * c⁻¹ < (q : ℝ) ^ ε)
  linarith

private lemma not_liouvilleWith_inv_of_exp_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {μ : ℝ} (hμ : 2 < μ) :
    ¬ LiouvilleWith μ (Real.exp (-((a : ℝ) / (b : ℝ)))) := by
  rw [Real.exp_neg]; intro hL; let x : ℝ := Real.exp ((a : ℝ) / (b : ℝ)); have hx_pos : 0 < x := Real.exp_pos _
  let ε : ℝ := (μ - 2) / 4; have hε : 0 < ε := by dsimp [ε]; linarith
  let q_mid : ℝ := 2 + 2 * ε; have hq_mid_pos : 0 < q_mid := by dsimp [q_mid]; linarith
  have hq_mid_lt : q_mid < μ := by dsimp [q_mid, ε]; linarith
  obtain ⟨c, hc_pos, hbd⟩ := exp_pos_rat_approx_eps ha hb hε
  let C_inv : ℝ := 2 * x ^ 2 * ((2 / 3 : ℝ) * x) ^ (-q_mid)
  have hev : ∀ᶠ q : ℕ in Filter.atTop, 1 ≤ q ∧ (q : ℝ) ^ (-q_mid) < x⁻¹ / 2 ∧ C_inv * c⁻¹ < ((q : ℝ) * (x⁻¹ / 2)) ^ ε := by
    refine (Filter.eventually_ge_atTop 1).and (Filter.Eventually.and ?_ ?_)
    · exact (((tendsto_rpow_atTop hq_mid_pos).comp tendsto_natCast_atTop_atTop).eventually
        (Filter.eventually_gt_atTop (2 * x))).mono fun q hq => by
          rw [Real.rpow_neg (Nat.cast_nonneg q)]; exact (inv_strictAnti₀ (by positivity) hq).trans_eq (by ring)
    · exact ((tendsto_rpow_atTop hε).comp (Filter.Tendsto.atTop_mul_const (by positivity : 0 < x⁻¹ / 2) tendsto_natCast_atTop_atTop)).eventually
        (Filter.eventually_gt_atTop _)
  obtain ⟨q, ⟨hq1, hq_small, hq_big⟩, p, _, hlt⟩ := (hev.and_frequently (hL.frequently_lt_rpow_neg hq_mid_lt)).exists
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have habs_lt := abs_lt.mp (lt_trans hlt hq_small)
  have hp_gt : (q : ℝ) * (x⁻¹ / 2) < (p : ℝ) := by
    have h1 : x⁻¹ / 2 < (p : ℝ) / (q : ℝ) := by linarith [habs_lt.2]
    have h2 := (lt_div_iff₀ hq_pos).mp h1; linarith
  have hp_lt : (p : ℝ) < (q : ℝ) * (3 * x⁻¹ / 2) := by
    have h1 : (p : ℝ) / (q : ℝ) < 3 * x⁻¹ / 2 := by linarith [habs_lt.1]
    have h2 := (div_lt_iff₀ hq_pos).mp h1; linarith
  have hp_posR : 0 < (p : ℝ) := lt_trans (by positivity) hp_gt
  have hp_posZ : 0 < p := by exact_mod_cast hp_posR
  let pN : ℕ := p.toNat
  have hpN_cast : (pN : ℝ) = (p : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hp_posZ.le : (pN : ℤ) = p)
  have hpN1 : 1 ≤ pN := by omega
  have hpN_pos : (0 : ℝ) < (pN : ℝ) := by exact_mod_cast hpN1
  have hqp_lt : (q : ℝ) / (pN : ℝ) < 2 * x := by
    rw [hpN_cast, div_lt_iff₀ hp_posR]
    have hmul : (q : ℝ) * (x⁻¹ / 2) * (2 * x) = (q : ℝ) := by field_simp [hx_pos.ne']
    nlinarith [mul_lt_mul_of_pos_right hp_gt (by positivity : 0 < 2 * x)]
  have hq_ge_p : (2 / 3 : ℝ) * x * (pN : ℝ) ≤ (q : ℝ) := by
    have hmul : (q : ℝ) * (3 * x⁻¹ / 2) * ((2 / 3 : ℝ) * x) = (q : ℝ) := by field_simp [hx_pos.ne']
    rw [← hpN_cast] at hp_lt; nlinarith [mul_lt_mul_of_pos_right hp_lt (by positivity : 0 < (2 / 3 : ℝ) * x)]
  have hdiff_x : |x - (q : ℝ) / (pN : ℝ)| = x * ((q : ℝ) / (pN : ℝ)) * |x⁻¹ - (p : ℝ) / (q : ℝ)| := by
    rw [hpN_cast]
    have hid : x - (q : ℝ) / (p : ℝ) = -(x * ((q : ℝ) / (p : ℝ)) * (x⁻¹ - (p : ℝ) / (q : ℝ))) := by
      field_simp [hx_pos.ne', hp_posR.ne', hq_pos.ne']; ring
    rw [hid, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < x * ((q : ℝ) / (p : ℝ)))]
  have hup_x : |x - (q : ℝ) / (pN : ℝ)| < C_inv * (pN : ℝ) ^ (-q_mid) := by
    have hmul1 : x * ((q : ℝ) / (pN : ℝ)) * |x⁻¹ - (p : ℝ) / (q : ℝ)| < 2 * x ^ 2 * (q : ℝ) ^ (-q_mid) := by
      have h1 : x * ((q : ℝ) / (pN : ℝ)) < 2 * x ^ 2 := by nlinarith
      exact (mul_lt_mul_of_pos_left hlt (by positivity)).trans_le (mul_le_mul_of_nonneg_right h1.le (Real.rpow_pos_of_pos hq_pos _).le)
    have hq_rpow_le : (q : ℝ) ^ (-q_mid) ≤ ((2 / 3 : ℝ) * x * (pN : ℝ)) ^ (-q_mid) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hq_ge_p (by linarith)
    have hmul2 : 2 * x ^ 2 * (q : ℝ) ^ (-q_mid) ≤ C_inv * (pN : ℝ) ^ (-q_mid) := by
      calc 2 * x ^ 2 * (q : ℝ) ^ (-q_mid) ≤ 2 * x ^ 2 * (((2 / 3 : ℝ) * x) * (pN : ℝ)) ^ (-q_mid) := by gcongr
        _ = C_inv * (pN : ℝ) ^ (-q_mid) := by rw [Real.mul_rpow (by positivity) (by positivity)]; dsimp [C_inv]; ring
    rw [hdiff_x]; exact hmul1.trans_le hmul2
  have hlow_x := hbd (q : ℤ) pN hpN1
  rw [Int.cast_natCast] at hlow_x
  have hp_big : C_inv * c⁻¹ < (pN : ℝ) ^ ε := hq_big.trans (Real.rpow_lt_rpow (by positivity) (hpN_cast ▸ hp_gt) hε)
  have hC_lt : C_inv * (pN : ℝ) ^ (-q_mid) < c / (pN : ℝ) ^ ((2 : ℝ) + ε) := rpow_lower_contradict hc_pos hpN_pos hp_big
  linarith

/-- **Part 1.2: Exact Sharp Irrationality Exponent `μ(e^r) = 2` for ALL Nonzero Rationals `r`.** -/
theorem not_liouvilleWith_exp_rat_of_two_lt (r : ℚ) (hr : r ≠ 0) {μ : ℝ} (hμ : 2 < μ) :
    ¬ LiouvilleWith μ (Real.exp (r : ℝ)) := by
  by_cases hr_pos : 0 < r
  · let a : ℕ := r.num.toNat; have ha : 1 ≤ a := by have := Rat.num_pos.mpr hr_pos; omega
    have hcast : (r : ℝ) = (a : ℝ) / (r.den : ℝ) := by
      rw [Rat.cast_def, show (r.num : ℝ) = (a : ℝ) from by exact_mod_cast (Int.toNat_of_nonneg (Rat.num_pos.mpr hr_pos).le).symm]
    rw [hcast]; exact not_liouvilleWith_pos_exp_rat ha r.pos hμ
  · have hr_neg : r < 0 := lt_of_le_of_ne (not_lt.mp hr_pos) hr
    let a : ℕ := (-r.num).toNat; have ha : 1 ≤ a := by have := Rat.num_neg.mpr hr_neg; omega
    have hcast : (r : ℝ) = -((a : ℝ) / (r.den : ℝ)) := by
      rw [Rat.cast_def, show (r.num : ℝ) = -(a : ℝ) from by have := Rat.num_neg.mpr hr_neg; exact_mod_cast (by omega : r.num = -(a : ℤ)), neg_div]
    rw [hcast]; exact not_liouvilleWith_inv_of_exp_pos ha r.pos hμ

end GeneralRationalMuTwo

/-! ## Part 2: Measure-Parametric Algebraic Independence Against Super-Liouville Numbers -/

section SuperLiouvilleAndAlgIndep

def IsSuperLiouville (lam : ℝ) : Prop :=
  ∀ K B : ℕ, ∃ (p : ℤ) (q : ℕ), B ≤ q ∧ 2 ≤ q ∧ 0 < |lam - (p : ℝ) / (q : ℝ)| ∧ |lam - (p : ℝ) / (q : ℝ)| ≤ Real.exp (-(Real.log (q : ℝ)) ^ K)

def superLiouvilleExp (k : ℕ) : ℕ := 2 ^ Nat.factorial (k + 1)

def superLiouvilleConst : ℝ := ∑' k : ℕ, ((2 : ℝ) ^ superLiouvilleExp k)⁻¹

private lemma superLiouvilleExp_ge_two (k : ℕ) : 2 ≤ superLiouvilleExp k :=
  Nat.le_self_pow (Nat.factorial_pos (k + 1)).ne' 2

private lemma superLiouvilleExp_succ (k : ℕ) : superLiouvilleExp (k + 1) = (superLiouvilleExp k) ^ (k + 2) := by
  unfold superLiouvilleExp; rw [Nat.factorial_succ, mul_comm, pow_mul]

private lemma superLiouvilleExp_step_le (m : ℕ) : superLiouvilleExp m * 2 ≤ superLiouvilleExp (m + 1) := by
  have hge := superLiouvilleExp_ge_two m; rw [superLiouvilleExp_succ]
  exact ((Nat.mul_le_mul_left _ hge).trans_eq (by ring)).trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ m + 2))

private lemma superLiouvilleExp_add_le (N m : ℕ) : superLiouvilleExp (N + 1) + m ≤ superLiouvilleExp (N + 1 + m) := by
  induction m with
  | zero => simp
  | succ m ih => have hstep := superLiouvilleExp_step_le (N + 1 + m); have h2 := superLiouvilleExp_ge_two (N + 1 + m); rw [show N + 1 + (m + 1) = N + 1 + m + 1 by omega]; linarith

private lemma nat_le_superLiouvilleExp (k : ℕ) : k ≤ superLiouvilleExp k := by
  induction k with
  | zero => exact (superLiouvilleExp_ge_two 0).trans' (by omega)
  | succ m ih => have h1 := superLiouvilleExp_step_le m; have h2 := superLiouvilleExp_ge_two m; linarith

private lemma summable_superLiouvilleConst : Summable (fun k : ℕ => ((2 : ℝ) ^ superLiouvilleExp k)⁻¹) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
  rw [one_div, inv_pow]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (nat_le_superLiouvilleExp k))

theorem isSuperLiouville_const : IsSuperLiouville superLiouvilleConst := by
  intro K B; let N : ℕ := max K (max B 2)
  have hNK : K ≤ N := le_max_left _ _; have hNB : B ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  let q : ℕ := 2 ^ superLiouvilleExp N
  let p : ℤ := ∑ k ∈ Finset.range (N + 1), (2 ^ (superLiouvilleExp N - superLiouvilleExp k) : ℤ)
  have hEN2 : 2 ≤ superLiouvilleExp N := superLiouvilleExp_ge_two N
  have hq_ge2 : 2 ≤ q := (Nat.le_self_pow (by omega) 2).trans (Nat.pow_le_pow_right (by norm_num) hEN2)
  have h2_le_pow : ∀ m : ℕ, m ≤ 2 ^ m := fun m => by
    induction m with | zero => norm_num | succ m ih => rw [pow_succ]; nlinarith [Nat.one_le_pow m 2 (by norm_num)]
  have hq_geB : B ≤ q := hNB.trans ((nat_le_superLiouvilleExp N).trans (h2_le_pow (superLiouvilleExp N)))
  have hp_div_q : (p : ℝ) / (q : ℝ) = ∑ k ∈ Finset.range (N + 1), ((2 : ℝ) ^ superLiouvilleExp k)⁻¹ := by
    rw [div_eq_iff (by positivity : (q : ℝ) ≠ 0), Finset.sum_mul]; dsimp [p, q]; push_cast; refine Finset.sum_congr rfl fun k hk => ?_
    have hkN : superLiouvilleExp k ≤ superLiouvilleExp N := Nat.pow_le_pow_right (by norm_num) (Nat.factorial_le (Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) 1))
    field_simp; norm_cast; rw [← pow_add, Nat.sub_add_cancel hkN]
  have hs1 := (summable_nat_add_iff (N + 1)).mpr summable_superLiouvilleConst; simp_rw [Nat.add_comm _ (N + 1)] at hs1
  have htail_eq : superLiouvilleConst - (p : ℝ) / (q : ℝ) = ∑' m : ℕ, ((2 : ℝ) ^ superLiouvilleExp (N + 1 + m))⁻¹ := by
    rw [hp_div_q, superLiouvilleConst]; have hsplit := Summable.sum_add_tsum_nat_add (N + 1) summable_superLiouvilleConst; simp_rw [Nat.add_comm _ (N + 1)] at hsplit; linarith
  have htail_pos : 0 < superLiouvilleConst - (p : ℝ) / (q : ℝ) := by rw [htail_eq]; exact lt_of_lt_of_le (by positivity) (Summable.le_tsum hs1 0 (fun _ _ => by positivity))
  have htail_le : superLiouvilleConst - (p : ℝ) / (q : ℝ) ≤ 2 * ((2 : ℝ) ^ superLiouvilleExp (N + 1))⁻¹ := by
    rw [htail_eq]; have hs2 := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((2 : ℝ) ^ superLiouvilleExp (N + 1))⁻¹
    have hterm : ∀ m : ℕ, ((2 : ℝ) ^ superLiouvilleExp (N + 1 + m))⁻¹ ≤ ((2 : ℝ) ^ superLiouvilleExp (N + 1))⁻¹ * (1 / 2 : ℝ) ^ m := fun m => by
      rw [one_div, inv_pow, ← mul_inv, ← pow_add]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (superLiouvilleExp_add_le N m))
    exact (Summable.tsum_le_tsum hterm hs1 hs2).trans_eq (by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)]; ring)
  have hlog2_lt1 : Real.log 2 < 1 := by rw [← Real.log_exp 1]; exact Real.log_lt_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
  have hlog2_gt_half : 1 / 2 < Real.log 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num]; linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) (lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq)
  have hexp_bound : 2 * ((2 : ℝ) ^ superLiouvilleExp (N + 1))⁻¹ ≤ Real.exp (-(Real.log (q : ℝ)) ^ K) := by
    have h2_eq : 2 * ((2 : ℝ) ^ superLiouvilleExp (N + 1))⁻¹ = Real.exp (Real.log 2 - (superLiouvilleExp (N + 1) : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), ← Real.exp_neg, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg]; ring_nf
    rw [h2_eq, Real.exp_le_exp]; have hEN_ge2 : (2 : ℝ) ≤ (superLiouvilleExp N : ℝ) := (by exact_mod_cast hEN2); have h4 : (4 : ℝ) ≤ (superLiouvilleExp N : ℝ) ^ 2 := by nlinarith
    have hENK : 4 * (superLiouvilleExp N : ℝ) ^ K ≤ (superLiouvilleExp (N + 1) : ℝ) :=
      calc 4 * (superLiouvilleExp N : ℝ) ^ K ≤ (superLiouvilleExp N : ℝ) ^ 2 * (superLiouvilleExp N : ℝ) ^ K := by gcongr
        _ = (superLiouvilleExp N : ℝ) ^ (K + 2) := by rw [← pow_add]; ring_nf
        _ ≤ (superLiouvilleExp (N + 1) : ℝ) := by rw [superLiouvilleExp_succ]; push_cast; exact pow_le_pow_right₀ (by linarith) (by omega)
    have hlogqK : (Real.log (q : ℝ)) ^ K ≤ (superLiouvilleExp N : ℝ) ^ K := pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))) (by dsimp [q]; push_cast; rw [Real.log_pow]; exact mul_le_of_le_one_right (by positivity) hlog2_lt1.le) K
    have h1_le : (1 : ℝ) ≤ (superLiouvilleExp N : ℝ) ^ K := one_le_pow₀ (by linarith)
    have hprod : 2 * (superLiouvilleExp N : ℝ) ^ K ≤ (superLiouvilleExp (N + 1) : ℝ) * Real.log 2 :=
      (by ring : 2 * (superLiouvilleExp N : ℝ) ^ K = (4 * (superLiouvilleExp N : ℝ) ^ K) * (1 / 2)).trans_le (mul_le_mul hENK hlog2_gt_half.le (by norm_num) (by positivity))
    linarith
  exact ⟨p, q, hq_geB, hq_ge2, by rw [abs_of_pos htail_pos]; exact htail_pos, by rw [abs_of_pos htail_pos]; exact htail_le.trans hexp_bound⟩

private lemma bivar_poly_of_not_algIndep {ξ lam : ℝ} (hdep : ¬ AlgebraicIndependent ℚ ![ξ, lam]) :
    ∃ P : Polynomial (Polynomial ℤ), P ≠ 0 ∧ Polynomial.eval lam (P.map ((Polynomial.evalRingHom ξ).comp (Polynomial.mapRingHom (Int.castRingHom ℝ)))) = 0 := by
  rw [algebraicIndependent_iff_injective_aeval] at hdep
  have hker : ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧ MvPolynomial.aeval ![ξ, lam] Q = 0 := by
    by_contra hnone; push Not at hnone; apply hdep; intro a b hab; by_contra hne
    exact hnone (a - b) (sub_ne_zero.mpr hne) (by rw [map_sub, hab, sub_self])
  rcases hker with ⟨Q, hQ_ne, hQ_eval⟩
  let D : ℕ := ∏ m ∈ Q.support, (Q.coeff m).den; have hD_pos : 0 < D := Finset.prod_pos fun m _ => (Q.coeff m).pos
  let cZ : (Fin 2 →₀ ℕ) → ℤ := fun m => (Q.coeff m).num * ((D / (Q.coeff m).den : ℕ) : ℤ)
  let P : Polynomial (Polynomial ℤ) := ∑ m ∈ Q.support, Polynomial.C (Polynomial.C (cZ m) * Polynomial.X ^ (m 0)) * Polynomial.X ^ (m 1)
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hQ_ne
  have hcZ_ne : cZ m₀ ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hm₀)) (by exact_mod_cast (Nat.div_pos (Nat.le_of_dvd hD_pos (Finset.dvd_prod_of_mem _ hm₀)) (Q.coeff m₀).pos).ne')
  refine ⟨P, ?_, ?_⟩
  · intro h0; have hcoeff_m0 : ((P.coeff (m₀ 1)).coeff (m₀ 0)) = cZ m₀ := by
      dsimp [P]; rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, Finset.sum_eq_single m₀]
      · simp only [Polynomial.coeff_C_mul_X_pow, ite_true]
      · intro m _ hm_ne; by_cases h1 : m 1 = m₀ 1
        · have h0_ne : m 0 ≠ m₀ 0 := fun h0_eq => hm_ne (by ext i; fin_cases i <;> assumption)
          simp only [Polynomial.coeff_C_mul_X_pow, h1, ite_true, h0_ne.symm, ite_false]
        · simp only [Polynomial.coeff_C_mul_X_pow, Ne.symm h1, ite_false, Polynomial.coeff_zero]
      · exact fun hnot => absurd hm₀ hnot
    rw [h0, Polynomial.coeff_zero, Polynomial.coeff_zero] at hcoeff_m0; exact hcZ_ne hcoeff_m0.symm
  · let evalZ : Polynomial ℤ →+* ℝ := (Polynomial.evalRingHom ξ).comp (Polynomial.mapRingHom (Int.castRingHom ℝ))
    have hev_Q : MvPolynomial.aeval ![ξ, lam] Q = ∑ m ∈ Q.support, ((Q.coeff m : ℚ) : ℝ) * ξ ^ (m 0) * lam ^ (m 1) := by
      conv_lhs => rw [MvPolynomial.as_sum Q, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => by simp),
        Fin.prod_univ_two]; simp [eq_ratCast]; ring
    have hev_P : Polynomial.eval lam (P.map evalZ) = ∑ m ∈ Q.support, (cZ m : ℝ) * ξ ^ (m 0) * lam ^ (m 1) := by
      dsimp [P]; rw [Polynomial.map_sum, Polynomial.eval_finsetSum]; exact Finset.sum_congr rfl fun m _ => by simp [evalZ]
    rw [hev_P]
    have hterm : ∀ m ∈ Q.support, (cZ m : ℝ) * ξ ^ (m 0) * lam ^ (m 1) = (D : ℝ) * (((Q.coeff m : ℚ) : ℝ) * ξ ^ (m 0) * lam ^ (m 1)) := fun m hm => by
      have hcZ_R : (cZ m : ℝ) * ((Q.coeff m).den : ℝ) = ((Q.coeff m).num : ℝ) * (D : ℝ) := by
        have hZ : cZ m * ((Q.coeff m).den : ℤ) = (Q.coeff m).num * (D : ℤ) := by dsimp [cZ]; rw [mul_assoc]; congr 1; exact_mod_cast Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ hm)
        exact_mod_cast hZ
      have hden_ne : ((Q.coeff m).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Q.coeff m).pos.ne'
      have hrat : ((Q.coeff m : ℚ) : ℝ) = ((Q.coeff m).num : ℝ) / ((Q.coeff m).den : ℝ) := by rw [Rat.cast_def]
      rw [hrat]; field_simp [hden_ne]; linear_combination (ξ ^ m 0 * lam ^ m 1) * hcZ_R
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hev_Q, hQ_eval, mul_zero]

private lemma abs_pow_sub_pow_le {x y : ℝ} (j : ℕ) {B : ℝ} (hB1 : 1 ≤ B) (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |x ^ j - y ^ j| ≤ |x - y| * (j : ℝ) * B ^ j := by
  induction j with
  | zero => simp
  | succ m ih =>
    rw [show x ^ (m + 1) - y ^ (m + 1) = x * (x ^ m - y ^ m) + (x - y) * y ^ m by ring]
    have htri := abs_add_le (x * (x ^ m - y ^ m)) ((x - y) * y ^ m); rw [abs_mul, abs_mul, abs_pow] at htri
    have h1 : |x| * |x ^ m - y ^ m| ≤ B * (|x - y| * (m : ℝ) * B ^ m) := by gcongr
    have h2 : |x - y| * |y| ^ m ≤ |x - y| * B ^ m := by gcongr
    have h3 : |x - y| * B ^ m ≤ |x - y| * B ^ (m + 1) :=
      mul_le_mul_of_nonneg_left (by rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by linarith) m) hB1) (abs_nonneg _)
    have h4 : B * (|x - y| * (m : ℝ) * B ^ m) = |x - y| * (m : ℝ) * B ^ (m + 1) := by rw [pow_succ]; ring
    push_cast; linarith

private lemma specialized_poly_norm_and_eval_le (P : Polynomial (Polynomial ℤ)) {ξ lam : ℝ}
    (hP_eval : Polynomial.eval lam (P.map ((Polynomial.evalRingHom ξ).comp (Polynomial.mapRingHom (Int.castRingHom ℝ)))) = 0)
    {L_lam : ℕ} (hL1 : (1 : ℝ) ≤ L_lam) (hlamL : |lam| ≤ L_lam) {p : ℤ} {q K : ℕ} (hq1 : (1 : ℝ) ≤ q)
    (hpqL : |(p : ℝ) / q| ≤ L_lam) (hdiff_le : |lam - (p : ℝ) / q| ≤ Real.exp (-(Real.log q) ^ K)) :
    let M := P.natDegree; let D_x := degX P
    let Rq : Polynomial ℤ := ∑ j ∈ Finset.range (M + 1), P.coeff j * Polynomial.C (p ^ j * (q : ℤ) ^ (M - j))
    Rq.natDegree ≤ D_x ∧
      (polyNorm Rq : ℝ) + 2 ≤ (((M : ℝ) + 1) * ((D_x : ℝ) + 1) * ((bivarNorm P : ℝ) + 1) * (L_lam : ℝ) ^ M + 2) * (q : ℝ) ^ M ∧
      ‖Polynomial.aeval (ξ : ℂ) Rq‖ ≤
        (((M : ℝ) + 1) * ((bivarNorm P : ℝ) + 1) * ((D_x : ℝ) + 1) * (max 1 |ξ|) ^ D_x * (M : ℝ) * (L_lam : ℝ) ^ M + 1) *
          Real.exp ((M : ℝ) * Real.log (q : ℝ) - (Real.log (q : ℝ)) ^ K) := by
  intro M D_x Rq; have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hp_bd : |(p : ℝ)| ≤ (L_lam : ℝ) * (q : ℝ) := by rwa [abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos] at hpqL
  have hP_coeff_le : ∀ j i : ℕ, ((P.coeff j).coeff i).natAbs ≤ bivarNorm P := fun j i => by
    by_cases hj : j ∈ P.support
    · by_cases hi : i ∈ (P.coeff j).support
      · unfold bivarNorm; exact le_trans (Finset.le_sup (f := fun k => ((P.coeff j).coeff k).natAbs) hi)
          (Finset.le_sup (f := fun m => (P.coeff m).support.sup (fun k => ((P.coeff m).coeff k).natAbs)) hj)
      · rw [Polynomial.notMem_support_iff.mp hi, Int.natAbs_zero]; exact Nat.zero_le _
    · rw [Polynomial.notMem_support_iff.mp hj, Polynomial.coeff_zero, Int.natAbs_zero]; exact Nat.zero_le _
  refine ⟨?_, ?_, ?_⟩
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => (Polynomial.natDegree_mul_le).trans (by
      simp only [Polynomial.natDegree_C, add_zero]
      by_cases hj : j ∈ P.support
      · exact Finset.le_sup (f := fun k => (P.coeff k).natDegree) hj
      · rw [Polynomial.notMem_support_iff.mp hj, Polynomial.natDegree_zero]; exact Nat.zero_le _)
  · have hsum_le := polyNorm_sum_le (Finset.range (M + 1)) fun j => P.coeff j * Polynomial.C (p ^ j * (q : ℤ) ^ (M - j))
    have hterm_le : ∀ j ∈ Finset.range (M + 1), (polyNorm (P.coeff j * Polynomial.C (p ^ j * (q : ℤ) ^ (M - j))) : ℝ) ≤
        ((D_x : ℝ) + 1) * ((bivarNorm P : ℝ) + 1) * (L_lam : ℝ) ^ M * (q : ℝ) ^ M := fun j hj => by
      have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hmul := polyNorm_mul_le (P.coeff j) (Polynomial.C (p ^ j * (q : ℤ) ^ (M - j))); rw [polyNorm_C] at hmul
      have hmulR : (polyNorm (P.coeff j * Polynomial.C (p ^ j * (q : ℤ) ^ (M - j))) : ℝ) ≤
          ((P.coeff j).natDegree + 1 : ℝ) * (polyNorm (P.coeff j) : ℝ) * ((p ^ j * (q : ℤ) ^ (M - j)).natAbs : ℝ) := by exact_mod_cast hmul
      have hdeg_j : ((P.coeff j).natDegree + 1 : ℝ) ≤ (D_x : ℝ) + 1 := by
        by_cases hjs : j ∈ P.support
        · exact_mod_cast Nat.add_le_add_right (Finset.le_sup (f := fun k => (P.coeff k).natDegree) hjs) 1
        · rw [Polynomial.notMem_support_iff.mp hjs, Polynomial.natDegree_zero]; exact_mod_cast Nat.add_le_add_right (Nat.zero_le D_x) 1
      have hp_norm_j : (polyNorm (P.coeff j) : ℝ) ≤ (bivarNorm P : ℝ) + 1 := by exact_mod_cast (polyNorm_le_iff.mpr (hP_coeff_le j)).trans (Nat.le_succ _)
      have hpow_j : ((p ^ j * (q : ℤ) ^ (M - j)).natAbs : ℝ) ≤ (L_lam : ℝ) ^ M * (q : ℝ) ^ M := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rw [abs_mul, abs_pow, abs_pow, abs_of_pos hq_pos]
        have hqM : (q : ℝ) ^ j * (q : ℝ) ^ (M - j) = (q : ℝ) ^ M := by rw [← pow_add, Nat.add_sub_of_le hjM]
        calc |(p : ℝ)| ^ j * (q : ℝ) ^ (M - j) ≤ ((L_lam : ℝ) * (q : ℝ)) ^ j * (q : ℝ) ^ (M - j) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hp_bd j) (by positivity)
          _ = (L_lam : ℝ) ^ j * (q : ℝ) ^ M := by rw [mul_pow, mul_assoc, hqM]
          _ ≤ (L_lam : ℝ) ^ M * (q : ℝ) ^ M := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hjM) (by positivity)
      exact hmulR.trans ((mul_le_mul (mul_le_mul hdeg_j hp_norm_j (by positivity) (by positivity)) hpow_j (by positivity) (by positivity)).trans_eq (by ring))
    have hpn : (polyNorm Rq : ℝ) ≤ ((M : ℝ) + 1) * ((D_x : ℝ) + 1) * ((bivarNorm P : ℝ) + 1) * (L_lam : ℝ) ^ M * (q : ℝ) ^ M :=
      calc (polyNorm Rq : ℝ) ≤ ∑ j ∈ Finset.range (M + 1), (polyNorm (P.coeff j * Polynomial.C (p ^ j * (q : ℤ) ^ (M - j))) : ℝ) := by exact_mod_cast hsum_le
        _ ≤ ∑ _j ∈ Finset.range (M + 1), ((D_x : ℝ) + 1) * ((bivarNorm P : ℝ) + 1) * (L_lam : ℝ) ^ M * (q : ℝ) ^ M := Finset.sum_le_sum hterm_le
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have : (1 : ℝ) ≤ (q : ℝ) ^ M := one_le_pow₀ hq1; linarith
  · rw [show Polynomial.aeval (ξ : ℂ) Rq = ((Polynomial.aeval ξ Rq : ℝ) : ℂ) by simpa using Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) ξ Rq, Complex.norm_real, Real.norm_eq_abs]
    let evalZ : Polynomial ℤ →+* ℝ := (Polynomial.evalRingHom ξ).comp (Polynomial.mapRingHom (Int.castRingHom ℝ))
    have hφ_aeval : ∀ f : Polynomial ℤ, Polynomial.aeval ξ f = evalZ f := fun f => by simp [evalZ, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have hP_sum : Polynomial.eval lam (P.map evalZ) = ∑ j ∈ Finset.range (M + 1), evalZ (P.coeff j) * lam ^ j := by
      conv_lhs => rw [P.as_sum_range_C_mul_X_pow, Polynomial.map_sum, Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun j _ => by simp
    have hRq_eq_diff : Polynomial.aeval ξ Rq = (q : ℝ) ^ M * ∑ j ∈ Finset.range (M + 1), evalZ (P.coeff j) * (((p : ℝ) / (q : ℝ)) ^ j - lam ^ j) := by
      have hRq_sum : Polynomial.aeval ξ Rq = ∑ j ∈ Finset.range (M + 1), evalZ (P.coeff j) * (p : ℝ) ^ j * (q : ℝ) ^ (M - j) := by
        dsimp [Rq]; rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_mul, hφ_aeval, Polynomial.aeval_C, eq_intCast]; push_cast; ring
      rw [hRq_sum]; have hzero_sub : (∑ j ∈ Finset.range (M + 1), evalZ (P.coeff j) * lam ^ j) = 0 := by rw [← hP_sum, hP_eval]
      calc ∑ j ∈ Finset.range (M + 1), evalZ (P.coeff j) * (p : ℝ) ^ j * (q : ℝ) ^ (M - j)
          = (q : ℝ) ^ M * ∑ j ∈ Finset.range (M + 1), evalZ (P.coeff j) * ((p : ℝ) / (q : ℝ)) ^ j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
            have hpow_q : (q : ℝ) ^ M = (q : ℝ) ^ j * (q : ℝ) ^ (M - j) := by rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
            rw [div_pow, hpow_q]; field_simp [hq_pos.ne']
        _ = (q : ℝ) ^ M * (∑ j ∈ Finset.range (M + 1), evalZ (P.coeff j) * ((p : ℝ) / (q : ℝ)) ^ j - ∑ j ∈ Finset.range (M + 1), evalZ (P.coeff j) * lam ^ j) := by rw [hzero_sub, sub_zero]
        _ = (q : ℝ) ^ M * ∑ j ∈ Finset.range (M + 1), evalZ (P.coeff j) * (((p : ℝ) / (q : ℝ)) ^ j - lam ^ j) := by rw [← Finset.sum_sub_distrib]; congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    have heval_CX : ∀ (c : ℤ) (i : ℕ), evalZ (Polynomial.C c * Polynomial.X ^ i) = (c : ℝ) * ξ ^ i := fun c i => by simp [evalZ]
    have hφ_bd : ∀ j : ℕ, |evalZ (P.coeff j)| ≤ ((bivarNorm P : ℝ) + 1) * ((D_x : ℝ) + 1) * (max 1 |ξ|) ^ D_x := fun j => by
      have hdeg_lt : (P.coeff j).natDegree < D_x + 1 :=
        if hj0 : P.coeff j = 0 then by rw [hj0, Polynomial.natDegree_zero]; omega
        else Nat.lt_succ_of_le (Finset.le_sup (f := fun k => (P.coeff k).natDegree) (Polynomial.mem_support_iff.mpr hj0))
      rw [Polynomial.as_sum_range_C_mul_X_pow' (P.coeff j) hdeg_lt, map_sum]; simp_rw [heval_CX]
      calc |∑ i ∈ Finset.range (D_x + 1), ((P.coeff j).coeff i : ℝ) * ξ ^ i| ≤ ∑ i ∈ Finset.range (D_x + 1), |((P.coeff j).coeff i : ℝ) * ξ ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range (D_x + 1), ((bivarNorm P : ℝ) + 1) * (max 1 |ξ|) ^ D_x := Finset.sum_le_sum fun i hi => by
            rw [abs_mul, abs_pow]; have hc : |((P.coeff j).coeff i : ℝ)| ≤ (bivarNorm P : ℝ) + 1 := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast (hP_coeff_le j i).trans (Nat.le_succ _)
            exact mul_le_mul hc ((pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) i).trans (pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))) (by positivity) (by positivity)
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hsum_bd : |∑ j ∈ Finset.range (M + 1), evalZ (P.coeff j) * (((p : ℝ) / (q : ℝ)) ^ j - lam ^ j)| ≤ (((M : ℝ) + 1) * ((bivarNorm P : ℝ) + 1) * ((D_x : ℝ) + 1) * (max 1 |ξ|) ^ D_x * (M : ℝ) * (L_lam : ℝ) ^ M + 1) * |lam - (p : ℝ) / (q : ℝ)| :=
      calc |∑ j ∈ Finset.range (M + 1), evalZ (P.coeff j) * (((p : ℝ) / (q : ℝ)) ^ j - lam ^ j)| ≤ ∑ j ∈ Finset.range (M + 1), |evalZ (P.coeff j)| * |((p : ℝ) / (q : ℝ)) ^ j - lam ^ j| := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by rw [abs_mul])
        _ ≤ ∑ _j ∈ Finset.range (M + 1), (((bivarNorm P : ℝ) + 1) * ((D_x : ℝ) + 1) * (max 1 |ξ|) ^ D_x) * (|lam - (p : ℝ) / (q : ℝ)| * (M : ℝ) * (L_lam : ℝ) ^ M) := Finset.sum_le_sum fun j hj => by
            have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); have hp_pow := abs_pow_sub_pow_le j hL1 hpqL hlamL; rw [abs_sub_comm ((p : ℝ) / (q : ℝ)) lam] at hp_pow
            exact mul_le_mul (hφ_bd j) (hp_pow.trans (mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hjM) (abs_nonneg _)) (pow_le_pow_right₀ hL1 hjM) (by positivity) (by positivity))) (abs_nonneg _) (by positivity)
        _ = ((M : ℝ) + 1) * ((bivarNorm P : ℝ) + 1) * ((D_x : ℝ) + 1) * (max 1 |ξ|) ^ D_x * (M : ℝ) * (L_lam : ℝ) ^ M * |lam - (p : ℝ) / (q : ℝ)| := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        _ ≤ _ := by nlinarith [abs_nonneg (lam - (p : ℝ) / (q : ℝ))]
    have hqM_exp : (q : ℝ) ^ M = Real.exp ((M : ℝ) * Real.log (q : ℝ)) := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos]; ring_nf
    rw [hRq_eq_diff, abs_mul, abs_of_pos (pow_pos hq_pos M), hqM_exp]
    calc Real.exp ((M : ℝ) * Real.log (q : ℝ)) * |∑ j ∈ Finset.range (M + 1), evalZ (P.coeff j) * (((p : ℝ) / (q : ℝ)) ^ j - lam ^ j)| ≤ Real.exp ((M : ℝ) * Real.log (q : ℝ)) * (_ * |lam - (p : ℝ) / (q : ℝ)|) := by gcongr
      _ ≤ Real.exp ((M : ℝ) * Real.log (q : ℝ)) * (_ * Real.exp (-(Real.log (q : ℝ)) ^ K)) := by gcongr
      _ = _ * Real.exp ((M : ℝ) * Real.log (q : ℝ) - (Real.log (q : ℝ)) ^ K) := by rw [mul_left_comm, ← Real.exp_add, sub_eq_add_neg]

/-- **Part 2: Fable's Repaired Measure-Parametric Algebraic Independence Theorem.** -/
theorem algIndep_of_poly_measure_gen_and_superLiouville {ξ lam : ℝ} {A_d A_H B : ℕ}
    (hξ : HasPolyTranscendenceMeasureGenExp (ξ : ℂ) A_d A_H B) (hlam : IsSuperLiouville lam) : AlgebraicIndependent ℚ ![ξ, lam] := by
  by_contra hdep; obtain ⟨P, hP_ne, hP_eval⟩ := bivar_poly_of_not_algIndep hdep; obtain ⟨Cξ, hCξ_pos, hCξ⟩ := hξ
  let M : ℕ := P.natDegree; let D_x : ℕ := degX P; let D : ℕ := max 1 D_x
  obtain ⟨j₀, hj₀⟩ := Polynomial.support_nonempty.mpr hP_ne; have hPj0_ne : P.coeff j₀ ≠ 0 := Polynomial.mem_support_iff.mp hj₀
  obtain ⟨i₀, hi₀⟩ := Polynomial.support_nonempty.mpr hPj0_ne
  let Q₀ : Polynomial ℤ := ∑ j ∈ Finset.range (M + 1), Polynomial.C ((P.coeff j).coeff i₀) * Polynomial.X ^ j
  have hQ₀_ne : Q₀ ≠ 0 := fun h0 => by
    have hc : Q₀.coeff j₀ = (P.coeff j₀).coeff i₀ := by
      dsimp [Q₀]; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · exact fun hnot => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hPj0_ne))) hnot
    rw [h0, Polynomial.coeff_zero] at hc; exact Polynomial.mem_support_iff.mp hi₀ hc.symm
  let Q₀R : Polynomial ℝ := Q₀.map (Int.castRingHom ℝ)
  have hQ₀R_ne : Q₀R ≠ 0 := (Polynomial.map_eq_zero_iff (Int.cast_injective)).not.mpr hQ₀_ne
  let S_roots : Finset ℝ := Q₀R.roots.toFinset.erase lam
  let δ : ℝ := if h : S_roots.Nonempty then S_roots.inf' h (fun r => |lam - r|) else 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]; split_ifs with hs
    · exact (Finset.lt_inf'_iff hs).mpr fun r hr => abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hr).symm)
    · norm_num
  let L_lam : ℕ := ⌈|lam|⌉₊ + 1
  have hL_lam_ge : |lam| + 1 ≤ (L_lam : ℝ) := by have := Nat.le_ceil |lam|; dsimp [L_lam]; push_cast; linarith
  have hL_lam_ge1 : (1 : ℝ) ≤ (L_lam : ℝ) := by linarith [abs_nonneg lam]
  let C_norm : ℝ := ((M : ℝ) + 1) * ((D_x : ℝ) + 1) * ((bivarNorm P : ℝ) + 1) * (L_lam : ℝ) ^ M + 2
  have hC_norm_ge2 : 2 ≤ C_norm := by have hnn : 0 ≤ ((M : ℝ) + 1) * ((D_x : ℝ) + 1) * ((bivarNorm P : ℝ) + 1) * (L_lam : ℝ) ^ M := (by positivity); dsimp [C_norm]; linarith
  let C_logH : ℝ := Real.log C_norm + (M : ℝ) + (D : ℝ)
  have hC_logH_pos : 0 < C_logH := by have hlp : 0 < Real.log C_norm := Real.log_pos (by linarith); dsimp [C_logH]; positivity
  let C_inner : ℝ := (D : ℝ) * C_logH + 100; let C_exp : ℝ := Cξ * (D : ℝ) ^ A_d * C_logH ^ A_H * C_inner ^ B; have hC_exp_pos : 0 < C_exp := (by positivity)
  let C_eval : ℝ := ((M : ℝ) + 1) * ((bivarNorm P : ℝ) + 1) * ((D_x : ℝ) + 1) * (max 1 |ξ|) ^ D_x * (M : ℝ) * (L_lam : ℝ) ^ M + 1
  have hC_eval_ge1 : 1 ≤ C_eval := by have hnn : 0 ≤ ((M : ℝ) + 1) * ((bivarNorm P : ℝ) + 1) * ((D_x : ℝ) + 1) * (max 1 |ξ|) ^ D_x * (M : ℝ) * (L_lam : ℝ) ^ M := (by positivity); dsimp [C_eval]; linarith
  let E_pow : ℕ := max 1 (A_H + B); let K : ℕ := E_pow + 1; let T_thresh : ℝ := C_exp + (M : ℝ) + Real.log C_eval + 2
  let B₀ : ℕ := max 3 (max (⌈Real.exp T_thresh⌉₊ + 1) (⌈Real.exp (max 1 (Real.log (1 / δ) + 1))⌉₊ + 1))
  obtain ⟨p, q, hqB0, _, hdiff_pos, hdiff_le⟩ := hlam K B₀
  have hq3 : 3 ≤ q := le_trans (le_max_left _ _) hqB0; have hq_pos : (0 : ℝ) < (q : ℝ) := (by positivity); have hq1 : (1 : ℝ) ≤ (q : ℝ) := (by exact_mod_cast (by omega : 1 ≤ q))
  have hlogq_ge1 : 1 ≤ Real.log (q : ℝ) := by have h3q : (3 : ℝ) ≤ (q : ℝ) := (by exact_mod_cast hq3); simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlogq_gt_T : T_thresh < Real.log (q : ℝ) := by
    have h1 : (⌈Real.exp T_thresh⌉₊ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hqB0)
    have hq_exp : Real.exp T_thresh < (q : ℝ) := by linarith [Nat.le_ceil (Real.exp T_thresh)]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos T_thresh) hq_exp
  have hdiff_lt_1 : |lam - (p : ℝ) / (q : ℝ)| ≤ 1 := hdiff_le.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg (by linarith) K)))
  have hdiff_lt_delta : |lam - (p : ℝ) / (q : ℝ)| < δ := by
    have h1 : (⌈Real.exp (max 1 (Real.log (1 / δ) + 1))⌉₊ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hqB0)
    have hq_exp : Real.exp (max 1 (Real.log (1 / δ) + 1)) < (q : ℝ) := by linarith [Nat.le_ceil (Real.exp (max 1 (Real.log (1 / δ) + 1)))]
    have hlogq_gt : max 1 (Real.log (1 / δ) + 1) < Real.log (q : ℝ) := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hq_exp
    have hpow : Real.log (q : ℝ) ≤ (Real.log (q : ℝ)) ^ K := le_self_pow₀ hlogq_ge1 (Nat.succ_ne_zero _)
    have h2 : Real.log (1 / δ) < (Real.log (q : ℝ)) ^ K := by linarith [le_max_right 1 (Real.log (1 / δ) + 1)]
    have hexp_eq : Real.exp (-Real.log (1 / δ)) = δ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
    exact hdiff_le.trans_lt ((Real.exp_lt_exp.mpr (by linarith)).trans_eq hexp_eq)
  let Rq : Polynomial ℤ := ∑ j ∈ Finset.range (M + 1), P.coeff j * Polynomial.C (p ^ j * (q : ℤ) ^ (M - j))
  have hRq_ne : Rq ≠ 0 := fun h0 => by
    have heval_Q0 : Polynomial.eval ((p : ℝ) / (q : ℝ)) Q₀R = ((Rq.coeff i₀ : ℤ) : ℝ) / (q : ℝ) ^ M := by
      dsimp [Q₀R, Q₀, Rq]; rw [Polynomial.map_sum, Polynomial.eval_finsetSum, Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_mul_C]; push_cast; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j hj => ?_
      have hpow_q : (q : ℝ) ^ M = (q : ℝ) ^ j * (q : ℝ) ^ (M - j) := by rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      simp [div_pow, hpow_q]; field_simp [hq_pos.ne']
    rw [h0, Polynomial.coeff_zero, Int.cast_zero, zero_div] at heval_Q0
    have hmem_S : ((p : ℝ) / (q : ℝ)) ∈ S_roots := Finset.mem_erase.mpr
      ⟨fun heq => by rw [heq, sub_self, abs_zero] at hdiff_pos; exact lt_irrefl 0 hdiff_pos, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ₀R_ne).mpr heval_Q0)⟩
    have hge_delta : δ ≤ |lam - (p : ℝ) / (q : ℝ)| := by dsimp [δ]; split_ifs with hs; exact Finset.inf'_le _ hmem_S; exact absurd ⟨_, hmem_S⟩ hs
    linarith
  have hp_div_q_bd : |(p : ℝ) / (q : ℝ)| ≤ (L_lam : ℝ) := by
    have heq : (p : ℝ) / (q : ℝ) = lam - (lam - (p : ℝ) / (q : ℝ)) := by ring
    calc |(p : ℝ) / (q : ℝ)| = |lam - (lam - (p : ℝ) / (q : ℝ))| := by conv_lhs => rw [heq]
      _ ≤ |lam| + |lam - (p : ℝ) / (q : ℝ)| := abs_sub _ _
      _ ≤ (L_lam : ℝ) := by linarith [hdiff_lt_1, hL_lam_ge]
  obtain ⟨hRq_deg_le, hRq_norm_le, hRq_eval_le⟩ := specialized_poly_norm_and_eval_le P hP_eval hL_lam_ge1 (by linarith) hq1 hp_div_q_bd hdiff_le
  change Rq.natDegree ≤ D_x at hRq_deg_le; change (polyNorm Rq : ℝ) + 2 ≤ C_norm * (q : ℝ) ^ M at hRq_norm_le
  change ‖Polynomial.aeval (ξ : ℂ) Rq‖ ≤ C_eval * Real.exp ((M : ℝ) * Real.log (q : ℝ) - (Real.log (q : ℝ)) ^ K) at hRq_eval_le
  have hlogq_pow_gt : C_exp * (Real.log (q : ℝ)) ^ E_pow + (M : ℝ) * Real.log (q : ℝ) + Real.log C_eval < (Real.log (q : ℝ)) ^ K := by
    have hpow_ge : (Real.log (q : ℝ)) ≤ (Real.log (q : ℝ)) ^ E_pow := le_self_pow₀ hlogq_ge1 (Nat.ne_of_gt (lt_of_lt_of_le (by omega : 0 < 1) (le_max_left 1 _)))
    have h1_pow : (1 : ℝ) ≤ (Real.log (q : ℝ)) ^ E_pow := one_le_pow₀ hlogq_ge1
    have hmul_lt := mul_lt_mul_of_pos_right (by dsimp [T_thresh] at hlogq_gt_T; linarith : C_exp + (M : ℝ) + Real.log C_eval < Real.log (q : ℝ)) (by positivity : 0 < (Real.log (q : ℝ)) ^ E_pow)
    rw [show Real.log (q : ℝ) * (Real.log (q : ℝ)) ^ E_pow = (Real.log (q : ℝ)) ^ K by dsimp [K]; rw [pow_succ']] at hmul_lt
    nlinarith [mul_nonneg (by positivity : 0 ≤ (M : ℝ)) (sub_nonneg.mpr hpow_ge), mul_nonneg (Real.log_nonneg hC_eval_ge1) (sub_nonneg.mpr h1_pow)]
  have hRq_lt_exp : ‖Polynomial.aeval (ξ : ℂ) Rq‖ < Real.exp (-C_exp * (Real.log (q : ℝ)) ^ E_pow) := by
    refine hRq_eval_le.trans_lt ?_
    have hexp_eq : C_eval * Real.exp ((M : ℝ) * Real.log (q : ℝ) - (Real.log (q : ℝ)) ^ K) = Real.exp (Real.log C_eval + ((M : ℝ) * Real.log (q : ℝ) - (Real.log (q : ℝ)) ^ K)) := by rw [Real.exp_add, Real.exp_log (by linarith)]
    rw [hexp_eq, Real.exp_lt_exp]; linarith
  by_cases hdeg0 : Rq.natDegree = 0
  · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hdeg0; have hc_ne : c ≠ 0 := fun h0 => hRq_ne (by rw [← hc, h0, Polynomial.C_0])
    have hc_abs : (1 : ℝ) ≤ ‖Polynomial.aeval (ξ : ℂ) Rq‖ := by rw [← hc, Polynomial.aeval_C, eq_intCast, Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hc_ne
    have hlt1 : ‖Polynomial.aeval (ξ : ℂ) Rq‖ < 1 := hRq_lt_exp.trans (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hC_exp_pos) (pow_pos (by linarith) _)))
    linarith
  · have hmeas := hCξ Rq hRq_ne (Nat.pos_of_ne_zero hdeg0); dsimp only at hmeas
    have hd_le : (Rq.natDegree : ℝ) ≤ (D : ℝ) := (by exact_mod_cast hRq_deg_le.trans (le_max_right 1 D_x))
    have hlog_polyNorm_nn : 0 ≤ Real.log ((polyNorm Rq : ℝ) + 2) := Real.log_nonneg (by have h0 : (0 : ℝ) ≤ (polyNorm Rq : ℝ) := Nat.cast_nonneg _; linarith)
    have hlogH_le : Real.log ((polyNorm Rq : ℝ) + 2) + (Rq.natDegree : ℝ) ≤ C_logH * Real.log (q : ℝ) := by
      have h1 : Real.log ((polyNorm Rq : ℝ) + 2) ≤ Real.log C_norm + (M : ℝ) * Real.log (q : ℝ) := (Real.log_le_log (by positivity) hRq_norm_le).trans_eq (by rw [Real.log_mul (by linarith) (by positivity), Real.log_pow])
      have hlnn : 0 ≤ Real.log C_norm := Real.log_nonneg (by linarith); dsimp [C_logH]; nlinarith
    have hinner_le : Real.log ((Rq.natDegree : ℝ) * Real.log ((polyNorm Rq : ℝ) + 2) + 100) ≤ C_inner * Real.log (q : ℝ) := by
      have hlogH_part : Real.log ((polyNorm Rq : ℝ) + 2) ≤ C_logH * Real.log (q : ℝ) := by have h0 : (0 : ℝ) ≤ (Rq.natDegree : ℝ) := Nat.cast_nonneg _; linarith
      have hprod_le : (Rq.natDegree : ℝ) * Real.log ((polyNorm Rq : ℝ) + 2) ≤ (D : ℝ) * (C_logH * Real.log (q : ℝ)) := by gcongr
      calc Real.log ((Rq.natDegree : ℝ) * Real.log ((polyNorm Rq : ℝ) + 2) + 100) ≤ (Rq.natDegree : ℝ) * Real.log ((polyNorm Rq : ℝ) + 2) + 100 - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ ≤ (D : ℝ) * (C_logH * Real.log (q : ℝ)) + 100 * Real.log (q : ℝ) := by linarith
        _ = C_inner * Real.log (q : ℝ) := by dsimp [C_inner]; ring
    have hlow_exp : Real.exp (-C_exp * (Real.log (q : ℝ)) ^ E_pow) ≤ ‖Polynomial.aeval (ξ : ℂ) Rq‖ := by
      refine hmeas.trans' (Real.exp_le_exp.mpr ?_)
      have hlogH_nn : 0 ≤ Real.log ((polyNorm Rq : ℝ) + 2) + (Rq.natDegree : ℝ) := add_nonneg hlog_polyNorm_nn (Nat.cast_nonneg _)
      have hinner_nn : 0 ≤ Real.log ((Rq.natDegree : ℝ) * Real.log ((polyNorm Rq : ℝ) + 2) + 100) := Real.log_nonneg (by linarith [mul_nonneg (Nat.cast_nonneg Rq.natDegree) hlog_polyNorm_nn])
      have hAB_le : (Real.log (q : ℝ)) ^ (A_H + B) ≤ (Real.log (q : ℝ)) ^ E_pow := pow_le_pow_right₀ hlogq_ge1 (le_max_right 1 (A_H + B))
      have h123 : Cξ * (Rq.natDegree : ℝ) ^ A_d * (Real.log ((polyNorm Rq : ℝ) + 2) + (Rq.natDegree : ℝ)) ^ A_H * (Real.log ((Rq.natDegree : ℝ) * Real.log ((polyNorm Rq : ℝ) + 2) + 100)) ^ B ≤ C_exp * (Real.log (q : ℝ)) ^ E_pow := by
        calc Cξ * (Rq.natDegree : ℝ) ^ A_d * (Real.log ((polyNorm Rq : ℝ) + 2) + (Rq.natDegree : ℝ)) ^ A_H * (Real.log ((Rq.natDegree : ℝ) * Real.log ((polyNorm Rq : ℝ) + 2) + 100)) ^ B
            ≤ Cξ * (D : ℝ) ^ A_d * (C_logH * Real.log (q : ℝ)) ^ A_H * (C_inner * Real.log (q : ℝ)) ^ B :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le A_d) hCξ_pos.le) (pow_le_pow_left₀ hlogH_nn hlogH_le A_H) (pow_nonneg hlogH_nn _) (by positivity)) (pow_le_pow_left₀ hinner_nn hinner_le B) (pow_nonneg hinner_nn _) (by positivity)
          _ = C_exp * (Real.log (q : ℝ)) ^ (A_H + B) := by dsimp [C_exp]; rw [mul_pow, mul_pow, pow_add]; ring
          _ ≤ C_exp * (Real.log (q : ℝ)) ^ E_pow := by gcongr
      linarith
    linarith

private lemma hasPolyTranscendenceMeasureGenExp_of_exp {α : ℂ} {A B : ℕ} (h : HasPolyTranscendenceMeasureExp α A B) :
    HasPolyTranscendenceMeasureGenExp α A 1 B := by
  obtain ⟨C, hC_pos, hC⟩ := h; refine ⟨C, hC_pos, fun R hR_ne hR_deg => ?_⟩
  have h1 := hC R hR_ne hR_deg; dsimp only at h1 ⊢; rw [pow_one]; convert h1 using 2; ring

theorem algIndep_classical_constants_and_superLiouville {ξ lam : ℝ} (hξ : ξ ∈ ({Real.exp 1, Real.pi, Real.log 2, (2 : ℝ) ^ Real.sqrt 2} : Set ℝ)) (hlam : IsSuperLiouville lam) : AlgebraicIndependent ℚ ![ξ, lam] := by
  rcases hξ with rfl | rfl | rfl | rfl
  · exact algIndep_of_poly_measure_gen_and_superLiouville (by rw [Complex.ofReal_exp, Complex.ofReal_one]; exact hasPolyTranscendenceMeasureGenExp_of_exp PiTower.Round8CijsouwSharpEMeasure.cijsouw_e_transcendence_measure_exp) hlam
  · exact algIndep_of_poly_measure_gen_and_superLiouville (hasPolyTranscendenceMeasureGenExp_of_exp (PiTower.Round8EffectivePiAndLogTwoMeasures.effective_pi_transcendence_measure_exp 5 le_rfl)) hlam
  · exact algIndep_of_poly_measure_gen_and_superLiouville (hasPolyTranscendenceMeasureGenExp_of_exp (PiTower.Round8EffectivePiAndLogTwoMeasures.effective_log_two_transcendence_measure_exp 5 le_rfl)) hlam
  · exact algIndep_of_poly_measure_gen_and_superLiouville PiTower.Round8EffectiveTwoSqrt2MeasureAndTrdegThree.effective_two_pow_sqrt2_measure_exp hlam

end SuperLiouvilleAndAlgIndep

/-! ## Part 3: O3 Hypothesis-Necessity Controls -/

section O3Controls

theorem o3_exp_zero_is_rational :
    Real.exp ((0 : ℚ) : ℝ) = ((1 : ℚ) : ℝ) ∧ ¬ Irrational (Real.exp ((0 : ℚ) : ℝ)) := by
  refine ⟨by simp, ?_⟩; simp only [Rat.cast_zero, Real.exp_zero]; exact Rat.not_irrational 1

theorem o3_superLiouville_pair_fails_for_self {lam : ℝ} (_hlam : IsSuperLiouville lam) :
    ¬ AlgebraicIndependent ℚ ![lam, lam] := by
  rw [algebraicIndependent_iff_injective_aeval]; intro hinj
  have hdiff : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ≠ MvPolynomial.X 1 := by
    intro heq
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) ℚ => p.coeff (Finsupp.single 0 1)) heq
    have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 0 1) = 1 := by simp [MvPolynomial.coeff_X]
    have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 0 1) = 0 := by
      simp [MvPolynomial.coeff_X]; intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
    rw [h0, h1] at hcoeff; norm_num at hcoeff
  exact hdiff (hinj (by simp))

end O3Controls

end

end PiTower.Staging.W13B3ExpRatMuTwoAndSuperLiouvilleIndep
