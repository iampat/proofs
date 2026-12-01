import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith

/-!
# Irrationality Exponent `μ(e^{a/b}) = 2` for All Nonzero Rationals
(`PiTower.Staging.W14B2aExpRatIrrationalityExponent`)

Formalizes the two-sided irrationality exponent `μ(exp r) = 2` for every nonzero rational `r : ℚ`:
1. Using the 3-term Hermite-Pade recurrence for `exp(a / b)` (`a, b ≥ 1`):
   - `exp_inv_nat_rat_approx_log_explicit` and `exp_inv_nat_rat_approx_log`:
     explicit `(1 / (192 * k)) / (q^2 * log(q + 2))` rational approximation lower bound for `exp(1 / k)`.
   - `not_liouvilleWith_exp_rat_of_two_lt`: `¬ LiouvilleWith μ (Real.exp (r : ℝ))` for all `2 < μ` and `r ≠ 0`.
2. Generic Dirichlet lower bound:
   - `liouvilleWith_two_of_irrational`: `LiouvilleWith 2 x` for every irrational `x : ℝ`,
     proved from `Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational`.
   - `exp_rat_irrationality_exponent_two`: two-sided `LiouvilleWith 2 (Real.exp r) ∧ ∀ μ > 2, ¬ LiouvilleWith μ (Real.exp r)`.
3. O3 controls (`o3_exp_zero_is_rational`, `o3_bound_fails_for_rational`).
-/

namespace PiTower.Staging.W14B2aExpRatIrrationalityExponent

noncomputable section

open MeasureTheory Real
open Nat (factorial factorial_one factorial_succ factorial_pos factorial_ne_zero factorial_le)

/-! ## Section 1: Hermite-Pade Recurrence and Integral Identity for `exp(a / b)` -/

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

private lemma hasDerivAt_exp_mul (r x : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (r * t)) (Real.exp (r * x) * r) x :=
  ((Real.hasDerivAt_exp (r * x)).comp x ((hasDerivAt_id' x).const_mul r)).congr_deriv (by ring)

private lemma hasDerivAt_one_sub (x : ℝ) : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (-1) x :=
  ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)

private lemma hasDerivAt_one_sub_pow (m : ℕ) (x : ℝ) : HasDerivAt (fun t : ℝ => (1 - t) ^ m) (-((m : ℝ) * (1 - x) ^ (m - 1))) x :=
  ((hasDerivAt_pow m (1 - x)).comp x (hasDerivAt_one_sub x)).congr_deriv (by ring)

private lemma padeJ_zero {r : ℝ} (hr : r ≠ 0) : padeJ r 0 = (Real.exp r - 1) / r := by
  unfold padeJ
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => Real.exp (r * t) / r) (x ^ 0 * (1 - x) ^ 0 * Real.exp (r * x)) x :=
    fun x _ => ((hasDerivAt_exp_mul r x).div_const r).congr_deriv (by field_simp [hr])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by continuity) 0 1)]; simp [sub_div]

private lemma padeJ_one {r : ℝ} (hr : r ≠ 0) : padeJ r 1 = (1 / r ^ 2 - 2 / r ^ 3) * Real.exp r + (1 / r ^ 2 + 2 / r ^ 3) := by
  unfold padeJ; let F : ℝ → ℝ := fun t => (t * (1 - t) / r - (1 - 2 * t) / r ^ 2 - 2 / r ^ 3) * Real.exp (r * t)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (x ^ 1 * (1 - x) ^ 1 * Real.exp (r * x)) x := fun x _ => by
    have h1 : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * x) x := ((hasDerivAt_id' x).fun_mul (hasDerivAt_one_sub x)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) x := ((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).const_mul 2)).congr_deriv (by ring)
    have hpoly : HasDerivAt (fun t : ℝ => t * (1 - t) / r - (1 - 2 * t) / r ^ 2 - 2 / r ^ 3) ((1 - 2 * x) / r + 2 / r ^ 2) x :=
      (((h1.div_const r).fun_sub (h2.div_const (r ^ 2))).fun_sub (hasDerivAt_const x (2 / r ^ 3))).congr_deriv (by ring)
    exact (hpoly.fun_mul (hasDerivAt_exp_mul r x)).congr_deriv (by field_simp [hr]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by continuity) 0 1)]
  dsimp [F]; simp only [mul_one, mul_zero, Real.exp_zero]; ring

private lemma padeJ_recurrence {r : ℝ} (hr : r ≠ 0) (n : ℕ) :
    padeJ r (n + 2) = (((n + 2 : ℝ) * (n + 1 : ℝ)) * padeJ r n - 2 * (n + 2 : ℝ) * (2 * (n : ℝ) + 3) * padeJ r (n + 1)) / r ^ 2 := by
  let u : ℝ → ℝ := fun t => t ^ (n + 2) * (1 - t) ^ (n + 2)
  let u1 : ℝ → ℝ := fun t => (n + 2 : ℝ) * t ^ (n + 1) * (1 - t) ^ (n + 1) * (1 - 2 * t)
  let u2 : ℝ → ℝ := fun t => (n + 2 : ℝ) * (n + 1 : ℝ) * t ^ n * (1 - t) ^ n - 2 * (n + 2 : ℝ) * (2 * (n : ℝ) + 3) * t ^ (n + 1) * (1 - t) ^ (n + 1)
  have hu1 : ∀ x : ℝ, HasDerivAt u (u1 x) x := fun x =>
    ((hasDerivAt_pow (n + 2) x).fun_mul (hasDerivAt_one_sub_pow (n + 2) x)).congr_deriv (by dsimp [u1]; push_cast; simp; ring)
  have hu2 : ∀ x : ℝ, HasDerivAt u1 (u2 x) x := fun x => by
    have hlin : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) x := ((hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).const_mul 2)).congr_deriv (by ring)
    exact ((((hasDerivAt_pow (n + 1) x).const_mul (n + 2 : ℝ)).fun_mul (hasDerivAt_one_sub_pow (n + 1) x)).fun_mul hlin).congr_deriv (by dsimp [u2]; push_cast; simp; ring)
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
        (2 * (n + 2 : ℝ) * (2 * (n : ℝ) + 3) / r ^ 2) * (x ^ (n + 1) * (1 - x) ^ (n + 1) * Real.exp (r * x))) := by ext x; dsimp [u, u2]; ring
  rw [hfun, intervalIntegral.integral_sub hint_u ((hint_n.const_mul _).sub (hint_n1.const_mul _)),
    intervalIntegral.integral_sub (hint_n.const_mul _) (hint_n1.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hzero
  change padeJ r (n + 2) - (((n + 2 : ℝ) * (n + 1 : ℝ) / r ^ 2) * padeJ r n - (2 * (n + 2 : ℝ) * (2 * (n : ℝ) + 3) / r ^ 2) * padeJ r (n + 1)) = 0 at hzero
  linarith [show (((n + 2 : ℝ) * (n + 1 : ℝ) / r ^ 2) * padeJ r n - (2 * (n + 2 : ℝ) * (2 * (n : ℝ) + 3) / r ^ 2) * padeJ r (n + 1)) =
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
    have hcast : ((p * padeA a b m - (q : ℤ) * padeB a b m : ℤ) : ℝ) = (p : ℝ) * (padeA a b m : ℝ) - (q : ℝ) * (padeB a b m : ℝ) := by push_cast; ring
    rw [← hcast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast (by omega : 1 ≤ (p * padeA a b m - (q : ℤ) * padeB a b m).natAbs)
  have hid : (padeA a b m : ℝ) * ((q : ℝ) * Real.exp ((a : ℝ) / (b : ℝ)) - (p : ℝ)) =
      (q : ℝ) * padeI a b m - ((p : ℝ) * (padeA a b m : ℝ) - (q : ℝ) * (padeB a b m : ℝ)) := by rw [padeI_eq_linear_form ha hb m]; ring
  have htri : (1 : ℝ) / 2 ≤ ((padeA a b m).natAbs : ℝ) * |(q : ℝ) * Real.exp ((a : ℝ) / (b : ℝ)) - (p : ℝ)| := by
    have habs_id : ((padeA a b m).natAbs : ℝ) * |(q : ℝ) * Real.exp ((a : ℝ) / (b : ℝ)) - (p : ℝ)| =
        |(q : ℝ) * padeI a b m - ((p : ℝ) * (padeA a b m : ℝ) - (q : ℝ) * (padeB a b m : ℝ))| := by
      rw [← hid, abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs_id, abs_sub_comm]
    have h1 := abs_sub_abs_le_abs_sub ((p : ℝ) * (padeA a b m : ℝ) - (q : ℝ) * (padeB a b m : ℝ)) ((q : ℝ) * padeI a b m)
    have h2 : |(q : ℝ) * padeI a b m| ≤ 1 / 2 := by rwa [abs_of_nonneg (mul_nonneg hq_pos.le (padeI_pos ha hb m).le)]
    linarith
  have hAm_pos : (0 : ℝ) < ((padeA a b m).natAbs : ℝ) := by
    by_contra hle; push Not at hle; rw [le_antisymm hle (Nat.cast_nonneg _), zero_mul] at htri; linarith
  have hq_eq : |Real.exp ((a : ℝ) / (b : ℝ)) - (p : ℝ) / (q : ℝ)| = |(q : ℝ) * Real.exp ((a : ℝ) / (b : ℝ)) - (p : ℝ)| / (q : ℝ) := by
    rw [show Real.exp ((a : ℝ) / (b : ℝ)) - (p : ℝ) / (q : ℝ) = ((q : ℝ) * Real.exp ((a : ℝ) / (b : ℝ)) - (p : ℝ)) / (q : ℝ) by field_simp [hq_pos.ne'], abs_div, abs_of_pos hq_pos]
  refine ⟨hAm_pos, ?_⟩
  rw [hq_eq, div_le_div_iff₀ (by positivity) hq_pos]; rw [div_le_iff₀ (by norm_num)] at htri; nlinarith

end PadeRecurrenceAndIntegral

/-! ## Section 2: Explicit `c / (q^2 * log (q + 2))` Lower Bound for `exp(1 / k)` -/

section UnitFractionLog

private lemma padeA_unit_mono_and_bound {k : ℕ} (hk : 1 ≤ k) :
    ∀ n : ℕ, (padeA 1 k n).natAbs ≤ (padeA 1 k (n + 1)).natAbs ∧
      (padeA 1 k (n + 1)).natAbs ≤ 4 * k * (n + 1) * (padeA 1 k n).natAbs := by
  let f : ℕ → ℕ := fun j => (padeA 1 (k : ℤ) j).natAbs
  intro n; induction n with
  | zero => simp only [padeA, Nat.zero_add, mul_one]; have hk1 : (1 - 2 * (k : ℤ)).natAbs = 2 * k - 1 := by omega
            rw [show (1 : ℤ).natAbs = 1 by decide, hk1]; omega
  | succ m ih =>
    have hA_rec : padeA 1 (k : ℤ) (m + 2) = -2 * (2 * (m : ℤ) + 3) * (k : ℤ) * padeA 1 (k : ℤ) (m + 1) + padeA 1 (k : ℤ) m := by simp [padeA]
    have hmul : (-2 * (2 * (m : ℤ) + 3) * (k : ℤ) * padeA 1 (k : ℤ) (m + 1)).natAbs = 2 * (2 * m + 3) * k * f (m + 1) := by
      simp only [Int.natAbs_mul]; rw [show (-2 : ℤ).natAbs = 2 by decide, show (2 * (m : ℤ) + 3).natAbs = 2 * m + 3 by exact_mod_cast Int.natAbs_natCast (2 * m + 3), Int.natAbs_natCast]
    have hupper : f (m + 2) ≤ 2 * (2 * m + 3) * k * f (m + 1) + f m := by dsimp [f]; rw [hA_rec]; exact (Int.natAbs_add_le _ _).trans (by rw [hmul])
    have hlower : 2 * (2 * m + 3) * k * f (m + 1) ≤ f (m + 2) + f m := by
      have h1 : (-2 * (2 * (m : ℤ) + 3) * (k : ℤ) * padeA 1 (k : ℤ) (m + 1)).natAbs ≤ f (m + 2) + (-padeA 1 (k : ℤ) m).natAbs := by
        dsimp [f]; rw [show -2 * (2 * (m : ℤ) + 3) * (k : ℤ) * padeA 1 (k : ℤ) (m + 1) = padeA 1 (k : ℤ) (m + 2) + (-padeA 1 (k : ℤ) m) by rw [hA_rec]; ring]
        exact Int.natAbs_add_le _ _
      rwa [hmul, Int.natAbs_neg] at h1
    have h6 := Nat.mul_le_mul_right (f (m + 1)) (by nlinarith : 6 ≤ 2 * (2 * m + 3) * k)
    have hih1 : f m ≤ f (m + 1) := ih.1
    refine ⟨by change f (m + 1) ≤ f (m + 2); omega, ?_⟩
    calc f (m + 2) ≤ 2 * (2 * m + 3) * k * f (m + 1) + f m := hupper
      _ ≤ 2 * (2 * m + 3) * k * f (m + 1) + f (m + 1) := Nat.add_le_add_left hih1 _
      _ = (2 * (2 * m + 3) * k + 1) * f (m + 1) := by ring
      _ ≤ 4 * k * (m + 2) * f (m + 1) := Nat.mul_le_mul_right _ (by nlinarith)

private lemma padeA_unit_le_factorial {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : (padeA 1 k n).natAbs ≤ (4 * k) ^ n * factorial n := by
  induction n with
  | zero => simp [padeA]
  | succ m ih =>
    calc (padeA 1 (k : ℤ) (m + 1)).natAbs ≤ 4 * k * (m + 1) * (padeA 1 (k : ℤ) m).natAbs := (padeA_unit_mono_and_bound hk m).2
      _ ≤ 4 * k * (m + 1) * ((4 * k) ^ m * factorial m) := Nat.mul_le_mul_left _ ih
      _ = (4 * k) ^ (m + 1) * factorial (m + 1) := by rw [pow_succ', factorial_succ]; ring

private lemma padeI_unit_upper {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : padeI 1 k n ≤ 3 / ((4 : ℝ) ^ n * (factorial n : ℝ) * (k : ℝ) ^ (n + 1)) := by
  have hexp_le3 : exp ((1 : ℝ) / (k : ℝ)) ≤ 3 := (exp_le_exp.mpr (div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity))).trans (lt_trans exp_one_lt_d9 (by norm_num)).le
  have h := padeI_le (a := 1) (b := k) le_rfl hk n; simp only [Nat.cast_one, one_pow, one_mul] at h; exact h.trans (div_le_div_of_nonneg_right hexp_le3 (by positivity))

private lemma padeI_unit_lower {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ ((padeA 1 k (n + 1)).natAbs : ℝ) * padeI 1 k n := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have heq : (padeA 1 k (n + 1) : ℝ) * padeI 1 k n - (padeA 1 k n : ℝ) * padeI 1 k (n + 1) = (padeA 1 k n * padeB 1 k (n + 1) - padeA 1 k (n + 1) * padeB 1 k n : ℤ) := by
    rw [padeI_eq_linear_form le_rfl hk n, padeI_eq_linear_form le_rfl hk (n + 1)]; push_cast; ring
  rw [pade_det] at heq; have habs_det : |(((-1 : ℤ) ^ (n + 1) * 2 * (1 : ℤ) ^ (2 * n + 1) : ℤ) : ℝ)| = 2 := by push_cast; simp [abs_mul]
  have htri : (2 : ℝ) ≤ ((padeA 1 k (n + 1)).natAbs : ℝ) * padeI 1 k n + ((padeA 1 k n).natAbs : ℝ) * padeI 1 k (n + 1) := by
    calc (2 : ℝ) = |(padeA 1 k (n + 1) : ℝ) * padeI 1 k n - (padeA 1 k n : ℝ) * padeI 1 k (n + 1)| := by rw [heq, habs_det]
      _ ≤ |(padeA 1 k (n + 1) : ℝ) * padeI 1 k n| + |(padeA 1 k n : ℝ) * padeI 1 k (n + 1)| := abs_sub _ _
      _ = ((padeA 1 k (n + 1)).natAbs : ℝ) * padeI 1 k n + ((padeA 1 k n).natAbs : ℝ) * padeI 1 k (n + 1) := by
          rw [abs_mul, abs_mul, abs_of_pos (padeI_pos le_rfl hk n), abs_of_pos (padeI_pos le_rfl hk (n + 1))]; simp only [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hprod_le : ((padeA 1 k n).natAbs : ℝ) * padeI 1 k (n + 1) ≤ 1 := by
    have hmul := mul_le_mul (by exact_mod_cast padeA_unit_le_factorial hk n : ((padeA 1 k n).natAbs : ℝ) ≤ (4 * (k : ℝ)) ^ n * (factorial n : ℝ))
      (padeI_unit_upper hk (n + 1)) (padeI_pos le_rfl hk (n + 1)).le (by positivity)
    have hfact : (factorial (n + 1) : ℝ) = (n + 1 : ℝ) * (factorial n : ℝ) := by rw [factorial_succ]; push_cast; ring
    have hn_fact_ne : (factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (factorial_ne_zero n)
    have hsimpl : ((4 * (k : ℝ)) ^ n * (factorial n : ℝ)) * (3 / ((4 : ℝ) ^ (n + 1) * (factorial (n + 1) : ℝ) * (k : ℝ) ^ (n + 2))) = 3 / (4 * (n + 1 : ℝ) * (k : ℝ) ^ 2) := by
      rw [hfact, mul_pow, pow_succ (4 : ℝ) n, show (k : ℝ) ^ (n + 2) = (k : ℝ) ^ n * (k : ℝ) ^ 2 by rw [← pow_add]]; field_simp [hkpos.ne', hn_fact_ne]
    rw [hsimpl] at hmul
    have hden : (3 : ℝ) ≤ 4 * (n + 1 : ℝ) * (k : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1)
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith [sq_nonneg ((k : ℝ) - 1)]
    exact hmul.trans (div_le_one_of_le₀ hden (by positivity))
  linarith

/-- Explicit `(1 / (192 * k)) / (q^2 * log (q + 2))` rational approximation lower bound for `exp (1 / k)` (`k ≥ 1`). -/
theorem exp_inv_nat_rat_approx_log_explicit (k : ℕ) (hk : 1 ≤ k) (p : ℤ) (q : ℕ) (hq : 2 ≤ q) :
    (1 / (192 * (k : ℝ))) / ((q : ℝ) ^ 2 * Real.log ((q : ℝ) + 2)) ≤
      |Real.exp (1 / (k : ℝ)) - (p : ℝ) / (q : ℝ)| := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let L : ℝ := log ((q : ℝ) + 2)
  let U : ℕ → ℝ := fun n => 3 / ((4 : ℝ) ^ n * (factorial n : ℝ) * (k : ℝ) ^ (n + 1))
  have hexists : ∃ n : ℕ, 1 ≤ n ∧ (q : ℝ) * U n ≤ 1 / 2 := by
    refine ⟨6 * q + 1, by omega, ?_⟩
    have hnat4 : ∀ m : ℕ, m ≤ 4 ^ m := fun m => by induction m with | zero => simp | succ m _ => have := Nat.one_le_pow m 4 (by omega); rw [pow_succ]; omega
    have h4_ge : 6 * (q : ℝ) ≤ (4 : ℝ) ^ (6 * q + 1) := by have := hnat4 (6 * q + 1); exact_mod_cast (by omega : 6 * q ≤ 4 ^ (6 * q + 1))
    have hden_ge : 6 * (q : ℝ) ≤ (4 : ℝ) ^ (6 * q + 1) * (factorial (6 * q + 1) : ℝ) * (k : ℝ) ^ (6 * q + 2) := by
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ (6 * q + 2) := one_le_pow₀ (by exact_mod_cast hk)
      have hf_ge1 : (1 : ℝ) ≤ (factorial (6 * q + 1) : ℝ) := by exact_mod_cast factorial_pos (6 * q + 1)
      calc 6 * (q : ℝ) = (6 * (q : ℝ)) * 1 * 1 := by ring
        _ ≤ (4 : ℝ) ^ (6 * q + 1) * (factorial (6 * q + 1) : ℝ) * (k : ℝ) ^ (6 * q + 2) := by gcongr
    dsimp [U]; rw [show (6 * q + 1) + 1 = 6 * q + 2 by omega]
    calc (q : ℝ) * (3 / ((4 : ℝ) ^ (6 * q + 1) * (factorial (6 * q + 1) : ℝ) * (k : ℝ) ^ (6 * q + 2))) ≤ (q : ℝ) * (3 / (6 * (q : ℝ))) := by gcongr
      _ = 1 / 2 := by field_simp [hq_pos.ne']; ring
  generalize hn_def : Nat.find hexists = n; have hn_spec : 1 ≤ n ∧ (q : ℝ) * U n ≤ 1 / 2 := hn_def ▸ Nat.find_spec hexists
  have hn1 : 1 ≤ n := hn_spec.1; have hqIn : (q : ℝ) * padeI 1 k n ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (padeI_unit_upper hk n) hq_pos.le).trans hn_spec.2
  have hlog_ge1 : 1 ≤ L := by
    have : (4 : ℝ) ≤ (q : ℝ) + 2 := by exact_mod_cast (by omega : 4 ≤ q + 2)
    simpa [L, log_exp] using log_le_log (exp_pos 1) (by linarith [exp_one_lt_d9])
  have hAn_pos : 0 < (padeA 1 k n).natAbs := by
    have hmono : ∀ m : ℕ, 1 ≤ (padeA 1 k m).natAbs := fun m => by induction m with | zero => simp [padeA] | succ m ih => exact ih.trans (padeA_unit_mono_and_bound hk m).1
    exact hmono n
  let An : ℝ := ((padeA 1 k n).natAbs : ℝ); have hAn_posR : 0 < An := by dsimp [An]; exact_mod_cast hAn_pos
  have hprev_prod : ∀ (_ : 2 ≤ n), (4 : ℝ) ^ (n - 1) * (factorial (n - 1) : ℝ) * (k : ℝ) ^ n < 6 * (q : ℝ) := fun _ => by
    have hprev_gt : 1 / 2 < (q : ℝ) * U (n - 1) := by by_contra hle; push Not at hle; exact Nat.find_min hexists (by rw [hn_def]; omega) ⟨by omega, hle⟩
    dsimp [U] at hprev_gt; rw [show n - 1 + 1 = n by omega, mul_div_assoc', lt_div_iff₀ (by positivity)] at hprev_gt; linarith
  have hn_le_log : (n : ℝ) ≤ 4 * L := by
    by_cases hn_eq1 : n = 1
    · rw [hn_eq1]; simp; linarith
    · have hprod_lt := hprev_prod (by omega)
      have h4_lt : (4 : ℝ) ^ (n - 1) < 6 * (q : ℝ) := by
        have h1 : (1 : ℝ) ≤ (factorial (n - 1) : ℝ) * (k : ℝ) ^ n := one_le_mul_of_one_le_of_one_le (by exact_mod_cast factorial_pos (n - 1)) (one_le_pow₀ (by exact_mod_cast hk))
        exact (le_mul_of_one_le_right (by positivity) h1).trans_lt (by linarith)
      have hexp_lt : exp (n : ℝ) < ((q : ℝ) + 2) ^ 4 := by
        have he1_le3 : exp 1 ≤ 3 := (lt_trans exp_one_lt_d9 (by norm_num)).le
        have hexp_n : exp (n : ℝ) = exp 1 * exp ((n - 1 : ℕ) : ℝ) := by rw [← exp_add]; congr 1; rw [Nat.cast_sub hn1]; simp
        have hexp_pow : exp ((n - 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (n - 1) :=
          calc exp ((n - 1 : ℕ) : ℝ) = exp ((n - 1 : ℕ) * (1 : ℝ)) := by rw [mul_one]
            _ = (exp 1) ^ (n - 1) := exp_nat_mul 1 (n - 1)
            _ ≤ (4 : ℝ) ^ (n - 1) := pow_le_pow_left₀ (exp_pos 1).le (by linarith) (n - 1)
        have hq4 : (4 : ℝ) ≤ (q : ℝ) + 2 := by exact_mod_cast (by omega : 4 ≤ q + 2)
        have hq3 : (18 : ℝ) ≤ ((q : ℝ) + 2) ^ 3 := (by norm_num : (18 : ℝ) ≤ 4 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hq4 3)
        calc exp (n : ℝ) = exp 1 * exp ((n - 1 : ℕ) : ℝ) := hexp_n
          _ ≤ 3 * (4 : ℝ) ^ (n - 1) := mul_le_mul he1_le3 hexp_pow (exp_pos _).le (by norm_num)
          _ < 3 * (6 * (q : ℝ)) := by gcongr
          _ ≤ 18 * ((q : ℝ) + 2) := by linarith
          _ ≤ ((q : ℝ) + 2) ^ 3 * ((q : ℝ) + 2) := by gcongr
          _ = ((q : ℝ) + 2) ^ 4 := by ring
      have hlog_lt := log_lt_log (exp_pos (n : ℝ)) hexp_lt; rw [log_exp, log_pow] at hlog_lt; exact hlog_lt.le
  by_cases hnum0 : p * padeA 1 k n - (q : ℤ) * padeB 1 k n = 0
  · have hdvd_A : (padeA 1 k n).natAbs ∣ 2 * q := by
      have hmul : (padeA 1 k n) * ((q : ℤ) * padeB 1 k (n + 1) - p * padeA 1 k (n + 1)) = (q : ℤ) * (padeA 1 k n * padeB 1 k (n + 1) - padeA 1 k (n + 1) * padeB 1 k n) := by linear_combination -(padeA 1 k (n + 1)) * hnum0
      rw [pade_det] at hmul; have hdvdN := Int.natAbs_dvd_natAbs.mpr ⟨_, hmul.symm⟩
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, show (-1 : ℤ).natAbs = 1 by decide, one_pow, one_mul,
        show (2 : ℤ).natAbs = 2 by decide, show (1 : ℤ) ^ (2 * n + 1) = 1 by ring, show (1 : ℤ).natAbs = 1 by decide, mul_one] at hdvdN
      simpa [mul_comm] using hdvdN
    have hAn_le_2q : An ≤ 2 * (q : ℝ) := by dsimp [An]; exact_mod_cast Nat.le_of_dvd (by omega) hdvd_A
    have hA_ne : (padeA 1 k n : ℝ) ≠ 0 := fun h0 => by have : (padeA 1 k n).natAbs = 0 := Int.natAbs_eq_zero.mpr (by exact_mod_cast h0); omega
    have heq_diff : |exp (1 / (k : ℝ)) - (p : ℝ) / (q : ℝ)| = padeI 1 k n / An := by
      have hB_eq : (p : ℝ) / (q : ℝ) = (padeB 1 k n : ℝ) / (padeA 1 k n : ℝ) := by
        have hpq : (p : ℝ) * (padeA 1 k n : ℝ) = (q : ℝ) * (padeB 1 k n : ℝ) := by exact_mod_cast sub_eq_zero.mp hnum0
        field_simp [hq_pos.ne', hA_ne]; linarith
      have hlin : exp (1 / (k : ℝ)) - (padeB 1 k n : ℝ) / (padeA 1 k n : ℝ) = padeI 1 k n / (padeA 1 k n : ℝ) := by
        have hI := padeI_eq_linear_form le_rfl hk n; simp only [Nat.cast_one] at hI; field_simp [hA_ne]; linarith
      rw [hB_eq, hlin, abs_div, abs_of_pos (padeI_pos le_rfl hk n), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hAn1_bd : ((padeA 1 k (n + 1)).natAbs : ℝ) ≤ 4 * (k : ℝ) * ((n : ℝ) + 1) * An := by dsimp [An]; exact_mod_cast (padeA_unit_mono_and_bound hk n).2
    have hI_ge : 1 / (4 * (k : ℝ) * ((n : ℝ) + 1) * An) ≤ padeI 1 k n := by
      rw [div_le_iff₀ (by positivity)]
      calc (1 : ℝ) ≤ ((padeA 1 k (n + 1)).natAbs : ℝ) * padeI 1 k n := padeI_unit_lower hk hn1
        _ ≤ (4 * (k : ℝ) * ((n : ℝ) + 1) * An) * padeI 1 k n := mul_le_mul_of_nonneg_right hAn1_bd (padeI_pos le_rfl hk n).le
        _ = padeI 1 k n * (4 * (k : ℝ) * ((n : ℝ) + 1) * An) := by ring
    have hden_le : 4 * (k : ℝ) * ((n : ℝ) + 1) * An ^ 2 ≤ 192 * (k : ℝ) * (q : ℝ) ^ 2 * L := by
      have hn1_le : (n : ℝ) + 1 ≤ 8 * L := by linarith
      have hsq : An ^ 2 ≤ 4 * (q : ℝ) ^ 2 := by nlinarith
      calc 4 * (k : ℝ) * ((n : ℝ) + 1) * An ^ 2 ≤ 4 * (k : ℝ) * (8 * L) * (4 * (q : ℝ) ^ 2) := by gcongr
        _ ≤ 192 * (k : ℝ) * (q : ℝ) ^ 2 * L := by nlinarith [show 0 ≤ (k : ℝ) * (q : ℝ) ^ 2 * L by positivity]
    rw [heq_diff]
    calc 1 / (192 * (k : ℝ)) / ((q : ℝ) ^ 2 * L) = 1 / (192 * (k : ℝ) * (q : ℝ) ^ 2 * L) := by ring
      _ ≤ 1 / (4 * (k : ℝ) * ((n : ℝ) + 1) * An ^ 2) := by gcongr
      _ = (1 / (4 * (k : ℝ) * ((n : ℝ) + 1) * An)) / An := by field_simp [hk_pos.ne', hAn_posR.ne']
      _ ≤ padeI 1 k n / An := by gcongr
  · have hAn_le_bd : An ≤ 96 * (k : ℝ) * (q : ℝ) * L := by
      by_cases hn_eq1 : n = 1
      · have hA1 : An ≤ 2 * (k : ℝ) := by dsimp [An]; rw [hn_eq1]; exact_mod_cast (by simp [padeA]; omega : (padeA 1 (k : ℤ) 1).natAbs ≤ 2 * k)
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
        nlinarith [mul_nonneg hk_pos.le (sub_nonneg.mpr hq1), mul_nonneg (mul_nonneg hk_pos.le hq_pos.le) (sub_nonneg.mpr hlog_ge1)]
      · have hprod_lt := hprev_prod (by omega); have hAn_fact : An ≤ (4 * (k : ℝ)) ^ n * (factorial n : ℝ) := by dsimp [An]; exact_mod_cast padeA_unit_le_factorial hk n
        obtain ⟨m, hm_eq⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have h4k_n : (4 * (k : ℝ)) ^ n * (factorial n : ℝ) = 4 * (n : ℝ) * ((4 : ℝ) ^ (n - 1) * (factorial (n - 1) : ℝ) * (k : ℝ) ^ n) := by
          rw [hm_eq, show m + 1 - 1 = m by omega, factorial_succ, mul_pow, pow_succ (4 : ℝ) m]; push_cast; ring
        have hAn_le_24 : An ≤ 24 * (n : ℝ) * (q : ℝ) := by rw [h4k_n] at hAn_fact; nlinarith [show (0 : ℝ) ≤ 4 * (n : ℝ) by positivity]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        calc An ≤ 24 * (n : ℝ) * (q : ℝ) := hAn_le_24
          _ ≤ 24 * (4 * L) * (q : ℝ) := by gcongr
          _ ≤ 96 * (k : ℝ) * (q : ℝ) * L := by nlinarith [show 0 ≤ 96 * L * (q : ℝ) by positivity]
    have hdiff := (pade_rat_lower_of_nz le_rfl hk (by omega : 1 ≤ q) hqIn hnum0).2; simp only [Nat.cast_one] at hdiff
    have hden_le : 2 * (q : ℝ) * An ≤ 192 * (k : ℝ) * (q : ℝ) ^ 2 * L :=
      calc 2 * (q : ℝ) * An ≤ 2 * (q : ℝ) * (96 * (k : ℝ) * (q : ℝ) * L) := by gcongr
        _ = 192 * (k : ℝ) * (q : ℝ) ^ 2 * L := by ring
    calc 1 / (192 * (k : ℝ)) / ((q : ℝ) ^ 2 * L) = 1 / (192 * (k : ℝ) * (q : ℝ) ^ 2 * L) := by ring
      _ ≤ 1 / (2 * (q : ℝ) * An) := by gcongr
      _ ≤ |Real.exp (1 / (k : ℝ)) - (p : ℝ) / (q : ℝ)| := hdiff

/-- Existential `c / (q^2 * log (q + 2))` rational approximation lower bound for `exp (1 / k)`. -/
theorem exp_inv_nat_rat_approx_log {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℤ) (q : ℕ), 2 ≤ q →
        c / ((q : ℝ) ^ 2 * Real.log ((q : ℝ) + 2)) ≤ |Real.exp (1 / (k : ℝ)) - (p : ℝ) / (q : ℝ)| :=
  ⟨1 / (192 * (k : ℝ)), by positivity, exp_inv_nat_rat_approx_log_explicit k hk⟩

end UnitFractionLog

/-! ## Section 3: Upper Bound `μ(e^r) ≤ 2` and Two-Sided Exponent `μ(e^r) = 2` for All Nonzero Rationals -/

section GeneralRationalMuTwo

private lemma padeA_gen_le_factorial {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    (padeA a b n).natAbs ≤ (4 * b + a ^ 2) ^ n * Nat.factorial n := by
  let M : ℕ := 4 * b + a ^ 2
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [padeA]
    | 1 => simp only [padeA, pow_one, Nat.factorial_one, mul_one]; have ha2 : a ≤ a ^ 2 := by nlinarith
           have h1 : ((a : ℤ) - 2 * (b : ℤ)).natAbs ≤ a + 2 * b := by omega
           omega
    | m + 2 =>
      have hrec : padeA (a : ℤ) (b : ℤ) (m + 2) = -2 * (2 * (m : ℤ) + 3) * (b : ℤ) * padeA (a : ℤ) (b : ℤ) (m + 1) + (a : ℤ) ^ 2 * padeA (a : ℤ) (b : ℤ) m := by simp [padeA]
      have htri : (padeA (a : ℤ) (b : ℤ) (m + 2)).natAbs ≤ 2 * (2 * m + 3) * b * (padeA (a : ℤ) (b : ℤ) (m + 1)).natAbs + a ^ 2 * (padeA (a : ℤ) (b : ℤ) m).natAbs := by
        rw [hrec]; refine (Int.natAbs_add_le _ _).trans ?_
        have h1 : (-2 * (2 * (m : ℤ) + 3) * (b : ℤ) * padeA (a : ℤ) (b : ℤ) (m + 1)).natAbs = 2 * (2 * m + 3) * b * (padeA (a : ℤ) (b : ℤ) (m + 1)).natAbs := by
          simp only [Int.natAbs_mul]; rw [show (-2 : ℤ).natAbs = 2 by decide, show (2 * (m : ℤ) + 3).natAbs = 2 * m + 3 by exact_mod_cast Int.natAbs_natCast (2 * m + 3), Int.natAbs_natCast]
        rw [h1, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      have hM1 : 1 ≤ M := by dsimp [M]; omega
      have h4b : 2 * (2 * m + 3) * b ≤ 4 * b * (m + 2) := by simpa [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_right b (by omega : 2 * (2 * m + 3) ≤ 4 * (m + 2))
      have hpoly : 2 * (2 * m + 3) * b * M * (m + 1) + a ^ 2 ≤ M ^ 2 * (m + 2) * (m + 1) := by
        have h1 : 2 * (2 * m + 3) * b * M * (m + 1) ≤ 4 * b * (m + 2) * M * (m + 1) := by simpa [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_right (M * (m + 1)) h4b
        have ha2_le : a ^ 2 ≤ a ^ 2 * M * (m + 2) * (m + 1) := calc a ^ 2 = a ^ 2 * 1 * 1 * 1 := by ring
          _ ≤ a ^ 2 * M * (m + 2) * (m + 1) := by gcongr <;> omega
        exact (Nat.add_le_add h1 ha2_le).trans_eq (by dsimp [M]; ring)
      calc (padeA (a : ℤ) (b : ℤ) (m + 2)).natAbs ≤ 2 * (2 * m + 3) * b * (padeA (a : ℤ) (b : ℤ) (m + 1)).natAbs + a ^ 2 * (padeA (a : ℤ) (b : ℤ) m).natAbs := htri
        _ ≤ 2 * (2 * m + 3) * b * (M ^ (m + 1) * Nat.factorial (m + 1)) + a ^ 2 * (M ^ m * Nat.factorial m) := Nat.add_le_add (Nat.mul_le_mul_left _ (ih (m + 1) (by omega))) (Nat.mul_le_mul_left _ (ih m (by omega)))
        _ = (2 * (2 * m + 3) * b * M * (m + 1) + a ^ 2) * (M ^ m * Nat.factorial m) := by rw [Nat.factorial_succ m, pow_succ']; ring
        _ ≤ (M ^ 2 * (m + 2) * (m + 1)) * (M ^ m * Nat.factorial m) := Nat.mul_le_mul_right _ hpoly
        _ = M ^ (m + 2) * Nat.factorial (m + 2) := by rw [Nat.factorial_succ, Nat.factorial_succ m, show M ^ (m + 2) = M ^ 2 * M ^ m by rw [← pow_add]; ring_nf]; ring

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
  let E₀ : ℝ := (a : ℝ) * exp ((a : ℝ) / (b : ℝ)) / (b : ℝ); let R : ℝ := (a : ℝ) ^ 2 / (4 * (b : ℝ))
  have hE₀_pos : 0 < E₀ := by positivity
  have hR_pos : 0 < R := by positivity
  let U : ℕ → ℝ := fun n => E₀ * R ^ n / (factorial n : ℝ)
  have hI_le_U : ∀ n : ℕ, padeI a b n ≤ U n := fun n => (padeI_le ha hb n).trans_eq (by
    dsimp [U, E₀, R]; rw [show (a : ℝ) ^ (2 * n + 1) = (a : ℝ) * ((a : ℝ) ^ 2) ^ n by rw [← pow_mul, mul_comm 2 n, pow_succ'], pow_succ' (b : ℝ) n, div_pow]; ring)
  let N₀ : ℕ := max 1 ⌈R⌉₊
  have hU_anti : ∀ m : ℕ, N₀ ≤ m → U (m + 1) ≤ U m := fun m hm => by
    dsimp [U]
    have hm1 : R ≤ (m + 1 : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast (le_trans (le_max_right 1 ⌈R⌉₊) hm).trans (Nat.le_succ m))
    have hfac : (factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (factorial m : ℝ) := by rw [factorial_succ]; push_cast; ring
    have hfac_ne : (factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (factorial_ne_zero m)
    calc E₀ * R ^ (m + 1) / (factorial (m + 1) : ℝ) = (E₀ * R ^ m / (factorial m : ℝ)) * (R / ((m : ℝ) + 1)) := by rw [pow_succ, hfac]; field_simp [hfac_ne]
      _ ≤ (E₀ * R ^ m / (factorial m : ℝ)) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hm1) (by positivity)
      _ = E₀ * R ^ m / (factorial m : ℝ) := mul_one _
  let M : ℕ := 4 * b + a ^ 2
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by dsimp [M]; omega : 1 ≤ M)
  let K : ℝ := 2 * (M : ℝ) * R; let T : ℝ := max 1 ((K * R ^ ε) ^ (1 / ε)); have hT1 : 1 ≤ T := le_max_left 1 _
  let A_N0 : ℝ := (M : ℝ) ^ (N₀ + 1) * (factorial (N₀ + 1) : ℝ)
  let C_pow : ℝ := 16 * (M : ℝ) ^ 2 * E₀ * T ^ (ε * (⌈T⌉₊ : ℝ)) * (2 * E₀) ^ ε
  let C_eff : ℝ := max A_N0 C_pow
  have hC_pos : 0 < C_eff := lt_of_lt_of_le (by positivity : 0 < A_N0) (le_max_left _ _)
  refine ⟨1 / (2 * C_eff), by positivity, fun p q hq => ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hexists : ∃ n : ℕ, N₀ ≤ n ∧ (q : ℝ) * U n ≤ 1 / 2 := by
    let T₀ : ℝ := max 1 (2 * R); let B₀ : ℕ := ⌈2 * (q : ℝ) * E₀ * T₀ ^ ⌈T₀⌉₊⌉₊
    refine ⟨max N₀ B₀, le_max_left _ _, ?_⟩; set n := max N₀ B₀
    have h2_pow : 2 * (q : ℝ) * E₀ * T₀ ^ ⌈T₀⌉₊ ≤ (2 : ℝ) ^ n := by
      have h1 : ∀ m : ℕ, m ≤ 2 ^ m := fun m => by induction m with | zero => norm_num | succ m ih => rw [pow_succ]; nlinarith [Nat.one_le_pow m 2 (by norm_num)]
      have hBn : (B₀ : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (le_max_right N₀ B₀).trans (h1 n)
      exact (Nat.le_ceil _).trans hBn
    have hRn : (2 * R) ^ n ≤ T₀ ^ ⌈T₀⌉₊ * (factorial n : ℝ) := (pow_le_pow_left₀ (by positivity) (le_max_right 1 (2 * R)) n).trans (pow_le_pow_mul_factorial (le_max_left 1 _) n)
    have hU_le : U n ≤ E₀ * T₀ ^ ⌈T₀⌉₊ / (2 : ℝ) ^ n := by
      dsimp [U]; rw [div_le_div_iff₀ (by exact_mod_cast factorial_pos n) (by positivity)]
      calc E₀ * R ^ n * (2 : ℝ) ^ n = E₀ * (2 * R) ^ n := by rw [mul_assoc, ← mul_pow, mul_comm R 2]
        _ ≤ E₀ * (T₀ ^ ⌈T₀⌉₊ * (factorial n : ℝ)) := mul_le_mul_of_nonneg_left hRn hE₀_pos.le
        _ = E₀ * T₀ ^ ⌈T₀⌉₊ * (factorial n : ℝ) := by ring
    calc (q : ℝ) * U n ≤ (q : ℝ) * (E₀ * T₀ ^ ⌈T₀⌉₊ / (2 : ℝ) ^ n) := by gcongr
      _ = ((q : ℝ) * E₀ * T₀ ^ ⌈T₀⌉₊) / (2 : ℝ) ^ n := by ring
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  generalize hn_def : Nat.find hexists = n
  have hn_spec : N₀ ≤ n ∧ (q : ℝ) * U n ≤ 1 / 2 := hn_def ▸ Nat.find_spec hexists
  have hn_N0 : N₀ ≤ n := hn_spec.1
  have hqIn : (q : ℝ) * padeI a b n ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (hI_le_U n) hq_pos.le).trans hn_spec.2
  have hqIn1 : (q : ℝ) * padeI a b (n + 1) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (hI_le_U (n + 1)) hq_pos.le).trans ((mul_le_mul_of_nonneg_left (hU_anti n hn_N0) hq_pos.le).trans hn_spec.2)
  have hM_bound : (M : ℝ) ^ (n + 1) * (factorial (n + 1) : ℝ) ≤ C_eff * (q : ℝ) ^ ((1 : ℝ) + ε) := by
    by_cases hn_eq : n = N₀
    · rw [hn_eq]; exact le_trans (le_max_left _ _) (le_mul_of_one_le_right hC_pos.le (one_le_rpow (by exact_mod_cast hq) (by positivity)))
    · have hn1 : 1 ≤ n := le_trans (le_max_left 1 ⌈R⌉₊) hn_N0
      have hprev_gt : 1 / 2 < (q : ℝ) * U (n - 1) := by by_contra hle; push Not at hle; exact Nat.find_min hexists (by rw [hn_def]; omega) ⟨by omega, hle⟩
      have hfac_lt : (factorial (n - 1) : ℝ) / R ^ (n - 1) < 2 * E₀ * (q : ℝ) := by
        dsimp [U] at hprev_gt; rw [mul_div_assoc', lt_div_iff₀ (by exact_mod_cast factorial_pos (n - 1))] at hprev_gt; rw [div_lt_iff₀ (by positivity)]; linarith
      have hsq_pow : ∀ m : ℕ, (m + 1 : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ m := fun m => by
        induction m with
        | zero => norm_num
        | succ m _ =>
          by_cases hm0 : m = 0
          · subst hm0; norm_num
          · by_cases hm1 : m = 1
            · subst hm1; norm_num
            · have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
              calc (((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 2 * (m + 1 : ℝ) ^ 2 := by push_cast; nlinarith [sq_nonneg ((m : ℝ) - 2)]
                _ ≤ 2 * (4 * (2 : ℝ) ^ m) := by gcongr
                _ = 4 * (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
      have hn_mul_le : (n : ℝ) * ((n : ℝ) + 1) ≤ 4 * (2 : ℝ) ^ n := (by nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity] : (n : ℝ) * ((n : ℝ) + 1) ≤ (n + 1 : ℝ) ^ 2).trans (hsq_pow n)
      obtain ⟨m, hm_eq⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hAn1_expand : (M : ℝ) ^ (n + 1) * (factorial (n + 1) : ℝ) = (M : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) + 1)) * (M : ℝ) ^ (n - 1) * (factorial (n - 1) : ℝ) := by
        rw [hm_eq, show m + 1 - 1 = m by omega, factorial_succ, factorial_succ]; push_cast; rw [show m + 1 + 1 = m + 2 by omega, pow_add]; ring
      have hK_eps : K ^ (n - 1) ≤ T ^ (ε * (⌈T⌉₊ : ℝ)) * (2 * E₀ * (q : ℝ)) ^ ε := by
        have hT_pow : K * R ^ ε ≤ T ^ ε := by
          have h1 : ((K * R ^ ε) ^ (1 / ε)) ^ ε ≤ T ^ ε := rpow_le_rpow (by positivity) (le_max_right 1 _) hε.le
          rwa [← rpow_mul (by positivity), one_div_mul_cancel hε.ne', rpow_one] at h1
        have hK_pow_bd : (K * R ^ ε) ^ (n - 1) ≤ T ^ (ε * (⌈T⌉₊ : ℝ)) * (factorial (n - 1) : ℝ) ^ ε :=
          calc (K * R ^ ε) ^ (n - 1) ≤ (T ^ ε) ^ (n - 1) := pow_le_pow_left₀ (by positivity) hT_pow _
            _ = (T ^ (n - 1)) ^ ε := by rw [← rpow_natCast T (n - 1), ← rpow_natCast (T ^ ε) (n - 1), ← rpow_mul (by positivity), ← rpow_mul (by positivity), mul_comm]
            _ ≤ (T ^ (⌈T⌉₊ : ℕ) * (factorial (n - 1) : ℝ)) ^ ε := rpow_le_rpow (by positivity) (pow_le_pow_mul_factorial hT1 (n - 1)) hε.le
            _ = T ^ (ε * (⌈T⌉₊ : ℝ)) * (factorial (n - 1) : ℝ) ^ ε := by rw [mul_rpow (by positivity) (by positivity), ← rpow_natCast T ⌈T⌉₊, ← rpow_mul (by positivity), mul_comm (⌈T⌉₊ : ℝ) ε]
        have hR_eps_eq : (R ^ ε) ^ (n - 1) = (R ^ (n - 1)) ^ ε := by rw [← rpow_natCast R (n - 1), ← rpow_natCast (R ^ ε) (n - 1), ← rpow_mul hR_pos.le, ← rpow_mul hR_pos.le, mul_comm]
        have hdiv : K ^ (n - 1) ≤ T ^ (ε * (⌈T⌉₊ : ℝ)) * ((factorial (n - 1) : ℝ) / R ^ (n - 1)) ^ ε := by
          rw [div_rpow (by positivity) (by positivity), mul_div_assoc', le_div_iff₀ (rpow_pos_of_pos (pow_pos hR_pos _) _), ← hR_eps_eq, ← mul_pow]; exact hK_pow_bd
        exact hdiv.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hfac_lt.le hε.le) (by positivity))
      have hAn1_final : (M : ℝ) ^ (n + 1) * (factorial (n + 1) : ℝ) ≤ C_pow * (q : ℝ) ^ ((1 : ℝ) + ε) := by
        have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by rw [hm_eq, show m + 1 - 1 = m by omega, pow_succ']
        have hfac_q : (factorial (n - 1) : ℝ) ≤ 2 * E₀ * (q : ℝ) * R ^ (n - 1) := by rw [← div_le_iff₀ (by positivity)]; exact hfac_lt.le
        calc (M : ℝ) ^ (n + 1) * (factorial (n + 1) : ℝ) = (M : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) + 1)) * (M : ℝ) ^ (n - 1) * (factorial (n - 1) : ℝ) := hAn1_expand
          _ ≤ (M : ℝ) ^ 2 * (4 * (2 : ℝ) ^ n) * (M : ℝ) ^ (n - 1) * (2 * E₀ * (q : ℝ) * R ^ (n - 1)) := by gcongr
          _ = 16 * (M : ℝ) ^ 2 * E₀ * K ^ (n - 1) * (q : ℝ) := by rw [h2n]; dsimp [K]; rw [mul_pow, mul_pow]; ring
          _ ≤ 16 * (M : ℝ) ^ 2 * E₀ * (T ^ (ε * (⌈T⌉₊ : ℝ)) * (2 * E₀ * (q : ℝ)) ^ ε) * (q : ℝ) := by gcongr
          _ = C_pow * (q : ℝ) ^ ((1 : ℝ) + ε) := by rw [mul_rpow (by positivity) (by positivity), rpow_add hq_pos, rpow_one]; dsimp [C_pow]; ring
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
      (1 / (2 * C_eff)) / (q : ℝ) ^ ((2 : ℝ) + ε) ≤ |exp ((a : ℝ) / (b : ℝ)) - (p : ℝ) / (q : ℝ)| := by
    intro m hm hqIm hnz
    have hAm_le_bd : ((padeA a b m).natAbs : ℝ) ≤ C_eff * (q : ℝ) ^ ((1 : ℝ) + ε) :=
      ((by exact_mod_cast padeA_gen_le_factorial ha hb m : ((padeA a b m).natAbs : ℝ) ≤ (M : ℝ) ^ m * (factorial m : ℝ)).trans
        (mul_le_mul (pow_le_pow_right₀ hM1 hm) (by exact_mod_cast factorial_le hm) (by positivity) (by positivity))).trans hM_bound
    obtain ⟨_, hdiff⟩ := pade_rat_lower_of_nz ha hb hq hqIm hnz
    have hden_le : 2 * (q : ℝ) * ((padeA a b m).natAbs : ℝ) ≤ 2 * C_eff * (q : ℝ) ^ ((2 : ℝ) + ε) :=
      calc 2 * (q : ℝ) * ((padeA a b m).natAbs : ℝ) ≤ 2 * (q : ℝ) * (C_eff * (q : ℝ) ^ ((1 : ℝ) + ε)) := by gcongr
        _ = 2 * C_eff * ((q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ ((1 : ℝ) + ε)) := by rw [rpow_one]; ring
        _ = 2 * C_eff * (q : ℝ) ^ ((2 : ℝ) + ε) := by rw [← rpow_add hq_pos, show (1 : ℝ) + ((1 : ℝ) + ε) = 2 + ε by ring]
    calc (1 / (2 * C_eff)) / (q : ℝ) ^ ((2 : ℝ) + ε) = 1 / (2 * C_eff * (q : ℝ) ^ ((2 : ℝ) + ε)) := by ring
      _ ≤ 1 / (2 * (q : ℝ) * ((padeA a b m).natAbs : ℝ)) := by gcongr
      _ ≤ |exp ((a : ℝ) / (b : ℝ)) - (p : ℝ) / (q : ℝ)| := hdiff
  rcases hpair_ne with hne_n | hne_n1
  · exact hstep_m n (Nat.le_succ n) hqIn hne_n
  · exact hstep_m (n + 1) le_rfl hqIn1 hne_n1

private lemma rpow_lower_contradict {c C q ε : ℝ} (hc : 0 < c) (hq : 0 < q) (hbig : C * c⁻¹ < q ^ ε) : C * q ^ (-(2 + 2 * ε)) < c / q ^ (2 + ε) := by
  have h1 : q ^ (-(2 + ε)) = q ^ (-(2 + 2 * ε)) * q ^ ε := by rw [← rpow_add hq]; congr 1; ring
  have h2 : c⁻¹ * (C * q ^ (-(2 + 2 * ε))) < q ^ ε * q ^ (-(2 + 2 * ε)) := by rw [← mul_assoc, mul_comm c⁻¹ C]; exact mul_lt_mul_of_pos_right hbig (rpow_pos_of_pos hq _)
  have h3 : C * q ^ (-(2 + 2 * ε)) < c * (q ^ (-(2 + 2 * ε)) * q ^ ε) := by rw [mul_comm (q ^ (-(2 + 2 * ε))) (q ^ ε)]; exact (inv_mul_lt_iff₀ hc).mp h2
  calc C * q ^ (-(2 + 2 * ε)) < c * q ^ (-(2 + ε)) := by rwa [h1]
    _ = c / q ^ (2 + ε) := by rw [rpow_neg hq.le, div_eq_mul_inv]

private lemma not_liouvilleWith_pos_exp_rat {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {μ : ℝ} (hμ : 2 < μ) : ¬ LiouvilleWith μ (exp ((a : ℝ) / (b : ℝ))) := by
  intro hL; let ε : ℝ := (μ - 2) / 4; have hε : 0 < ε := by dsimp [ε]; linarith
  have hq_mid_lt : 2 + 2 * ε < μ := by dsimp [ε]; linarith
  obtain ⟨c, hc_pos, hbd⟩ := exp_pos_rat_approx_eps ha hb hε
  have hev : ∀ᶠ q : ℕ in Filter.atTop, 1 ≤ q ∧ c⁻¹ < (q : ℝ) ^ ε := (Filter.eventually_ge_atTop 1).and (((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_gt_atTop (c⁻¹)))
  obtain ⟨q, ⟨hq1, hq_big⟩, p, _, hlt⟩ := (hev.and_frequently (hL.frequently_lt_rpow_neg hq_mid_lt)).exists
  have hlow := hbd p q hq1; have hC := rpow_lower_contradict hc_pos (by exact_mod_cast hq1 : (0 : ℝ) < q) (by simpa using hq_big : 1 * c⁻¹ < (q : ℝ) ^ ε); linarith

private lemma not_liouvilleWith_inv_of_exp_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {μ : ℝ} (hμ : 2 < μ) : ¬ LiouvilleWith μ (exp (-((a : ℝ) / (b : ℝ)))) := by
  rw [exp_neg]; intro hL; let x : ℝ := exp ((a : ℝ) / (b : ℝ)); have hx_pos : 0 < x := exp_pos _
  let ε : ℝ := (μ - 2) / 4; have hε : 0 < ε := by dsimp [ε]; linarith
  let q_mid : ℝ := 2 + 2 * ε; have hq_mid_pos : 0 < q_mid := by dsimp [q_mid]; linarith
  have hq_mid_lt : q_mid < μ := by dsimp [q_mid, ε]; linarith
  obtain ⟨c, hc_pos, hbd⟩ := exp_pos_rat_approx_eps ha hb hε
  let C_inv : ℝ := 2 * x ^ 2 * ((2 / 3 : ℝ) * x) ^ (-q_mid)
  have hev : ∀ᶠ q : ℕ in Filter.atTop, 1 ≤ q ∧ (q : ℝ) ^ (-q_mid) < x⁻¹ / 2 ∧ C_inv * c⁻¹ < ((q : ℝ) * (x⁻¹ / 2)) ^ ε := by
    refine (Filter.eventually_ge_atTop 1).and (Filter.Eventually.and ?_ ?_)
    · exact (((tendsto_rpow_atTop hq_mid_pos).comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_gt_atTop (2 * x))).mono fun q hq => by
        rw [rpow_neg (Nat.cast_nonneg q)]; exact (inv_strictAnti₀ (by positivity) hq).trans_eq (by ring)
    · exact ((tendsto_rpow_atTop hε).comp (Filter.Tendsto.atTop_mul_const (by positivity : 0 < x⁻¹ / 2) tendsto_natCast_atTop_atTop)).eventually (Filter.eventually_gt_atTop _)
  obtain ⟨q, ⟨hq1, hq_small, hq_big⟩, p, _, hlt⟩ := (hev.and_frequently (hL.frequently_lt_rpow_neg hq_mid_lt)).exists
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have habs_lt := abs_lt.mp (lt_trans hlt hq_small)
  have hp_gt : (q : ℝ) * (x⁻¹ / 2) < (p : ℝ) := by
    have h1 : x⁻¹ / 2 < (p : ℝ) / (q : ℝ) := by linarith [habs_lt.2]
    have h2 := (lt_div_iff₀ hq_pos).mp h1
    linarith
  have hp_lt : (p : ℝ) < (q : ℝ) * (3 * x⁻¹ / 2) := by
    have h1 : (p : ℝ) / (q : ℝ) < 3 * x⁻¹ / 2 := by linarith [habs_lt.1]
    have h2 := (div_lt_iff₀ hq_pos).mp h1
    linarith
  have hp_posR : 0 < (p : ℝ) := lt_trans (by positivity) hp_gt; have hp_posZ : 0 < p := by exact_mod_cast hp_posR
  let pN : ℕ := p.toNat; have hpN_cast : (pN : ℝ) = (p : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hp_posZ.le : (pN : ℤ) = p)
  have hpN1 : 1 ≤ pN := by omega
  have hpN_pos : (0 : ℝ) < (pN : ℝ) := by exact_mod_cast hpN1
  have hqp_lt : (q : ℝ) / (pN : ℝ) < 2 * x := by
    rw [hpN_cast, div_lt_iff₀ hp_posR]
    have hmul : (q : ℝ) * (x⁻¹ / 2) * (2 * x) = (q : ℝ) := by field_simp [hx_pos.ne']
    nlinarith [mul_lt_mul_of_pos_right hp_gt (by positivity : 0 < 2 * x)]
  have hq_ge_p : (2 / 3 : ℝ) * x * (pN : ℝ) ≤ (q : ℝ) := by
    have hmul : (q : ℝ) * (3 * x⁻¹ / 2) * ((2 / 3 : ℝ) * x) = (q : ℝ) := by field_simp [hx_pos.ne']
    rw [← hpN_cast] at hp_lt
    nlinarith [mul_lt_mul_of_pos_right hp_lt (by positivity : 0 < (2 / 3 : ℝ) * x)]
  have hdiff_x : |x - (q : ℝ) / (pN : ℝ)| = x * ((q : ℝ) / (pN : ℝ)) * |x⁻¹ - (p : ℝ) / (q : ℝ)| := by
    rw [hpN_cast]; have hid : x - (q : ℝ) / (p : ℝ) = -(x * ((q : ℝ) / (p : ℝ)) * (x⁻¹ - (p : ℝ) / (q : ℝ))) := by field_simp [hx_pos.ne', hp_posR.ne', hq_pos.ne']; ring
    rw [hid, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < x * ((q : ℝ) / (p : ℝ)))]
  have hup_x : |x - (q : ℝ) / (pN : ℝ)| < C_inv * (pN : ℝ) ^ (-q_mid) := by
    have hmul1 : x * ((q : ℝ) / (pN : ℝ)) * |x⁻¹ - (p : ℝ) / (q : ℝ)| < 2 * x ^ 2 * (q : ℝ) ^ (-q_mid) := by
      have h1 : x * ((q : ℝ) / (pN : ℝ)) < 2 * x ^ 2 := by nlinarith
      exact (mul_lt_mul_of_pos_left hlt (by positivity)).trans_le (mul_le_mul_of_nonneg_right h1.le (rpow_pos_of_pos hq_pos _).le)
    have hq_rpow_le : (q : ℝ) ^ (-q_mid) ≤ ((2 / 3 : ℝ) * x * (pN : ℝ)) ^ (-q_mid) := rpow_le_rpow_of_nonpos (by positivity) hq_ge_p (by linarith)
    have hmul2 : 2 * x ^ 2 * (q : ℝ) ^ (-q_mid) ≤ C_inv * (pN : ℝ) ^ (-q_mid) :=
      calc 2 * x ^ 2 * (q : ℝ) ^ (-q_mid) ≤ 2 * x ^ 2 * (((2 / 3 : ℝ) * x) * (pN : ℝ)) ^ (-q_mid) := by gcongr
        _ = C_inv * (pN : ℝ) ^ (-q_mid) := by rw [mul_rpow (by positivity) (by positivity)]; dsimp [C_inv]; ring
    rw [hdiff_x]; exact hmul1.trans_le hmul2
  have hlow_x := hbd (q : ℤ) pN hpN1; rw [Int.cast_natCast] at hlow_x
  have hp_big : C_inv * c⁻¹ < (pN : ℝ) ^ ε := hq_big.trans (rpow_lt_rpow (by positivity) (hpN_cast ▸ hp_gt) hε)
  have hC_lt : C_inv * (pN : ℝ) ^ (-q_mid) < c / (pN : ℝ) ^ ((2 : ℝ) + ε) := rpow_lower_contradict hc_pos hpN_pos hp_big; linarith

private lemma rat_eq_pos_or_neg_div {r : ℚ} (hr : r ≠ 0) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ ((r : ℝ) = (a : ℝ) / (b : ℝ) ∨ (r : ℝ) = -((a : ℝ) / (b : ℝ))) := by
  by_cases hr_pos : 0 < r
  · refine ⟨r.num.toNat, r.den, by have := Rat.num_pos.mpr hr_pos; omega, r.pos, Or.inl ?_⟩
    rw [Rat.cast_def, show (r.num : ℝ) = (r.num.toNat : ℝ) from by exact_mod_cast (Int.toNat_of_nonneg (Rat.num_pos.mpr hr_pos).le).symm]
  · have hr_neg : r < 0 := lt_of_le_of_ne (not_lt.mp hr_pos) hr
    refine ⟨(-r.num).toNat, r.den, by have := Rat.num_neg.mpr hr_neg; omega, r.pos, Or.inr ?_⟩
    rw [Rat.cast_def, show (r.num : ℝ) = -((-r.num).toNat : ℝ) from by have := Rat.num_neg.mpr hr_neg; exact_mod_cast (by omega : r.num = -((-r.num).toNat : ℤ)), neg_div]

/-- Upper bound on the irrationality exponent of `Real.exp (r : ℝ)` for every nonzero rational `r`. -/
theorem not_liouvilleWith_exp_rat_of_two_lt (r : ℚ) (hr : r ≠ 0) {μ : ℝ} (hμ : 2 < μ) :
    ¬ LiouvilleWith μ (Real.exp (r : ℝ)) := by
  obtain ⟨a, b, ha, hb, hcast | hcast⟩ := rat_eq_pos_or_neg_div hr <;> rw [hcast]
  · exact not_liouvilleWith_pos_exp_rat ha hb hμ
  · exact not_liouvilleWith_inv_of_exp_pos ha hb hμ

/-- Generic Dirichlet lower bound: every irrational real number satisfies `LiouvilleWith 2 x`. -/
theorem liouvilleWith_two_of_irrational {x : ℝ} (hx : Irrational x) : LiouvilleWith 2 x := by
  refine ⟨1, Filter.frequently_atTop.mpr fun N => ?_⟩
  let S : Set ℚ := {q : ℚ | |x - (q : ℝ)| < 1 / (q.den : ℝ) ^ 2}
  let M : ℤ := ⌈(|x| + 1) * (N : ℝ)⌉ + 1
  let T : Finset ℚ := ((Finset.Icc (-M) M) ×ˢ (Finset.range N)).image (fun p => (p.1 : ℚ) / (p.2 : ℚ))
  obtain ⟨q, hqS, hqT⟩ := ((Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hx).sdiff T.finite_toSet).nonempty
  have hq_den : N ≤ q.den := by
    by_contra hlt; have hq_den_lt : q.den < N := Nat.lt_of_not_ge hlt
    have hq_den_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
    have hq_den1 : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast Nat.succ_le_of_lt q.pos
    have hsq1 : (1 : ℝ) ≤ (q.den : ℝ) ^ 2 := one_le_pow₀ hq_den1
    have hdiff_lt1 : |x - (q : ℝ)| < 1 := lt_of_lt_of_le hqS (div_le_one_of_le₀ hsq1 (sq_nonneg (q.den : ℝ)))
    have hq_abs : |(q : ℝ)| < |x| + 1 := by have hsub := abs_sub_abs_le_abs_sub (q : ℝ) x; rw [abs_sub_comm] at hsub; linarith
    have hnum_abs : |(q.num : ℝ)| < (|x| + 1) * (N : ℝ) := by
      have hq_eq : |(q : ℝ)| = |(q.num : ℝ)| / (q.den : ℝ) := by rw [Rat.cast_def, abs_div, abs_of_pos hq_den_pos]
      have h1 : |(q.num : ℝ)| < (|x| + 1) * (q.den : ℝ) := by rwa [hq_eq, div_lt_iff₀ hq_den_pos] at hq_abs
      exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left (by exact_mod_cast hq_den_lt.le) (by positivity))
    have hM_ge : (|x| + 1) * (N : ℝ) ≤ (M : ℝ) := by dsimp [M]; push_cast; linarith [Int.le_ceil ((|x| + 1) * (N : ℝ))]
    have hR := abs_le.mp (le_trans hnum_abs.le hM_ge)
    exact hqT (Finset.mem_image.mpr ⟨(q.num, q.den), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast hR.1, by exact_mod_cast hR.2⟩, Finset.mem_range.mpr hq_den_lt⟩, Rat.num_div_den q⟩)
  refine ⟨q.den, hq_den, q.num, by simpa [Rat.cast_def] using hx.ne_rat q, ?_⟩
  have hlt : |x - (q : ℝ)| < 1 / (q.den : ℝ) ^ 2 := hqS
  simpa [Rat.cast_def, Real.rpow_two] using hlt

private lemma irrational_exp_pos_rat {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Irrational (Real.exp ((a : ℝ) / (b : ℝ))) := by
  intro ⟨q, hq⟩
  obtain ⟨c, hc_pos, hbd⟩ := exp_pos_rat_approx_eps ha hb (by norm_num : (0 : ℝ) < 1)
  have hlow := hbd q.num q.den q.pos
  rw [show (q.num : ℝ) / (q.den : ℝ) = Real.exp ((a : ℝ) / (b : ℝ)) from by rw [← Rat.cast_def, hq], sub_self, abs_zero] at hlow
  have hden : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
  linarith [show 0 < c / (q.den : ℝ) ^ ((2 : ℝ) + 1) by positivity]

/-- Irrationality of `Real.exp (r : ℝ)` for every nonzero rational `r : ℚ`. -/
theorem irrational_exp_rat (r : ℚ) (hr : r ≠ 0) : Irrational (Real.exp (r : ℝ)) := by
  obtain ⟨a, b, ha, hb, hcast | hcast⟩ := rat_eq_pos_or_neg_div hr <;> rw [hcast]
  · exact irrational_exp_pos_rat ha hb
  · rw [Real.exp_neg]; intro ⟨q, hq⟩
    have hq_ne : q ≠ 0 := fun h0 => (inv_pos.mpr (Real.exp_pos ((a : ℝ) / (b : ℝ)))).ne (by rw [h0, Rat.cast_zero] at hq; exact hq)
    exact irrational_exp_pos_rat ha hb ⟨q⁻¹, by rw [Rat.cast_inv, hq, inv_inv]⟩

/-- Two-sided irrationality exponent `μ(exp r) = 2` for every nonzero rational `r : ℚ`. -/
theorem exp_rat_irrationality_exponent_two (r : ℚ) (hr : r ≠ 0) :
    LiouvilleWith 2 (Real.exp (r : ℝ)) ∧ ∀ μ : ℝ, 2 < μ → ¬ LiouvilleWith μ (Real.exp (r : ℝ)) :=
  ⟨liouvilleWith_two_of_irrational (irrational_exp_rat r hr), fun _ hμ => not_liouvilleWith_exp_rat_of_two_lt r hr hμ⟩

end GeneralRationalMuTwo

/-! ## Section 4: O3 Controls -/

section O3Controls

theorem o3_exp_zero_is_rational :
    Real.exp ((0 : ℚ) : ℝ) = ((1 : ℚ) : ℝ) ∧ ¬ Irrational (Real.exp ((0 : ℚ) : ℝ)) := by
  refine ⟨by simp, ?_⟩; simp only [Rat.cast_zero, Real.exp_zero]; exact Rat.not_irrational 1

theorem o3_bound_fails_for_rational :
    ¬ (∃ c : ℝ, 0 < c ∧
      ∀ (p : ℤ) (q : ℕ), 2 ≤ q →
        c / ((q : ℝ) ^ 2 * Real.log ((q : ℝ) + 2)) ≤ |(3 / 2 : ℝ) - (p : ℝ) / (q : ℝ)|) := by
  rintro ⟨c, hc, hbound⟩
  have h2 := hbound 3 2 (by decide)
  rw [show |(3 / 2 : ℝ) - ((3 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)| = 0 by norm_num] at h2
  have hlog : (0 : ℝ) < Real.log (((2 : ℕ) : ℝ) + 2) := Real.log_pos (by norm_num)
  linarith [show 0 < c / (((2 : ℕ) : ℝ) ^ 2 * Real.log (((2 : ℕ) : ℝ) + 2)) by positivity]

end O3Controls

end

end PiTower.Staging.W14B2aExpRatIrrationalityExponent
