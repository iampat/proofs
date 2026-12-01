import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import PiTower.Verified.Round8ExpRatIrrationalityExponent

/-
# Irrationality Exponent Two for Bessel Ratio J_1(r) / J_0(r) at Nonzero Rationals
(`PiTower.Staging.W15A3BesselRatioIrrationalityExponent`)

Formalizes the nonvanishing of `Complex.besselJ 0 r` and `Complex.besselJ 1 r` and the
two-sided irrationality exponent `2` for `(Complex.besselJ 1 r / Complex.besselJ 0 r).re`
at every nonzero rational `r`, via the Lommel recurrence on the scaled Bessel series `u k x`.
-/

namespace PiTower.Staging.W15A3BesselRatioIrrationalityExponent

noncomputable section

open Real
open Nat (factorial factorial_one factorial_succ factorial_pos factorial_ne_zero factorial_le)

/- ## Section 1: Scaled Bessel Series, Bessel Identity, Lommel Recurrence, and Tail Bounds -/

section ScaledBesselSeries

def u (k : ℕ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, (-x) ^ j / ((factorial j : ℝ) * (factorial (k + j) : ℝ))

private lemma summable_u_term (k : ℕ) (x : ℝ) :
    Summable (fun j : ℕ => (-x) ^ j / ((factorial j : ℝ) * (factorial (k + j) : ℝ))) := by
  refine (Real.summable_pow_div_factorial |x|).of_norm_bounded fun j => ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg]
  have h1 : (1 : ℝ) ≤ (factorial (k + j) : ℝ) := by exact_mod_cast factorial_pos (k + j)
  have h2 : 0 < (factorial j : ℝ) := by exact_mod_cast factorial_pos j
  rw [abs_of_pos (mul_pos h2 (by positivity))]
  exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg x) j) h2
    (le_mul_of_one_le_right h2.le h1)

private lemma regularizedHGFun_zero_singleton_nat_eq_ofReal_u (k : ℕ) (x : ℝ) :
    Complex.regularizedHGFun 0 {((k : ℂ) + 1)} (-(x : ℂ)) = ((u k x : ℝ) : ℂ) := by
  have hsumm : Summable (fun j : ℕ => (-x) ^ j / ((factorial j : ℝ) * (factorial (k + j) : ℝ))) :=
    summable_u_term k x
  have hterm : ∀ j : ℕ,
      Complex.regularizedHGFunCoeff 0 {((k : ℂ) + 1)} j * (-(x : ℂ)) ^ j =
        ((((-x) ^ j / ((factorial j : ℝ) * (factorial (k + j) : ℝ)) : ℝ) : ℂ)) := by
    intro j
    have hgamma : Complex.Gamma (((k : ℂ) + 1) + (j : ℂ)) = ((factorial (k + j) : ℝ) : ℂ) := by
      have harg : ((k : ℂ) + 1) + (j : ℂ) = (((k + j : ℕ) : ℂ) + 1) := by push_cast; ring
      rw [harg, Complex.Gamma_nat_eq_factorial]
      push_cast; ring
    simp only [Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
      Multiset.map_singleton, Multiset.prod_singleton, hgamma]
    push_cast; ring
  have hsum_eq : Complex.regularizedHGFun 0 {((k : ℂ) + 1)} (-(x : ℂ)) =
      ∑' j : ℕ, ((((-x) ^ j / ((factorial j : ℝ) * (factorial (k + j) : ℝ)) : ℝ) : ℂ)) := by
    simp only [Complex.regularizedHGFun, Complex.regularizedHGFunSeries,
      FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    exact tsum_congr hterm
  rw [hsum_eq]
  exact (Complex.ofRealCLM.map_tsum hsumm).symm

theorem besselJ_nat_real_eq (k : ℕ) (r : ℝ) :
    Complex.besselJ (k : ℂ) (r : ℂ) = (((r / 2) ^ k * u k ((r / 2) ^ 2) : ℝ) : ℂ) := by
  unfold Complex.besselJ
  rw [show (r : ℂ) / 2 = (((r / 2 : ℝ) : ℂ)) by push_cast; ring, Complex.cpow_natCast,
    show -((((r / 2 : ℝ) : ℂ)) ^ 2) = -(((r / 2) ^ 2 : ℝ) : ℂ) by push_cast; ring,
    regularizedHGFun_zero_singleton_nat_eq_ofReal_u]
  push_cast; ring

theorem u_lommel_real (k : ℕ) (x : ℝ) :
    u k x = ((k : ℝ) + 1) * u (k + 1) x - x * u (k + 2) x := by
  have hC := Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul ((k : ℂ) + 1) (-(x : ℂ))
  have hk2 : ((k : ℂ) + 1) + 1 = (((k + 1 : ℕ) : ℂ) + 1) := by push_cast; ring
  have hk3 : ((k : ℂ) + 1) + 2 = (((k + 2 : ℕ) : ℂ) + 1) := by push_cast; ring
  rw [hk2, hk3, regularizedHGFun_zero_singleton_nat_eq_ofReal_u k x,
    regularizedHGFun_zero_singleton_nat_eq_ofReal_u (k + 1) x,
    regularizedHGFun_zero_singleton_nat_eq_ofReal_u (k + 2) x] at hC
  have hC' : ((u k x : ℝ) : ℂ) =
      ((((k : ℝ) + 1) * u (k + 1) x - x * u (k + 2) x : ℝ) : ℂ) := by
    convert hC using 1
    push_cast; ring
  exact Complex.ofReal_inj.mp hC'

theorem u_lommel_rat (a b : ℕ) (hb : b ≠ 0) (k : ℕ) :
    (b : ℝ) * u k ((a : ℝ) / (b : ℝ)) =
      (b : ℝ) * ((k : ℝ) + 1) * u (k + 1) ((a : ℝ) / (b : ℝ)) -
        (a : ℝ) * u (k + 2) ((a : ℝ) / (b : ℝ)) := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have h := congrArg (fun t : ℝ => (b : ℝ) * t) (u_lommel_real k ((a : ℝ) / (b : ℝ)))
  rw [h]
  field_simp [hb0]

private lemma tsum_pow_div_factorial_eq_exp (x : ℝ) :
    ∑' j : ℕ, x ^ j / (factorial j : ℝ) = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)]

lemma u_abs_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |u k x| ≤ Real.exp x / (factorial k : ℝ) := by
  have hsumm := summable_u_term k x
  have hk_pos : (0 : ℝ) < (factorial k : ℝ) := by exact_mod_cast factorial_pos k
  have hsumm_rhs : Summable (fun j : ℕ => x ^ j / (factorial j : ℝ) / (factorial k : ℝ)) :=
    (Real.summable_pow_div_factorial x).div_const _
  calc |u k x|
      ≤ ∑' j : ℕ, |(-x) ^ j / ((factorial j : ℝ) * (factorial (k + j) : ℝ))| := by
        unfold u
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsumm.norm
    _ ≤ ∑' j : ℕ, x ^ j / (factorial j : ℝ) / (factorial k : ℝ) := by
        refine Summable.tsum_le_tsum (fun j => ?_) hsumm.abs hsumm_rhs
        rw [abs_div, abs_pow, abs_neg, abs_of_nonneg hx,
          abs_of_pos (mul_pos (by exact_mod_cast factorial_pos j)
            (by exact_mod_cast factorial_pos (k + j)))]
        have hfac : (factorial k : ℝ) ≤ (factorial (k + j) : ℝ) := by
          exact_mod_cast factorial_le (Nat.le_add_right k j)
        rw [div_div]
        exact div_le_div_of_nonneg_left (pow_nonneg hx j) (by positivity)
          (mul_le_mul_of_nonneg_left hfac (by positivity))
    _ = Real.exp x / (factorial k : ℝ) := by
        rw [tsum_div_const, tsum_pow_div_factorial_eq_exp]

lemma u_sub_inv_factorial_abs_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |u k x - 1 / (factorial k : ℝ)| ≤ Real.exp x / (((k : ℝ) + 1) * (factorial k : ℝ)) := by
  have hsumm := summable_u_term k x
  have hsplit : u k x = 1 / (factorial k : ℝ) +
      ∑' j : ℕ, (-x) ^ (j + 1) / ((factorial (j + 1) : ℝ) * (factorial (k + (j + 1)) : ℝ)) := by
    simpa [u, Nat.add_zero, Nat.factorial_zero] using hsumm.tsum_eq_zero_add
  have htail_summ : Summable (fun j : ℕ =>
      (-x) ^ (j + 1) / ((factorial (j + 1) : ℝ) * (factorial (k + (j + 1)) : ℝ))) :=
    hsumm.comp_injective (fun _ _ h => Nat.succ.inj h)
  have hden_pos : 0 < ((k : ℝ) + 1) * (factorial k : ℝ) := by
    have : (0 : ℝ) < (factorial k : ℝ) := by exact_mod_cast factorial_pos k
    positivity
  have hrhs_summ : Summable (fun j : ℕ =>
      x ^ (j + 1) / (factorial (j + 1) : ℝ) / (((k : ℝ) + 1) * (factorial k : ℝ))) :=
    ((Real.summable_pow_div_factorial x).comp_injective (fun _ _ h => Nat.succ.inj h)).div_const _
  have htail_exp : ∑' j : ℕ, x ^ (j + 1) / (factorial (j + 1) : ℝ) ≤ Real.exp x := by
    have hs := (Real.summable_pow_div_factorial x).tsum_eq_zero_add
    rw [tsum_pow_div_factorial_eq_exp, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hs
    linarith
  calc |u k x - 1 / (factorial k : ℝ)|
      = |∑' j : ℕ, (-x) ^ (j + 1) / ((factorial (j + 1) : ℝ) * (factorial (k + (j + 1)) : ℝ))| := by
        rw [hsplit, add_sub_cancel_left]
    _ ≤ ∑' j : ℕ, |(-x) ^ (j + 1) / ((factorial (j + 1) : ℝ) * (factorial (k + (j + 1)) : ℝ))| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm htail_summ.norm
    _ ≤ ∑' j : ℕ, x ^ (j + 1) / (factorial (j + 1) : ℝ) / (((k : ℝ) + 1) * (factorial k : ℝ)) := by
        refine Summable.tsum_le_tsum (fun j => ?_) htail_summ.abs hrhs_summ
        rw [abs_div, abs_pow, abs_neg, abs_of_nonneg hx,
          abs_of_pos (mul_pos (by exact_mod_cast factorial_pos (j + 1))
            (by exact_mod_cast factorial_pos (k + (j + 1))))]
        have hfac : ((k : ℝ) + 1) * (factorial k : ℝ) ≤ (factorial (k + (j + 1)) : ℝ) := by
          have h1 : factorial (k + 1) ≤ factorial (k + (j + 1)) := factorial_le (by omega)
          have h2 : ((factorial (k + 1) : ℕ) : ℝ) = ((k : ℝ) + 1) * (factorial k : ℝ) := by
            rw [factorial_succ]; push_cast; ring
          exact h2 ▸ (by exact_mod_cast h1)
        rw [div_div]
        exact div_le_div_of_nonneg_left (pow_nonneg hx (j + 1)) (by positivity)
          (mul_le_mul_of_nonneg_left hfac (by positivity))
    _ = (∑' j : ℕ, x ^ (j + 1) / (factorial (j + 1) : ℝ)) / (((k : ℝ) + 1) * (factorial k : ℝ)) := by
        rw [tsum_div_const]
    _ ≤ Real.exp x / (((k : ℝ) + 1) * (factorial k : ℝ)) := by
        exact div_le_div_of_nonneg_right htail_exp hden_pos.le

lemma u_pos_of_large (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (hk : 2 * Real.exp x ≤ (k : ℝ) + 1) :
    0 < u k x ∧ u k x ≤ 2 / (factorial k : ℝ) := by
  have hk_fac : (0 : ℝ) < (factorial k : ℝ) := by exact_mod_cast factorial_pos k
  have h1 : Real.exp x / (((k : ℝ) + 1) * (factorial k : ℝ)) ≤ 1 / (2 * (factorial k : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : 2 * Real.exp x * (factorial k : ℝ) ≤ ((k : ℝ) + 1) * (factorial k : ℝ) :=
      mul_le_mul_of_nonneg_right hk hk_fac.le
    linarith
  have habs : |u k x - 1 / (factorial k : ℝ)| ≤ 1 / (2 * (factorial k : ℝ)) :=
    (u_sub_inv_factorial_abs_le k hx).trans h1
  have hbounds := abs_le.mp habs
  have hlow : 1 / (2 * (factorial k : ℝ)) ≤ u k x := by
    have hinv : 1 / (factorial k : ℝ) - 1 / (2 * (factorial k : ℝ)) = 1 / (2 * (factorial k : ℝ)) := by
      field_simp [hk_fac.ne']; ring
    linarith [hbounds.1]
  have hhigh : u k x ≤ 2 / (factorial k : ℝ) := by
    have : 1 / (factorial k : ℝ) + 1 / (2 * (factorial k : ℝ)) ≤ 2 / (factorial k : ℝ) := by
      field_simp [hk_fac.ne']; norm_num
    linarith [hbounds.2]
  exact ⟨lt_of_lt_of_le (by positivity) hlow, hhigh⟩

end ScaledBesselSeries

/- ## Section 2: Integer Linear Forms, Determinant, and Nonvanishing -/

section IntegerRecurrence

def besselP (a b : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | 2 => -b
  | k + 3 => b * ((k : ℤ) + 2) * besselP a b (k + 2) - a * b * besselP a b (k + 1)

def besselQ (a b : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => b
  | k + 3 => b * ((k : ℤ) + 2) * besselQ a b (k + 2) - a * b * besselQ a b (k + 1)

theorem bessel_det (a b : ℤ) :
    ∀ n : ℕ, 1 ≤ n →
      besselP a b n * besselQ a b (n + 1) - besselP a b (n + 1) * besselQ a b n =
        a ^ (n - 1) * b ^ n := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero => simp [besselP, besselQ]
  | succ m ih =>
    have ih' := ih (by omega)
    have hstep :
        besselP a b (m + 2) * besselQ a b (m + 3) -
          besselP a b (m + 3) * besselQ a b (m + 2) =
          a * b * (besselP a b (m + 1) * besselQ a b (m + 2) -
            besselP a b (m + 2) * besselQ a b (m + 1)) := by
      simp only [besselP, besselQ]; ring
    rw [hstep, ih']
    simp only [Nat.add_sub_cancel]
    rw [pow_succ a m, pow_succ b (m + 1)]
    ring

theorem bessel_linear_form {a b : ℕ} (_ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∀ n : ℕ, 1 ≤ n →
      (besselP a b n : ℝ) * u 0 ((a : ℝ) / (b : ℝ)) +
        (besselQ a b n : ℝ) * u 1 ((a : ℝ) / (b : ℝ)) =
          (a : ℝ) ^ (n - 1) * u n ((a : ℝ) / (b : ℝ)) := by
  have hb_ne : b ≠ 0 := by omega
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => simp [besselP, besselQ]
    | 2 =>
      simp only [besselP, besselQ, Int.cast_neg, Int.cast_natCast, Nat.reduceSub, pow_one]
      have hlom := u_lommel_rat a b hb_ne 0
      simp only [Nat.cast_zero, zero_add, mul_one] at hlom
      linarith
    | k + 3 =>
      have hk1 := ih (k + 1) (by omega) (by omega)
      have hk2 := ih (k + 2) (by omega) (by omega)
      have hlom := u_lommel_rat a b hb_ne (k + 1)
      rw [show k + 1 + 1 = k + 2 by omega, show k + 1 + 2 = k + 3 by omega] at hlom
      simp only [besselP, besselQ]
      push_cast
      have hlin : ((b : ℝ) * ((k : ℝ) + 2) * (besselP a b (k + 2) : ℝ) -
            (a : ℝ) * (b : ℝ) * (besselP a b (k + 1) : ℝ)) * u 0 ((a : ℝ) / (b : ℝ)) +
          ((b : ℝ) * ((k : ℝ) + 2) * (besselQ a b (k + 2) : ℝ) -
            (a : ℝ) * (b : ℝ) * (besselQ a b (k + 1) : ℝ)) * u 1 ((a : ℝ) / (b : ℝ)) =
          (b : ℝ) * ((k : ℝ) + 2) * ((besselP a b (k + 2) : ℝ) * u 0 ((a : ℝ) / (b : ℝ)) +
            (besselQ a b (k + 2) : ℝ) * u 1 ((a : ℝ) / (b : ℝ))) -
          (a : ℝ) * (b : ℝ) * ((besselP a b (k + 1) : ℝ) * u 0 ((a : ℝ) / (b : ℝ)) +
            (besselQ a b (k + 1) : ℝ) * u 1 ((a : ℝ) / (b : ℝ))) := by ring
      rw [hlin, hk1, hk2]
      have hlom' : (a : ℝ) * u (k + 3) ((a : ℝ) / (b : ℝ)) =
          (b : ℝ) * ((k : ℝ) + 2) * u (k + 2) ((a : ℝ) / (b : ℝ)) -
            (b : ℝ) * u (k + 1) ((a : ℝ) / (b : ℝ)) := by
        rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring] at hlom
        linarith
      calc (b : ℝ) * ((k : ℝ) + 2) * ((a : ℝ) ^ (k + 2 - 1) * u (k + 2) ((a : ℝ) / (b : ℝ))) -
            (a : ℝ) * (b : ℝ) * ((a : ℝ) ^ (k + 1 - 1) * u (k + 1) ((a : ℝ) / (b : ℝ)))
          = (a : ℝ) ^ (k + 1) * ((b : ℝ) * ((k : ℝ) + 2) * u (k + 2) ((a : ℝ) / (b : ℝ)) -
              (b : ℝ) * u (k + 1) ((a : ℝ) / (b : ℝ))) := by
            rw [show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega, pow_succ (a : ℝ) k]
            ring
        _ = (a : ℝ) ^ (k + 1) * ((a : ℝ) * u (k + 3) ((a : ℝ) / (b : ℝ))) := by rw [hlom']
        _ = (a : ℝ) ^ (k + 3 - 1) * u (k + 3) ((a : ℝ) / (b : ℝ)) := by
            rw [show k + 3 - 1 = k + 2 by omega, pow_succ (a : ℝ) (k + 1)]; ring

lemma besselQ_natAbs_le (a b : ℕ) (_ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    (besselQ a b n).natAbs ≤ (b + a * b) ^ n * factorial n := by
  let M : ℕ := b + a * b
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [besselQ]
    | 1 => rw [pow_one, factorial_one, mul_one]; simp only [besselQ, Int.natAbs_one]; exact hM1
    | 2 =>
      simp only [besselQ, Int.natAbs_natCast, factorial_succ]
      have hbM : b ≤ M := by dsimp [M]; omega
      calc b ≤ M := hbM
        _ ≤ M ^ 2 * 2 := by nlinarith
        _ = M ^ 2 * (2 * factorial 1) := by rw [factorial_one, mul_one]
    | k + 3 =>
      have hrec : besselQ (a : ℤ) (b : ℤ) (k + 3) =
          (b : ℤ) * ((k : ℤ) + 2) * besselQ a b (k + 2) -
            (a : ℤ) * (b : ℤ) * besselQ a b (k + 1) := by simp [besselQ]
      have htri : (besselQ (a : ℤ) (b : ℤ) (k + 3)).natAbs ≤
          b * (k + 2) * (besselQ a b (k + 2)).natAbs +
            a * b * (besselQ a b (k + 1)).natAbs := by
        rw [hrec, sub_eq_add_neg]
        refine (Int.natAbs_add_le _ _).trans ?_
        rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul,
          Int.natAbs_natCast, Int.natAbs_natCast]
        have hk2 : ((k : ℤ) + 2).natAbs = k + 2 := by exact_mod_cast Int.natAbs_natCast (k + 2)
        rw [hk2]
      have hpoly : b * (k + 2) * M * (k + 2) + a * b ≤ M ^ 2 * (k + 3) * (k + 2) := by
        have h1 : b * (k + 2) * M * (k + 2) ≤ b * M * (k + 3) * (k + 2) := by
          have hk23 : k + 2 ≤ k + 3 := by omega
          calc b * (k + 2) * M * (k + 2) = b * M * (k + 2) * (k + 2) := by ring
            _ ≤ b * M * (k + 3) * (k + 2) := by gcongr
        have h2 : a * b ≤ a * b * M * (k + 3) * (k + 2) := by
          calc a * b = a * b * 1 * 1 * 1 := by ring
            _ ≤ a * b * M * (k + 3) * (k + 2) := by gcongr <;> omega
        exact (Nat.add_le_add h1 h2).trans_eq (by dsimp [M]; ring)
      calc (besselQ (a : ℤ) (b : ℤ) (k + 3)).natAbs
          ≤ b * (k + 2) * (besselQ a b (k + 2)).natAbs +
              a * b * (besselQ a b (k + 1)).natAbs := htri
        _ ≤ b * (k + 2) * (M ^ (k + 2) * factorial (k + 2)) +
              a * b * (M ^ (k + 1) * factorial (k + 1)) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (ih (k + 2) (by omega)))
              (Nat.mul_le_mul_left _ (ih (k + 1) (by omega)))
        _ = (b * (k + 2) * M * (k + 2) + a * b) * (M ^ (k + 1) * factorial (k + 1)) := by
            rw [factorial_succ (k + 1), pow_succ' M (k + 1)]; ring
        _ ≤ (M ^ 2 * (k + 3) * (k + 2)) * (M ^ (k + 1) * factorial (k + 1)) :=
            Nat.mul_le_mul_right _ hpoly
        _ = M ^ (k + 3) * factorial (k + 3) := by
            rw [factorial_succ (k + 2), factorial_succ (k + 1),
              show M ^ (k + 3) = M ^ 2 * M ^ (k + 1) by rw [← pow_add]; ring_nf]; ring

private lemma pow_le_pow_mul_factorial {T : ℝ} (hT : 1 ≤ T) (n : ℕ) :
    T ^ n ≤ T ^ ⌈T⌉₊ * (factorial n : ℝ) := by
  induction n with
  | zero => simp [one_le_pow₀ hT]
  | succ m ih =>
    by_cases hm : m < ⌈T⌉₊
    · exact (pow_le_pow_right₀ hT hm).trans
        (le_mul_of_one_le_right (by positivity) (by exact_mod_cast factorial_pos (m + 1)))
    · have hm_ge : (⌈T⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast not_lt.mp hm
      have hT_le : T ≤ (m + 1 : ℝ) := (Nat.le_ceil T).trans (by linarith)
      rw [pow_succ', factorial_succ]; push_cast
      calc T * T ^ m ≤ (m + 1 : ℝ) * (T ^ ⌈T⌉₊ * (factorial m : ℝ)) :=
            mul_le_mul hT_le ih (by positivity) (by positivity)
        _ = T ^ ⌈T⌉₊ * ((m + 1 : ℝ) * (factorial m : ℝ)) := by ring

lemma u_no_int_relation {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (α β : ℤ) (hαβ : α ≠ 0 ∨ β ≠ 0) :
    (α : ℝ) * u 0 ((a : ℝ) / (b : ℝ)) + (β : ℝ) * u 1 ((a : ℝ) / (b : ℝ)) ≠ 0 := by
  intro hrel
  let x : ℝ := (a : ℝ) / (b : ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hu_nz : 0 < |u 0 x| + |u 1 x| := by
    let N1 : ℕ := ⌈2 * Real.exp x⌉₊ + 1
    have hN1_pos : 0 < u N1 x :=
      (u_pos_of_large N1 hx (by have := Nat.le_ceil (2 * Real.exp x); push_cast [N1]; linarith)).1
    by_contra hle; push Not at hle
    have hz0 : u 0 x = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (u 0 x), abs_nonneg (u 1 x)])
    have hz1 : u 1 x = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (u 0 x), abs_nonneg (u 1 x)])
    have hlin := bessel_linear_form ha hb N1 (by dsimp [N1]; omega)
    rw [show (a : ℝ) / (b : ℝ) = x from rfl, hz0, hz1, mul_zero, mul_zero, add_zero] at hlin
    have hpos : 0 < (a : ℝ) ^ (N1 - 1) * u N1 x := mul_pos (pow_pos ha0 _) hN1_pos
    linarith
  let C0 : ℝ := ((α.natAbs + β.natAbs : ℕ) : ℝ) * Real.exp x * (a : ℝ) ^ ⌈(a : ℝ)⌉₊
  have hC0_nonneg : 0 ≤ C0 := by dsimp [C0]; positivity
  let k : ℕ := max 1 (⌈C0 / (|u 0 x| + |u 1 x|)⌉₊ + 1)
  have hk1 : 1 ≤ k := le_max_left _ _
  let M_fn : ℕ → ℤ := fun m => α * besselQ a b m - β * besselP a b m
  have hdet_ne : M_fn k ≠ 0 ∨ M_fn (k + 1) ≠ 0 := by
    by_contra hboth; push Not at hboth
    have hP_det : α * (besselP a b k * besselQ a b (k + 1) - besselP a b (k + 1) * besselQ a b k) =
        besselP a b k * M_fn (k + 1) - besselP a b (k + 1) * M_fn k := by dsimp [M_fn]; ring
    have hQ_det : β * (besselP a b k * besselQ a b (k + 1) - besselP a b (k + 1) * besselQ a b k) =
        besselQ a b k * M_fn (k + 1) - besselQ a b (k + 1) * M_fn k := by dsimp [M_fn]; ring
    rw [hboth.1, hboth.2, mul_zero, mul_zero, sub_self, bessel_det _ _ k hk1] at hP_det hQ_det
    have hpow_ne : (a : ℤ) ^ (k - 1) * (b : ℤ) ^ k ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (by omega : a ≠ 0)))
        (pow_ne_zero _ (by exact_mod_cast (by omega : b ≠ 0)))
    rcases hαβ with hα | hβ
    · exact mul_ne_zero hα hpow_ne hP_det
    · exact mul_ne_zero hβ hpow_ne hQ_det
  obtain ⟨m, hm_ge, hm_ne⟩ : ∃ m : ℕ, k ≤ m ∧ M_fn m ≠ 0 := by
    rcases hdet_ne with hk_ne | hk1_ne
    · exact ⟨k, le_rfl, hk_ne⟩
    · exact ⟨k + 1, Nat.le_succ k, hk1_ne⟩
  have hm1 : 1 ≤ m := hk1.trans hm_ge
  have hMm_ge1 : (1 : ℝ) ≤ |(M_fn m : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast (by omega : 1 ≤ (M_fn m).natAbs)
  have hMm_u0 : (M_fn m : ℝ) * u 0 x =
      -(β : ℝ) * ((besselP a b m : ℝ) * u 0 x + (besselQ a b m : ℝ) * u 1 x) := by
    dsimp [M_fn]; push_cast; linear_combination (besselQ a b m : ℝ) * hrel
  have hMm_u1 : (M_fn m : ℝ) * u 1 x =
      (α : ℝ) * ((besselP a b m : ℝ) * u 0 x + (besselQ a b m : ℝ) * u 1 x) := by
    dsimp [M_fn]; push_cast; linear_combination -(besselP a b m : ℝ) * hrel
  have hL : |(besselP a b m : ℝ) * u 0 x + (besselQ a b m : ℝ) * u 1 x| ≤
      (a : ℝ) ^ (m - 1) * (Real.exp x / (factorial m : ℝ)) := by
    rw [bessel_linear_form ha hb m hm1, abs_mul, abs_of_pos (pow_pos ha0 _)]
    exact mul_le_mul_of_nonneg_left (u_abs_le m hx) (pow_nonneg ha0.le _)
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hpow_fac : (a : ℝ) ^ (m - 1) / (factorial m : ℝ) ≤ (a : ℝ) ^ ⌈(a : ℝ)⌉₊ / (m : ℝ) := by
    have ha_le : (a : ℝ) ^ (m - 1) ≤ (a : ℝ) ^ ⌈(a : ℝ)⌉₊ * (factorial (m - 1) : ℝ) :=
      pow_le_pow_mul_factorial ha1 (m - 1)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hfac_eq : (factorial m : ℝ) = (m : ℝ) * (factorial (m - 1) : ℝ) := by
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel, factorial_succ]; push_cast; ring
    have hfac1_pos : (0 : ℝ) < (factorial (m - 1) : ℝ) := by exact_mod_cast factorial_pos (m - 1)
    rw [hfac_eq, div_le_div_iff₀ (by positivity) hm_pos]
    calc (a : ℝ) ^ (m - 1) * (m : ℝ)
        ≤ ((a : ℝ) ^ ⌈(a : ℝ)⌉₊ * (factorial (m - 1) : ℝ)) * (m : ℝ) := mul_le_mul_of_nonneg_right ha_le hm_pos.le
      _ = (a : ℝ) ^ ⌈(a : ℝ)⌉₊ * ((m : ℝ) * (factorial (m - 1) : ℝ)) := by ring
  have hsum_abs : |u 0 x| + |u 1 x| ≤ C0 / (m : ℝ) := by
    have h1 : |(M_fn m : ℝ)| * |u 0 x| = |(β : ℝ)| * |(besselP a b m : ℝ) * u 0 x + (besselQ a b m : ℝ) * u 1 x| := by
      rw [← abs_mul, hMm_u0, abs_mul, abs_neg]
    have h2 : |(M_fn m : ℝ)| * |u 1 x| = |(α : ℝ)| * |(besselP a b m : ℝ) * u 0 x + (besselQ a b m : ℝ) * u 1 x| := by
      rw [← abs_mul, hMm_u1, abs_mul]
    have hα_abs : |(α : ℝ)| = (α.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hβ_abs : |(β : ℝ)| = (β.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    calc |u 0 x| + |u 1 x|
        ≤ |(M_fn m : ℝ)| * |u 0 x| + |(M_fn m : ℝ)| * |u 1 x| :=
          add_le_add (le_mul_of_one_le_left (abs_nonneg _) hMm_ge1) (le_mul_of_one_le_left (abs_nonneg _) hMm_ge1)
      _ = (|(α : ℝ)| + |(β : ℝ)|) * |(besselP a b m : ℝ) * u 0 x + (besselQ a b m : ℝ) * u 1 x| := by rw [h1, h2]; ring
      _ ≤ ((α.natAbs + β.natAbs : ℕ) : ℝ) * ((a : ℝ) ^ (m - 1) * (Real.exp x / (factorial m : ℝ))) := by
          rw [hα_abs, hβ_abs]; push_cast; exact mul_le_mul_of_nonneg_left hL (by positivity)
      _ = ((α.natAbs + β.natAbs : ℕ) : ℝ) * Real.exp x * ((a : ℝ) ^ (m - 1) / (factorial m : ℝ)) := by ring
      _ ≤ ((α.natAbs + β.natAbs : ℕ) : ℝ) * Real.exp x * ((a : ℝ) ^ ⌈(a : ℝ)⌉₊ / (m : ℝ)) := by gcongr
      _ = C0 / (m : ℝ) := by dsimp [C0]; ring
  have hm_gt : C0 / (|u 0 x| + |u 1 x|) < (m : ℝ) := by
    have hceil : C0 / (|u 0 x| + |u 1 x|) < (⌈C0 / (|u 0 x| + |u 1 x|)⌉₊ + 1 : ℕ) := by
      have := Nat.le_ceil (C0 / (|u 0 x| + |u 1 x|)); push_cast; linarith
    exact hceil.trans_le (by exact_mod_cast (le_max_right 1 _).trans hm_ge)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hcontra : C0 / (m : ℝ) < |u 0 x| + |u 1 x| := by rw [div_lt_iff₀ hm_pos]; rw [div_lt_iff₀ hu_nz] at hm_gt; linarith
  linarith

end IntegerRecurrence

/- ## Section 3: Irrationality Exponent Two and Verbatim Headlines -/

section IrrationalityExponent

lemma u_zero_ne_zero {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    u 0 ((a : ℝ) / (b : ℝ)) ≠ 0 := by
  have h := u_no_int_relation ha hb 1 0 (Or.inl one_ne_zero)
  simpa using h

lemma u_one_ne_zero {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    u 1 ((a : ℝ) / (b : ℝ)) ≠ 0 := by
  have h := u_no_int_relation ha hb 0 1 (Or.inr one_ne_zero)
  simpa using h

lemma irrational_u_ratio {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Irrational (u 1 ((a : ℝ) / (b : ℝ)) / u 0 ((a : ℝ) / (b : ℝ))) := by
  intro ⟨q, hq⟩
  have hu0 : u 0 ((a : ℝ) / (b : ℝ)) ≠ 0 := u_zero_ne_zero ha hb
  have hrel : ((q.num : ℤ) : ℝ) * u 0 ((a : ℝ) / (b : ℝ)) +
      ((-(q.den : ℤ) : ℤ) : ℝ) * u 1 ((a : ℝ) / (b : ℝ)) = 0 := by
    have hq_real : u 1 ((a : ℝ) / (b : ℝ)) / u 0 ((a : ℝ) / (b : ℝ)) = (q.num : ℝ) / (q.den : ℝ) := by
      rw [← hq, Rat.cast_def]
    have hqden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.pos.ne'
    have hmul : (q.num : ℝ) * u 0 ((a : ℝ) / (b : ℝ)) = (q.den : ℝ) * u 1 ((a : ℝ) / (b : ℝ)) := by
      field_simp [hu0, hqden] at hq_real; linarith
    push_cast; linarith
  exact u_no_int_relation ha hb q.num (-(q.den : ℤ))
    (Or.inr (by exact_mod_cast (by have := q.pos; omega : -(q.den : ℤ) ≠ 0))) hrel

private lemma u_ratio_rat_lower_of_nz {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {p : ℤ} {q m : ℕ} (hq : 1 ≤ q) (hm1 : 1 ≤ m)
    (hqL : (q : ℝ) * ((a : ℝ) ^ (m - 1) * |u m ((a : ℝ) / (b : ℝ))| / |u 0 ((a : ℝ) / (b : ℝ))|) ≤ 1 / 2)
    (hnz : (q : ℤ) * besselP a b m + p * besselQ a b m ≠ 0) :
    0 < ((besselQ a b m).natAbs : ℝ) ∧
      1 / (2 * (q : ℝ) * ((besselQ a b m).natAbs : ℝ)) ≤
        |u 1 ((a : ℝ) / (b : ℝ)) / u 0 ((a : ℝ) / (b : ℝ)) - (p : ℝ) / (q : ℝ)| := by
  let x : ℝ := (a : ℝ) / (b : ℝ); let y : ℝ := u 1 x / u 0 x
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hu0_ne : u 0 x ≠ 0 := u_zero_ne_zero ha hb
  have hnz_real : (1 : ℝ) ≤ |(q : ℝ) * (besselP a b m : ℝ) + (p : ℝ) * (besselQ a b m : ℝ)| := by
    have hcast : (((q : ℤ) * besselP a b m + p * besselQ a b m : ℤ) : ℝ) =
        (q : ℝ) * (besselP a b m : ℝ) + (p : ℝ) * (besselQ a b m : ℝ) := by push_cast; ring
    rw [← hcast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast (by omega : 1 ≤ ((q : ℤ) * besselP a b m + p * besselQ a b m).natAbs)
  have hlin : (besselP a b m : ℝ) + (besselQ a b m : ℝ) * y = (a : ℝ) ^ (m - 1) * u m x / u 0 x := by
    have h1 := bessel_linear_form ha hb m hm1; dsimp [y, x]
    rw [← h1, add_div, mul_div_cancel_right₀ _ hu0_ne, mul_div_assoc]
  have hid : (besselQ a b m : ℝ) * ((q : ℝ) * y - (p : ℝ)) =
      (q : ℝ) * ((a : ℝ) ^ (m - 1) * u m x / u 0 x) -
        ((q : ℝ) * (besselP a b m : ℝ) + (p : ℝ) * (besselQ a b m : ℝ)) := by rw [← hlin]; ring
  have hL_abs : |(q : ℝ) * ((a : ℝ) ^ (m - 1) * u m x / u 0 x)| ≤ 1 / 2 := by
    rw [abs_mul, abs_div, abs_mul, abs_of_pos hq_pos,
      abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ (a : ℝ)) (m - 1))]; exact hqL
  have htri : (1 : ℝ) / 2 ≤ ((besselQ a b m).natAbs : ℝ) * |(q : ℝ) * y - (p : ℝ)| := by
    have habs_id : ((besselQ a b m).natAbs : ℝ) * |(q : ℝ) * y - (p : ℝ)| =
        |(q : ℝ) * ((a : ℝ) ^ (m - 1) * u m x / u 0 x) -
          ((q : ℝ) * (besselP a b m : ℝ) + (p : ℝ) * (besselQ a b m : ℝ))| := by
      rw [← hid, abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs_id, abs_sub_comm]
    have h1 := abs_sub_abs_le_abs_sub ((q : ℝ) * (besselP a b m : ℝ) + (p : ℝ) * (besselQ a b m : ℝ))
      ((q : ℝ) * ((a : ℝ) ^ (m - 1) * u m x / u 0 x))
    linarith
  have hQm_pos : (0 : ℝ) < ((besselQ a b m).natAbs : ℝ) := by
    by_contra hle; push Not at hle; rw [le_antisymm hle (Nat.cast_nonneg _), zero_mul] at htri; linarith
  have hq_eq : |y - (p : ℝ) / (q : ℝ)| = |(q : ℝ) * y - (p : ℝ)| / (q : ℝ) := by
    rw [show y - (p : ℝ) / (q : ℝ) = ((q : ℝ) * y - (p : ℝ)) / (q : ℝ) by field_simp [hq_pos.ne'],
      abs_div, abs_of_pos hq_pos]
  refine ⟨hQm_pos, ?_⟩
  rw [hq_eq, div_le_div_iff₀ (by positivity) hq_pos]; rw [div_le_iff₀ (by norm_num)] at htri; nlinarith

lemma u_ratio_rat_approx_eps {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℤ) (q : ℕ), 1 ≤ q →
        c / (q : ℝ) ^ ((2 : ℝ) + ε) ≤
          |u 1 ((a : ℝ) / (b : ℝ)) / u 0 ((a : ℝ) / (b : ℝ)) - (p : ℝ) / (q : ℝ)| := by
  let x : ℝ := (a : ℝ) / (b : ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hu0_ne : u 0 x ≠ 0 := u_zero_ne_zero ha hb
  have hu0_pos : 0 < |u 0 x| := abs_pos.mpr hu0_ne
  let E₀ : ℝ := Real.exp x / |u 0 x|
  have hE₀_pos : 0 < E₀ := by positivity
  let U : ℕ → ℝ := fun n => E₀ * (a : ℝ) ^ n / (factorial n : ℝ)
  have hL_le_U : ∀ n : ℕ, 1 ≤ n →
      (a : ℝ) ^ (n - 1) * |u n x| / |u 0 x| ≤ U n := by
    intro n hn
    have hpow : (a : ℝ) ^ (n - 1) ≤ (a : ℝ) ^ n := pow_le_pow_right₀ ha1 (Nat.sub_le n 1)
    have h1 : |u n x| ≤ Real.exp x / (factorial n : ℝ) := u_abs_le n hx
    dsimp [U, E₀]
    calc (a : ℝ) ^ (n - 1) * |u n x| / |u 0 x|
        ≤ (a : ℝ) ^ n * (Real.exp x / (factorial n : ℝ)) / |u 0 x| := by gcongr
      _ = Real.exp x / |u 0 x| * (a : ℝ) ^ n / (factorial n : ℝ) := by ring
  let N₀ : ℕ := max 1 a
  have hU_anti : ∀ m : ℕ, N₀ ≤ m → U (m + 1) ≤ U m := fun m hm => by
    dsimp [U]
    have hm1 : (a : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (le_trans (le_max_right 1 a) hm).trans (Nat.le_succ m)
    have hfac : (factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (factorial m : ℝ) := by rw [factorial_succ]; push_cast; ring
    have hfac_ne : (factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (factorial_ne_zero m)
    calc E₀ * (a : ℝ) ^ (m + 1) / (factorial (m + 1) : ℝ)
        = (E₀ * (a : ℝ) ^ m / (factorial m : ℝ)) * ((a : ℝ) / ((m : ℝ) + 1)) := by rw [pow_succ, hfac]; field_simp [hfac_ne]
      _ ≤ (E₀ * (a : ℝ) ^ m / (factorial m : ℝ)) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hm1) (by positivity)
      _ = E₀ * (a : ℝ) ^ m / (factorial m : ℝ) := mul_one _
  let M : ℕ := b + a * b; have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by dsimp [M]; omega : 1 ≤ M)
  let K : ℝ := 2 * (M : ℝ) * (a : ℝ); let T : ℝ := max 1 ((K * (a : ℝ) ^ ε) ^ (1 / ε)); have hT1 : 1 ≤ T := le_max_left 1 _
  let Q_N0 : ℝ := (M : ℝ) ^ (N₀ + 1) * (factorial (N₀ + 1) : ℝ)
  let C_pow : ℝ := 16 * (M : ℝ) ^ 2 * E₀ * T ^ (ε * (⌈T⌉₊ : ℝ)) * (2 * E₀) ^ ε
  let C_eff : ℝ := max Q_N0 C_pow
  have hC_pos : 0 < C_eff := lt_of_lt_of_le (by positivity : 0 < Q_N0) (le_max_left _ _)
  refine ⟨1 / (2 * C_eff), by positivity, fun p q hq => ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hexists : ∃ n : ℕ, N₀ ≤ n ∧ (q : ℝ) * U n ≤ 1 / 2 := by
    let T₀ : ℝ := max 1 (2 * (a : ℝ)); let B₀ : ℕ := ⌈2 * (q : ℝ) * E₀ * T₀ ^ ⌈T₀⌉₊⌉₊
    refine ⟨max N₀ B₀, le_max_left _ _, ?_⟩; set n := max N₀ B₀
    have h2_pow : 2 * (q : ℝ) * E₀ * T₀ ^ ⌈T₀⌉₊ ≤ (2 : ℝ) ^ n := by
      have h1 : ∀ m : ℕ, m ≤ 2 ^ m := fun m => by
        induction m with | zero => norm_num | succ m ih => rw [pow_succ]; nlinarith [Nat.one_le_pow m 2 (by norm_num)]
      have hBn : (B₀ : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (le_max_right N₀ B₀).trans (h1 n)
      exact (Nat.le_ceil _).trans hBn
    have ha_n : (2 * (a : ℝ)) ^ n ≤ T₀ ^ ⌈T₀⌉₊ * (factorial n : ℝ) :=
      (pow_le_pow_left₀ (by positivity) (le_max_right 1 (2 * (a : ℝ))) n).trans (pow_le_pow_mul_factorial (le_max_left 1 _) n)
    have hU_le : U n ≤ E₀ * T₀ ^ ⌈T₀⌉₊ / (2 : ℝ) ^ n := by
      dsimp [U]; rw [div_le_div_iff₀ (by exact_mod_cast factorial_pos n) (by positivity)]
      calc E₀ * (a : ℝ) ^ n * (2 : ℝ) ^ n = E₀ * (2 * (a : ℝ)) ^ n := by rw [mul_assoc, ← mul_pow, mul_comm (a : ℝ) 2]
        _ ≤ E₀ * (T₀ ^ ⌈T₀⌉₊ * (factorial n : ℝ)) := mul_le_mul_of_nonneg_left ha_n hE₀_pos.le
        _ = E₀ * T₀ ^ ⌈T₀⌉₊ * (factorial n : ℝ) := by ring
    calc (q : ℝ) * U n ≤ (q : ℝ) * (E₀ * T₀ ^ ⌈T₀⌉₊ / (2 : ℝ) ^ n) := by gcongr
      _ = ((q : ℝ) * E₀ * T₀ ^ ⌈T₀⌉₊) / (2 : ℝ) ^ n := by ring
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  generalize hn_def : Nat.find hexists = n
  have hn_spec : N₀ ≤ n ∧ (q : ℝ) * U n ≤ 1 / 2 := hn_def ▸ Nat.find_spec hexists
  have hn_N0 : N₀ ≤ n := hn_spec.1; have hn1 : 1 ≤ n := le_trans (le_max_left 1 a) hn_N0
  have hqLn : (q : ℝ) * ((a : ℝ) ^ (n - 1) * |u n x| / |u 0 x|) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (hL_le_U n hn1) hq_pos.le).trans hn_spec.2
  have hqLn1 : (q : ℝ) * ((a : ℝ) ^ (n + 1 - 1) * |u (n + 1) x| / |u 0 x|) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (hL_le_U (n + 1) (by omega)) hq_pos.le).trans
      ((mul_le_mul_of_nonneg_left (hU_anti n hn_N0) hq_pos.le).trans hn_spec.2)
  have hM_bound : (M : ℝ) ^ (n + 1) * (factorial (n + 1) : ℝ) ≤ C_eff * (q : ℝ) ^ ((1 : ℝ) + ε) := by
    by_cases hn_eq : n = N₀
    · rw [hn_eq]; exact le_trans (le_max_left _ _) (le_mul_of_one_le_right hC_pos.le (one_le_rpow (by exact_mod_cast hq) (by positivity)))
    · have hprev_gt : 1 / 2 < (q : ℝ) * U (n - 1) := by
        by_contra hle; push Not at hle; exact Nat.find_min hexists (by rw [hn_def]; omega) ⟨by omega, hle⟩
      have hfac_lt : (factorial (n - 1) : ℝ) / (a : ℝ) ^ (n - 1) < 2 * E₀ * (q : ℝ) := by
        dsimp [U] at hprev_gt; rw [mul_div_assoc', lt_div_iff₀ (by exact_mod_cast factorial_pos (n - 1))] at hprev_gt
        rw [div_lt_iff₀ (by positivity)]; linarith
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
      have hn_mul_le : (n : ℝ) * ((n : ℝ) + 1) ≤ 4 * (2 : ℝ) ^ n :=
        (by nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity] : (n : ℝ) * ((n : ℝ) + 1) ≤ (n + 1 : ℝ) ^ 2).trans (hsq_pow n)
      obtain ⟨m, hm_eq⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hMn1_expand : (M : ℝ) ^ (n + 1) * (factorial (n + 1) : ℝ) =
          (M : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) + 1)) * (M : ℝ) ^ (n - 1) * (factorial (n - 1) : ℝ) := by
        rw [hm_eq, show m + 1 - 1 = m by omega, factorial_succ, factorial_succ]; push_cast; rw [show m + 1 + 1 = m + 2 by omega, pow_add]; ring
      have hK_eps : K ^ (n - 1) ≤ T ^ (ε * (⌈T⌉₊ : ℝ)) * (2 * E₀ * (q : ℝ)) ^ ε := by
        have hT_pow : K * (a : ℝ) ^ ε ≤ T ^ ε := by
          have h1 : ((K * (a : ℝ) ^ ε) ^ (1 / ε)) ^ ε ≤ T ^ ε := rpow_le_rpow (by positivity) (le_max_right 1 _) hε.le
          rwa [← rpow_mul (by positivity), one_div_mul_cancel hε.ne', rpow_one] at h1
        have hK_pow_bd : (K * (a : ℝ) ^ ε) ^ (n - 1) ≤ T ^ (ε * (⌈T⌉₊ : ℝ)) * (factorial (n - 1) : ℝ) ^ ε :=
          calc (K * (a : ℝ) ^ ε) ^ (n - 1) ≤ (T ^ ε) ^ (n - 1) := pow_le_pow_left₀ (by positivity) hT_pow _
            _ = (T ^ (n - 1)) ^ ε := by rw [← rpow_natCast T (n - 1), ← rpow_natCast (T ^ ε) (n - 1), ← rpow_mul (by positivity), ← rpow_mul (by positivity), mul_comm]
            _ ≤ (T ^ (⌈T⌉₊ : ℕ) * (factorial (n - 1) : ℝ)) ^ ε := rpow_le_rpow (by positivity) (pow_le_pow_mul_factorial hT1 (n - 1)) hε.le
            _ = T ^ (ε * (⌈T⌉₊ : ℝ)) * (factorial (n - 1) : ℝ) ^ ε := by rw [mul_rpow (by positivity) (by positivity), ← rpow_natCast T ⌈T⌉₊, ← rpow_mul (by positivity), mul_comm (⌈T⌉₊ : ℝ) ε]
        have ha_eps_eq : ((a : ℝ) ^ ε) ^ (n - 1) = ((a : ℝ) ^ (n - 1)) ^ ε := by
          rw [← rpow_natCast (a : ℝ) (n - 1), ← rpow_natCast ((a : ℝ) ^ ε) (n - 1), ← rpow_mul ha0.le, ← rpow_mul ha0.le, mul_comm]
        have hdiv : K ^ (n - 1) ≤ T ^ (ε * (⌈T⌉₊ : ℝ)) * ((factorial (n - 1) : ℝ) / (a : ℝ) ^ (n - 1)) ^ ε := by
          rw [div_rpow (by positivity) (by positivity), mul_div_assoc', le_div_iff₀ (rpow_pos_of_pos (pow_pos ha0 _) _), ← ha_eps_eq, ← mul_pow]; exact hK_pow_bd
        exact hdiv.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hfac_lt.le hε.le) (by positivity))
      have hMn1_final : (M : ℝ) ^ (n + 1) * (factorial (n + 1) : ℝ) ≤ C_pow * (q : ℝ) ^ ((1 : ℝ) + ε) := by
        have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by rw [hm_eq, show m + 1 - 1 = m by omega, pow_succ']
        have hfac_q : (factorial (n - 1) : ℝ) ≤ 2 * E₀ * (q : ℝ) * (a : ℝ) ^ (n - 1) := by rw [← div_le_iff₀ (by positivity)]; exact hfac_lt.le
        calc (M : ℝ) ^ (n + 1) * (factorial (n + 1) : ℝ)
            = (M : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) + 1)) * (M : ℝ) ^ (n - 1) * (factorial (n - 1) : ℝ) := hMn1_expand
          _ ≤ (M : ℝ) ^ 2 * (4 * (2 : ℝ) ^ n) * (M : ℝ) ^ (n - 1) * (2 * E₀ * (q : ℝ) * (a : ℝ) ^ (n - 1)) := by gcongr
          _ = 16 * (M : ℝ) ^ 2 * E₀ * K ^ (n - 1) * (q : ℝ) := by rw [h2n]; dsimp [K]; rw [mul_pow, mul_pow]; ring
          _ ≤ 16 * (M : ℝ) ^ 2 * E₀ * (T ^ (ε * (⌈T⌉₊ : ℝ)) * (2 * E₀ * (q : ℝ)) ^ ε) * (q : ℝ) := by gcongr
          _ = C_pow * (q : ℝ) ^ ((1 : ℝ) + ε) := by rw [mul_rpow (by positivity) (by positivity), rpow_add hq_pos, rpow_one]; dsimp [C_pow]; ring
      exact hMn1_final.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hdet_ne : (q : ℤ) * (besselP a b n * besselQ a b (n + 1) - besselP a b (n + 1) * besselQ a b n) ≠ 0 := by
    rw [bessel_det _ _ n hn1]; exact mul_ne_zero (by exact_mod_cast (by omega : q ≠ 0))
      (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (by omega : a ≠ 0))) (pow_ne_zero _ (by exact_mod_cast (by omega : b ≠ 0))))
  have hpair_ne : (q : ℤ) * besselP a b n + p * besselQ a b n ≠ 0 ∨ (q : ℤ) * besselP a b (n + 1) + p * besselQ a b (n + 1) ≠ 0 := by
    by_contra hboth; push Not at hboth
    have hid : (q : ℤ) * (besselP a b n * besselQ a b (n + 1) - besselP a b (n + 1) * besselQ a b n) =
        besselQ a b (n + 1) * ((q : ℤ) * besselP a b n + p * besselQ a b n) - besselQ a b n * ((q : ℤ) * besselP a b (n + 1) + p * besselQ a b (n + 1)) := by ring
    rw [hboth.1, hboth.2, mul_zero, mul_zero, sub_self] at hid; exact hdet_ne hid
  have hstep_m : ∀ m : ℕ, 1 ≤ m → m ≤ n + 1 → (q : ℝ) * ((a : ℝ) ^ (m - 1) * |u m x| / |u 0 x|) ≤ 1 / 2 →
      (q : ℤ) * besselP a b m + p * besselQ a b m ≠ 0 → (1 / (2 * C_eff)) / (q : ℝ) ^ ((2 : ℝ) + ε) ≤ |u 1 x / u 0 x - (p : ℝ) / (q : ℝ)| := by
    intro m hm1 hm hqLm hnz
    have hQm_bd : ((besselQ a b m).natAbs : ℝ) ≤ C_eff * (q : ℝ) ^ ((1 : ℝ) + ε) :=
      ((by exact_mod_cast besselQ_natAbs_le a b ha hb m : ((besselQ a b m).natAbs : ℝ) ≤ (M : ℝ) ^ m * (factorial m : ℝ)).trans
        (mul_le_mul (pow_le_pow_right₀ hM1 hm) (by exact_mod_cast factorial_le hm) (by positivity) (by positivity))).trans hM_bound
    obtain ⟨hQm_pos, hdiff⟩ := u_ratio_rat_lower_of_nz ha hb hq hm1 hqLm hnz
    have hden_le : 2 * (q : ℝ) * ((besselQ a b m).natAbs : ℝ) ≤ 2 * C_eff * (q : ℝ) ^ ((2 : ℝ) + ε) :=
      calc 2 * (q : ℝ) * ((besselQ a b m).natAbs : ℝ) ≤ 2 * (q : ℝ) * (C_eff * (q : ℝ) ^ ((1 : ℝ) + ε)) := by gcongr
        _ = 2 * C_eff * ((q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ ((1 : ℝ) + ε)) := by rw [rpow_one]; ring
        _ = 2 * C_eff * (q : ℝ) ^ ((2 : ℝ) + ε) := by rw [← rpow_add hq_pos, show (1 : ℝ) + ((1 : ℝ) + ε) = 2 + ε by ring]
    calc (1 / (2 * C_eff)) / (q : ℝ) ^ ((2 : ℝ) + ε) = 1 / (2 * C_eff * (q : ℝ) ^ ((2 : ℝ) + ε)) := by ring
      _ ≤ 1 / (2 * (q : ℝ) * ((besselQ a b m).natAbs : ℝ)) := by gcongr
      _ ≤ |u 1 x / u 0 x - (p : ℝ) / (q : ℝ)| := hdiff
  rcases hpair_ne with hne_n | hne_n1
  · exact hstep_m n hn1 (Nat.le_succ n) hqLn hne_n
  · exact hstep_m (n + 1) (by omega) le_rfl hqLn1 hne_n1

private lemma rpow_lower_contradict {c C q ε : ℝ} (hc : 0 < c) (hq : 0 < q)
    (hbig : C * c⁻¹ < q ^ ε) : C * q ^ (-(2 + 2 * ε)) < c / q ^ (2 + ε) := by
  have h1 : q ^ (-(2 + ε)) = q ^ (-(2 + 2 * ε)) * q ^ ε := by rw [← rpow_add hq]; congr 1; ring
  have h2 : c⁻¹ * (C * q ^ (-(2 + 2 * ε))) < q ^ ε * q ^ (-(2 + 2 * ε)) := by
    rw [← mul_assoc, mul_comm c⁻¹ C]; exact mul_lt_mul_of_pos_right hbig (rpow_pos_of_pos hq _)
  have h3 : C * q ^ (-(2 + 2 * ε)) < c * (q ^ (-(2 + 2 * ε)) * q ^ ε) := by
    rw [mul_comm (q ^ (-(2 + 2 * ε))) (q ^ ε)]; exact (inv_mul_lt_iff₀ hc).mp h2
  calc C * q ^ (-(2 + 2 * ε)) < c * q ^ (-(2 + ε)) := by rwa [h1]
    _ = c / q ^ (2 + ε) := by rw [rpow_neg hq.le, div_eq_mul_inv]

lemma not_liouvilleWith_u_ratio {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {μ : ℝ} (hμ : 2 < μ) :
    ¬ LiouvilleWith μ (u 1 ((a : ℝ) / (b : ℝ)) / u 0 ((a : ℝ) / (b : ℝ))) := by
  intro hL
  let ε : ℝ := (μ - 2) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hq_mid_lt : 2 + 2 * ε < μ := by dsimp [ε]; linarith
  obtain ⟨c, hc_pos, hbd⟩ := u_ratio_rat_approx_eps ha hb hε
  have hev : ∀ᶠ q : ℕ in Filter.atTop, 1 ≤ q ∧ c⁻¹ < (q : ℝ) ^ ε :=
    (Filter.eventually_ge_atTop 1).and
      (((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually
        (Filter.eventually_gt_atTop (c⁻¹)))
  obtain ⟨q, ⟨hq1, hq_big⟩, p, _, hlt⟩ := (hev.and_frequently (hL.frequently_lt_rpow_neg hq_mid_lt)).exists
  have hlow := hbd p q hq1
  have hC := rpow_lower_contradict hc_pos (by exact_mod_cast hq1 : (0 : ℝ) < q)
    (by simpa using hq_big : 1 * c⁻¹ < (q : ℝ) ^ ε)
  linarith

private lemma rat_half_sq_eq (r : ℚ) (hr : r ≠ 0) :
    let a : ℕ := r.num.natAbs ^ 2
    let b : ℕ := 4 * r.den ^ 2
    1 ≤ a ∧ 1 ≤ b ∧ ((r : ℝ) / 2) ^ 2 = (a : ℝ) / (b : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · have hnum : r.num ≠ 0 := Rat.num_ne_zero.mpr hr
    have : 1 ≤ r.num.natAbs := Int.natAbs_pos.mpr hnum
    nlinarith
  · have := r.pos; nlinarith
  · rw [Rat.cast_def]
    have hnum_sq : (r.num : ℝ) ^ 2 = ((r.num.natAbs ^ 2 : ℕ) : ℝ) := by simp
    rw [div_pow, div_pow, hnum_sq]
    push_cast; ring

theorem besselJ0_and_besselJ1_rat_ne_zero :
    ∀ r : ℚ, r ≠ 0 → Complex.besselJ 0 (r : ℂ) ≠ 0 ∧ Complex.besselJ 1 (r : ℂ) ≠ 0 := by
  intro r hr
  obtain ⟨ha, hb, hsq⟩ := rat_half_sq_eq r hr
  let a : ℕ := r.num.natAbs ^ 2
  let b : ℕ := 4 * r.den ^ 2
  have hu0 : u 0 ((a : ℝ) / (b : ℝ)) ≠ 0 := u_zero_ne_zero ha hb
  have hu1 : u 1 ((a : ℝ) / (b : ℝ)) ≠ 0 := u_one_ne_zero ha hb
  have hr2 : (r : ℝ) / 2 ≠ 0 := div_ne_zero (Rat.cast_ne_zero.mpr hr) two_ne_zero
  have hJ0 : Complex.besselJ 0 (r : ℂ) = ((u 0 ((a : ℝ) / (b : ℝ)) : ℝ) : ℂ) := by
    have h := besselJ_nat_real_eq 0 (r : ℝ)
    rw [pow_zero, one_mul, hsq] at h
    exact h
  have hJ1 : Complex.besselJ 1 (r : ℂ) = (((r : ℝ) / 2 * u 1 ((a : ℝ) / (b : ℝ)) : ℝ) : ℂ) := by
    have h := besselJ_nat_real_eq 1 (r : ℝ)
    rw [pow_one, hsq] at h
    exact h
  refine ⟨?_, ?_⟩
  · rw [hJ0]; exact Complex.ofReal_ne_zero.mpr hu0
  · rw [hJ1]; exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hr2 hu1)

theorem bessel_ratio_irrationality_exponent_two :
    ∀ r : ℚ, r ≠ 0 →
      (Complex.besselJ 1 (r : ℂ) / Complex.besselJ 0 (r : ℂ)).im = 0 ∧
      LiouvilleWith 2 (Complex.besselJ 1 (r : ℂ) / Complex.besselJ 0 (r : ℂ)).re ∧
      ∀ μ : ℝ, 2 < μ → ¬ LiouvilleWith μ (Complex.besselJ 1 (r : ℂ) / Complex.besselJ 0 (r : ℂ)).re := by
  intro r hr
  obtain ⟨ha, hb, hsq⟩ := rat_half_sq_eq r hr
  let a : ℕ := r.num.natAbs ^ 2
  let b : ℕ := 4 * r.den ^ 2
  have hJ0 : Complex.besselJ 0 (r : ℂ) = ((u 0 ((a : ℝ) / (b : ℝ)) : ℝ) : ℂ) := by
    have h := besselJ_nat_real_eq 0 (r : ℝ)
    rw [pow_zero, one_mul, hsq] at h
    exact h
  have hJ1 : Complex.besselJ 1 (r : ℂ) = (((r : ℝ) / 2 * u 1 ((a : ℝ) / (b : ℝ)) : ℝ) : ℂ) := by
    have h := besselJ_nat_real_eq 1 (r : ℝ)
    rw [pow_one, hsq] at h
    exact h
  have hdiv : Complex.besselJ 1 (r : ℂ) / Complex.besselJ 0 (r : ℂ) =
      ((((r / 2 : ℚ) : ℝ) * (u 1 ((a : ℝ) / (b : ℝ)) / u 0 ((a : ℝ) / (b : ℝ))) : ℝ) : ℂ) := by
    rw [hJ0, hJ1, ← Complex.ofReal_div]
    congr 1
    push_cast; ring
  have hr2 : (r / 2 : ℚ) ≠ 0 := div_ne_zero hr (by norm_num)
  rw [hdiv, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_, ?_⟩
  · exact (LiouvilleWith.rat_mul_iff hr2).mpr
      (PiTower.Round8ExpRatIrrationalityExponent.liouvilleWith_two_of_irrational
        (irrational_u_ratio ha hb))
  · intro μ hμ hL
    exact not_liouvilleWith_u_ratio ha hb hμ ((LiouvilleWith.rat_mul_iff hr2).mp hL)

theorem o3_bessel_ratio_at_zero_rational :
    Complex.besselJ 1 (0 : ℂ) / Complex.besselJ 0 (0 : ℂ) = 0 ∧
      ¬ Irrational (Complex.besselJ 1 (0 : ℂ) / Complex.besselJ 0 (0 : ℂ)).re := by
  have hdiv : Complex.besselJ 1 (0 : ℂ) / Complex.besselJ 0 (0 : ℂ) = 0 := by
    simp [Complex.besselJ_zero]
  refine ⟨hdiv, ?_⟩
  rw [hdiv, Complex.zero_re]
  exact Rat.not_irrational 0

end IrrationalityExponent

end

end PiTower.Staging.W15A3BesselRatioIrrationalityExponent
