import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic

/-!
# Arcsin / Apéry-Limit Formal ODEs & Exact Sharp Denominator Type `S6`
(`PiTower.Verified.ArcsinDenominatorAndS6`)

Clean-room Lean 4 formalization of the formal power series `A(z) = (1 - 4z^2)^{-1/2}`,
`arcsin(2z)`, and `B(z) = -2 A(z) arcsin(2z)` from Calegari–Dimitrov–Tang (`arXiv:2510.04156`
§3.3 Eq. 3.13) and Blueprint Subgoal `S6` (`HOLONOMY_TRANSCENDENCE_BLUEPRINT.md` §2):

1. **Formal Power Series Definitions (`Aser`, `asin2`, `Bser`) & Holonomic ODEs:**
   - `derivative_asin2`: `d/dX asin2 = 2 * Aser`
   - `ode_Aser`: `(1 - 4 * X^2) * d/dX Aser = 4 * X * Aser`
   - `Aser_sq_identity`: `(1 - 4 * X^2) * Aser^2 = 1`
   - `ode_Bser`: `(1 - 4 * X^2) * d/dX Bser - 4 * X * Bser = -4`
   - Exact recurrence `coeff_Bser_recurrence`: `(n + 1) * coeff (n + 1) Bser = 4 * n * coeff (n - 1) Bser`
     for all `n ≥ 1`, parity `coeff_Bser_even` (`coeff (2m) Bser = 0`), and closed form
     `coeff_Bser_odd`: `coeff (2m + 1) Bser = -4^(2m + 1) / ((2m + 1) * choose (2m) m)`.
2. **LCM Denominators & General Convolution Denominator-Type Lemma:**
   - `lcmUpto n := (Finset.Icc 1 n).lcm id`
   - `coeff_Aser_int`, `coeff_asin2_denom`, `coeff_Bser_denom`:
     `((Finset.Icc 1 n).lcm id : ℚ) * coeff n Bser ∈ ℤ` for all `n`.
   - `cauchy_mul_denominator_type`: general convolution denominator theorem for monotone
     denominator sequences `D_u, D_v`.
3. **Sorting Pigeonhole & Sharp Power Denominator-Type Theorem (`S6_denominator_type`):**
   - `prod_lcmUpto_dvd_of_sum_eq`: for any `m : Fin j → ℕ` with `∑ i, m i = n`, sorting in
     antitone order via `Tuple.sort` + `Fin.revPerm` gives `m'(i) ≤ n / (i + 1)`, hence
     `(∏ i : Fin j, lcmUpto (m i)) ∣ ∏ i ∈ Finset.range j, lcmUpto (n / (i + 1))`.
   - `lcm_pow_denominator_type`: general sharp denominator theorem for `F ^ j` whenever
     `lcmUpto m * coeff m F ∈ ℤ`.
   - `S6_denominator_type`: exact Blueprint Subgoal `S6` certifying that
     `∏_{i=0}^{j-1} lcm[1..⌊n/(i+1)⌋] * coeff n (Bser ^ j) ∈ ℤ` for all `j, n : ℕ`.
-/

namespace PiTower.ArcsinDenominatorAndS6

open scoped PowerSeries
open Finset

/-! ## Section 1: Formal Power Series `Aser`, `asin2`, `Bser` & Holonomic ODEs -/

/-- Formal power series `A(z) = (1 - 4z^2)^{-1/2} = ∑_{m ≥ 0} choose(2m, m) z^{2m}`. -/
noncomputable def Aser : PowerSeries ℚ :=
  PowerSeries.mk fun n => if Even n then ((n.choose (n / 2) : ℕ) : ℚ) else 0

/-- Formal power series `arcsin(2z) = ∑_{m ≥ 0} (2 * choose(2m, m) / (2m + 1)) z^{2m + 1}`. -/
noncomputable def asin2 : PowerSeries ℚ :=
  PowerSeries.mk fun n => if Odd n then 2 * (((n - 1).choose ((n - 1) / 2) : ℕ) : ℚ) / n else 0

/-- Formal power series `B(z) = -2 * A(z) * arcsin(2z)`. -/
noncomputable def Bser : PowerSeries ℚ :=
  -2 * Aser * asin2

/-- Binomial step identity for central binomial coefficients:
`(k + 1) * choose(2k + 2, k + 1) = 2 * (2k + 1) * choose(2k, k)`. -/
theorem succ_mul_centralBinom (k : ℕ) :
    (k + 1) * (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
  have h1 : (2 * k + 2).choose (k + 1) = (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) :=
    Nat.choose_succ_succ (2 * k + 1) k
  have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
    have h := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    rw [show 2 * k + 1 - k = k + 1 by omega] at h
    exact h
  have h2 : (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1).choose k := by omega
  have h3 : (2 * k + 1) * (2 * k).choose k = (k + 1) * (2 * k + 1).choose (k + 1) := by
    have hfac1 : (2 * k).choose k * k.factorial * k.factorial = (2 * k).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
      rwa [show 2 * k - k = k by omega] at this
    have hfac2 : (2 * k + 1).choose (k + 1) * (k + 1).factorial * k.factorial =
        (2 * k + 1).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * k + 1 by omega)
      rwa [show 2 * k + 1 - (k + 1) = k by omega] at this
    have hpos : 0 < k.factorial * k.factorial :=
      Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos k)
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc ((2 * k + 1) * (2 * k).choose k) * (k.factorial * k.factorial)
        = (2 * k + 1) * ((2 * k).choose k * k.factorial * k.factorial) := by ring
      _ = (2 * k + 1) * (2 * k).factorial := by rw [hfac1]
      _ = (2 * k + 1).factorial := (Nat.factorial_succ (2 * k)).symm
      _ = (2 * k + 1).choose (k + 1) * (k + 1).factorial * k.factorial := hfac2.symm
      _ = (2 * k + 1).choose (k + 1) * ((k + 1) * k.factorial) * k.factorial := by
          rw [Nat.factorial_succ]
      _ = ((k + 1) * (2 * k + 1).choose (k + 1)) * (k.factorial * k.factorial) := by ring
  rw [h2, ← hsym]
  linarith

/-- Formal derivative of `arcsin(2z)` equals `2 * A(z)`. -/
theorem derivative_asin2 : PowerSeries.derivative asin2 = 2 * Aser := by
  ext n
  rw [PowerSeries.coeff_derivative]
  have h2 : (2 : PowerSeries ℚ) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
  rw [h2, PowerSeries.coeff_C_mul]
  simp only [asin2, Aser, PowerSeries.coeff_mk]
  by_cases hn : Even n
  · have hodd : Odd (n + 1) := hn.add_odd odd_one
    have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    simp only [hn, hodd, ↓reduceIte, Nat.add_sub_cancel]
    push_cast
    field_simp [hne]
  · have hnotodd : ¬ Odd (n + 1) := by
      intro hodd
      apply hn
      rcases hodd with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    simp [hn, hnotodd]

/-- Formal linear ODE for `A(z) = (1 - 4z^2)^{-1/2}`: `(1 - 4 X^2) * A'(z) = 4 X * A(z)`. -/
theorem ode_Aser :
    (1 - 4 * PowerSeries.X ^ 2) * PowerSeries.derivative Aser = 4 * PowerSeries.X * Aser := by
  ext n
  have h4 : (4 : PowerSeries ℚ) = PowerSeries.C 4 := (map_ofNat PowerSeries.C 4).symm
  have hlhs : PowerSeries.coeff n ((1 - 4 * PowerSeries.X ^ 2) * PowerSeries.derivative Aser) =
      PowerSeries.coeff n (PowerSeries.derivative Aser) -
      4 * (if 2 ≤ n then PowerSeries.coeff (n - 2) (PowerSeries.derivative Aser) else 0) := by
    rw [sub_mul, one_mul, map_sub, mul_assoc, h4, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul']
  have hrhs : PowerSeries.coeff n (4 * PowerSeries.X * Aser) =
      4 * (if 1 ≤ n then PowerSeries.coeff (n - 1) Aser else 0) := by
    rw [mul_assoc, h4, PowerSeries.coeff_C_mul]
    cases n with
    | zero => simp
    | succ m =>
      simp [PowerSeries.coeff_succ_X_mul]
  rw [hlhs, hrhs]
  cases n with
  | zero =>
    simp [PowerSeries.coeff_derivative, Aser]
  | succ m =>
    rw [PowerSeries.coeff_derivative]
    by_cases hm : Even m
    · rcases hm with ⟨k, rfl⟩
      rw [show k + k = 2 * k by omega]
      by_cases hk : k = 0
      · subst hk
        simp [Aser]
        norm_num
      · have hge2 : 2 ≤ 2 * k + 1 := by omega
        have hge1 : 1 ≤ 2 * k + 1 := by omega
        have hev_lhs : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
        have hev_k : Even (2 * k) := ⟨k, by omega⟩
        have hsub1 : 2 * k + 1 - 1 = 2 * k := by omega
        have hsub2 : 2 * k + 1 - 2 + 1 = 2 * k := by omega
        simp only [hge2, hge1, ↓reduceIte, PowerSeries.coeff_derivative, hsub1, hsub2,
          Aser, PowerSeries.coeff_mk, hev_lhs, hev_k]
        have hdiv1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        have hdiv2 : (2 * k) / 2 = k := by omega
        have h2k2 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
        rw [hdiv1, hdiv2, h2k2]
        have hcb : ((k + 1 : ℕ) : ℚ) * (((2 * k + 2).choose (k + 1) : ℕ) : ℚ) =
            2 * ((2 * k + 1 : ℕ) : ℚ) * (((2 * k).choose k : ℕ) : ℚ) := by
          exact_mod_cast succ_mul_centralBinom k
        have hsub_nat : (2 * k + 1 - 2 : ℕ) + 1 = 2 * k := by omega
        have hk_cast : ((2 * k + 1 - 2 : ℕ) : ℚ) + 1 = 2 * (k : ℚ) := by
          exact_mod_cast hsub_nat
        rw [hk_cast]
        push_cast at hcb ⊢
        linarith
    · have hodd_m : Odd m := Nat.not_even_iff_odd.mp hm
      rcases hodd_m with ⟨k, rfl⟩
      have hnot_ev1 : ¬ Even (2 * k + 1 + 1 + 1) := by rintro ⟨j, hj⟩; omega
      have hnot_ev2 : ¬ Even (2 * k + 1) := by rintro ⟨j, hj⟩; omega
      have hge1 : 1 ≤ 2 * k + 1 + 1 := by omega
      have hge2 : 2 ≤ 2 * k + 1 + 1 := by omega
      simp only [hge1, hge2, ↓reduceIte, PowerSeries.coeff_derivative, Aser, PowerSeries.coeff_mk]
      have hsub : 2 * k + 1 + 1 - 2 + 1 = 2 * k + 1 := by omega
      rw [hsub]
      simp [hnot_ev1, hnot_ev2]

/-- Algebraic square identity `(1 - 4 X^2) * A(z)^2 = 1` in `PowerSeries ℚ`, proved via
`PowerSeries.derivative.ext` from `ode_Aser`. -/
theorem Aser_sq_identity : (1 - 4 * PowerSeries.X ^ 2) * Aser ^ 2 = 1 := by
  apply PowerSeries.derivative.ext
  · have hderiv_poly : PowerSeries.derivative (1 - 4 * PowerSeries.X ^ 2 : PowerSeries ℚ) =
        -8 * PowerSeries.X := by
      have h4 : (4 : PowerSeries ℚ) = PowerSeries.C 4 := (map_ofNat PowerSeries.C 4).symm
      have h2 : (2 : PowerSeries ℚ) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
      rw [map_sub, PowerSeries.derivative_one, h4, Derivation.leibniz,
        PowerSeries.derivative_C, PowerSeries.derivative_X_sq]
      simp only [smul_eq_mul, mul_zero, add_zero, zero_sub]
      rw [← h4, ← h2]
      ring
    rw [Derivation.leibniz, hderiv_poly, PowerSeries.derivative_pow, PowerSeries.derivative_one]
    simp only [smul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    have hrearr :
        (1 - 4 * PowerSeries.X ^ 2) * (2 * Aser * PowerSeries.derivative Aser) +
        Aser ^ 2 * (-8 * PowerSeries.X) =
        2 * Aser * ((1 - 4 * PowerSeries.X ^ 2) * PowerSeries.derivative Aser -
          4 * PowerSeries.X * Aser) := by ring
    rw [hrearr, ode_Aser, sub_self, mul_zero]
  · simp [Aser]

/-- Formal inhomogeneous holonomic ODE for `B(z) = -2 A(z) arcsin(2z)`:
`(1 - 4 X^2) * B'(z) - 4 X * B(z) = -4`. -/
theorem ode_Bser :
    (1 - 4 * PowerSeries.X ^ 2) * PowerSeries.derivative Bser - 4 * PowerSeries.X * Bser = -4 := by
  have hderiv_B : PowerSeries.derivative Bser =
      -2 * PowerSeries.derivative Aser * asin2 - 4 * Aser ^ 2 := by
    unfold Bser
    have hm2 : (-2 : PowerSeries ℚ) = PowerSeries.C (-2) := by
      rw [map_neg, map_ofNat]
    rw [mul_assoc, hm2, Derivation.leibniz, PowerSeries.derivative_C, Derivation.leibniz,
      derivative_asin2]
    simp only [smul_eq_mul, mul_zero, add_zero]
    rw [← hm2]
    ring
  rw [hderiv_B]
  unfold Bser
  calc (1 - 4 * PowerSeries.X ^ 2) * (-2 * PowerSeries.derivative Aser * asin2 - 4 * Aser ^ 2) -
        4 * PowerSeries.X * (-2 * Aser * asin2)
      = -2 * ((1 - 4 * PowerSeries.X ^ 2) * PowerSeries.derivative Aser - 4 * PowerSeries.X * Aser) * asin2 -
        4 * ((1 - 4 * PowerSeries.X ^ 2) * Aser ^ 2) := by ring
    _ = -2 * 0 * asin2 - 4 * 1 := by rw [ode_Aser, sub_self, Aser_sq_identity]
    _ = -4 := by ring

theorem coeff_Bser_zero : PowerSeries.coeff 0 Bser = 0 := by
  unfold Bser
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  simp [Aser, asin2]

theorem coeff_Bser_one : PowerSeries.coeff 1 Bser = -4 := by
  have h0 := congrArg (PowerSeries.coeff 0) ode_Bser
  simp only [map_sub, map_neg, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    PowerSeries.constantCoeff_X, mul_zero, zero_mul, sub_zero, map_pow, zero_pow (by norm_num : 2 ≠ 0),
    one_mul, map_one, map_ofNat] at h0
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_derivative] at h0
  simpa using h0

/-- Exact recurrence for `B(z)` coefficients from `ode_Bser`:
for all `n ≥ 1`, `(n + 1) * coeff (n + 1) Bser = 4 * n * coeff (n - 1) Bser`. -/
theorem coeff_Bser_recurrence (n : ℕ) (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) Bser =
      4 * (n : ℚ) * PowerSeries.coeff (n - 1) Bser := by
  have h := congrArg (PowerSeries.coeff n) ode_Bser
  have h4 : (4 : PowerSeries ℚ) = PowerSeries.C 4 := (map_ofNat PowerSeries.C 4).symm
  have hneg4 : PowerSeries.coeff n (-4 : PowerSeries ℚ) = 0 := by
    have hC : (-4 : PowerSeries ℚ) = PowerSeries.C (-4) := by rw [map_neg, map_ofNat]
    rw [hC, PowerSeries.coeff_C]
    simp [show n ≠ 0 by omega]
  rw [map_sub, hneg4, sub_mul, one_mul, map_sub, mul_assoc, mul_assoc, h4,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
  cases n with
  | zero => omega
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at h
    cases m with
    | zero =>
      simp only [Nat.reduceLeDiff, ↓reduceIte, mul_zero, sub_zero] at h
      push_cast at h ⊢
      linarith
    | succ k =>
      have hge2 : 2 ≤ k + 1 + 1 := by omega
      simp only [hge2, ↓reduceIte] at h
      have hsub : k + 1 + 1 - 2 = k := by omega
      rw [hsub, PowerSeries.coeff_derivative] at h
      push_cast at h ⊢
      linarith

/-- Parity of `B(z)`: all even-indexed coefficients vanish (`coeff (2m) Bser = 0`). -/
theorem coeff_Bser_even (m : ℕ) : PowerSeries.coeff (2 * m) Bser = 0 := by
  induction m with
  | zero => exact coeff_Bser_zero
  | succ k ih =>
    have hrec := coeff_Bser_recurrence (2 * k + 1) (by omega)
    have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    rw [h2]
    rw [hsub, ih, mul_zero] at hrec
    have hne : ((2 * k + 1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hrec).resolve_left hne

/-- Exact closed form for odd-indexed coefficients of `B(z)`:
`coeff (2m + 1) Bser = -4^(2m + 1) / ((2m + 1) * choose(2m, m))`. -/
theorem coeff_Bser_odd (m : ℕ) :
    PowerSeries.coeff (2 * m + 1) Bser =
      -((4 : ℚ) ^ (2 * m + 1)) /
        (((2 * m + 1 : ℕ) : ℚ) * (((2 * m).choose m : ℕ) : ℚ)) := by
  induction m with
  | zero =>
    simp [coeff_Bser_one]
  | succ k ih =>
    have hrec := coeff_Bser_recurrence (2 * k + 2) (by omega)
    have hidx : 2 * (k + 1) + 1 = 2 * k + 2 + 1 := by omega
    have hsub : 2 * k + 2 - 1 = 2 * k + 1 := by omega
    rw [hidx]
    rw [hsub, ih] at hrec
    have hcb : ((k + 1 : ℕ) : ℚ) * (((2 * k + 2).choose (k + 1) : ℕ) : ℚ) =
        2 * ((2 * k + 1 : ℕ) : ℚ) * (((2 * k).choose k : ℕ) : ℚ) := by
      exact_mod_cast succ_mul_centralBinom k
    have hne1 : ((2 * k + 2 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hne2 : ((2 * k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hne3 : (((2 * k).choose k : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    have hne4 : (((2 * (k + 1)).choose (k + 1) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    have h2k2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2k2] at hne4 ⊢
    apply mul_left_cancel₀ hne1
    rw [hrec]
    field_simp [hne1, hne2, hne3, hne4]
    have hcb' : ((k : ℚ) + 1) * (((2 * k + 2).choose (k + 1) : ℕ) : ℚ) =
        2 * (2 * (k : ℚ) + 1) * (((2 * k).choose k : ℕ) : ℚ) := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hcb
    push_cast
    have hpow : (4 : ℚ) ^ (2 * k + 2 + 1) = 16 * (4 : ℚ) ^ (2 * k + 1) := by ring
    rw [hpow]
    linear_combination -8 * (4 : ℚ) ^ (2 * k + 1) * hcb'

/-! ## Section 2: LCM Denominators & Convolution Denominator-Type Lemma -/

/-- Least common multiple `lcm(1, ..., n)` (`= 1` for `n = 0`). -/
def lcmUpto (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).lcm id

theorem lcmUpto_dvd_of_le {a b : ℕ} (hab : a ≤ b) : lcmUpto a ∣ lcmUpto b := by
  unfold lcmUpto
  refine Finset.lcm_dvd fun x hx => Finset.dvd_lcm ?_
  simp only [Finset.mem_Icc] at hx ⊢
  omega

theorem dvd_lcmUpto_of_le {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ lcmUpto n := by
  unfold lcmUpto
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)

/-- Helper: if `d ∣ D` and `(d : ℚ) * x` is an integer, then `(D : ℚ) * x` is an integer. -/
theorem exists_int_of_dvd {d D : ℕ} {x : ℚ} (hdvd : d ∣ D) (hx : ∃ z : ℤ, (d : ℚ) * x = (z : ℚ)) :
    ∃ z : ℤ, (D : ℚ) * x = (z : ℚ) := by
  rcases hdvd with ⟨q, rfl⟩
  rcases hx with ⟨z, hz⟩
  refine ⟨(q : ℤ) * z, ?_⟩
  push_cast
  calc ((d : ℚ) * (q : ℚ)) * x = (q : ℚ) * ((d : ℚ) * x) := by ring
    _ = (q : ℚ) * (z : ℚ) := by rw [hz]

/-- Every coefficient of `Aser` is an integer. -/
theorem coeff_Aser_int (n : ℕ) : ∃ z : ℤ, PowerSeries.coeff n Aser = (z : ℚ) := by
  simp only [Aser, PowerSeries.coeff_mk]
  by_cases hn : Even n
  · exact ⟨(n.choose (n / 2) : ℤ), by simp [hn]⟩
  · exact ⟨0, by simp [hn]⟩

/-- For every `n`, `(lcmUpto n : ℚ) * coeff n asin2` is an integer. -/
theorem coeff_asin2_denom (n : ℕ) :
    ∃ z : ℤ, (lcmUpto n : ℚ) * PowerSeries.coeff n asin2 = (z : ℚ) := by
  simp only [asin2, PowerSeries.coeff_mk]
  by_cases hn : Odd n
  · have hn1 : 1 ≤ n := by rcases hn with ⟨k, rfl⟩; omega
    have hdvd : n ∣ lcmUpto n := dvd_lcmUpto_of_le hn1 le_rfl
    refine exists_int_of_dvd hdvd ⟨2 * ((n - 1).choose ((n - 1) / 2) : ℤ), ?_⟩
    have hne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [hn, ↓reduceIte]
    push_cast
    field_simp [hne]
  · exact ⟨0, by simp [hn]⟩

/-- **General Convolution Denominator-Type Lemma:**
If `D_u, D_v : ℕ → ℕ` are divisibility-monotone and `u, v : PowerSeries ℚ` satisfy
`(D_u k : ℚ) * coeff k u ∈ ℤ` and `(D_v k : ℚ) * coeff k v ∈ ℤ`, then
`((D_u n * D_v n : ℕ) : ℚ) * coeff n (u * v) ∈ ℤ`. -/
theorem cauchy_mul_denominator_type {u v : PowerSeries ℚ} {D_u D_v : ℕ → ℕ}
    (hDu : ∀ {a b : ℕ}, a ≤ b → D_u a ∣ D_u b)
    (hDv : ∀ {a b : ℕ}, a ≤ b → D_v a ∣ D_v b)
    (hu : ∀ k : ℕ, ∃ z : ℤ, (D_u k : ℚ) * PowerSeries.coeff k u = (z : ℚ))
    (hv : ∀ k : ℕ, ∃ z : ℤ, (D_v k : ℚ) * PowerSeries.coeff k v = (z : ℚ))
    (n : ℕ) :
    ∃ z : ℤ, ((D_u n * D_v n : ℕ) : ℚ) * PowerSeries.coeff n (u * v) = (z : ℚ) := by
  rw [PowerSeries.coeff_mul, Finset.mul_sum]
  have hterm : ∀ p ∈ Finset.antidiagonal n,
      ∃ z : ℤ, ((D_u n * D_v n : ℕ) : ℚ) * (PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 v) =
        (z : ℚ) := by
    intro p hp
    have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    obtain ⟨zu, hzu⟩ := exists_int_of_dvd (hDu (show p.1 ≤ n by omega)) (hu p.1)
    obtain ⟨zv, hzv⟩ := exists_int_of_dvd (hDv (show p.2 ≤ n by omega)) (hv p.2)
    refine ⟨zu * zv, ?_⟩
    push_cast
    calc ((D_u n : ℚ) * (D_v n : ℚ)) * (PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 v)
        = ((D_u n : ℚ) * PowerSeries.coeff p.1 u) * ((D_v n : ℚ) * PowerSeries.coeff p.2 v) := by
          ring
      _ = (zu : ℚ) * (zv : ℚ) := by rw [hzu, hzv]
  choose zfn hzfn using fun p : {p // p ∈ Finset.antidiagonal n} => hterm p.1 p.2
  refine ⟨∑ p ∈ (Finset.antidiagonal n).attach, zfn p, ?_⟩
  rw [← Finset.sum_attach (Finset.antidiagonal n), Int.cast_sum]
  exact Finset.sum_congr rfl fun p _ => hzfn p

/-- For every `n`, `(lcmUpto n : ℚ) * coeff n Bser` is an integer. -/
theorem coeff_Bser_denom (n : ℕ) :
    ∃ z : ℤ, (lcmUpto n : ℚ) * PowerSeries.coeff n Bser = (z : ℚ) := by
  have hconv := cauchy_mul_denominator_type (u := Aser) (v := asin2)
    (D_u := fun _ => 1) (D_v := lcmUpto)
    (fun _ => dvd_refl 1) (fun h => lcmUpto_dvd_of_le h)
    (fun k => by simpa using coeff_Aser_int k) coeff_asin2_denom n
  rcases hconv with ⟨z, hz⟩
  refine ⟨-2 * z, ?_⟩
  have hm2 : (-2 : PowerSeries ℚ) = PowerSeries.C (-2) := by rw [map_neg, map_ofNat]
  unfold Bser
  rw [mul_assoc, hm2, PowerSeries.coeff_C_mul]
  simp only [one_mul] at hz
  push_cast
  calc (lcmUpto n : ℚ) * (-2 * PowerSeries.coeff n (Aser * asin2))
      = -2 * ((lcmUpto n : ℚ) * PowerSeries.coeff n (Aser * asin2)) := by ring
    _ = -2 * (z : ℚ) := by rw [hz]

/-! ## Section 3: Sorting Pigeonhole & Sharp Power Denominator-Type Theorem (`S6`) -/

/-- Expansion of `coeff n (F ^ j)` as a sum over `j`-tuples in `Fin (N + 1)` summing to `n`
(for any uniform upper bound `N ≥ n`). -/
theorem coeff_pow_eq_sum_fin (F : PowerSeries ℚ) (N : ℕ) :
    ∀ (j n : ℕ), n ≤ N →
      PowerSeries.coeff n (F ^ j) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin j → Fin (N + 1) => ∑ i, (m i).1 = n),
          ∏ i : Fin j, PowerSeries.coeff (m i).1 F := by
  intro j
  induction j with
  | zero =>
    intro n _
    rw [pow_zero, PowerSeries.coeff_one]
    by_cases hn : n = 0
    · subst hn
      simp only [↓reduceIte]
      have hfilt : Finset.univ.filter (fun m : Fin 0 → Fin (N + 1) => ∑ i, (m i).1 = 0) =
          Finset.univ := by
        ext m
        simp
      rw [hfilt]
      simp [Finset.sum_const]
    · simp only [hn, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun m hm => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hm
      exact absurd hm.symm hn
  | succ j ih =>
    intro n hnN
    rw [pow_succ, PowerSeries.coeff_mul]
    have hstep :
        ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 (F ^ j) * PowerSeries.coeff p.2 F =
        ∑ p ∈ Finset.antidiagonal n,
          ∑ m' ∈ Finset.univ.filter (fun m' : Fin j → Fin (N + 1) => ∑ i, (m' i).1 = p.1),
            (∏ i : Fin j, PowerSeries.coeff (m' i).1 F) * PowerSeries.coeff p.2 F := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp1 : p.1 ≤ N := by
        have := Finset.mem_antidiagonal.mp hp; omega
      rw [ih p.1 hp1, Finset.sum_mul]
    rw [hstep]
    rw [← Finset.sum_sigma (s := Finset.antidiagonal n)
      (t := fun p => Finset.univ.filter (fun m' : Fin j → Fin (N + 1) => ∑ i, (m' i).1 = p.1))
      (f := fun x => (∏ i : Fin j, PowerSeries.coeff (x.2 i).1 F) * PowerSeries.coeff x.1.2 F)]
    refine Finset.sum_bij
      (fun x hx =>
        have hmem : x.1.1 + x.1.2 = n := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hx).1
        Fin.snoc x.2 ⟨x.1.2, by omega⟩)
      ?_ ?_ ?_ ?_
    · intro x hx
      have hmem1 : x.1.1 + x.1.2 = n := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hx).1
      have hmem2 : ∑ i : Fin j, (x.2 i).1 = x.1.1 :=
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last, hmem2, hmem1]
    · intro x₁ hx₁ x₂ hx₂ heq
      have hmem1 : x₁.1.1 + x₁.1.2 = n := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hx₁).1
      have hmem2 : x₂.1.1 + x₂.1.2 = n := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hx₂).1
      have hlast : x₁.1.2 = x₂.1.2 := by
        have h := congrFun heq (Fin.last j)
        simp only [Fin.snoc_last] at h
        exact congrArg Fin.val h
      have hfst : x₁.1.1 = x₂.1.1 := by omega
      have hp_eq : x₁.1 = x₂.1 := Prod.ext hfst hlast
      have hm_eq : x₁.2 = x₂.2 := by
        funext i
        have h := congrFun heq i.castSucc
        simpa [Fin.snoc_castSucc] using h
      cases x₁; cases x₂
      simp only at hp_eq hm_eq
      subst hp_eq; subst hm_eq; rfl
    · intro m hm
      have hsum : ∑ i : Fin (j + 1), (m i).1 = n := (Finset.mem_filter.mp hm).2
      rw [Fin.sum_univ_castSucc] at hsum
      refine ⟨⟨(∑ i : Fin j, (m i.castSucc).1, (m (Fin.last j)).1), Fin.init m⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter, Finset.mem_univ,
          true_and, Fin.init]
        exact ⟨hsum, trivial⟩
      · funext i
        refine Fin.lastCases ?_ (fun k => ?_) i
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc, Fin.init]
    · intro x hx
      rw [Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- **Sorting Pigeonhole Divisibility Lemma:**
For any tuple `m : Fin j → ℕ` summing to `n`, sorting `m` in decreasing order shows the
`i`-th largest entry is at most `⌊n / (i + 1)⌋`, so
`(∏ i : Fin j, lcmUpto (m i)) ∣ ∏ i ∈ Finset.range j, lcmUpto (n / (i + 1))`. -/
theorem prod_lcmUpto_dvd_of_sum_eq {j n : ℕ} (m : Fin j → ℕ) (hsum : ∑ i : Fin j, m i = n) :
    (∏ i : Fin j, lcmUpto (m i)) ∣ ∏ i ∈ Finset.range j, lcmUpto (n / (i + 1)) := by
  let σ : Equiv.Perm (Fin j) := Tuple.sort m
  let π : Equiv.Perm (Fin j) := Fin.revPerm.trans σ
  let m' : Fin j → ℕ := m ∘ π
  have hanti : Antitone m' := by
    intro a b hab
    change m (σ (Fin.rev b)) ≤ m (σ (Fin.rev a))
    exact Tuple.monotone_sort m (Fin.rev_le_rev.mpr hab)
  have hsum' : ∑ i : Fin j, m' i = n := by
    simpa [m'] using (Equiv.sum_comp π m).trans hsum
  have hprod_eq : ∏ i : Fin j, lcmUpto (m i) = ∏ i : Fin j, lcmUpto (m' i) :=
    (Equiv.prod_comp π (fun i => lcmUpto (m i))).symm
  rw [hprod_eq, ← Fin.prod_univ_eq_prod_range (fun i => lcmUpto (n / (i + 1))) j]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  apply lcmUpto_dvd_of_le
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos i.1)]
  have hcard : (Finset.Iic i).card = i.1 + 1 := Fin.card_Iic i
  calc m' i * (i.1 + 1)
      = (Finset.Iic i).card * m' i := by rw [hcard, mul_comm]
    _ = ∑ _r ∈ Finset.Iic i, m' i := by simp
    _ ≤ ∑ r ∈ Finset.Iic i, m' r := Finset.sum_le_sum fun r hr => hanti (Finset.mem_Iic.mp hr)
    _ ≤ ∑ r : Fin j, m' r := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = n := hsum'

/-- **General Sharp Harmonic-Denominator Power Theorem:**
For ANY power series `F : PowerSeries ℚ` satisfying `(lcmUpto m : ℚ) * coeff m F ∈ ℤ` for all `m`,
the `n`-th coefficient of `F ^ j` has denominator dividing `∏_{i=0}^{j-1} lcm[1..⌊n / (i + 1)⌋]`. -/
theorem lcm_pow_denominator_type {F : PowerSeries ℚ}
    (hF : ∀ m : ℕ, ∃ z : ℤ, (lcmUpto m : ℚ) * PowerSeries.coeff m F = (z : ℚ))
    (j n : ℕ) :
    ∃ z : ℤ,
      ((∏ i ∈ Finset.range j, lcmUpto (n / (i + 1)) : ℕ) : ℚ) * PowerSeries.coeff n (F ^ j) =
        (z : ℚ) := by
  let D : ℕ := ∏ i ∈ Finset.range j, lcmUpto (n / (i + 1))
  rw [coeff_pow_eq_sum_fin F n j n le_rfl, Finset.mul_sum]
  let S := Finset.univ.filter (fun m : Fin j → Fin (n + 1) => ∑ i, (m i).1 = n)
  have hterm : ∀ m ∈ S,
      ∃ z : ℤ, (D : ℚ) * (∏ i : Fin j, PowerSeries.coeff (m i).1 F) = (z : ℚ) := by
    intro m hm
    have hsum : ∑ i : Fin j, (m i).1 = n := (Finset.mem_filter.mp hm).2
    have hdvd : (∏ i : Fin j, lcmUpto (m i).1) ∣ D :=
      prod_lcmUpto_dvd_of_sum_eq (fun i => (m i).1) hsum
    choose zfn hzfn using fun i : Fin j => hF (m i).1
    refine exists_int_of_dvd hdvd ⟨∏ i : Fin j, zfn i, ?_⟩
    push_cast
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hzfn i
  choose zfn hzfn using fun m : {m // m ∈ S} => hterm m.1 m.2
  refine ⟨∑ m ∈ S.attach, zfn m, ?_⟩
  rw [← Finset.sum_attach S, Int.cast_sum]
  exact Finset.sum_congr rfl fun m _ => hzfn m

/-- **Blueprint Subgoal `S6` (Exact Verbatim Signature):**
For every `j, n : ℕ`, the `n`-th Taylor coefficient of `B(z)^j` (`B(z) = -2 (1 - 4z^2)^{-1/2} arcsin(2z)`)
has denominator dividing `∏_{i=0}^{j-1} lcm[1..⌊n / (i + 1)⌋]`. -/
theorem S6_denominator_type (j n : ℕ) : ∃ z : ℤ,
    ((∏ i ∈ Finset.range j, ((Finset.Icc 1 (n / (i + 1))).lcm id : ℕ)) : ℚ) *
      PowerSeries.coeff n (Bser ^ j) = z := by
  simpa [lcmUpto, Nat.cast_prod] using lcm_pow_denominator_type coeff_Bser_denom j n

/-- Corollary: `((lcmUpto n ^ j : ℕ) : ℚ) * coeff n (Bser ^ j)` is also an integer
(the coarser uniform product bound `lcm[1..n]^j`). -/
theorem Bser_pow_coarse_denominator (j n : ℕ) : ∃ z : ℤ,
    ((lcmUpto n ^ j : ℕ) : ℚ) * PowerSeries.coeff n (Bser ^ j) = z := by
  have hdvd : (∏ i ∈ Finset.range j, lcmUpto (n / (i + 1))) ∣ lcmUpto n ^ j := by
    calc (∏ i ∈ Finset.range j, lcmUpto (n / (i + 1)))
        ∣ ∏ _i ∈ Finset.range j, lcmUpto n :=
          Finset.prod_dvd_prod_of_dvd _ _ fun i _ => lcmUpto_dvd_of_le (Nat.div_le_self n (i + 1))
      _ = lcmUpto n ^ j := by simp
  exact exists_int_of_dvd hdvd (lcm_pow_denominator_type coeff_Bser_denom j n)

end PiTower.ArcsinDenominatorAndS6
