import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.Chebyshev
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8BallRivoalKernelBounds
import PiTower.Verified.Round8BesselEFunAndCorollaries
import PiTower.Verified.Round8EFunAlgebra
import PiTower.Verified.Round8SiegelBesselKernelAndOrder

/-
# Normalized Kummer-Bessel E-Function Foundation for Rational Parameters

Formalizes Siegel's normalized Kummer-Bessel power series `kesselPS lam` over `ℚ` for any
rational parameter `lam : ℚ` avoiding negative integers (`∀ m : ℕ, lam + 1 + (m : ℚ) ≠ 0`):
1. `kessel_pair_ode`: the first-order matrix ODE `X y' = kesselA lam * y` for `(K_lam, K_lam')`.
2. `isEFunQ_kesselG`: strict rational `E`-function growth via prime-power clearing against
   `Nat.lcmUpto M * m.factorial` and `Round8BallRivoalKernelBounds.lcmUpto_le_220_pow`.
3. `kesselC_zero_eq_besselJ0`, `kesselDerivC_zero_eq_neg_besselJ1`, `besselJ_eq_kesselC`, and
   `besselJ_ratio_eq_neg_kessel_ratio`: exact complex evaluation bridge to `Complex.besselJ`.
4. `o3_kessel_half_eq_sinc`, `o3_kessel_half_pythagorean`, and `o3_kessel_half_algDependent`:
   O3 sharpness control at `lam = 1 / 2` proving the half-integer exclusion is necessary.
-/

noncomputable section

namespace PiTower.Staging.W31K1KesselEFunAndOde

open scoped Polynomial PowerSeries
open PiTower.Round8EFunAlgebra (evalC IsEFunQ evalC_add evalC_mul evalC_coe)
open PiTower.Round8BallRivoalKernelBounds (lcmUpto_le_220_pow)
open PiTower.Round8SiegelBesselKernelAndOrder (besselJ0PS)
open PiTower.Round8BesselEFunAndCorollaries (evalC_bG_zero evalC_bG_one)

/- ## Section 1: Definitions and First-Order ODE System -/

/-- Normalized Kummer-Bessel formal power series `K_lam(X)` over `ℚ`. -/
def kesselPS (lam : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun k =>
    if Even k then
      let m := k / 2
      (-1 : ℚ) ^ m /
        ((m.factorial : ℚ) * (∏ j ∈ Finset.range m, (lam + 1 + (j : ℚ))) * (4 : ℚ) ^ m)
    else 0

/-- The pair `(K_lam, K_lam')` of rational formal power series. -/
def kesselG (lam : ℚ) : Fin 2 → PowerSeries ℚ :=
  fun i => if i = 0 then kesselPS lam else PowerSeries.derivative (kesselPS lam)

/-- The `2 x 2` polynomial matrix `A_lam(X)` of the first-order system `X y' = A_lam(X) y`. -/
def kesselA (lam : ℚ) : Matrix (Fin 2) (Fin 2) (Polynomial ℚ) :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 1 then Polynomial.X
    else if i = 1 ∧ j = 0 then -Polynomial.X
    else if i = 1 ∧ j = 1 then -Polynomial.C (2 * lam + 1)
    else 0

/-- Complex evaluation `K_lam(z)` of `kesselPS lam` at `z : ℂ`. -/
def kesselC (lam : ℚ) (z : ℂ) : ℂ := evalC (kesselPS lam) z

/-- Complex evaluation `K_lam'(z)` of `PowerSeries.derivative (kesselPS lam)` at `z : ℂ`. -/
def kesselDerivC (lam : ℚ) (z : ℂ) : ℂ := evalC (PowerSeries.derivative (kesselPS lam)) z

private lemma prod_shift_ne_zero (lam : ℚ) (hlam : ∀ m : ℕ, lam + 1 + (m : ℚ) ≠ 0) (m : ℕ) :
    (∏ j ∈ Finset.range m, (lam + 1 + (j : ℚ))) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro j _
  exact hlam j

private lemma kesselPS_ode (lam : ℚ) (hlam : ∀ m : ℕ, lam + 1 + (m : ℚ) ≠ 0) :
    PowerSeries.X * PowerSeries.derivative (PowerSeries.derivative (kesselPS lam)) +
      PowerSeries.C (2 * lam + 1) * PowerSeries.derivative (kesselPS lam) +
      PowerSeries.X * kesselPS lam = 0 := by
  ext n
  cases n with
  | zero =>
    rw [map_add, map_add, map_zero, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_derivative, PowerSeries.coeff_zero_X_mul]
    simp [kesselPS]
  | succ k =>
    rw [map_add, map_add, map_zero, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul]
    by_cases hk : Even k
    · obtain ⟨r, hr⟩ := hk
      have hk2 : k + 2 = (r + 1) + (r + 1) := by omega
      have hev1 : Even k := ⟨r, hr⟩
      have hev2 : Even (k + 2) := ⟨r + 1, hk2⟩
      have hdiv1 : k / 2 = r := by omega
      have hdiv2 : (k + 2) / 2 = r + 1 := by omega
      simp only [kesselPS, PowerSeries.coeff_mk, hev1, hev2, ↓reduceIte, hdiv1, hdiv2]
      have hfact : ((r + 1).factorial : ℚ) = ((r : ℚ) + 1) * (r.factorial : ℚ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hprod : ∏ j ∈ Finset.range (r + 1), (lam + 1 + (j : ℚ)) =
          (∏ j ∈ Finset.range r, (lam + 1 + (j : ℚ))) * (lam + 1 + (r : ℚ)) :=
        Finset.prod_range_succ _ r
      have hfact_ne : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hr1_ne : (r : ℚ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero r
      have hprod_ne : (∏ j ∈ Finset.range r, (lam + 1 + (j : ℚ))) ≠ 0 :=
        prod_shift_ne_zero lam hlam r
      have hlam_r : lam + 1 + (r : ℚ) ≠ 0 := hlam r
      have hk_cast : (k : ℚ) = 2 * (r : ℚ) := by
        have hk_eq : k = 2 * r := by omega
        exact_mod_cast hk_eq
      rw [hfact, hprod, pow_succ (-1 : ℚ) r, pow_succ (4 : ℚ) r]
      push_cast
      rw [hk_cast]
      field_simp [hfact_ne, hr1_ne, hprod_ne, hlam_r]
      ring
    · have hk2 : ¬ Even (k + 2) := by
        rintro ⟨r, hr⟩
        exact hk ⟨r - 1, by omega⟩
      simp [kesselPS, hk, hk2]

/-- The power series pair `kesselG lam = (K_lam, K_lam')` satisfies `X y' = 0 + kesselA lam * y`. -/
theorem kessel_pair_ode (lam : ℚ) (hlam : ∀ m : ℕ, lam + 1 + (m : ℚ) ≠ 0) (i : Fin 2) :
    ((Polynomial.X : Polynomial ℚ) : PowerSeries ℚ) * PowerSeries.derivative (kesselG lam i) =
      (((0 : Fin 2 → Polynomial ℚ) i : Polynomial ℚ) : PowerSeries ℚ) +
        ∑ j : Fin 2, ((kesselA lam i j : Polynomial ℚ) : PowerSeries ℚ) * kesselG lam j := by
  fin_cases i
  · simp [kesselG, kesselA, Fin.sum_univ_two, Polynomial.coe_X]
  · simp [kesselG, kesselA, Fin.sum_univ_two, Polynomial.coe_neg, Polynomial.coe_C,
      Polynomial.coe_X]
    have hode := kesselPS_ode lam hlam
    simp only [map_add, map_mul, map_one] at hode
    linear_combination hode

/- ## Section 2: Strict Rational E-Function Property -/

private def zFactor (lam : ℚ) (j : ℕ) : ℤ :=
  lam.num + (lam.den : ℤ) * ((j : ℤ) + 1)

private def aFactor (lam : ℚ) (j : ℕ) : ℕ :=
  (zFactor lam j).natAbs

private lemma lam_shift_eq_zFactor_div (lam : ℚ) (j : ℕ) :
    lam + 1 + (j : ℚ) = (zFactor lam j : ℚ) / (lam.den : ℚ) := by
  have hden_ne : (lam.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr lam.den_nz
  have hrat : lam = (lam.num : ℚ) / (lam.den : ℚ) := lam.num_div_den.symm
  dsimp [zFactor]
  push_cast
  conv_lhs => lhs; lhs; rw [hrat]
  field_simp [hden_ne]
  ring

private lemma zFactor_ne_zero (lam : ℚ) (hlam : ∀ m : ℕ, lam + 1 + (m : ℚ) ≠ 0) (j : ℕ) :
    zFactor lam j ≠ 0 := by
  intro hz
  have hzero : lam + 1 + (j : ℚ) = 0 := by
    rw [lam_shift_eq_zFactor_div lam j, hz, Int.cast_zero, zero_div]
  exact hlam j hzero

private lemma aFactor_pos (lam : ℚ) (hlam : ∀ m : ℕ, lam + 1 + (m : ℚ) ≠ 0) (j : ℕ) :
    0 < aFactor lam j :=
  Int.natAbs_pos.mpr (zFactor_ne_zero lam hlam j)

private lemma aFactor_le_bound (lam : ℚ) {j n : ℕ} (hj : j < n) :
    aFactor lam j ≤ lam.num.natAbs + lam.den * n := by
  have h1 : aFactor lam j ≤ lam.num.natAbs + ((lam.den : ℤ) * ((j : ℤ) + 1)).natAbs := by
    dsimp [aFactor, zFactor]
    exact Int.natAbs_add_le _ _
  have h2 : ((lam.den : ℤ) * ((j : ℤ) + 1)).natAbs = lam.den * (j + 1) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; rfl,
      Int.natAbs_natCast]
  have hj1 : j + 1 ≤ n := hj
  have h3 : lam.den * (j + 1) ≤ lam.den * n := Nat.mul_le_mul_left lam.den hj1
  omega

private lemma prod_aFactor_pos (lam : ℚ) (hlam : ∀ m : ℕ, lam + 1 + (m : ℚ) ≠ 0) (m : ℕ) :
    0 < ∏ j ∈ Finset.range m, aFactor lam j :=
  Finset.prod_pos fun j _ => aFactor_pos lam hlam j

private lemma factorization_eq_sum_Ico_dvd {a ℓ B : ℕ} (ha : a ≠ 0) (hℓ : ℓ.Prime)
    (hlog : a.factorization ℓ ≤ B) :
    a.factorization ℓ = ∑ e ∈ Finset.Ico 1 (B + 1), if ℓ ^ e ∣ a then 1 else 0 := by
  have heq : ∀ e : ℕ, (if ℓ ^ e ∣ a then (1 : ℕ) else 0) =
      (if e ≤ a.factorization ℓ then 1 else 0) := by
    intro e
    simp only [hℓ.pow_dvd_iff_le_factorization ha]
  simp_rw [heq, Finset.sum_boole]
  have hfilt : {e ∈ Finset.Ico 1 (B + 1) | e ≤ a.factorization ℓ} =
      Finset.Ico 1 (a.factorization ℓ + 1) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [hfilt, Nat.card_Ico]
  simp only [Nat.cast_id]
  omega

private lemma factorization_le_log_of_le {a ℓ M : ℕ} (ha : a ≠ 0) (hℓ : ℓ.Prime) (haM : a ≤ M) :
    a.factorization ℓ ≤ Nat.log ℓ M := by
  have hdvd : ℓ ^ (a.factorization ℓ) ∣ a := (hℓ.pow_dvd_iff_le_factorization ha).mpr le_rfl
  have hle : ℓ ^ (a.factorization ℓ) ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hdvd
  exact (Nat.le_log_of_pow_le hℓ.one_lt hle).trans (Nat.log_mono_right haM)

private lemma not_dvd_aFactor_of_prime_dvd_den (lam : ℚ) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hden : ℓ ∣ lam.den) (j : ℕ) : ¬ (ℓ ∣ aFactor lam j) := by
  intro hdvd
  have hz : (ℓ : ℤ) ∣ zFactor lam j := Int.natCast_dvd.mpr hdvd
  have hq : (ℓ : ℤ) ∣ (lam.den : ℤ) * ((j : ℤ) + 1) :=
    dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hden) _
  have hnum_z : (ℓ : ℤ) ∣ lam.num := by
    have hsub : zFactor lam j - (lam.den : ℤ) * ((j : ℤ) + 1) = lam.num := by
      dsimp [zFactor]
      ring
    rw [← hsub]
    exact dvd_sub hz hq
  have hnum : ℓ ∣ lam.num.natAbs := Int.natCast_dvd.mp hnum_z
  have h1 : ℓ ∣ 1 := Nat.dvd_gcd hnum hden |>.trans (by rw [lam.reduced.gcd_eq_one])
  exact hℓ.not_dvd_one h1

private lemma zFactor_sub (lam : ℚ) {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    zFactor lam j₂ - zFactor lam j₁ = (lam.den : ℤ) * ((j₂ - j₁ : ℕ) : ℤ) := by
  dsimp [zFactor]
  have hcast : ((j₂ - j₁ : ℕ) : ℤ) = (j₂ : ℤ) - (j₁ : ℤ) := Int.ofNat_sub hle
  rw [hcast]
  ring

private lemma card_filter_dvd_aFactor_le (lam : ℚ) {ℓ e m : ℕ} (hℓ : ℓ.Prime)
    (hnot : ¬ (ℓ ∣ lam.den)) :
    ((Finset.range m).filter (fun j => ℓ ^ e ∣ aFactor lam j)).card ≤ m / ℓ ^ e + 1 := by
  let s := (Finset.range m).filter (fun j => ℓ ^ e ∣ aFactor lam j)
  let t := Finset.range (m / ℓ ^ e + 1)
  have hpow_pos : 0 < ℓ ^ e := pow_pos hℓ.pos e
  have hmaps : Set.MapsTo (fun j => j / ℓ ^ e) (s : Set ℕ) (t : Set ℕ) := by
    intro j hj
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
    rw [Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hj.1.le)
  have hinj : Set.InjOn (fun j => j / ℓ ^ e) (s : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ hdiv
    rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
    wlog hle : j₁ ≤ j₂ generalizing j₁ j₂
    · exact (this hj₂ hj₁ hdiv.symm (Nat.le_of_not_ge hle)).symm
    have hcop_l : Nat.Coprime ℓ lam.den := hℓ.coprime_iff_not_dvd.mpr hnot
    have hcop_pow : Nat.Coprime (ℓ ^ e) lam.den := hcop_l.pow_left e
    have hpow_dvd_z1 : ((ℓ ^ e : ℕ) : ℤ) ∣ zFactor lam j₁ := Int.natCast_dvd.mpr hj₁.2
    have hpow_dvd_z2 : ((ℓ ^ e : ℕ) : ℤ) ∣ zFactor lam j₂ := Int.natCast_dvd.mpr hj₂.2
    have hpow_dvd_diff : ((ℓ ^ e : ℕ) : ℤ) ∣ (lam.den : ℤ) * ((j₂ - j₁ : ℕ) : ℤ) := by
      rw [← zFactor_sub lam hle]
      exact dvd_sub hpow_dvd_z2 hpow_dvd_z1
    have hpow_dvd_mul : ℓ ^ e ∣ lam.den * (j₂ - j₁) := by
      exact_mod_cast hpow_dvd_diff
    have hpow_dvd_sub : ℓ ^ e ∣ j₂ - j₁ := hcop_pow.dvd_of_dvd_mul_left hpow_dvd_mul
    have hsub_lt : j₂ - j₁ < ℓ ^ e := by
      dsimp only at hdiv
      have h1 : j₁ = ℓ ^ e * (j₁ / ℓ ^ e) + j₁ % ℓ ^ e := (Nat.div_add_mod j₁ (ℓ ^ e)).symm
      have h2 : j₂ = ℓ ^ e * (j₂ / ℓ ^ e) + j₂ % ℓ ^ e := (Nat.div_add_mod j₂ (ℓ ^ e)).symm
      have hm1 : j₁ % ℓ ^ e < ℓ ^ e := Nat.mod_lt j₁ hpow_pos
      have hm2 : j₂ % ℓ ^ e < ℓ ^ e := Nat.mod_lt j₂ hpow_pos
      rw [hdiv] at h1
      have hm1_ge : 0 ≤ j₁ % ℓ ^ e := Nat.zero_le _
      have hlt : j₂ < j₁ + ℓ ^ e := by linarith [h1, h2, hm2, hm1_ge]
      omega
    have hsub_zero : j₂ - j₁ = 0 := Nat.eq_zero_of_dvd_of_lt hpow_dvd_sub hsub_lt
    omega
  have hle_card : s.card ≤ t.card := Finset.card_le_card_of_injOn (fun j => j / ℓ ^ e) hmaps hinj
  simpa [t, Finset.card_range] using hle_card

private lemma prod_aFactor_dvd_lcmUpto_mul_factorial (lam : ℚ)
    (hlam : ∀ m : ℕ, lam + 1 + (m : ℚ) ≠ 0) {m M : ℕ} (hmM : m ≤ M)
    (hbound : ∀ j < m, aFactor lam j ≤ M) :
    (∏ j ∈ Finset.range m, aFactor lam j) ∣ Nat.lcmUpto M * m.factorial := by
  have hD_pos : 0 < ∏ j ∈ Finset.range m, aFactor lam j := prod_aFactor_pos lam hlam m
  have hR_pos : 0 < Nat.lcmUpto M * m.factorial :=
    Nat.mul_pos (Nat.lcmUpto_pos M) (Nat.factorial_pos m)
  rw [← Nat.factorization_le_iff_dvd hD_pos.ne' hR_pos.ne']
  intro ℓ
  by_cases hℓ : ℓ.Prime
  · rw [Nat.factorization_prod_apply fun j _ => (aFactor_pos lam hlam j).ne',
      Nat.factorization_mul (Nat.lcmUpto_ne_zero M) (Nat.factorial_ne_zero m),
      Finsupp.coe_add, Pi.add_apply]
    by_cases hden : ℓ ∣ lam.den
    · have hzero : ∑ j ∈ Finset.range m, (aFactor lam j).factorization ℓ = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        exact Nat.factorization_eq_zero_of_not_dvd (not_dvd_aFactor_of_prime_dvd_den lam hℓ hden j)
      rw [hzero]
      exact Nat.zero_le _
    · have hterm : ∀ j ∈ Finset.range m,
          (aFactor lam j).factorization ℓ =
            ∑ e ∈ Finset.Ico 1 (Nat.log ℓ M + 1), if ℓ ^ e ∣ aFactor lam j then 1 else 0 := by
        intro j hj
        have hjlt : j < m := Finset.mem_range.mp hj
        have ha_ne : aFactor lam j ≠ 0 := (aFactor_pos lam hlam j).ne'
        have hlog : (aFactor lam j).factorization ℓ ≤ Nat.log ℓ M :=
          factorization_le_log_of_le ha_ne hℓ (hbound j hjlt)
        exact factorization_eq_sum_Ico_dvd ha_ne hℓ hlog
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      have hcard : ∀ e ∈ Finset.Ico 1 (Nat.log ℓ M + 1),
          (∑ j ∈ Finset.range m, if ℓ ^ e ∣ aFactor lam j then (1 : ℕ) else 0) ≤
            m / ℓ ^ e + 1 := by
        intro e _
        rw [Finset.sum_boole]
        simpa only [Nat.cast_id] using card_filter_dvd_aFactor_le lam hℓ hden
      have hsum_le :
          (∑ e ∈ Finset.Ico 1 (Nat.log ℓ M + 1),
              ∑ j ∈ Finset.range m, if ℓ ^ e ∣ aFactor lam j then (1 : ℕ) else 0) ≤
            ∑ e ∈ Finset.Ico 1 (Nat.log ℓ M + 1), (m / ℓ ^ e + 1) :=
        Finset.sum_le_sum hcard
      have hsplit :
          ∑ e ∈ Finset.Ico 1 (Nat.log ℓ M + 1), (m / ℓ ^ e + 1) =
            (∑ e ∈ Finset.Ico 1 (Nat.log ℓ M + 1), m / ℓ ^ e) + Nat.log ℓ M := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
        omega
      have hfac : m.factorial.factorization ℓ =
          ∑ e ∈ Finset.Ico 1 (Nat.log ℓ M + 1), m / ℓ ^ e :=
        Nat.factorization_factorial hℓ (Nat.lt_succ_of_le (Nat.log_mono_right hmM))
      have hlcm : (Nat.lcmUpto M).factorization ℓ = Nat.log ℓ M :=
        Nat.factorization_lcmUpto M hℓ
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hℓ]

private lemma factorial_le_two_pow_mul_factorial_prod (lam : ℚ)
    (hlam : ∀ m : ℕ, lam + 1 + (m : ℚ) ≠ 0) (m : ℕ) :
    m.factorial ≤ 2 ^ m * lam.num.natAbs.factorial * ∏ j ∈ Finset.range m, aFactor lam j := by
  by_cases hm : m ≤ lam.num.natAbs
  · have hfac : m.factorial ≤ lam.num.natAbs.factorial := Nat.factorial_le hm
    have h2 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    have hprod : 1 ≤ ∏ j ∈ Finset.range m, aFactor lam j := prod_aFactor_pos lam hlam m
    calc
      m.factorial ≤ lam.num.natAbs.factorial := hfac
      _ = 1 * lam.num.natAbs.factorial * 1 := by ring
      _ ≤ 2 ^ m * lam.num.natAbs.factorial * ∏ j ∈ Finset.range m, aFactor lam j := by
          exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h2) hprod
  · replace hm : lam.num.natAbs ≤ m := Nat.le_of_not_ge hm
    let p : ℕ := lam.num.natAbs
    have hsplit :
        ∏ j ∈ Finset.range m, aFactor lam j =
          (∏ j ∈ Finset.range p, aFactor lam j) *
            (∏ i ∈ Finset.range (m - p), aFactor lam (p + i)) := by
      have hm_eq : m = p + (m - p) := (Nat.add_sub_of_le hm).symm
      conv_lhs => rw [hm_eq, Finset.prod_range_add]
    have htail_ge : (m - p).factorial ≤ ∏ i ∈ Finset.range (m - p), aFactor lam (p + i) := by
      have hfac_prod : (m - p).factorial = ∏ i ∈ Finset.range (m - p), (i + 1) := by
        clear hm hsplit
        induction (m - p) with
        | zero => simp
        | succ k ih =>
          rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]
          ring
      rw [hfac_prod]
      refine Finset.prod_le_prod fun i _ => ?_
      have hden_ge1 : (1 : ℤ) ≤ (lam.den : ℤ) := by exact_mod_cast lam.pos
      have hj_pos : (0 : ℤ) ≤ (p : ℤ) + (i : ℤ) + 1 := by positivity
      have hden_mul : (p : ℤ) + (i : ℤ) + 1 ≤ (lam.den : ℤ) * ((p : ℤ) + (i : ℤ) + 1) := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right hden_ge1 hj_pos
      have hnum_ge : -(p : ℤ) ≤ lam.num := neg_le_of_abs_le (by
        have h : |lam.num| = (p : ℤ) := Int.abs_eq_natAbs lam.num
        rw [h])
      have hz_ge : ((i + 1 : ℕ) : ℤ) ≤ zFactor lam (p + i) := by
        dsimp [zFactor]
        linarith [hden_mul, hnum_ge]
      have hz_nonneg : 0 ≤ zFactor lam (p + i) := by
        have hi1 : (0 : ℤ) ≤ ((i + 1 : ℕ) : ℤ) := by positivity
        exact hi1.trans hz_ge
      have habs_eq : (aFactor lam (p + i) : ℤ) = zFactor lam (p + i) := by
        dsimp [aFactor]
        exact Int.natAbs_of_nonneg hz_nonneg
      exact_mod_cast hz_ge.trans_eq habs_eq.symm
    have hhead_ge : 1 ≤ ∏ j ∈ Finset.range p, aFactor lam j := prod_aFactor_pos lam hlam p
    have hprod_ge : (m - p).factorial ≤ ∏ j ∈ Finset.range m, aFactor lam j := by
      rw [hsplit]
      calc
        (m - p).factorial = 1 * (m - p).factorial := (one_mul _).symm
        _ ≤ (∏ j ∈ Finset.range p, aFactor lam j) *
              (∏ i ∈ Finset.range (m - p), aFactor lam (p + i)) :=
            Nat.mul_le_mul hhead_ge htail_ge
    have hchoose : m.factorial = m.choose p * p.factorial * (m - p).factorial :=
      (Nat.choose_mul_factorial_mul_factorial hm).symm
    have hchoose_le : m.choose p ≤ 2 ^ m := Nat.choose_le_two_pow m p
    calc
      m.factorial = m.choose p * p.factorial * (m - p).factorial := hchoose
      _ ≤ 2 ^ m * p.factorial * ∏ j ∈ Finset.range m, aFactor lam j :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hchoose_le) hprod_ge

private lemma natAbs_prod_zFactor (lam : ℚ) (m : ℕ) :
    (∏ j ∈ Finset.range m, zFactor lam j).natAbs = ∏ j ∈ Finset.range m, aFactor lam j := by
  dsimp [aFactor]
  induction m with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Int.natAbs_mul, ih]

private lemma isEFunQ_kesselPS_succ_margin (lam : ℚ) (hlam : ∀ m : ℕ, lam + 1 + (m : ℚ) ≠ 0) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ C ^ (n + 1) ∧
      ∀ k ≤ n + 1, ∃ z : ℤ,
        (d : ℚ) * ((k.factorial : ℚ) * PowerSeries.coeff k (kesselPS lam)) = z ∧
          |z| ≤ (C : ℤ) ^ (n + 1) := by
  let p : ℕ := lam.num.natAbs
  let q : ℕ := lam.den
  let C : ℕ := 8 * q * 220 ^ p * 220 ^ q * p.factorial
  have hC_pos : 0 < C :=
    Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) lam.pos) (by positivity))
        (by positivity))
      (Nat.factorial_pos p)
  refine ⟨C, hC_pos, fun n => ?_⟩
  let M : ℕ := p + q * (n + 1)
  let L : ℕ := Nat.lcmUpto M
  let d : ℕ := 4 ^ (n + 1) * L
  have hL_pos : 0 < L := Nat.lcmUpto_pos M
  have hd_pos : 0 < d := Nat.mul_pos (by positivity) hL_pos
  have hL_le : L ≤ 220 ^ p * (220 ^ q) ^ (n + 1) := by
    have hreal : (L : ℝ) ≤ (220 : ℝ) ^ M := lcmUpto_le_220_pow M
    have hnat : L ≤ 220 ^ M := by exact_mod_cast hreal
    simpa [M, pow_add, pow_mul] using hnat
  have h220p_pow : 220 ^ p ≤ (220 ^ p) ^ (n + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero n) (220 ^ p)
  have hL_le_pow : L ≤ (220 ^ p * 220 ^ q) ^ (n + 1) := by
    calc
      L ≤ 220 ^ p * (220 ^ q) ^ (n + 1) := hL_le
      _ ≤ (220 ^ p) ^ (n + 1) * (220 ^ q) ^ (n + 1) := Nat.mul_le_mul_right _ h220p_pow
      _ = (220 ^ p * 220 ^ q) ^ (n + 1) := (mul_pow _ _ (n + 1)).symm
  have hd_le : d ≤ C ^ (n + 1) := by
    have hq1 : 1 ≤ q := lam.pos
    have hpf1 : 1 ≤ p.factorial := Nat.factorial_pos p
    have hbase : 4 * (220 ^ p * 220 ^ q) ≤ C := by
      dsimp [C]
      calc
        4 * (220 ^ p * 220 ^ q) = 4 * 1 * 220 ^ p * 220 ^ q * 1 := by ring
        _ ≤ 8 * q * 220 ^ p * 220 ^ q * p.factorial := by gcongr; norm_num
    calc
      d = 4 ^ (n + 1) * L := rfl
      _ ≤ 4 ^ (n + 1) * (220 ^ p * 220 ^ q) ^ (n + 1) := Nat.mul_le_mul_left _ hL_le_pow
      _ = (4 * (220 ^ p * 220 ^ q)) ^ (n + 1) := (mul_pow _ _ (n + 1)).symm
      _ ≤ C ^ (n + 1) := Nat.pow_le_pow_left hbase (n + 1)
  refine ⟨d, hd_pos, hd_le, fun k hk => ?_⟩
  by_cases hk_even : Even k
  · rcases hk_even with ⟨m, hm⟩
    have hk_eq : k = 2 * m := by omega
    have hm_le : m ≤ n + 1 := by omega
    have hdiv : k / 2 = m := by omega
    have hev : Even k := ⟨m, hm⟩
    have hmM : m ≤ M := by
      have hq1 : 1 ≤ q := lam.pos
      have h1 : n + 1 ≤ q * (n + 1) := by simpa [one_mul] using Nat.mul_le_mul_right (n + 1) hq1
      dsimp [M]
      omega
    have hbound : ∀ j < m, aFactor lam j ≤ M := fun j hj =>
      aFactor_le_bound lam (lt_of_lt_of_le hj hm_le)
    have hdvd_nat : (∏ j ∈ Finset.range m, aFactor lam j) ∣ L * m.factorial :=
      prod_aFactor_dvd_lcmUpto_mul_factorial lam hlam hmM hbound
    let Zprod : ℤ := ∏ j ∈ Finset.range m, zFactor lam j
    have hZprod_abs : Zprod.natAbs = ∏ j ∈ Finset.range m, aFactor lam j :=
      natAbs_prod_zFactor lam m
    have hZprod_ne : Zprod ≠ 0 := by
      intro hz
      have h0 : Zprod.natAbs = 0 := by rw [hz, Int.natAbs_zero]
      rw [hZprod_abs] at h0
      exact (prod_aFactor_pos lam hlam m).ne' h0
    have hdvd_int : Zprod ∣ ((L * m.factorial : ℕ) : ℤ) := by
      rw [← Int.natAbs_dvd_natAbs, hZprod_abs, Int.natAbs_natCast]
      exact hdvd_nat
    let w : ℤ := ((L * m.factorial : ℕ) : ℤ) / Zprod
    have hw_mul : w * Zprod = ((L * m.factorial : ℕ) : ℤ) := Int.ediv_mul_cancel hdvd_int
    let z : ℤ := (-1 : ℤ) ^ m * (4 : ℤ) ^ (n + 1 - m) * ((2 * m).choose m : ℤ) * (q : ℤ) ^ m * w
    refine ⟨z, ?_, ?_⟩
    · simp only [kesselPS, PowerSeries.coeff_mk, hev, ↓reduceIte, hdiv]
      have hprod_rat :
          ∏ j ∈ Finset.range m, (lam + 1 + (j : ℚ)) = (Zprod : ℚ) / (q : ℚ) ^ m := by
        have h1 : ∏ j ∈ Finset.range m, (lam + 1 + (j : ℚ)) =
            ∏ j ∈ Finset.range m, ((zFactor lam j : ℚ) / (q : ℚ)) := by
          refine Finset.prod_congr rfl fun j _ => lam_shift_eq_zFactor_div lam j
        rw [h1, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
        congr 1
        dsimp [Zprod]
        push_cast
        rfl
      have hbinom : ((2 * m).factorial : ℚ) = ((2 * m).choose m : ℚ) * (m.factorial : ℚ) ^ 2 := by
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
        rw [show 2 * m - m = m by omega] at h
        exact_mod_cast (show (2 * m).factorial = (2 * m).choose m * m.factorial ^ 2 by
          rw [← h, sq]; ring)
      have hpow4 : (4 : ℚ) ^ (n + 1) = (4 : ℚ) ^ (n + 1 - m) * (4 : ℚ) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hm_le]
      have hw_rat : (w : ℚ) * (Zprod : ℚ) = (L : ℚ) * (m.factorial : ℚ) := by
        exact_mod_cast hw_mul
      have hmf_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h4m_ne : (4 : ℚ) ^ m ≠ 0 := by positivity
      have hqm_ne : (q : ℚ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr lam.den_nz)
      have hZ_ne : (Zprod : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hZprod_ne
      have hprod_ne : (∏ j ∈ Finset.range m, (lam + 1 + (j : ℚ))) ≠ 0 :=
        prod_shift_ne_zero lam hlam m
      dsimp [d, z]
      rw [hk_eq, hbinom]
      push_cast
      rw [hpow4, hprod_rat]
      field_simp [hmf_ne, h4m_ne, hqm_ne, hZ_ne, hprod_ne]
      calc
        (L : ℚ) * ((2 * m).choose m : ℚ) * (m.factorial : ℚ)
            = ((2 * m).choose m : ℚ) * ((L : ℚ) * (m.factorial : ℚ)) := by ring
        _ = ((2 * m).choose m : ℚ) * ((w : ℚ) * (Zprod : ℚ)) := by rw [hw_rat]
        _ = ((2 * m).choose m : ℚ) * (Zprod : ℚ) * (w : ℚ) := by ring
    · have hw_abs : w.natAbs = (L * m.factorial) / Zprod.natAbs := by
        have hmul_abs : w.natAbs * Zprod.natAbs = L * m.factorial := by
          rw [← Int.natAbs_mul, hw_mul, Int.natAbs_natCast]
        have hpos_z : 0 < Zprod.natAbs := Int.natAbs_pos.mpr hZprod_ne
        rw [← hmul_abs, Nat.mul_div_cancel _ hpos_z]
      have hfac_bound : m.factorial ≤ 2 ^ m * p.factorial * Zprod.natAbs := by
        rw [hZprod_abs]
        exact factorial_le_two_pow_mul_factorial_prod lam hlam m
      have hw_le : w.natAbs ≤ L * 2 ^ m * p.factorial := by
        rw [hw_abs]
        refine Nat.div_le_of_le_mul ?_
        calc
          L * m.factorial ≤ L * (2 ^ m * p.factorial * Zprod.natAbs) :=
            Nat.mul_le_mul_left L hfac_bound
          _ = Zprod.natAbs * (L * 2 ^ m * p.factorial) := by ring
      have hchoose_le : (2 * m).choose m ≤ 4 ^ m := by
        calc
          (2 * m).choose m ≤ 2 ^ (2 * m) := Nat.choose_le_two_pow (2 * m) m
          _ = 4 ^ m := by rw [pow_mul]; norm_num
      have h4_le : 4 ^ (n + 1 - m) * (2 * m).choose m ≤ 4 ^ (n + 1) := by
        calc
          4 ^ (n + 1 - m) * (2 * m).choose m ≤ 4 ^ (n + 1 - m) * 4 ^ m :=
            Nat.mul_le_mul_left _ hchoose_le
          _ = 4 ^ (n + 1) := by rw [← pow_add, Nat.sub_add_cancel hm_le]
      have hq_le : q ^ m ≤ q ^ (n + 1) := Nat.pow_le_pow_right lam.pos hm_le
      have h2_le : 2 ^ m ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) hm_le
      have hpf_le : p.factorial ≤ p.factorial ^ (n + 1) :=
        Nat.le_self_pow (Nat.succ_ne_zero n) p.factorial
      have hnat_le :
          4 ^ (n + 1 - m) * (2 * m).choose m * q ^ m * w.natAbs ≤ C ^ (n + 1) := by
        calc
          4 ^ (n + 1 - m) * (2 * m).choose m * q ^ m * w.natAbs
              ≤ 4 ^ (n + 1) * q ^ (n + 1) * (L * 2 ^ m * p.factorial) :=
            Nat.mul_le_mul (Nat.mul_le_mul h4_le hq_le) hw_le
          _ ≤ 4 ^ (n + 1) * q ^ (n + 1) *
                ((220 ^ p * 220 ^ q) ^ (n + 1) * 2 ^ (n + 1) * p.factorial ^ (n + 1)) := by
            gcongr
          _ = (8 * q * 220 ^ p * 220 ^ q * p.factorial) ^ (n + 1) := by
            rw [show (8 * q * 220 ^ p * 220 ^ q * p.factorial) =
                4 * q * ((220 ^ p * 220 ^ q) * 2 * p.factorial) by ring]
            simp only [mul_pow]
      have hz_abs : |z| = ((4 ^ (n + 1 - m) * (2 * m).choose m * q ^ m * w.natAbs : ℕ) : ℤ) := by
        dsimp [z]
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_pow, show |(4 : ℤ)| = 4 by decide, abs_pow, Int.abs_natCast, Int.abs_natCast]
        push_cast
        rw [Int.abs_eq_natAbs]
      rw [hz_abs]
      exact_mod_cast hnat_le
  · refine ⟨0, ?_, by simp⟩
    simp [kesselPS, hk_even]

/-- Both components of `kesselG lam = (K_lam, K_lam')` satisfy the strict rational
`E`-function growth bound whenever `lam + 1 + m ≠ 0` for all `m : ℕ`. -/
theorem isEFunQ_kesselG (lam : ℚ) (hlam : ∀ m : ℕ, lam + 1 + (m : ℚ) ≠ 0) (i : Fin 2) :
    IsEFunQ (kesselG lam i) := by
  obtain ⟨C, _, hC⟩ := isEFunQ_kesselPS_succ_margin lam hlam
  refine ⟨C, fun n => ?_⟩
  obtain ⟨d, hdpos, hdle, hz⟩ := hC n
  refine ⟨d, hdpos, hdle, fun k hk => ?_⟩
  fin_cases i
  · exact hz k (by omega)
  · have hcoeff : (k.factorial : ℚ) * PowerSeries.coeff k (PowerSeries.derivative (kesselPS lam)) =
        ((k + 1).factorial : ℚ) * PowerSeries.coeff (k + 1) (kesselPS lam) := by
      rw [PowerSeries.coeff_derivative, Nat.factorial_succ]
      push_cast
      ring
    change ∃ z : ℤ, (d : ℚ) * ((k.factorial : ℚ) *
        PowerSeries.coeff k (PowerSeries.derivative (kesselPS lam))) = z ∧ |z| ≤ (C : ℤ) ^ (n + 1)
    rw [hcoeff]
    exact hz (k + 1) (by omega)

/- ## Section 3: Complex Bessel-Ratio Bridge -/

private lemma kesselPS_zero_eq_besselJ0PS : kesselPS 0 = besselJ0PS := by
  ext k
  by_cases hk : Even k
  · simp only [kesselPS, besselJ0PS, PowerSeries.coeff_mk, hk, ↓reduceIte]
    have hprod : ∏ j ∈ Finset.range (k / 2), ((0 : ℚ) + 1 + (j : ℚ)) = ((k / 2).factorial : ℚ) := by
      clear hk
      induction (k / 2) with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
        push_cast
        ring
    rw [hprod]
    ring
  · simp [kesselPS, besselJ0PS, hk]

/-- Evaluation of `kesselPS 0` at `z : ℂ` equals `Complex.besselJ 0 z`. -/
theorem kesselC_zero_eq_besselJ0 (z : ℂ) : kesselC 0 z = Complex.besselJ 0 z := by
  unfold kesselC
  rw [kesselPS_zero_eq_besselJ0PS]
  exact evalC_bG_zero z

/-- Evaluation of `PowerSeries.derivative (kesselPS 0)` at `z : ℂ` equals `-Complex.besselJ 1 z`. -/
theorem kesselDerivC_zero_eq_neg_besselJ1 (z : ℂ) :
    kesselDerivC 0 z = -Complex.besselJ 1 z := by
  unfold kesselDerivC
  rw [kesselPS_zero_eq_besselJ0PS]
  exact evalC_bG_one z

private lemma gamma_add_nat_eq_prod_mul (s : ℂ) (hs : ∀ m : ℕ, s + (m : ℂ) ≠ 0) (m : ℕ) :
    Complex.Gamma (s + (m : ℂ)) = (∏ j ∈ Finset.range m, (s + (j : ℂ))) * Complex.Gamma s := by
  induction m with
  | zero => simp
  | succ m ih =>
    have harg : s + ((m + 1 : ℕ) : ℂ) = (s + (m : ℂ)) + 1 := by
      push_cast
      ring
    rw [harg, Complex.Gamma_add_one _ (hs m), ih, Finset.prod_range_succ]
    ring

private lemma gamma_rat_add_one_ne_zero (lam : ℚ) (hlam : ∀ m : ℕ, lam + 1 + (m : ℚ) ≠ 0) :
    Complex.Gamma ((lam : ℂ) + 1) ≠ 0 := by
  refine Complex.Gamma_ne_zero fun m hm => ?_
  have heq : ((lam + 1 + (m : ℚ) : ℚ) : ℂ) = 0 := by
    push_cast
    rw [hm]
    ring
  exact hlam m (Rat.cast_injective heq)

/-- Complex Bessel identity `J_lam(z) = (z / 2)^lam / Gamma(lam + 1) * K_lam(z)` for every
rational `lam` not equal to a negative integer. -/
theorem besselJ_eq_kesselC (lam : ℚ) (hlam : ∀ m : ℕ, lam + 1 + (m : ℚ) ≠ 0) (z : ℂ) :
    Complex.besselJ (lam : ℂ) z =
      (z / 2) ^ (lam : ℂ) * (Complex.Gamma ((lam : ℂ) + 1))⁻¹ * kesselC lam z := by
  unfold kesselC evalC
  have hsupp : Function.support
      (fun k : ℕ => ((PowerSeries.coeff k (kesselPS lam) : ℚ) : ℂ) * z ^ k) ⊆
      Set.range (fun k : ℕ => 2 * k) := fun k hk => by
    by_contra hnot
    exact hk (by
      simp [kesselPS, show ¬ Even k by rintro ⟨m, hm⟩; exact hnot ⟨m, by dsimp; omega⟩])
  rw [← Function.Injective.tsum_eq (fun a b (h : 2 * a = 2 * b) => by omega) hsupp]
  rw [Complex.besselJ_def]
  simp only [Complex.regularizedHGFun, Complex.regularizedHGFunSeries,
    FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  rw [mul_assoc]
  refine congrArg ((z / 2) ^ (lam : ℂ) * ·) ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have hev : Even (2 * m) := ⟨m, by omega⟩
  have hdiv : (2 * m) / 2 = m := by omega
  simp only [kesselPS, PowerSeries.coeff_mk, hev, ↓reduceIte, hdiv]
  simp only [Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton, one_div]
  have hs : ∀ j : ℕ, ((lam : ℂ) + 1) + (j : ℂ) ≠ 0 := by
    intro j hj
    have heq : ((lam + 1 + (j : ℚ) : ℚ) : ℂ) = 0 := by
      push_cast
      exact hj
    exact hlam j (Rat.cast_injective heq)
  rw [gamma_add_nat_eq_prod_mul ((lam : ℂ) + 1) hs m]
  have hgam_ne : Complex.Gamma ((lam : ℂ) + 1) ≠ 0 := gamma_rat_add_one_ne_zero lam hlam
  have hmf_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h4m_ne : (4 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hprod_ne : (∏ j ∈ Finset.range m, ((lam : ℂ) + 1 + (j : ℂ))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact hs j
  push_cast
  rw [show -((z / 2) ^ 2) = (-1 : ℂ) * (z ^ 2) / 4 by ring, mul_div_assoc, mul_pow,
    div_pow, pow_mul z 2 m]
  field_simp [hgam_ne, hmf_ne, h4m_ne, hprod_ne]

private lemma kesselDerivC_eq_neg_mul_kesselC_add_one (lam : ℚ)
    (hlam : ∀ m : ℕ, lam + 1 + (m : ℚ) ≠ 0) (z : ℂ) :
    kesselDerivC lam z = -(z / 2) * ((lam : ℂ) + 1)⁻¹ * kesselC (lam + 1) z := by
  unfold kesselDerivC kesselC evalC
  have hsupp1 : Function.support
      (fun k : ℕ => ((PowerSeries.coeff k (PowerSeries.derivative (kesselPS lam)) : ℚ) : ℂ) * z ^ k) ⊆
      Set.range (fun m : ℕ => 2 * m + 1) := fun k hk => by
    by_contra hnot
    exact hk (by
      simp [PowerSeries.coeff_derivative, kesselPS,
        show ¬ Even (k + 1) by rintro ⟨m, hm⟩; exact hnot ⟨m - 1, by dsimp; omega⟩])
  have hsupp2 : Function.support
      (fun k : ℕ => ((PowerSeries.coeff k (kesselPS (lam + 1)) : ℚ) : ℂ) * z ^ k) ⊆
      Set.range (fun m : ℕ => 2 * m) := fun k hk => by
    by_contra hnot
    exact hk (by
      simp [kesselPS, show ¬ Even k by rintro ⟨m, hm⟩; exact hnot ⟨m, by dsimp; omega⟩])
  rw [← Function.Injective.tsum_eq (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega) hsupp1,
    ← Function.Injective.tsum_eq (fun a b (h : 2 * a = 2 * b) => by omega) hsupp2,
    ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have hev1 : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
  have hev2 : Even (2 * m) := ⟨m, by omega⟩
  have hdiv1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have hdiv2 : (2 * m) / 2 = m := by omega
  rw [PowerSeries.coeff_derivative]
  simp only [kesselPS, PowerSeries.coeff_mk, hev1, hev2, ↓reduceIte, hdiv1, hdiv2]
  have hfac : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hprod :
      ∏ j ∈ Finset.range (m + 1), (lam + 1 + (j : ℚ)) =
        (∏ j ∈ Finset.range m, (lam + 1 + 1 + (j : ℚ))) * (lam + 1) := by
    rw [Finset.prod_range_succ']
    have hshift :
        ∏ k ∈ Finset.range m, (lam + 1 + ((k + 1 : ℕ) : ℚ)) =
          ∏ j ∈ Finset.range m, (lam + 1 + 1 + (j : ℚ)) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [hshift]
    simp only [Nat.cast_zero, add_zero]
  have hlam0 : (lam : ℂ) + 1 ≠ 0 := by
    have h := hlam 0
    simp only [Nat.cast_zero, add_zero] at h
    exact_mod_cast h
  have hm1_ne : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
  have hmf_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h4m_ne : (4 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hprod_ne : (∏ j ∈ Finset.range m, ((lam : ℂ) + 1 + 1 + (j : ℂ))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    have h := hlam (j + 1)
    have heq : (lam : ℂ) + 1 + 1 + (j : ℂ) = ((lam + 1 + ((j + 1 : ℕ) : ℚ) : ℚ) : ℂ) := by
      push_cast
      ring
    rw [heq]
    exact_mod_cast h
  rw [hfac, hprod, pow_succ (-1 : ℚ) m, pow_succ (4 : ℚ) m]
  push_cast
  rw [show (2 * (m : ℂ) + 1 + 1) = 2 * ((m : ℂ) + 1) by ring, pow_succ' z (2 * m)]
  field_simp [hlam0, hm1_ne, hmf_ne, h4m_ne, hprod_ne]
  ring

/-- Ratio identity `J_{lam + 1}(z) / J_lam(z) = -K_lam'(z) / K_lam(z)` for every `z ≠ 0` and
every rational `lam` avoiding negative integers. -/
theorem besselJ_ratio_eq_neg_kessel_ratio (lam : ℚ) (hlam : ∀ m : ℕ, lam + 1 + (m : ℚ) ≠ 0)
    (z : ℂ) (hz : z ≠ 0) :
    Complex.besselJ ((lam : ℂ) + 1) z / Complex.besselJ (lam : ℂ) z =
      -kesselDerivC lam z / kesselC lam z := by
  have hlam1 : ∀ m : ℕ, (lam + 1) + 1 + (m : ℚ) ≠ 0 := by
    intro m
    have h : (lam + 1) + 1 + (m : ℚ) = lam + 1 + ((m + 1 : ℕ) : ℚ) := by
      push_cast
      ring
    rw [h]
    exact hlam (m + 1)
  have hJ0 := besselJ_eq_kesselC lam hlam z
  have hJ1 := besselJ_eq_kesselC (lam + 1) hlam1 z
  have hz2_ne : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hcpow_ne : (z / 2) ^ (lam : ℂ) ≠ 0 := (Complex.cpow_ne_zero_iff).mpr (Or.inl hz2_ne)
  have hgam_ne : Complex.Gamma ((lam : ℂ) + 1) ≠ 0 := gamma_rat_add_one_ne_zero lam hlam
  have hc_ne : (z / 2) ^ (lam : ℂ) * (Complex.Gamma ((lam : ℂ) + 1))⁻¹ ≠ 0 :=
    mul_ne_zero hcpow_ne (inv_ne_zero hgam_ne)
  have hlam0 : (lam : ℂ) + 1 ≠ 0 := by
    have h := hlam 0
    simp only [Nat.cast_zero, add_zero] at h
    exact_mod_cast h
  have hcpow_succ : (z / 2) ^ ((lam : ℂ) + 1) = (z / 2) ^ (lam : ℂ) * (z / 2) := by
    rw [Complex.cpow_add _ _ hz2_ne, Complex.cpow_one]
  have hgam_succ : Complex.Gamma (((lam : ℂ) + 1) + 1) =
      ((lam : ℂ) + 1) * Complex.Gamma ((lam : ℂ) + 1) :=
    Complex.Gamma_add_one _ hlam0
  have hJ1_eq : Complex.besselJ ((lam : ℂ) + 1) z =
      ((z / 2) ^ (lam : ℂ) * (Complex.Gamma ((lam : ℂ) + 1))⁻¹) * (-kesselDerivC lam z) := by
    have hcast : ((lam + 1 : ℚ) : ℂ) = (lam : ℂ) + 1 := by push_cast; rfl
    rw [← hcast, hJ1, hcast, hcpow_succ, hgam_succ,
      kesselDerivC_eq_neg_mul_kesselC_add_one lam hlam z]
    rw [mul_inv]
    ring
  rw [hJ1_eq, hJ0, mul_div_mul_left _ _ hc_ne]

/- ## Section 4: O3 Sharpness Control at `lam = 1 / 2` -/

private lemma kessel_half_ne_neg_int (m : ℕ) : (1 / 2 : ℚ) + 1 + (m : ℚ) ≠ 0 := by
  positivity

private lemma kessel_half_denom_eq_factorial (m : ℕ) :
    (m.factorial : ℚ) * (∏ j ∈ Finset.range m, ((1 / 2 : ℚ) + 1 + (j : ℚ))) * (4 : ℚ) ^ m =
      ((2 * m + 1).factorial : ℚ) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.factorial_succ, Finset.prod_range_succ, pow_succ]
    have hfac2 : ((2 * (m + 1) + 1).factorial : ℚ) =
        ((2 * (m : ℚ) + 3) * (2 * (m : ℚ) + 2)) * ((2 * m + 1).factorial : ℚ) := by
      have h1 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [hfac2, ← ih]
    push_cast
    ring

private lemma kesselPS_half_coeff (k : ℕ) :
    PowerSeries.coeff k (kesselPS (1 / 2)) =
      if Even k then (-1 : ℚ) ^ (k / 2) / (((k + 1).factorial : ℚ)) else 0 := by
  by_cases hk : Even k
  · rcases hk with ⟨m, hm⟩
    have hk_eq : k = 2 * m := by omega
    have hdiv : k / 2 = m := by omega
    have hev : Even k := ⟨m, hm⟩
    rw [kesselPS, PowerSeries.coeff_mk, ite_eq_left hev, ite_eq_left hev, hdiv]
    dsimp only
    rw [kessel_half_denom_eq_factorial m, hk_eq]
  · rw [kesselPS, PowerSeries.coeff_mk, ite_eq_right hk, ite_eq_right hk]

/-- O3 sharpness identity: `z * K_{1/2}(z) = sin z` for all `z : ℂ`. -/
theorem o3_kessel_half_eq_sinc (z : ℂ) : z * kesselC (1 / 2) z = Complex.sin z := by
  unfold kesselC evalC
  have hsupp : Function.support
      (fun k : ℕ => ((PowerSeries.coeff k (kesselPS (1 / 2)) : ℚ) : ℂ) * z ^ k) ⊆
      Set.range (fun m : ℕ => 2 * m) := fun k hk => by
    by_contra hnot
    have hodd : ¬ Even k := by
      rintro ⟨m, hm⟩
      exact hnot ⟨m, by dsimp; omega⟩
    exact hk (by dsimp only; rw [kesselPS_half_coeff k, ite_eq_right hodd]; simp)
  rw [← Function.Injective.tsum_eq (fun a b (h : 2 * a = 2 * b) => by omega) hsupp,
    ← tsum_mul_left, ← (Complex.hasSum_sin z).tsum_eq]
  refine tsum_congr fun m => ?_
  have hev : Even (2 * m) := ⟨m, by omega⟩
  rw [kesselPS_half_coeff (2 * m), ite_eq_left hev, show (2 * m) / 2 = m by omega]
  push_cast
  rw [pow_succ']
  ring

private lemma o3_kessel_half_deriv_eq_cos (z : ℂ) :
    z * kesselDerivC (1 / 2) z + kesselC (1 / 2) z = Complex.cos z := by
  let F : PowerSeries ℚ :=
    ((Polynomial.X : Polynomial ℚ) : PowerSeries ℚ) * PowerSeries.derivative (kesselPS (1 / 2)) +
      kesselPS (1 / 2)
  have hF_coeff : ∀ k : ℕ, PowerSeries.coeff k F =
      if Even k then (-1 : ℚ) ^ (k / 2) / (k.factorial : ℚ) else 0 := by
    intro k
    dsimp [F]
    rw [map_add]
    cases k with
    | zero =>
      rw [Polynomial.coe_X, PowerSeries.coeff_zero_X_mul, zero_add, kesselPS_half_coeff 0]
      norm_num
    | succ k =>
      rw [Polynomial.coe_X, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      by_cases hk : Even (k + 1)
      · rw [kesselPS_half_coeff (k + 1), ite_eq_left hk, ite_eq_left hk]
        have hfac : ((k + 1 + 1).factorial : ℚ) = ((k : ℚ) + 2) * ((k + 1).factorial : ℚ) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
        have hfac_ne : ((k + 1).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
        have hk2_ne : (k : ℚ) + 2 ≠ 0 := by positivity
        rw [hfac]
        field_simp [hfac_ne, hk2_ne]
        ring
      · rw [kesselPS_half_coeff (k + 1), ite_eq_right hk, ite_eq_right hk]
        ring
  have hefun0 : IsEFunQ (kesselPS (1 / 2)) := isEFunQ_kesselG (1 / 2) kessel_half_ne_neg_int 0
  have hefun1 : IsEFunQ (PowerSeries.derivative (kesselPS (1 / 2))) :=
    isEFunQ_kesselG (1 / 2) kessel_half_ne_neg_int 1
  have hefunX : IsEFunQ ((Polynomial.X : Polynomial ℚ) : PowerSeries ℚ) :=
    PiTower.Round8EFunAlgebra.isEFunQ_coe Polynomial.X
  have heval : evalC F z = z * kesselDerivC (1 / 2) z + kesselC (1 / 2) z := by
    dsimp [F, kesselDerivC, kesselC]
    rw [evalC_add (hefunX.mul hefun1) hefun0 z, evalC_mul hefunX hefun1 z, evalC_coe]
    simp
  rw [← heval]
  unfold evalC
  have hsupp : Function.support
      (fun k : ℕ => ((PowerSeries.coeff k F : ℚ) : ℂ) * z ^ k) ⊆
      Set.range (fun m : ℕ => 2 * m) := fun k hk => by
    by_contra hnot
    have hodd : ¬ Even k := by
      rintro ⟨m, hm⟩
      exact hnot ⟨m, by dsimp; omega⟩
    exact hk (by dsimp only; rw [hF_coeff k, ite_eq_right hodd]; simp)
  rw [← Function.Injective.tsum_eq (fun a b (h : 2 * a = 2 * b) => by omega) hsupp,
    ← (Complex.hasSum_cos z).tsum_eq]
  refine tsum_congr fun m => ?_
  have hev : Even (2 * m) := ⟨m, by omega⟩
  rw [hF_coeff (2 * m), ite_eq_left hev, show (2 * m) / 2 = m by omega]
  push_cast
  ring

/-- O3 sharpness Pythagorean relation:
`z^2 * K_{1/2}(z)^2 + (z * K_{1/2}'(z) + K_{1/2}(z))^2 = 1` for all `z : ℂ`. -/
theorem o3_kessel_half_pythagorean (z : ℂ) :
    z ^ 2 * (kesselC (1 / 2) z) ^ 2 + (z * kesselDerivC (1 / 2) z + kesselC (1 / 2) z) ^ 2 = 1 := by
  have h1 : z ^ 2 * (kesselC (1 / 2) z) ^ 2 = Complex.sin z ^ 2 := by
    rw [← mul_pow, o3_kessel_half_eq_sinc z]
  have h2 : (z * kesselDerivC (1 / 2) z + kesselC (1 / 2) z) ^ 2 = Complex.cos z ^ 2 := by
    rw [o3_kessel_half_deriv_eq_cos z]
  rw [h1, h2, Complex.sin_sq_add_cos_sq]

/-- O3 sharpness control: for every algebraic `α : ℂ`, `K_{1/2}(α)` and `K_{1/2}'(α)` are
algebraically dependent over `ℚ`, demonstrating that Siegel's half-integer exclusion is necessary. -/
theorem o3_kessel_half_algDependent (α : ℂ) (hα : IsAlgebraic ℚ α) :
    ¬ AlgebraicIndependent ℚ
      (Matrix.vecCons (kesselC (1 / 2) α)
        (Matrix.vecCons (kesselDerivC (1 / 2) α) Matrix.vecEmpty)) := by
  intro hind
  let S := Subalgebra.algebraicClosure ℚ ℂ
  let αS : S := ⟨α, hα⟩
  let P : MvPolynomial (Fin 2) S :=
    MvPolynomial.C αS ^ 2 * MvPolynomial.X 0 ^ 2 +
      (MvPolynomial.C αS * MvPolynomial.X 1 + MvPolynomial.X 0) ^ 2 - 1
  have hS_ind := (algebraicIndependent_iff.mp hind.subalgebraAlgebraicClosure) P
  have haeval : MvPolynomial.aeval
      (Matrix.vecCons (kesselC (1 / 2) α)
        (Matrix.vecCons (kesselDerivC (1 / 2) α) Matrix.vecEmpty)) P = 0 := by
    simp only [P, map_sub, map_add, map_mul, map_pow, map_one,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    change α ^ 2 * (kesselC (1 / 2) α) ^ 2 +
        (α * kesselDerivC (1 / 2) α + kesselC (1 / 2) α) ^ 2 - 1 = 0
    rw [o3_kessel_half_pythagorean α, sub_self]
  have hP0 : P = 0 := hS_ind haeval
  have hev0 := congrArg (MvPolynomial.eval (0 : Fin 2 → S)) hP0
  simp only [P, map_sub, map_add, map_mul, map_pow, map_one, map_zero,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.zero_apply] at hev0
  have hneg1 : (-1 : S) = 0 := by
    simp at hev0
  have hval : (-1 : ℂ) = 0 := by
    simpa using congrArg Subtype.val hneg1
  norm_num at hval

end PiTower.Staging.W31K1KesselEFunAndOde

end
