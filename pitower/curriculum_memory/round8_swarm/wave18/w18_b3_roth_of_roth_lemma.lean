import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import PiTower.Verified.Round8DysonGelfondApproximation
import PiTower.Verified.Round8ExpRatIrrationalityExponent
import PiTower.Verified.Round8RothIndexTheoremMVar
import PiTower.Verified.Round8RothLemmaBivariate
import PiTower.Verified.Round8ThueApproximation

/-
# Roth's Theorem from the Multivariate Roth Lemma

This module derives Roth's theorem (`¬ LiouvilleWith μ α` for `2 < μ` when `α` is
real algebraic of degree at least `2`) from the multivariate Roth lemma predicate
`RothLemmaMVar`, together with denominator clearing for shifted integer polynomial
coefficients, quantitative diagonal-to-rational Taylor transfer, the unconditional
lower bound `LiouvilleWith 2 α`, and irrationality-exponent controls.
-/

namespace PiTower.Staging.W18B3RothOfRothLemma

noncomputable section

open scoped Polynomial
open PiTower.Round8RothLemmaBivariate
open PiTower.Round8DysonGelfondApproximation
open PiTower.Round8RothIndexTheoremMVar

/- Section 1: Multivariate Roth Lemma Interface -/

/-- Multivariate Roth lemma interface over `m + 2` variables with threshold `η`. -/
def RothLemmaMVar : Prop :=
  ∀ (m : ℕ) (η : ℝ), 0 < η → η ≤ 1 →
    ∃ ω C : ℝ, 0 < ω ∧ ω ≤ 1 ∧
      ∀ (r : Fin (m + 2) → ℕ) (p : Fin (m + 2) → ℤ) (q : Fin (m + 2) → ℕ)
        (P : MvPolynomial (Fin (m + 2)) ℤ),
        (∀ h, 1 ≤ r h) →
        (∀ h : Fin (m + 1), (r h.succ : ℝ) ≤ ω * (r h.castSucc : ℝ)) →
        (∀ h, IsCoprime (p h) (q h : ℤ)) →
        (∀ h, C ≤ (q h : ℝ) ^ ω) →
        (∀ h, (q 0 : ℝ) ^ (r 0) ≤ (q h : ℝ) ^ (r h)) →
        P ≠ 0 →
        (∀ h, P.degreeOf h ≤ r h) →
        (∀ j, (|P.coeff j| : ℝ) ≤ (q 0 : ℝ) ^ (ω * (r 0 : ℝ))) →
        ¬ RothIndexGE P (fun h => (p h : ℝ) / (q h : ℝ)) r η

/- Section 2: Denominator Clearing for Shifted Coefficients -/

/-- Multiplying a shifted integer polynomial coefficient at a rational point by `∏ h, q h ^ r h` yields an integer. -/
theorem rothShift_coeff_mul_den_eq_int :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℤ) (r : Fin n → ℕ) (p : Fin n → ℤ) (q : Fin n → ℕ),
      (∀ h, 1 ≤ q h) →
      (∀ h, P.degreeOf h ≤ r h) →
      ∀ i : Fin n →₀ ℕ,
        ∃ Z : ℤ, (Z : ℝ) =
          (∏ h, (q h : ℝ) ^ (r h)) * (rothShift P (fun h => (p h : ℝ) / (q h : ℝ))).coeff i := by
  intro n P r p q hq hdeg i
  let Z : ℤ := ∑ j ∈ P.support,
    (∏ h : Fin n, ((Nat.choose (j h) (i h) : ℤ) * (p h) ^ (j h - i h) *
      (q h : ℤ) ^ (r h - (j h - i h)))) * P.coeff j
  refine ⟨Z, ?_⟩
  rw [rothShift_coeff_eq_sum, Finset.mul_sum]
  dsimp [Z]
  push_cast
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun h _ => ?_
  have hj_le : j h - i h ≤ r h :=
    le_trans (Nat.sub_le _ _) (le_trans (MvPolynomial.monomial_le_degreeOf h hj) (hdeg h))
  have hq_ne : (q h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq h; omega)
  have hpow : (q h : ℝ) ^ (r h) =
      (q h : ℝ) ^ (r h - (j h - i h)) * (q h : ℝ) ^ (j h - i h) := by
    rw [← pow_add, Nat.sub_add_cancel hj_le]
  rw [div_pow, hpow]
  field_simp [hq_ne]

/- Section 3: Quantitative Diagonal-to-Rational Taylor Transfer -/

private lemma nat_add_one_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

private lemma support_card_le_two_pow_sum {n : ℕ} {R : Type*} [CommSemiring R]
    (Q : MvPolynomial (Fin n) R) (r : Fin n → ℕ) (hdeg : ∀ h, Q.degreeOf h ≤ r h) :
    Q.support.card ≤ 2 ^ (∑ h : Fin n, r h) := by
  let f : Q.support → ((h : Fin n) → Fin (r h + 1)) := fun a h =>
    ⟨a.1 h, Nat.lt_succ_of_le (le_trans (MvPolynomial.monomial_le_degreeOf h a.2) (hdeg h))⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    ext h
    have := congr_arg Fin.val (congr_fun hab h)
    simpa [f] using this
  have hcard : Q.support.card ≤ ∏ h : Fin n, (r h + 1) := by
    calc Q.support.card = Fintype.card Q.support := (Fintype.card_coe _).symm
      _ ≤ Fintype.card ((h : Fin n) → Fin (r h + 1)) := Fintype.card_le_of_injective f hfinj
      _ = ∏ h : Fin n, (r h + 1) := by simp [Fintype.card_pi]
  calc Q.support.card ≤ ∏ h : Fin n, (r h + 1) := hcard
    _ ≤ ∏ h : Fin n, 2 ^ (r h) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun h _ => nat_add_one_le_two_pow (r h))
    _ = 2 ^ (∑ h : Fin n, r h) := Finset.prod_pow_eq_pow_sum Finset.univ r 2

private lemma prod_rpow_eq_rpow_sum {ι : Type*} {s : Finset ι} {a : ℝ}
    (ha : 0 < a) (f : ι → ℝ) :
    (∏ h ∈ s, a ^ (f h)) = a ^ (∑ h ∈ s, f h) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert h s hh ih =>
    rw [Finset.prod_insert hh, Finset.sum_insert hh, ih, Real.rpow_add ha]

private lemma abs_rothShift_diag_coeff_le {n : ℕ} {P : MvPolynomial (Fin n) ℤ}
    {r : Fin n → ℕ} {B : ℕ} {α Mα : ℝ}
    (hdeg : ∀ h, P.degreeOf h ≤ r h)
    (hB : ∀ k, |P.coeff k| ≤ (B : ℤ) ^ (∑ h, r h))
    (hMα : 1 ≤ Mα) (hα : |α| ≤ Mα) (j : Fin n →₀ ℕ) :
    |(rothShift P (fun _ => α)).coeff j| ≤ (4 * Mα * (B : ℝ)) ^ (∑ h, r h) := by
  let R : ℕ := ∑ h : Fin n, r h
  rw [rothShift_coeff_eq_sum]
  have hterm : ∀ k ∈ P.support,
      |(∏ h : Fin n, ((Nat.choose (k h) (j h) : ℝ) * α ^ (k h - j h))) * (P.coeff k : ℝ)| ≤
        (2 * Mα * (B : ℝ)) ^ R := by
    intro k hk
    have hprod_le :
        |∏ h : Fin n, ((Nat.choose (k h) (j h) : ℝ) * α ^ (k h - j h))| ≤
          (2 * Mα) ^ R := by
      rw [Finset.abs_prod]
      calc ∏ h : Fin n, |(Nat.choose (k h) (j h) : ℝ) * α ^ (k h - j h)|
          ≤ ∏ h : Fin n, ((2 : ℝ) ^ (r h) * Mα ^ (r h)) := by
            refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun h _ => ?_
            have hk_le : k h ≤ r h := le_trans (MvPolynomial.monomial_le_degreeOf h hk) (hdeg h)
            have hc : (Nat.choose (k h) (j h) : ℝ) ≤ (2 : ℝ) ^ (r h) := by
              exact_mod_cast (Nat.choose_le_two_pow _ _).trans
                (Nat.pow_le_pow_right (by omega) hk_le)
            have ha : |α| ^ (k h - j h) ≤ Mα ^ (r h) :=
              (pow_le_pow_left₀ (abs_nonneg α) hα _).trans
                (pow_le_pow_right₀ hMα (le_trans (Nat.sub_le _ _) hk_le))
            rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
            exact mul_le_mul hc ha (by positivity) (by positivity)
        _ = ∏ h : Fin n, (2 * Mα) ^ (r h) := by
            refine Finset.prod_congr rfl fun h _ => ?_
            rw [mul_pow]
        _ = (2 * Mα) ^ R := Finset.prod_pow_eq_pow_sum Finset.univ r (2 * Mα)
    have hP : |(P.coeff k : ℝ)| ≤ (B : ℝ) ^ R := by exact_mod_cast hB k
    rw [abs_mul]
    calc |∏ h : Fin n, ((Nat.choose (k h) (j h) : ℝ) * α ^ (k h - j h))| * |(P.coeff k : ℝ)|
        ≤ (2 * Mα) ^ R * (B : ℝ) ^ R :=
          mul_le_mul hprod_le hP (abs_nonneg _) (by positivity)
      _ = (2 * Mα * (B : ℝ)) ^ R := by rw [← mul_pow]
  have hcard : (P.support.card : ℝ) ≤ (2 : ℝ) ^ R := by
    exact_mod_cast support_card_le_two_pow_sum P r hdeg
  calc |∑ k ∈ P.support,
        (∏ h : Fin n, ((Nat.choose (k h) (j h) : ℝ) * α ^ (k h - j h))) * (P.coeff k : ℝ)|
      ≤ ∑ k ∈ P.support,
          |(∏ h : Fin n, ((Nat.choose (k h) (j h) : ℝ) * α ^ (k h - j h))) * (P.coeff k : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ P.support, (2 * Mα * (B : ℝ)) ^ R := Finset.sum_le_sum hterm
    _ = (P.support.card : ℝ) * (2 * Mα * (B : ℝ)) ^ R := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ R * (2 * Mα * (B : ℝ)) ^ R :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (4 * Mα * (B : ℝ)) ^ R := by
        rw [← mul_pow]
        congr 1
        ring

/-- Quantitative multivariate Taylor transfer from `α` to rational approximants `p h / q h`. -/
theorem rothIndexGE_rat_of_diag :
    ∀ (m : ℕ) (P : MvPolynomial (Fin (m + 1)) ℤ)
      (r : Fin (m + 1) → ℕ) (p : Fin (m + 1) → ℤ) (q : Fin (m + 1) → ℕ)
      (B : ℕ) (α Mα t η μ' : ℝ),
      (∀ h, 1 ≤ r h) →
      (∀ h, r h ≤ r 0) →
      2 ≤ q 0 →
      (∀ h, 1 ≤ q h) →
      (∀ h, (q 0 : ℝ) ^ (r 0) ≤ (q h : ℝ) ^ (r h)) →
      (∏ h, (q h : ℝ) ^ (r h)) ≤ (q 0 : ℝ) ^ ((m + 2) * r 0) →
      0 < μ' →
      1 ≤ Mα →
      |α| ≤ Mα →
      (∀ h, |(p h : ℝ) / (q h : ℝ) - α| < (q h : ℝ) ^ (-μ')) →
      (∀ h, P.degreeOf h ≤ r h) →
      (∀ j, |P.coeff j| ≤ (B : ℤ) ^ (∑ h, r h)) →
      RothIndexGE P (fun _ => α) r t →
      (16 * Mα * (B : ℝ)) ^ (m + 1) < (q 0 : ℝ) ^ ((μ' * (t - η) - ((m : ℝ) + 2)) / 2) →
      1 < ((μ' * (t - η) - ((m : ℝ) + 2)) / 2) * (r 0 : ℝ) →
      RothIndexGE P (fun h => (p h : ℝ) / (q h : ℝ)) r η := by
  intro m P r p q B α Mα t η μ' hr_pos hr_le_r0 hq0_ge2 hq_pos hqq_lo hq_prod_hi
    hμ' hMα hα happrox hdeg hB hidx hCT hr0_big
  let R : ℕ := ∑ h : Fin (m + 1), r h
  have hr0_ge1 : 1 ≤ r 0 := hr_pos 0
  have hR_ge1 : 1 ≤ R :=
    le_trans hr0_ge1 (Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0))
  by_cases hB0 : B = 0
  · subst hB0
    have hP0 : P = 0 := by
      ext j
      have hj := hB j
      rw [Int.ofNat_zero, zero_pow (by omega : R ≠ 0)] at hj
      have hj0 : P.coeff j = 0 := abs_nonpos_iff.mp hj
      simp [hj0]
    rw [hP0]
    exact rothIndexGE_zero _ r η
  · have hB_ge1 : 1 ≤ B := Nat.pos_of_ne_zero hB0
    intro i hi
    let x : Fin (m + 1) → ℝ := fun _ => α
    let y : Fin (m + 1) → ℝ := fun h => (p h : ℝ) / (q h : ℝ)
    have hq0_pos : (0 : ℝ) < (q 0 : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq0_gt1 : (1 : ℝ) < (q 0 : ℝ) := by exact_mod_cast (by omega : 1 < q 0)
    have hR_le : R ≤ (m + 1) * r 0 := by
      calc R = ∑ h : Fin (m + 1), r h := rfl
        _ ≤ ∑ _h : Fin (m + 1), r 0 := Finset.sum_le_sum fun h _ => hr_le_r0 h
        _ = (m + 1) * r 0 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hcard_shift : ((rothShift P x).support.card : ℝ) ≤ (2 : ℝ) ^ R := by
      have hdeg_shift : ∀ h : Fin (m + 1), (rothShift P x).degreeOf h ≤ r h :=
        fun h => (degreeOf_rothShift_le P x h).trans (hdeg h)
      exact_mod_cast support_card_le_two_pow_sum (rothShift P x) r hdeg_shift
    have hterm_bd : ∀ j ∈ (rothShift P x).support,
        |(∏ h : Fin (m + 1), ((Nat.choose (j h) (i h) : ℝ) * (y h - x h) ^ (j h - i h))) *
            (rothShift P x).coeff j| ≤
          (8 * Mα * (B : ℝ)) ^ R * (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ)) := by
      intro j hj
      by_cases hij : ∀ h : Fin (m + 1), i h ≤ j h
      · have hji_sum : t ≤ ∑ h : Fin (m + 1), (j h : ℝ) / (r h : ℝ) := by
          by_contra hlt
          push Not at hlt
          exact (MvPolynomial.mem_support_iff.mp hj) (hidx j hlt)
        have hdiff_sum :
            t - η ≤ ∑ h : Fin (m + 1), ((j h - i h : ℕ) : ℝ) / (r h : ℝ) := by
          have hsub :
              (∑ h : Fin (m + 1), ((j h - i h : ℕ) : ℝ) / (r h : ℝ)) =
                (∑ h : Fin (m + 1), (j h : ℝ) / (r h : ℝ)) -
                  (∑ h : Fin (m + 1), (i h : ℝ) / (r h : ℝ)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [Nat.cast_sub (hij h), sub_div]
          linarith
        have hch_prod : (∏ h : Fin (m + 1), (Nat.choose (j h) (i h) : ℝ)) ≤ (2 : ℝ) ^ R := by
          calc (∏ h : Fin (m + 1), (Nat.choose (j h) (i h) : ℝ))
              ≤ ∏ h : Fin (m + 1), (2 : ℝ) ^ (r h) := by
                refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun h _ => ?_
                have hj_le : j h ≤ r h :=
                  le_trans (MvPolynomial.monomial_le_degreeOf h hj)
                    ((degreeOf_rothShift_le P x h).trans (hdeg h))
                exact_mod_cast (Nat.choose_le_two_pow _ _).trans
                  (Nat.pow_le_pow_right (by omega) hj_le)
            _ = (2 : ℝ) ^ R := Finset.prod_pow_eq_pow_sum Finset.univ r 2
        have hpow_fac : ∀ h : Fin (m + 1),
            |y h - x h| ^ (j h - i h) ≤
              (q 0 : ℝ) ^ (-μ' * (r 0 : ℝ) * (((j h - i h : ℕ) : ℝ) / (r h : ℝ))) := by
          intro h
          have hqh_pos : (0 : ℝ) < (q h : ℝ) := Nat.cast_pos.mpr (hq_pos h)
          have hrh_pos : (0 : ℝ) < (r h : ℝ) := Nat.cast_pos.mpr (hr_pos h)
          have h1 : |y h - x h| ^ (j h - i h) ≤ ((q h : ℝ) ^ (-μ')) ^ (j h - i h) :=
            pow_le_pow_left₀ (abs_nonneg _) (happrox h).le _
          have hexp_h : ((q h : ℝ) ^ (-μ')) ^ (j h - i h) =
              ((q h : ℝ) ^ (r h)) ^ (-μ' * (((j h - i h : ℕ) : ℝ) / (r h : ℝ))) := by
            rw [← Real.rpow_natCast ((q h : ℝ) ^ (-μ')), ← Real.rpow_mul hqh_pos.le,
              ← Real.rpow_natCast (q h : ℝ) (r h), ← Real.rpow_mul hqh_pos.le]
            congr 1
            field_simp [hrh_pos.ne']
          have hexp_0 : ((q 0 : ℝ) ^ (r 0)) ^ (-μ' * (((j h - i h : ℕ) : ℝ) / (r h : ℝ))) =
              (q 0 : ℝ) ^ (-μ' * (r 0 : ℝ) * (((j h - i h : ℕ) : ℝ) / (r h : ℝ))) := by
            rw [← Real.rpow_natCast (q 0 : ℝ) (r 0), ← Real.rpow_mul hq0_pos.le]
            ring_nf
          have hle_base : ((q h : ℝ) ^ (r h)) ^ (-μ' * (((j h - i h : ℕ) : ℝ) / (r h : ℝ))) ≤
              ((q 0 : ℝ) ^ (r 0)) ^ (-μ' * (((j h - i h : ℕ) : ℝ) / (r h : ℝ))) :=
            Real.rpow_le_rpow_of_nonpos (pow_pos hq0_pos _) (hqq_lo h)
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ'.le) (by positivity))
          exact h1.trans (hexp_h.symm ▸ hle_base.trans_eq hexp_0)
        have herr_prod :
            (∏ h : Fin (m + 1), |y h - x h| ^ (j h - i h)) ≤
              (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ)) := by
          calc (∏ h : Fin (m + 1), |y h - x h| ^ (j h - i h))
              ≤ ∏ h : Fin (m + 1),
                  (q 0 : ℝ) ^ (-μ' * (r 0 : ℝ) * (((j h - i h : ℕ) : ℝ) / (r h : ℝ))) :=
                Finset.prod_le_prod₀ (fun _ _ => by positivity) fun h _ => hpow_fac h
            _ = (q 0 : ℝ) ^ (∑ h : Fin (m + 1),
                  -μ' * (r 0 : ℝ) * (((j h - i h : ℕ) : ℝ) / (r h : ℝ))) :=
                prod_rpow_eq_rpow_sum hq0_pos _
            _ = (q 0 : ℝ) ^ (-μ' * (r 0 : ℝ) *
                  ∑ h : Fin (m + 1), ((j h - i h : ℕ) : ℝ) / (r h : ℝ)) := by
                rw [← Finset.mul_sum]
            _ ≤ (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ)) := by
                refine Real.rpow_le_rpow_of_exponent_le hq0_gt1.le ?_
                have hr0_nonneg : (0 : ℝ) ≤ (r 0 : ℝ) := Nat.cast_nonneg _
                have hmul := mul_le_mul_of_nonneg_left hdiff_sum (mul_nonneg hμ'.le hr0_nonneg)
                linarith
        have hshift_coeff : |(rothShift P x).coeff j| ≤ (4 * Mα * (B : ℝ)) ^ R :=
          abs_rothShift_diag_coeff_le hdeg hB hMα hα j
        have hprod_split :
            |∏ h : Fin (m + 1), ((Nat.choose (j h) (i h) : ℝ) * (y h - x h) ^ (j h - i h))| =
              (∏ h : Fin (m + 1), (Nat.choose (j h) (i h) : ℝ)) *
                ∏ h : Fin (m + 1), |y h - x h| ^ (j h - i h) := by
          rw [Finset.abs_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun h _ => ?_
          rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
        rw [abs_mul, hprod_split]
        calc (∏ h : Fin (m + 1), (Nat.choose (j h) (i h) : ℝ)) *
              (∏ h : Fin (m + 1), |y h - x h| ^ (j h - i h)) * |(rothShift P x).coeff j|
            = ((∏ h : Fin (m + 1), (Nat.choose (j h) (i h) : ℝ)) * |(rothShift P x).coeff j|) *
                (∏ h : Fin (m + 1), |y h - x h| ^ (j h - i h)) := by ring
          _ ≤ ((2 : ℝ) ^ R * (4 * Mα * (B : ℝ)) ^ R) *
                (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ)) :=
              mul_le_mul (mul_le_mul hch_prod hshift_coeff (by positivity) (by positivity))
                herr_prod (by positivity) (by positivity)
          _ = (8 * Mα * (B : ℝ)) ^ R * (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ)) := by
              rw [← mul_pow]
              congr 2
              ring
      · push Not at hij
        obtain ⟨h₀, hh₀⟩ := hij
        have hch0 : (Nat.choose (j h₀) (i h₀) : ℝ) = 0 := by
          rw [Nat.choose_eq_zero_of_lt hh₀, Nat.cast_zero]
        have hprod0 :
            (∏ h : Fin (m + 1), ((Nat.choose (j h) (i h) : ℝ) * (y h - x h) ^ (j h - i h))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ h₀) (by simp [hch0])
        rw [hprod0, zero_mul, abs_zero]
        positivity
    have hcoeff_ub :
        |(rothShift P y).coeff i| ≤
          (16 * Mα * (B : ℝ)) ^ R * (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ)) := by
      rw [rothShift_coeff_shift_eq (m + 1) P x y i]
      calc |∑ j ∈ (rothShift P x).support,
            (∏ h : Fin (m + 1), ((Nat.choose (j h) (i h) : ℝ) * (y h - x h) ^ (j h - i h))) *
              (rothShift P x).coeff j|
          ≤ ∑ j ∈ (rothShift P x).support,
              |(∏ h : Fin (m + 1), ((Nat.choose (j h) (i h) : ℝ) * (y h - x h) ^ (j h - i h))) *
                (rothShift P x).coeff j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ (rothShift P x).support,
              (8 * Mα * (B : ℝ)) ^ R * (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ)) :=
            Finset.sum_le_sum hterm_bd
        _ = ((rothShift P x).support.card : ℝ) *
              ((8 * Mα * (B : ℝ)) ^ R * (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ R *
              ((8 * Mα * (B : ℝ)) ^ R * (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_shift (by positivity)
        _ = (16 * Mα * (B : ℝ)) ^ R * (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ)) := by
            rw [← mul_assoc, ← mul_pow]
            congr 2
            ring
    have hbase_ge1 : 1 ≤ 16 * Mα * (B : ℝ) := by
      have hB_real : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_ge1
      nlinarith
    have hpow_R_le : (16 * Mα * (B : ℝ)) ^ R ≤ ((16 * Mα * (B : ℝ)) ^ (m + 1)) ^ (r 0) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hbase_ge1 hR_le
    let δ : ℝ := (μ' * (t - η) - ((m : ℝ) + 2)) / 2
    have hCT_pow : ((16 * Mα * (B : ℝ)) ^ (m + 1)) ^ (r 0) < (q 0 : ℝ) ^ (δ * (r 0 : ℝ)) := by
      have hpow := pow_lt_pow_left₀ hCT (by positivity) (by omega : r 0 ≠ 0)
      rwa [← Real.rpow_natCast ((q 0 : ℝ) ^ δ) (r 0), ← Real.rpow_mul hq0_pos.le] at hpow
    have hq_prod_cast :
        (∏ h : Fin (m + 1), (q h : ℝ) ^ (r h)) ≤ (q 0 : ℝ) ^ (((m : ℝ) + 2) * (r 0 : ℝ)) := by
      have hpow_eq : (q 0 : ℝ) ^ ((m + 2) * r 0) = (q 0 : ℝ) ^ (((m : ℝ) + 2) * (r 0 : ℝ)) := by
        rw [← Real.rpow_natCast (q 0 : ℝ) ((m + 2) * r 0)]
        congr 1
        push_cast
        ring
      exact hq_prod_hi.trans_eq hpow_eq
    have hden_lt : (∏ h : Fin (m + 1), (q h : ℝ) ^ (r h)) * |(rothShift P y).coeff i| < 1 := by
      have h1 : (16 * Mα * (B : ℝ)) ^ R * (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ)) <
          (q 0 : ℝ) ^ (δ * (r 0 : ℝ)) * (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ)) :=
        mul_lt_mul_of_pos_right (hpow_R_le.trans_lt hCT_pow) (Real.rpow_pos_of_pos hq0_pos _)
      have h2 : (∏ h : Fin (m + 1), (q h : ℝ) ^ (r h)) * |(rothShift P y).coeff i| <
          (q 0 : ℝ) ^ (((m : ℝ) + 2) * (r 0 : ℝ)) *
            ((q 0 : ℝ) ^ (δ * (r 0 : ℝ)) * (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ))) :=
        mul_lt_mul' hq_prod_cast (hcoeff_ub.trans_lt h1) (abs_nonneg _) (by positivity)
      have h3 : (q 0 : ℝ) ^ (((m : ℝ) + 2) * (r 0 : ℝ)) *
            ((q 0 : ℝ) ^ (δ * (r 0 : ℝ)) * (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ))) =
          (q 0 : ℝ) ^ (-(δ * (r 0 : ℝ))) := by
        rw [← Real.rpow_add hq0_pos, ← Real.rpow_add hq0_pos]
        congr 1
        dsimp [δ]
        ring
      have h4 : (q 0 : ℝ) ^ (-(δ * (r 0 : ℝ))) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg hq0_gt1 (by dsimp [δ]; linarith)
      exact h2.trans_eq h3 |>.trans h4
    obtain ⟨Z, hZ⟩ := rothShift_coeff_mul_den_eq_int (m + 1) P r p q hq_pos hdeg i
    have hprod_pos : 0 < ∏ h : Fin (m + 1), (q h : ℝ) ^ (r h) :=
      Finset.prod_pos fun h _ => pow_pos (Nat.cast_pos.mpr (hq_pos h)) _
    have hZ_abs : |(Z : ℝ)| < 1 := by
      rw [hZ, abs_mul, abs_of_pos hprod_pos]
      exact hden_lt
    have hZ_int : |Z| < 1 := by exact_mod_cast hZ_abs
    have hZ_zero : Z = 0 := Int.abs_lt_one_iff.mp hZ_int
    rw [hZ_zero, Int.cast_zero] at hZ
    exact (mul_eq_zero.mp hZ.symm).resolve_left hprod_pos.ne'

/- Section 4: Full Roth's Theorem from `RothLemmaMVar` -/

private lemma exists_coprime_approx_chain {α μ μ' : ℝ}
    (hL : LiouvilleWith μ α) (hμ' : 1 ≤ μ') (hμ'_lt : μ' < μ)
    (Q₀ K₁ : ℕ) (n : ℕ) :
    ∃ (p : Fin (n + 1) → ℤ) (q : Fin (n + 1) → ℕ),
      Q₀ < q 0 ∧
      (∀ h : Fin n, q h.castSucc ^ K₁ < q h.succ) ∧
      (∀ h, IsCoprime (p h) (q h : ℤ)) ∧
      (∀ h, |α - (p h : ℝ) / (q h : ℝ)| < (q h : ℝ) ^ (-μ')) := by
  induction n with
  | zero =>
    obtain ⟨p₀, q₀, hq₀, hcop₀, happrox₀⟩ := exists_coprime_approx_gt hL hμ' hμ'_lt Q₀
    refine ⟨fun _ => p₀, fun _ => q₀, hq₀, fun h => Fin.elim0 h, fun _ => hcop₀, fun _ => happrox₀⟩
  | succ k ih =>
    obtain ⟨p, q, hq0, hstep, hcop, happrox⟩ := ih
    obtain ⟨p_last, q_last, hq_last, hcop_last, happrox_last⟩ :=
      exists_coprime_approx_gt hL hμ' hμ'_lt (q (Fin.last k) ^ K₁)
    refine ⟨Fin.snoc p p_last, Fin.snoc q q_last, ?_, ?_, ?_, ?_⟩
    · have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
      rw [h0, Fin.snoc_castSucc]
      exact hq0
    · intro h
      refine Fin.lastCases ?_ (fun j => ?_) h
      · have hcast : (Fin.last k).castSucc = Fin.castSucc (Fin.last k) := rfl
        have hsucc : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext (by simp)
        rw [hcast, Fin.snoc_castSucc, hsucc, Fin.snoc_last]
        exact hq_last
      · have hsucc : j.castSucc.succ = j.succ.castSucc := Fin.ext (by simp)
        rw [Fin.snoc_castSucc, hsucc, Fin.snoc_castSucc]
        exact hstep j
    · intro h
      refine Fin.lastCases ?_ (fun j => ?_) h
      · simpa using hcop_last
      · simpa using hcop j
    · intro h
      refine Fin.lastCases ?_ (fun j => ?_) h
      · simpa using happrox_last
      · simpa using happrox j

/-- Roth's 1955 theorem (`¬ LiouvilleWith μ α` for `2 < μ`) conditional on `RothLemmaMVar`. -/
theorem roth_of_roth_lemma (hL : RothLemmaMVar) :
    ∀ α : ℝ, IsAlgebraic ℚ α →
      2 ≤ (minpoly ℚ α).natDegree →
      ∀ μ : ℝ, 2 < μ → ¬ LiouvilleWith μ α := by
  intro α hα hd μ hμ hLiouv
  let d : ℕ := (minpoly ℚ α).natDegree
  have hd_pos : 0 < d := by omega
  let μ' : ℝ := (2 + μ) / 2
  have hμ'_gt2 : 2 < μ' := by dsimp [μ']; linarith
  have hμ'_lt : μ' < μ := by dsimp [μ']; linarith
  let ε : ℝ := min (1 / 4) ((μ' - 2) / (4 * μ'))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let γ : ℝ := 3 * (μ' - 2) / 8
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  let m : ℕ := max (Nat.ceil (16 * Real.log (4 * (d : ℝ)) / ε ^ 2)) (Nat.ceil ((μ' + 3) / γ))
  have hm_log : 16 * Real.log (4 * (d : ℝ)) ≤ ε ^ 2 * ((m + 2 : ℕ) : ℝ) := by
    have h1 : 16 * Real.log (4 * (d : ℝ)) / ε ^ 2 ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))
    have h2 : 16 * Real.log (4 * (d : ℝ)) ≤ ε ^ 2 * (m : ℝ) := by
      have := (div_le_iff₀ (sq_pos_of_pos hε0)).mp h1
      linarith
    have h3 : (m : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m 2
    nlinarith [sq_nonneg ε]
  let t : ℝ := ((m + 2 : ℕ) : ℝ) / 2 * (1 - ε)
  let δ : ℝ := (μ' * (t - 1) - (((m + 1 : ℕ) : ℝ) + 2)) / 2
  have hδ_gt1 : 1 < δ := by
    have hε_le : ε ≤ (μ' - 2) / (4 * μ') := min_le_right _ _
    have hμε : μ' * ε ≤ (μ' - 2) / 4 := by
      have h1 := mul_le_mul_of_nonneg_left hε_le (by linarith : 0 ≤ μ')
      have h2 : μ' * ((μ' - 2) / (4 * μ')) = (μ' - 2) / 4 := by
        field_simp [show μ' ≠ 0 by linarith]
      exact h1.trans_eq h2
    have hγ_le : γ ≤ μ' * (1 - ε) / 2 - 1 := by
      dsimp [γ]
      linarith
    have hm_gt : (μ' + 3) / γ < ((m + 2 : ℕ) : ℝ) := by
      have hceil : (μ' + 3) / γ ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
      have hm2 : (m : ℝ) < ((m + 2 : ℕ) : ℝ) := by push_cast; linarith
      exact hceil.trans_lt hm2
    have hmul : μ' + 3 < γ * ((m + 2 : ℕ) : ℝ) :=
      ((div_lt_iff₀ hγ_pos).mp hm_gt).trans_eq (mul_comm _ _)
    have hm2_nonneg : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hcoeff : γ * ((m + 2 : ℕ) : ℝ) ≤ (μ' * (1 - ε) / 2 - 1) * ((m + 2 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hγ_le hm2_nonneg
    have hid : μ' * (t - 1) - (((m + 1 : ℕ) : ℝ) + 2) =
        (μ' * (1 - ε) / 2 - 1) * ((m + 2 : ℕ) : ℝ) - (μ' + 1) := by
      dsimp [t]
      push_cast
      ring
    dsimp [δ]
    linarith
  obtain ⟨B, hB1, haux⟩ := roth_index_theorem_m_var α hα
  obtain ⟨ω, C, hω0, hω1, hroth⟩ := hL m 1 (by norm_num) le_rfl
  let Mα : ℝ := |α| + 1
  have hMα : 1 ≤ Mα := le_add_of_nonneg_left (abs_nonneg α)
  have hα_le : |α| ≤ Mα := le_add_of_nonneg_right zero_le_one
  let C_T : ℝ := (16 * Mα * (B : ℝ)) ^ (m + 2)
  have hCT_pos : 0 < C_T := by
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
    positivity
  let C₀ : ℝ := max 1 (max C ((B : ℝ) ^ (m + 2)))
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K₁ : ℕ := Nat.ceil (2 / ω) + 1
  have hK₁_ge1 : 1 ≤ K₁ := Nat.le_add_left 1 _
  let Q₀ : ℕ := max 2 (max (Nat.ceil (C₀ ^ (1 / ω)) + 1) (Nat.ceil (C_T ^ (1 / δ)) + 1))
  obtain ⟨p, q, hq0_gt, hq_step, hcop, happrox⟩ :=
    exists_coprime_approx_chain hLiouv (by linarith) hμ'_lt Q₀ K₁ (m + 1)
  have hq0_ge2 : 2 ≤ q 0 := by
    have h1 : 2 ≤ Q₀ := le_max_left _ _
    omega
  have hq_ge2 : ∀ h : Fin (m + 2), 2 ≤ q h := by
    have haux_k : ∀ k : ℕ, ∀ hk : k < m + 2, 2 ≤ q ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro hk; exact hq0_ge2
      | succ k ih =>
        intro hk
        have hk' : k < m + 1 := by omega
        have hih := ih (Nat.lt_succ_of_lt hk')
        have hstep_k := hq_step ⟨k, hk'⟩
        have hcast : (⟨k, hk'⟩ : Fin (m + 1)).castSucc = ⟨k, Nat.lt_succ_of_lt hk'⟩ := rfl
        have hsucc : (⟨k, hk'⟩ : Fin (m + 1)).succ = ⟨k + 1, hk⟩ := rfl
        rw [hcast, hsucc] at hstep_k
        have hpow : q ⟨k, Nat.lt_succ_of_lt hk'⟩ ≤ q ⟨k, Nat.lt_succ_of_lt hk'⟩ ^ K₁ :=
          Nat.le_self_pow (by omega : K₁ ≠ 0) _
        omega
    intro h
    exact haux_k h.val h.isLt
  have hq_pos : ∀ h : Fin (m + 2), 1 ≤ q h := fun h => by have := hq_ge2 h; omega
  have hq_mono : ∀ i j : Fin (m + 2), i ≤ j → q i ≤ q j := by
    have haux_mono : ∀ k : ℕ, ∀ hk : k < m + 2, ∀ i : Fin (m + 2), i.val ≤ k → q i ≤ q ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk i hi
        have hi0 : i = ⟨0, hk⟩ := Fin.ext (Nat.le_zero.mp hi)
        subst hi0
        exact le_rfl
      | succ k ih =>
        intro hk i hi
        rcases eq_or_lt_of_le hi with heq | hlt
        · have hik : i = ⟨k + 1, hk⟩ := Fin.ext heq
          subst hik
          exact le_rfl
        · have hk' : k < m + 1 := by omega
          have h1 := ih (Nat.lt_succ_of_lt hk') i (Nat.lt_succ_iff.mp hlt)
          have hstep_k := hq_step ⟨k, hk'⟩
          have hcast : (⟨k, hk'⟩ : Fin (m + 1)).castSucc = ⟨k, Nat.lt_succ_of_lt hk'⟩ := rfl
          have hsucc : (⟨k, hk'⟩ : Fin (m + 1)).succ = ⟨k + 1, hk⟩ := rfl
          rw [hcast, hsucc] at hstep_k
          have hpow : q ⟨k, Nat.lt_succ_of_lt hk'⟩ ≤ q ⟨k, Nat.lt_succ_of_lt hk'⟩ ^ K₁ :=
            Nat.le_self_pow (by omega : K₁ ≠ 0) _
          omega
    intro i j hij
    exact haux_mono j.val j.isLt i hij
  have hq0_C₀ : C₀ < (q 0 : ℝ) ^ ω := by
    have hnt : Nat.ceil (C₀ ^ (1 / ω)) < q 0 := by
      have h1 : Nat.ceil (C₀ ^ (1 / ω)) + 1 ≤ Q₀ := (le_max_left _ _).trans (le_max_right _ _)
      omega
    have hlt : C₀ ^ (1 / ω) < (q 0 : ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast hnt)
    have hrpow := Real.rpow_lt_rpow (by positivity) hlt hω0
    rwa [← Real.rpow_mul hC₀_pos.le, one_div_mul_cancel hω0.ne', Real.rpow_one] at hrpow
  have hq_C : ∀ h : Fin (m + 2), C ≤ (q h : ℝ) ^ ω := by
    intro h
    have hC_le : C ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
    have hq0_le : (q 0 : ℝ) ≤ (q h : ℝ) := by exact_mod_cast hq_mono 0 h (Fin.zero_le h)
    have hrpow : (q 0 : ℝ) ^ ω ≤ (q h : ℝ) ^ ω :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hq0_le hω0.le
    exact (hC_le.trans hq0_C₀.le).trans hrpow
  have hq0_B : (B : ℝ) ^ (m + 2) ≤ (q 0 : ℝ) ^ ω :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hq0_C₀.le
  have hCT_lt : C_T < (q 0 : ℝ) ^ δ := by
    have hnt : Nat.ceil (C_T ^ (1 / δ)) < q 0 := by
      have h1 : Nat.ceil (C_T ^ (1 / δ)) + 1 ≤ Q₀ := (le_max_right _ _).trans (le_max_right _ _)
      omega
    have hlt : C_T ^ (1 / δ) < (q 0 : ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast hnt)
    have hrpow := Real.rpow_lt_rpow (by positivity) hlt (by linarith : 0 < δ)
    rwa [← Real.rpow_mul hCT_pos.le, one_div_mul_cancel (by linarith : δ ≠ 0), Real.rpow_one] at hrpow
  let Q_last : ℕ := q (Fin.last (m + 1))
  let P_tail : ℕ := ∏ h : Fin (m + 1), q h.succ
  let r₀ : ℕ := max 1 (max (Nat.log (q 0) Q_last + 1) (Nat.log (q 0) P_tail + 1))
  have hr₀_ge1 : 1 ≤ r₀ := le_max_left _ _
  let r : Fin (m + 2) → ℕ := fun h => if h = 0 then r₀ else Nat.log (q h) (q 0 ^ r₀) + 1
  have hr_zero : r 0 = r₀ := by simp [r]
  have hr_pos : ∀ h : Fin (m + 2), 1 ≤ r h := by
    intro h
    by_cases h0 : h = 0
    · subst h0; simpa [r] using hr₀_ge1
    · simp [r, h0]
  have hqq_lo_nat : ∀ h : Fin (m + 2), q 0 ^ r₀ ≤ q h ^ r h := by
    intro h
    by_cases h0 : h = 0
    · subst h0; simp [r]
    · simp only [r, h0, ↓reduceIte]
      exact (Nat.lt_pow_succ_log_self (by have := hq_ge2 h; omega : 1 < q h) (q 0 ^ r₀)).le
  have hqq_lo : ∀ h : Fin (m + 2), (q 0 : ℝ) ^ (r 0) ≤ (q h : ℝ) ^ (r h) := by
    intro h
    rw [hr_zero]
    exact_mod_cast hqq_lo_nat h
  have hprod_hi_nat : ∏ h : Fin (m + 2), q h ^ r h ≤ q 0 ^ ((m + 3) * r₀) := by
    rw [Fin.prod_univ_succ, hr_zero]
    have htail_fac : ∀ h : Fin (m + 1), q h.succ ^ r h.succ ≤ q 0 ^ r₀ * q h.succ := by
      intro h
      have hne : h.succ ≠ 0 := Fin.succ_ne_zero h
      have hr_eq : r h.succ = Nat.log (q h.succ) (q 0 ^ r₀) + 1 := by simp [r, hne]
      rw [hr_eq, pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self (q h.succ) (pow_ne_zero r₀ (by omega)))
    have htail_prod :
        ∏ h : Fin (m + 1), q h.succ ^ r h.succ ≤ (q 0 ^ r₀) ^ (m + 1) * P_tail := by
      calc ∏ h : Fin (m + 1), q h.succ ^ r h.succ
          ≤ ∏ h : Fin (m + 1), (q 0 ^ r₀ * q h.succ) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun h _ => htail_fac h
        _ = (∏ _h : Fin (m + 1), q 0 ^ r₀) * (∏ h : Fin (m + 1), q h.succ) :=
            Finset.prod_mul_distrib
        _ = (q 0 ^ r₀) ^ (m + 1) * P_tail := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hP_tail_le : P_tail ≤ q 0 ^ r₀ := by
      have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < q 0) P_tail
      have hexp : Nat.log (q 0) P_tail + 1 ≤ r₀ := (le_max_right _ _).trans (le_max_right _ _)
      exact hlt.le.trans (Nat.pow_le_pow_right (by omega : 0 < q 0) hexp)
    calc q 0 ^ r₀ * ∏ h : Fin (m + 1), q h.succ ^ r h.succ
        ≤ q 0 ^ r₀ * ((q 0 ^ r₀) ^ (m + 1) * q 0 ^ r₀) :=
          Nat.mul_le_mul_left _ (htail_prod.trans (Nat.mul_le_mul_left _ hP_tail_le))
      _ = (q 0 ^ r₀) ^ (m + 3) := by ring
      _ = q 0 ^ ((m + 3) * r₀) := by rw [← pow_mul, Nat.mul_comm]
  have hprod_hi : ∏ h : Fin (m + 2), (q h : ℝ) ^ (r h) ≤ (q 0 : ℝ) ^ ((m + 1 + 2) * r 0) := by
    rw [hr_zero, show m + 1 + 2 = m + 3 by omega]
    exact_mod_cast hprod_hi_nat
  have hr_ratio : ∀ h : Fin (m + 1), (r h.succ : ℝ) ≤ ω * (r h.castSucc : ℝ) := by
    intro h
    have hne : h.succ ≠ 0 := Fin.succ_ne_zero h
    let a : ℕ := Nat.log (q h.succ) (q 0 ^ r₀)
    have hr_succ : r h.succ = a + 1 := by simp [r, hne, a]
    have ha_pos : 1 ≤ a := by
      refine Nat.le_log_of_pow_le (by have := hq_ge2 h.succ; omega : 1 < q h.succ) ?_
      rw [pow_one]
      have h1 : q h.succ ≤ Q_last := hq_mono h.succ (Fin.last (m + 1)) (Fin.le_last _)
      have h2 : Q_last < q 0 ^ (Nat.log (q 0) Q_last + 1) :=
        Nat.lt_pow_succ_log_self (by omega : 1 < q 0) Q_last
      have h3 : Nat.log (q 0) Q_last + 1 ≤ r₀ := (le_max_left _ _).trans (le_max_right _ _)
      exact h1.trans (h2.le.trans (Nat.pow_le_pow_right (by omega : 0 < q 0) h3))
    have hpow_le : q h.castSucc ^ (K₁ * a) ≤ q h.castSucc ^ (r h.castSucc) := by
      calc q h.castSucc ^ (K₁ * a) = (q h.castSucc ^ K₁) ^ a := pow_mul _ _ _
        _ ≤ q h.succ ^ a := Nat.pow_le_pow_left (hq_step h).le a
        _ ≤ q 0 ^ r₀ := Nat.pow_log_le_self (q h.succ) (pow_ne_zero r₀ (by omega))
        _ ≤ q h.castSucc ^ (r h.castSucc) := hqq_lo_nat h.castSucc
    have hKa_le : K₁ * a ≤ r h.castSucc :=
      (Nat.pow_le_pow_iff_right (by have := hq_ge2 h.castSucc; omega : 1 < q h.castSucc)).mp hpow_le
    have hr_le_2a : (r h.succ : ℝ) ≤ 2 * (a : ℝ) := by
      rw [hr_succ]
      exact_mod_cast (by omega : a + 1 ≤ 2 * a)
    have hK₁_real : 2 ≤ ω * (K₁ : ℝ) := by
      have hceil : 2 / ω ≤ (K₁ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      have hmul := mul_le_mul_of_nonneg_left hceil hω0.le
      rwa [mul_div_cancel₀ _ hω0.ne'] at hmul
    calc (r h.succ : ℝ) ≤ 2 * (a : ℝ) := hr_le_2a
      _ ≤ (ω * (K₁ : ℝ)) * (a : ℝ) := mul_le_mul_of_nonneg_right hK₁_real (Nat.cast_nonneg a)
      _ = ω * ((K₁ * a : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ω * (r h.castSucc : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hKa_le) hω0.le
  have hr_le_r0 : ∀ h : Fin (m + 2), r h ≤ r 0 := by
    have haux_r : ∀ k : ℕ, ∀ hk : k < m + 2, r ⟨k, hk⟩ ≤ r 0 := by
      intro k
      induction k with
      | zero => intro hk; exact le_rfl
      | succ k ih =>
        intro hk
        have hk' : k < m + 1 := by omega
        have hih := ih (Nat.lt_succ_of_lt hk')
        have hstep := hr_ratio ⟨k, hk'⟩
        have hcast : (⟨k, hk'⟩ : Fin (m + 1)).castSucc = ⟨k, Nat.lt_succ_of_lt hk'⟩ := rfl
        have hsucc : (⟨k, hk'⟩ : Fin (m + 1)).succ = ⟨k + 1, hk⟩ := rfl
        rw [hcast, hsucc] at hstep
        have hle_real : (r ⟨k + 1, hk⟩ : ℝ) ≤ (r ⟨k, Nat.lt_succ_of_lt hk'⟩ : ℝ) :=
          hstep.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hω1)
        exact le_trans (by exact_mod_cast hle_real) hih
    intro h
    exact haux_r h.val h.isLt
  have hr0_big : 1 < δ * (r 0 : ℝ) := by
    have hr0_real : (1 : ℝ) ≤ (r 0 : ℝ) := by
      rw [hr_zero]
      exact_mod_cast hr₀_ge1
    nlinarith
  obtain ⟨P, hP_ne, hP_deg, hP_coeff, hP_idx⟩ := haux ε hε0 hε1 (m + 2) hm_log r hr_pos
  have hP_coeff_roth : ∀ j, (|P.coeff j| : ℝ) ≤ (q 0 : ℝ) ^ (ω * (r 0 : ℝ)) := by
    intro j
    have hsum_le : ∑ h : Fin (m + 2), r h ≤ (m + 2) * r 0 := by
      calc ∑ h : Fin (m + 2), r h ≤ ∑ _h : Fin (m + 2), r 0 := Finset.sum_le_sum fun h _ => hr_le_r0 h
        _ = (m + 2) * r 0 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have h1 : (|P.coeff j| : ℝ) ≤ (B : ℝ) ^ (∑ h : Fin (m + 2), r h) := by exact_mod_cast hP_coeff j
    have h2 : (B : ℝ) ^ (∑ h : Fin (m + 2), r h) ≤ (B : ℝ) ^ ((m + 2) * r 0) :=
      pow_le_pow_right₀ (by exact_mod_cast hB1) hsum_le
    have h3 : (B : ℝ) ^ ((m + 2) * r 0) ≤ ((q 0 : ℝ) ^ ω) ^ (r 0) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hq0_B (r 0)
    have h4 : ((q 0 : ℝ) ^ ω) ^ (r 0) = (q 0 : ℝ) ^ (ω * (r 0 : ℝ)) := by
      rw [← Real.rpow_natCast ((q 0 : ℝ) ^ ω) (r 0), ← Real.rpow_mul (by positivity)]
    exact h1.trans (h2.trans (h3.trans_eq h4))
  have hP_rat_idx : RothIndexGE P (fun h => (p h : ℝ) / (q h : ℝ)) r 1 :=
    rothIndexGE_rat_of_diag (m + 1) P r p q B α Mα t 1 μ'
      hr_pos hr_le_r0 hq0_ge2 hq_pos hqq_lo hprod_hi
      (by linarith) hMα hα_le
      (fun h => by rw [abs_sub_comm]; exact happrox h)
      hP_deg hP_coeff hP_idx hCT_lt hr0_big
  exact hroth r p q P hr_pos hr_ratio hcop hq_C hqq_lo hP_ne hP_deg hP_coeff_roth hP_rat_idx

/- Section 5: Unconditional Lower Bound, Two-Sided Corollary, and Controls -/

/-- Dirichlet lower bound `LiouvilleWith 2 α` for any real algebraic number of degree at least `2`. -/
theorem liouvilleWith_two_of_isAlgebraic_deg_ge_two :
    ∀ α : ℝ, IsAlgebraic ℚ α → 2 ≤ (minpoly ℚ α).natDegree → LiouvilleWith 2 α := by
  intro α _ hd
  have hirr : Irrational α := by
    rintro ⟨q, rfl⟩
    let lin : ℚ[X] := Polynomial.X - Polynomial.C q
    have hlin_ne : lin ≠ 0 := Polynomial.X_sub_C_ne_zero q
    have hlin_eval : Polynomial.aeval (q : ℝ) lin = 0 := by simp [lin]
    have hdvd : minpoly ℚ (q : ℝ) ∣ lin := minpoly.dvd ℚ (q : ℝ) hlin_eval
    have hdeg_le : (minpoly ℚ (q : ℝ)).natDegree ≤ lin.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hlin_ne
    have hlin_deg : lin.natDegree = 1 := Polynomial.natDegree_X_sub_C q
    omega
  exact PiTower.Round8ExpRatIrrationalityExponent.liouvilleWith_two_of_irrational hirr

/-- Two-sided irrationality exponent `μ(α) = 2` for real algebraic numbers of degree at least `2` conditional on `RothLemmaMVar`. -/
theorem roth_irrationality_exponent_two_of_roth_lemma (hL : RothLemmaMVar) :
    ∀ α : ℝ, IsAlgebraic ℚ α → 2 ≤ (minpoly ℚ α).natDegree →
      (∀ μ : ℝ, 2 < μ → ¬ LiouvilleWith μ α) ∧ LiouvilleWith 2 α :=
  fun α hα hd => ⟨roth_of_roth_lemma hL α hα hd, liouvilleWith_two_of_isAlgebraic_deg_ge_two α hα hd⟩

/-- Positive control: `sqrt 2` has degree `2` and satisfies `LiouvilleWith 2 (sqrt 2)`. -/
theorem o3_roth_sharp_at_sqrt_two :
    IsAlgebraic ℚ (Real.sqrt 2) ∧
      (minpoly ℚ (Real.sqrt 2)).natDegree = 2 ∧
      LiouvilleWith 2 (Real.sqrt 2) :=
  ⟨o3_dyson_gelfond_sharp_at_sqrt_two.1,
   o3_dyson_gelfond_sharp_at_sqrt_two.2.1,
   PiTower.Round8ThueApproximation.o3_liouvilleWith_two_sqrt_two⟩

/-- Non-algebraic control: `liouvilleNumber 2` is not algebraic over `ℚ` and satisfies `LiouvilleWith μ` for all `μ`. -/
theorem o3_roth_needs_algebraic :
    ¬ IsAlgebraic ℚ (liouvilleNumber 2) ∧ ∀ μ : ℝ, LiouvilleWith μ (liouvilleNumber 2) :=
  PiTower.Round8ThueApproximation.o3_thue_needs_algebraic

end

end PiTower.Staging.W18B3RothOfRothLemma
