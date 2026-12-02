import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.FieldTheory.Minpoly.Field
import PiTower.Verified.Round8DysonGelfondApproximation
import PiTower.Verified.Round8RothLemmaBivariate
import PiTower.Verified.Round8RothLemmaMVar
import PiTower.Verified.Round8RothSlabIndex
import PiTower.Verified.Round8RothTheorem

/-
# Two-Sided Ridout Core Theorem for One Pair of Bases with Free Factors

This module proves:
- `rothShift_two_sided_divisibility`: two-sided shifted integer polynomial
  coefficient divisibility extracting `(a : ℝ) ^ A * (b : ℝ) ^ B` from
  numerator and denominator exponent headroom.
- `ridout_two_sided_core`: finiteness of coprime rational approximations
  `p / q` to any nonzero real algebraic number `α` with `p = u * a ^ l`,
  `|u| ≤ c * |p| ^ μ`, `q = v * b ^ k`, `v ≤ c * q ^ ν`, and
  `|α - p / q| < q ^ (-κ)` when `μ + ν < κ`.
- O3 necessity controls for `α ≠ 0` and strict `μ + ν < κ`.
-/

namespace PiTower.Staging.W20B1RidoutTwoSidedCore

noncomputable section

open scoped Polynomial
open PiTower.Round8RothLemmaBivariate
open PiTower.Round8DysonGelfondApproximation
open PiTower.Round8RothLemmaMVar
open PiTower.Round8RothTheorem
open PiTower.Round8RothSlabIndex (roth_slab_index_two_sided)

/- Section 1: Two-Sided Shifted Coefficient Divisibility -/

/-- Two-sided denominator clearing extracting `a ^ A * b ^ B` from slab degree headroom. -/
theorem rothShift_two_sided_divisibility
    (n : ℕ) (P : MvPolynomial (Fin n) ℤ) (r k l : Fin n → ℕ)
    (u : Fin n → ℤ) (v : Fin n → ℕ) (a b A B : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hv : ∀ h, 1 ≤ v h) (hdeg : ∀ h, P.degreeOf h ≤ r h)
    (i : Fin n →₀ ℕ)
    (hA : ∀ j ∈ P.support, A ≤ ∑ h, l h * (j h - i h))
    (hB : ∀ j ∈ P.support, B ≤ ∑ h, k h * (r h - j h)) :
    ∃ Z : ℤ, (Z : ℝ) * ((a : ℝ) ^ A * (b : ℝ) ^ B) =
      (∏ h, ((v h : ℝ) * (b : ℝ) ^ k h) ^ r h) *
        (rothShift P (fun h => ((u h : ℝ) * (a : ℝ) ^ l h) / ((v h : ℝ) * (b : ℝ) ^ k h))).coeff i := by
  let _ := ha
  let Z : ℤ := ∑ j ∈ P.support,
    (∏ h : Fin n, ((Nat.choose (j h) (i h) : ℤ) * (u h) ^ (j h - i h) *
      (v h : ℤ) ^ (r h - (j h - i h)))) *
      (a : ℤ) ^ ((∑ h : Fin n, l h * (j h - i h)) - A) *
      (b : ℤ) ^ ((∑ h : Fin n, k h * (r h - (j h - i h))) - B) *
      P.coeff j
  refine ⟨Z, ?_⟩
  rw [rothShift_coeff_eq_sum, Finset.mul_sum]
  dsimp [Z]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hA_le : A ≤ ∑ h : Fin n, l h * (j h - i h) := hA j hj
  have hB_le : B ≤ ∑ h : Fin n, k h * (r h - (j h - i h)) :=
    (hB j hj).trans (Finset.sum_le_sum fun h _ =>
      Nat.mul_le_mul_left (k h) (Nat.sub_le_sub_left (Nat.sub_le (j h) (i h)) (r h)))
  have hpow_A : (a : ℝ) ^ ((∑ h : Fin n, l h * (j h - i h)) - A) * (a : ℝ) ^ A =
      ∏ h : Fin n, (a : ℝ) ^ (l h * (j h - i h)) := by
    rw [← pow_add, Nat.sub_add_cancel hA_le, Finset.prod_pow_eq_pow_sum Finset.univ _ (a : ℝ)]
  have hpow_B : (b : ℝ) ^ ((∑ h : Fin n, k h * (r h - (j h - i h))) - B) * (b : ℝ) ^ B =
      ∏ h : Fin n, (b : ℝ) ^ (k h * (r h - (j h - i h))) := by
    rw [← pow_add, Nat.sub_add_cancel hB_le, Finset.prod_pow_eq_pow_sum Finset.univ _ (b : ℝ)]
  calc ((∏ h : Fin n, ((Nat.choose (j h) (i h) : ℝ) * (u h : ℝ) ^ (j h - i h) *
          (v h : ℝ) ^ (r h - (j h - i h)))) *
          (a : ℝ) ^ ((∑ h : Fin n, l h * (j h - i h)) - A) *
          (b : ℝ) ^ ((∑ h : Fin n, k h * (r h - (j h - i h))) - B) *
          (P.coeff j : ℝ)) * ((a : ℝ) ^ A * (b : ℝ) ^ B)
      = ((∏ h : Fin n, ((Nat.choose (j h) (i h) : ℝ) * (u h : ℝ) ^ (j h - i h) *
            (v h : ℝ) ^ (r h - (j h - i h)))) *
          ((a : ℝ) ^ ((∑ h : Fin n, l h * (j h - i h)) - A) * (a : ℝ) ^ A) *
          ((b : ℝ) ^ ((∑ h : Fin n, k h * (r h - (j h - i h))) - B) * (b : ℝ) ^ B)) *
          (P.coeff j : ℝ) := by ring
    _ = ((∏ h : Fin n, ((Nat.choose (j h) (i h) : ℝ) * (u h : ℝ) ^ (j h - i h) *
            (v h : ℝ) ^ (r h - (j h - i h)))) *
          (∏ h : Fin n, (a : ℝ) ^ (l h * (j h - i h))) *
          (∏ h : Fin n, (b : ℝ) ^ (k h * (r h - (j h - i h))))) *
          (P.coeff j : ℝ) := by
        rw [hpow_A, hpow_B]
    _ = (∏ h : Fin n, (((Nat.choose (j h) (i h) : ℝ) * (u h : ℝ) ^ (j h - i h) *
            (v h : ℝ) ^ (r h - (j h - i h))) *
          (a : ℝ) ^ (l h * (j h - i h)) *
          (b : ℝ) ^ (k h * (r h - (j h - i h))))) * (P.coeff j : ℝ) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    _ = (∏ h : Fin n, ((v h : ℝ) * (b : ℝ) ^ k h) ^ r h) *
          ((∏ h : Fin n, ((Nat.choose (j h) (i h) : ℝ) *
            (((u h : ℝ) * (a : ℝ) ^ l h) / ((v h : ℝ) * (b : ℝ) ^ k h)) ^ (j h - i h))) *
          (P.coeff j : ℝ)) := by
        rw [← mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun h _ => ?_
        have hj_le : j h - i h ≤ r h :=
          le_trans (Nat.sub_le _ _) (le_trans (MvPolynomial.monomial_le_degreeOf h hj) (hdeg h))
        have hv_ne : (v h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hv h; omega)
        have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hpow_v : (v h : ℝ) ^ r h =
            (v h : ℝ) ^ (r h - (j h - i h)) * (v h : ℝ) ^ (j h - i h) := by
          rw [← pow_add, Nat.sub_add_cancel hj_le]
        have hpow_b : ((b : ℝ) ^ k h) ^ r h =
            (b : ℝ) ^ (k h * (r h - (j h - i h))) * ((b : ℝ) ^ k h) ^ (j h - i h) := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hj_le]
        rw [mul_pow, div_pow, mul_pow, hpow_v, hpow_b, ← pow_mul]
        field_simp [hv_ne, hb_ne]
        ring

/- Section 2: Two-Sided Quantitative Diagonal-to-Rational Taylor Transfer -/

private lemma nat_floor_le_of_le_cast {X : ℝ} {N : ℕ} (h : X ≤ (N : ℝ)) : Nat.floor X ≤ N := by
  by_cases hX : 0 ≤ X
  · exact_mod_cast (Nat.floor_le hX).trans h
  · rw [Nat.floor_eq_zero.mpr (by linarith)]
    exact Nat.zero_le N

private lemma cast_sub_le_nat_sub_cast (j i : ℕ) : (j : ℝ) - (i : ℝ) ≤ ((j - i : ℕ) : ℝ) := by
  by_cases hij : i ≤ j
  · rw [Nat.cast_sub hij]
  · have hlt : j < i := Nat.lt_of_not_ge hij
    rw [Nat.sub_eq_zero_of_le hlt.le, Nat.cast_zero]
    have hltR : (j : ℝ) < (i : ℝ) := by exact_mod_cast hlt
    linarith

private theorem rothIndexGE_two_sided_of_diag
    (m : ℕ) (P : MvPolynomial (Fin (m + 2)) ℤ)
    (r k l : Fin (m + 2) → ℕ) (p u : Fin (m + 2) → ℤ)
    (q v : Fin (m + 2) → ℕ) (a b B : ℕ) (α μ ν c κ t : ℝ)
    (hα0 : α ≠ 0) (ha : 1 ≤ a) (hb : 1 ≤ b) (hB1 : 1 ≤ B)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (_hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hc : 1 ≤ c) (hκ : 0 < κ)
    (ha_deg : a = 1 → μ = 1) (hb_deg : b = 1 → ν = 1)
    (hr_pos : ∀ h, 1 ≤ r h) (hr_le_r0 : ∀ h, r h ≤ r 0)
    (hq0_ge2 : 2 ≤ q 0) (hq_pos : ∀ h, 1 ≤ q h) (hv_pos : ∀ h, 1 ≤ v h)
    (hp_eq : ∀ h, p h = u h * (a : ℤ) ^ l h)
    (hq_eq : ∀ h, q h = v h * b ^ k h)
    (hp_lo : ∀ h, (|α| / 2) * (q h : ℝ) ≤ |(p h : ℝ)|)
    (hp_hi : ∀ h, |(p h : ℝ)| ≤ (|α| + 1) * (q h : ℝ))
    (hu_bd : ∀ h, |(u h : ℝ)| ≤ c * |(p h : ℝ)| ^ μ)
    (hv_bd : ∀ h, (v h : ℝ) ≤ c * (q h : ℝ) ^ ν)
    (hqq_lo : ∀ h, (q 0 : ℝ) ^ (r 0) ≤ (q h : ℝ) ^ (r h))
    (hqq_hi : ∀ h, (q h : ℝ) ^ (r h) ≤ ((q 0 : ℝ) ^ (r 0)) ^ 2)
    (hq_prod_hi : (∏ h : Fin (m + 2), (q h : ℝ) ^ (r h)) ≤ (q 0 : ℝ) ^ ((m + 3) * r 0))
    (happrox : ∀ h, |(p h : ℝ) / (q h : ℝ) - α| < (q h : ℝ) ^ (-κ))
    (hdeg : ∀ h, P.degreeOf h ≤ r h)
    (hB : ∀ j, |P.coeff j| ≤ (B : ℤ) ^ (∑ h, r h))
    (hslab : ∀ j ∈ P.support,
      t ≤ (∑ h, (j h : ℝ) / (r h : ℝ)) ∧
        (∑ h, (j h : ℝ) / (r h : ℝ)) ≤ ((m + 2 : ℕ) : ℝ) - t)
    (hidx : RothIndexGE P (fun _ => α) r t)
    (hC_all :
      (16 * (|α| + 1) * (B : ℝ)) ^ (m + 2) *
        ((a : ℝ) * (b : ℝ) * (|α| + 1) * (c ^ 2 * max 1 (2 / |α|)) ^ (m + 2)) <
      (q 0 : ℝ) ^ (κ * (t - 1) + (2 - μ - ν) * t - 2 - ((m : ℝ) + 3))) :
    RothIndexGE P (fun h => (p h : ℝ) / (q h : ℝ)) r 1 := by
  intro i hi
  let R : ℕ := ∑ h : Fin (m + 2), r h
  let x : Fin (m + 2) → ℝ := fun _ => α
  let y : Fin (m + 2) → ℝ := fun h => (p h : ℝ) / (q h : ℝ)
  let Mα : ℝ := |α| + 1
  let M_inv : ℝ := max 1 (2 / |α|)
  have hr0_ge1 : 1 ≤ r 0 := hr_pos 0
  have hr0_pos : (0 : ℝ) < (r 0 : ℝ) := Nat.cast_pos.mpr hr0_ge1
  have hq0_pos : (0 : ℝ) < (q 0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq0_gt1 : (1 : ℝ) < (q 0 : ℝ) := by exact_mod_cast (by omega : 1 < q 0)
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hc_pos : (0 : ℝ) < c := by linarith
  have hMα : 1 ≤ Mα := le_add_of_nonneg_left (abs_nonneg α)
  have hα_le : |α| ≤ Mα := le_add_of_nonneg_right zero_le_one
  have hMα_pos : 0 < Mα := by linarith
  have hM_inv_ge1 : 1 ≤ M_inv := le_max_left _ _
  have hM_inv_pos : 0 < M_inv := by linarith
  have h2_div_le : 2 / |α| ≤ M_inv := le_max_right _ _
  have habs_pos : 0 < |α| := abs_pos.mpr hα0
  have hR_le : R ≤ (m + 2) * r 0 := by
    calc R = ∑ h : Fin (m + 2), r h := rfl
      _ ≤ ∑ _h : Fin (m + 2), r 0 := Finset.sum_le_sum fun h _ => hr_le_r0 h
      _ = (m + 2) * r 0 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hcard_shift : ((rothShift P x).support.card : ℝ) ≤ (2 : ℝ) ^ R := by
    have hdeg_shift : ∀ h : Fin (m + 2), (rothShift P x).degreeOf h ≤ r h :=
      fun h => (degreeOf_rothShift_le P x h).trans (hdeg h)
    exact_mod_cast support_card_le_two_pow_sum (rothShift P x) r hdeg_shift
  have hterm_bd : ∀ j ∈ (rothShift P x).support,
      |(∏ h : Fin (m + 2), ((Nat.choose (j h) (i h) : ℝ) * (y h - x h) ^ (j h - i h))) *
          (rothShift P x).coeff j| ≤
        (8 * Mα * (B : ℝ)) ^ R * (q 0 : ℝ) ^ (-κ * (t - 1) * (r 0 : ℝ)) := by
    intro j hj
    by_cases hij : ∀ h : Fin (m + 2), i h ≤ j h
    · have hji_sum : t ≤ ∑ h : Fin (m + 2), (j h : ℝ) / (r h : ℝ) := by
        by_contra hlt
        push Not at hlt
        exact (MvPolynomial.mem_support_iff.mp hj) (hidx j hlt)
      have hdiff_sum :
          t - 1 ≤ ∑ h : Fin (m + 2), ((j h - i h : ℕ) : ℝ) / (r h : ℝ) := by
        have hsub :
            (∑ h : Fin (m + 2), ((j h - i h : ℕ) : ℝ) / (r h : ℝ)) =
              (∑ h : Fin (m + 2), (j h : ℝ) / (r h : ℝ)) -
                (∑ h : Fin (m + 2), (i h : ℝ) / (r h : ℝ)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Nat.cast_sub (hij h), sub_div]
        linarith
      have hch_prod : (∏ h : Fin (m + 2), (Nat.choose (j h) (i h) : ℝ)) ≤ (2 : ℝ) ^ R := by
        calc (∏ h : Fin (m + 2), (Nat.choose (j h) (i h) : ℝ))
            ≤ ∏ h : Fin (m + 2), (2 : ℝ) ^ (r h) := by
              refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun h _ => ?_
              have hj_le : j h ≤ r h :=
                le_trans (MvPolynomial.monomial_le_degreeOf h hj)
                  ((degreeOf_rothShift_le P x h).trans (hdeg h))
              exact_mod_cast (Nat.choose_le_two_pow _ _).trans
                (Nat.pow_le_pow_right (by omega) hj_le)
          _ = (2 : ℝ) ^ R := Finset.prod_pow_eq_pow_sum Finset.univ r 2
      have hpow_fac : ∀ h : Fin (m + 2),
          |y h - x h| ^ (j h - i h) ≤
            (q 0 : ℝ) ^ (-κ * (r 0 : ℝ) * (((j h - i h : ℕ) : ℝ) / (r h : ℝ))) := by
        intro h
        have hqh_pos : (0 : ℝ) < (q h : ℝ) := Nat.cast_pos.mpr (hq_pos h)
        have hrh_pos : (0 : ℝ) < (r h : ℝ) := Nat.cast_pos.mpr (hr_pos h)
        have h1 : |y h - x h| ^ (j h - i h) ≤ ((q h : ℝ) ^ (-κ)) ^ (j h - i h) :=
          pow_le_pow_left₀ (abs_nonneg _) (happrox h).le _
        have hexp_h : ((q h : ℝ) ^ (-κ)) ^ (j h - i h) =
            ((q h : ℝ) ^ (r h)) ^ (-κ * (((j h - i h : ℕ) : ℝ) / (r h : ℝ))) := by
          rw [← Real.rpow_natCast ((q h : ℝ) ^ (-κ)), ← Real.rpow_mul hqh_pos.le,
            ← Real.rpow_natCast (q h : ℝ) (r h), ← Real.rpow_mul hqh_pos.le]
          congr 1
          field_simp [hrh_pos.ne']
        have hexp_0 : ((q 0 : ℝ) ^ (r 0)) ^ (-κ * (((j h - i h : ℕ) : ℝ) / (r h : ℝ))) =
            (q 0 : ℝ) ^ (-κ * (r 0 : ℝ) * (((j h - i h : ℕ) : ℝ) / (r h : ℝ))) := by
          rw [← Real.rpow_natCast (q 0 : ℝ) (r 0), ← Real.rpow_mul hq0_pos.le]
          ring_nf
        have hle_base : ((q h : ℝ) ^ (r h)) ^ (-κ * (((j h - i h : ℕ) : ℝ) / (r h : ℝ))) ≤
            ((q 0 : ℝ) ^ (r 0)) ^ (-κ * (((j h - i h : ℕ) : ℝ) / (r h : ℝ))) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos hq0_pos _) (hqq_lo h)
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) (by positivity))
        exact h1.trans (hexp_h.symm ▸ hle_base.trans_eq hexp_0)
      have herr_prod :
          (∏ h : Fin (m + 2), |y h - x h| ^ (j h - i h)) ≤
            (q 0 : ℝ) ^ (-κ * (t - 1) * (r 0 : ℝ)) := by
        calc (∏ h : Fin (m + 2), |y h - x h| ^ (j h - i h))
            ≤ ∏ h : Fin (m + 2),
                (q 0 : ℝ) ^ (-κ * (r 0 : ℝ) * (((j h - i h : ℕ) : ℝ) / (r h : ℝ))) :=
              Finset.prod_le_prod₀ (fun _ _ => by positivity) fun h _ => hpow_fac h
          _ = (q 0 : ℝ) ^ (∑ h : Fin (m + 2),
                -κ * (r 0 : ℝ) * (((j h - i h : ℕ) : ℝ) / (r h : ℝ))) :=
              prod_rpow_eq_rpow_sum hq0_pos _
          _ = (q 0 : ℝ) ^ (-κ * (r 0 : ℝ) *
                ∑ h : Fin (m + 2), ((j h - i h : ℕ) : ℝ) / (r h : ℝ)) := by
              rw [← Finset.mul_sum]
          _ ≤ (q 0 : ℝ) ^ (-κ * (t - 1) * (r 0 : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le hq0_gt1.le ?_
              have hmul := mul_le_mul_of_nonneg_left hdiff_sum (mul_nonneg hκ.le hr0_pos.le)
              linarith
      have hshift_coeff : |(rothShift P x).coeff j| ≤ (4 * Mα * (B : ℝ)) ^ R :=
        abs_rothShift_diag_coeff_le hdeg hB hMα hα_le j
      have hprod_split :
          |∏ h : Fin (m + 2), ((Nat.choose (j h) (i h) : ℝ) * (y h - x h) ^ (j h - i h))| =
            (∏ h : Fin (m + 2), (Nat.choose (j h) (i h) : ℝ)) *
              ∏ h : Fin (m + 2), |y h - x h| ^ (j h - i h) := by
        rw [Finset.abs_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun h _ => ?_
        rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
      rw [abs_mul, hprod_split]
      calc (∏ h : Fin (m + 2), (Nat.choose (j h) (i h) : ℝ)) *
            (∏ h : Fin (m + 2), |y h - x h| ^ (j h - i h)) * |(rothShift P x).coeff j|
          = ((∏ h : Fin (m + 2), (Nat.choose (j h) (i h) : ℝ)) * |(rothShift P x).coeff j|) *
              (∏ h : Fin (m + 2), |y h - x h| ^ (j h - i h)) := by ring
        _ ≤ ((2 : ℝ) ^ R * (4 * Mα * (B : ℝ)) ^ R) *
              (q 0 : ℝ) ^ (-κ * (t - 1) * (r 0 : ℝ)) :=
            mul_le_mul (mul_le_mul hch_prod hshift_coeff (by positivity) (by positivity))
              herr_prod (by positivity) (by positivity)
        _ = (8 * Mα * (B : ℝ)) ^ R * (q 0 : ℝ) ^ (-κ * (t - 1) * (r 0 : ℝ)) := by
            rw [← mul_pow]
            congr 2
            ring
    · push Not at hij
      obtain ⟨h₀, hh₀⟩ := hij
      have hch0 : (Nat.choose (j h₀) (i h₀) : ℝ) = 0 := by
        rw [Nat.choose_eq_zero_of_lt hh₀, Nat.cast_zero]
      have hprod0 :
          (∏ h : Fin (m + 2), ((Nat.choose (j h) (i h) : ℝ) * (y h - x h) ^ (j h - i h))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ h₀) (by simp [hch0])
      rw [hprod0, zero_mul, abs_zero]
      positivity
  have hcoeff_ub :
      |(rothShift P y).coeff i| ≤
        (16 * Mα * (B : ℝ)) ^ R * (q 0 : ℝ) ^ (-κ * (t - 1) * (r 0 : ℝ)) := by
    rw [rothShift_coeff_shift_eq (m + 2) P x y i]
    calc |∑ j ∈ (rothShift P x).support,
          (∏ h : Fin (m + 2), ((Nat.choose (j h) (i h) : ℝ) * (y h - x h) ^ (j h - i h))) *
            (rothShift P x).coeff j|
        ≤ ∑ j ∈ (rothShift P x).support,
            |(∏ h : Fin (m + 2), ((Nat.choose (j h) (i h) : ℝ) * (y h - x h) ^ (j h - i h))) *
              (rothShift P x).coeff j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ (rothShift P x).support,
            (8 * Mα * (B : ℝ)) ^ R * (q 0 : ℝ) ^ (-κ * (t - 1) * (r 0 : ℝ)) :=
          Finset.sum_le_sum hterm_bd
      _ = ((rothShift P x).support.card : ℝ) *
            ((8 * Mα * (B : ℝ)) ^ R * (q 0 : ℝ) ^ (-κ * (t - 1) * (r 0 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ R *
            ((8 * Mα * (B : ℝ)) ^ R * (q 0 : ℝ) ^ (-κ * (t - 1) * (r 0 : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_shift (by positivity)
      _ = (16 * Mα * (B : ℝ)) ^ R * (q 0 : ℝ) ^ (-κ * (t - 1) * (r 0 : ℝ)) := by
          rw [← mul_assoc, ← mul_pow]
          congr 2
          ring
  have hbase_ge1 : 1 ≤ 16 * Mα * (B : ℝ) := by
    have hB_real : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
    nlinarith
  have hpow_R_le : (16 * Mα * (B : ℝ)) ^ R ≤ ((16 * Mα * (B : ℝ)) ^ (m + 2)) ^ (r 0) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hbase_ge1 hR_le
  let L_log : ℝ := (r 0 : ℝ) * Real.log (q 0 : ℝ)
  have hlog_q0_pos : 0 < Real.log (q 0 : ℝ) := Real.log_pos hq0_gt1
  have hL_log_pos : 0 < L_log := mul_pos hr0_pos hlog_q0_pos
  have hlog_qh_lo : ∀ h : Fin (m + 2), L_log ≤ (r h : ℝ) * Real.log (q h : ℝ) := by
    intro h
    have h1 : Real.log ((q 0 : ℝ) ^ (r 0)) ≤ Real.log ((q h : ℝ) ^ (r h)) :=
      Real.log_le_log (pow_pos hq0_pos _) (hqq_lo h)
    simpa [L_log, Real.log_pow] using h1
  have hlog_qh_hi : ∀ h : Fin (m + 2), (r h : ℝ) * Real.log (q h : ℝ) ≤ 2 * L_log := by
    intro h
    have hqh_pos : (0 : ℝ) < (q h : ℝ) := Nat.cast_pos.mpr (hq_pos h)
    have h1 : Real.log ((q h : ℝ) ^ (r h)) ≤ Real.log (((q 0 : ℝ) ^ (r 0)) ^ 2) :=
      Real.log_le_log (pow_pos hqh_pos _) (hqq_hi h)
    rw [Real.log_pow, Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    dsimp [L_log]
    linarith
  let X_B : ℝ := (1 - ν) * t * L_log - ((m + 2 : ℕ) : ℝ) * (r 0 : ℝ) * Real.log c
  let B_exp : ℕ := if b = 1 then 0 else Nat.floor (X_B / Real.log (b : ℝ))
  have hB_cond : ∀ j ∈ P.support, B_exp ≤ ∑ h, k h * (r h - j h) := by
    intro j hj
    by_cases hb1 : b = 1
    · simp [B_exp, hb1]
    · have hb_ge2 : 2 ≤ b := by omega
      have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
      have hlog_b_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
      have hB_eq : B_exp = Nat.floor (X_B / Real.log (b : ℝ)) := by simp [B_exp, hb1]
      rw [hB_eq]
      refine nat_floor_le_of_le_cast ?_
      rw [div_le_iff₀ hlog_b_pos]
      have hterm_log : ∀ h : Fin (m + 2),
          (1 - ν) * Real.log (q h : ℝ) - Real.log c ≤ (k h : ℝ) * Real.log (b : ℝ) := by
        intro h
        have hqh_pos : (0 : ℝ) < (q h : ℝ) := Nat.cast_pos.mpr (hq_pos h)
        have hq_eq_real : (q h : ℝ) = (v h : ℝ) * (b : ℝ) ^ k h := by exact_mod_cast hq_eq h
        have hq_le_mul : (q h : ℝ) ≤ (c * (q h : ℝ) ^ ν) * (b : ℝ) ^ k h := by
          calc (q h : ℝ) = (v h : ℝ) * (b : ℝ) ^ k h := hq_eq_real
            _ ≤ (c * (q h : ℝ) ^ ν) * (b : ℝ) ^ k h :=
                mul_le_mul_of_nonneg_right (hv_bd h) (by positivity)
        have hq_rpow_pos : 0 < (q h : ℝ) ^ ν := Real.rpow_pos_of_pos hqh_pos ν
        have hq_sub_le : (q h : ℝ) ^ (1 - ν) ≤ c * (b : ℝ) ^ k h := by
          rw [Real.rpow_sub hqh_pos, Real.rpow_one, div_le_iff₀ hq_rpow_pos]
          linarith [hq_le_mul]
        have hlog_le : Real.log ((q h : ℝ) ^ (1 - ν)) ≤ Real.log (c * (b : ℝ) ^ k h) :=
          Real.log_le_log (Real.rpow_pos_of_pos hqh_pos _) hq_sub_le
        rw [Real.log_rpow hqh_pos, Real.log_mul hc_pos.ne' (pow_pos hb_pos _).ne',
          Real.log_pow] at hlog_le
        linarith
      have hterm_mul : ∀ h : Fin (m + 2),
          (1 - (j h : ℝ) / (r h : ℝ)) * (1 - ν) * L_log - (r 0 : ℝ) * Real.log c ≤
            ((k h * (r h - j h) : ℕ) : ℝ) * Real.log (b : ℝ) := by
        intro h
        have hj_le : j h ≤ r h := le_trans (MvPolynomial.monomial_le_degreeOf h hj) (hdeg h)
        have hrh_pos : (0 : ℝ) < (r h : ℝ) := Nat.cast_pos.mpr (hr_pos h)
        have hdiff_nonneg : 0 ≤ ((r h - j h : ℕ) : ℝ) := Nat.cast_nonneg _
        have hdiff_id : ((r h - j h : ℕ) : ℝ) = (r h : ℝ) * (1 - (j h : ℝ) / (r h : ℝ)) := by
          rw [Nat.cast_sub hj_le]
          field_simp [hrh_pos.ne']
        have hdiff_le_r0 : ((r h - j h : ℕ) : ℝ) ≤ (r 0 : ℝ) := by
          exact_mod_cast le_trans (Nat.sub_le _ _) (hr_le_r0 h)
        have h1_nonneg : 0 ≤ 1 - (j h : ℝ) / (r h : ℝ) := by
          rw [hdiff_id] at hdiff_nonneg
          exact nonneg_of_mul_nonneg_right hdiff_nonneg hrh_pos
        have hlog_c_nonneg : 0 ≤ Real.log c := Real.log_nonneg hc
        have hmul1 : ((r h - j h : ℕ) : ℝ) * ((1 - ν) * Real.log (q h : ℝ) - Real.log c) ≤
            ((k h * (r h - j h) : ℕ) : ℝ) * Real.log (b : ℝ) := by
          have := mul_le_mul_of_nonneg_left (hterm_log h) hdiff_nonneg
          simpa [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using this
        have hmul2 : (1 - (j h : ℝ) / (r h : ℝ)) * (1 - ν) * L_log ≤
            ((r h - j h : ℕ) : ℝ) * ((1 - ν) * Real.log (q h : ℝ)) := by
          have hL := mul_le_mul_of_nonneg_left (hlog_qh_lo h)
            (mul_nonneg h1_nonneg (sub_nonneg.mpr hν1))
          calc (1 - (j h : ℝ) / (r h : ℝ)) * (1 - ν) * L_log
              ≤ (1 - (j h : ℝ) / (r h : ℝ)) * (1 - ν) * ((r h : ℝ) * Real.log (q h : ℝ)) := by
                linarith
            _ = ((r h - j h : ℕ) : ℝ) * ((1 - ν) * Real.log (q h : ℝ)) := by
                rw [hdiff_id]; ring
        have hmul3 : ((r h - j h : ℕ) : ℝ) * Real.log c ≤ (r 0 : ℝ) * Real.log c :=
          mul_le_mul_of_nonneg_right hdiff_le_r0 hlog_c_nonneg
        linarith
      have hsum_le : X_B ≤ (∑ h : Fin (m + 2), ((k h * (r h - j h) : ℕ) : ℝ)) * Real.log (b : ℝ) := by
        have hsum_rem : t ≤ ∑ h : Fin (m + 2), (1 - (j h : ℝ) / (r h : ℝ)) := by
          have hid : ∑ h : Fin (m + 2), (1 - (j h : ℝ) / (r h : ℝ)) =
              ((m + 2 : ℕ) : ℝ) - ∑ h : Fin (m + 2), (j h : ℝ) / (r h : ℝ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
          linarith [(hslab j hj).2]
        have hX_le : X_B ≤ ∑ h : Fin (m + 2),
            ((1 - (j h : ℝ) / (r h : ℝ)) * (1 - ν) * L_log - (r 0 : ℝ) * Real.log c) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hmul := mul_le_mul_of_nonneg_right hsum_rem
            (mul_nonneg (sub_nonneg.mpr hν1) hL_log_pos.le)
          dsimp [X_B]
          linarith
        calc X_B ≤ ∑ h : Fin (m + 2),
              ((1 - (j h : ℝ) / (r h : ℝ)) * (1 - ν) * L_log - (r 0 : ℝ) * Real.log c) := hX_le
          _ ≤ ∑ h : Fin (m + 2), ((k h * (r h - j h) : ℕ) : ℝ) * Real.log (b : ℝ) :=
              Finset.sum_le_sum fun h _ => hterm_mul h
          _ = (∑ h : Fin (m + 2), ((k h * (r h - j h) : ℕ) : ℝ)) * Real.log (b : ℝ) := by
              rw [← Finset.sum_mul]
      simpa [Nat.cast_sum] using hsum_le
  have hB_lb : (q 0 : ℝ) ^ ((1 - ν) * t * (r 0 : ℝ)) ≤
      (b : ℝ) ^ (r 0) * c ^ ((m + 2) * r 0) * (b : ℝ) ^ B_exp := by
    have hq_exp : (q 0 : ℝ) ^ ((1 - ν) * t * (r 0 : ℝ)) =
        Real.exp X_B * c ^ ((m + 2) * r 0) := by
      have h1 : (q 0 : ℝ) ^ ((1 - ν) * t * (r 0 : ℝ)) = Real.exp ((1 - ν) * t * L_log) := by
        rw [Real.rpow_def_of_pos hq0_pos]
        congr 1
        dsimp [L_log]
        ring
      have h2 : c ^ ((m + 2) * r 0) =
          Real.exp (((m + 2 : ℕ) : ℝ) * (r 0 : ℝ) * Real.log c) := by
        rw [← Real.rpow_natCast c ((m + 2) * r 0), Real.rpow_def_of_pos hc_pos]
        congr 1
        push_cast
        ring
      rw [h1, h2, ← Real.exp_add]
      congr 1
      dsimp [X_B]
      ring
    have hexp_B : Real.exp X_B ≤ (b : ℝ) * (b : ℝ) ^ B_exp := by
      by_cases hb1 : b = 1
      · have hν_eq : ν = 1 := hb_deg hb1
        have hX_le : X_B ≤ 0 := by
          have hlog_c_nonneg : 0 ≤ Real.log c := Real.log_nonneg hc
          have hc_term : 0 ≤ ((m + 2 : ℕ) : ℝ) * (r 0 : ℝ) * Real.log c := by positivity
          have hν_term : (1 - ν) * t * L_log = 0 := by rw [hν_eq]; ring
          dsimp [X_B]
          linarith
        have hexp_le1 : Real.exp X_B ≤ 1 := Real.exp_le_one_iff.mpr hX_le
        simpa [B_exp, hb1] using hexp_le1
      · have hb_ge2 : 2 ≤ b := by omega
        have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
        have hlog_b_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
        have hB_eq : B_exp = Nat.floor (X_B / Real.log (b : ℝ)) := by simp [B_exp, hb1]
        have hlt_floor : X_B / Real.log (b : ℝ) < (B_exp : ℝ) + 1 := by
          rw [hB_eq]
          exact Nat.lt_floor_add_one _
        have hX_lt : X_B < ((B_exp : ℝ) + 1) * Real.log (b : ℝ) :=
          (div_lt_iff₀ hlog_b_pos).mp hlt_floor
        have hexp_lt : Real.exp X_B < Real.exp (((B_exp : ℝ) + 1) * Real.log (b : ℝ)) :=
          Real.exp_lt_exp.mpr hX_lt
        have hexp_eq : Real.exp (((B_exp : ℝ) + 1) * Real.log (b : ℝ)) =
            (b : ℝ) * (b : ℝ) ^ B_exp := by
          rw [mul_comm, ← Real.rpow_def_of_pos hb_pos, Real.rpow_add hb_pos, Real.rpow_one,
            Real.rpow_natCast]
          ring
        exact (hexp_lt.trans_eq hexp_eq).le
    have hb_le_pow : (b : ℝ) ≤ (b : ℝ) ^ (r 0) := le_self_pow₀ hb_ge1 (by omega : r 0 ≠ 0)
    rw [hq_exp]
    calc Real.exp X_B * c ^ ((m + 2) * r 0)
        ≤ ((b : ℝ) * (b : ℝ) ^ B_exp) * c ^ ((m + 2) * r 0) :=
          mul_le_mul_of_nonneg_right hexp_B (by positivity)
      _ = (b : ℝ) * c ^ ((m + 2) * r 0) * (b : ℝ) ^ B_exp := by ring
      _ ≤ (b : ℝ) ^ (r 0) * c ^ ((m + 2) * r 0) * (b : ℝ) ^ B_exp := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb_le_pow (by positivity))
            (by positivity)
  let X_A : ℝ := ((1 - μ) * t - 2) * L_log -
    ((m + 2 : ℕ) : ℝ) * (r 0 : ℝ) * Real.log (c * M_inv) - (r 0 : ℝ) * Real.log Mα
  let A_exp : ℕ := if a = 1 then 0 else Nat.floor (X_A / Real.log (a : ℝ))
  have hA_cond : ∀ j ∈ P.support, A_exp ≤ ∑ h, l h * (j h - i h) := by
    intro j hj
    by_cases ha1 : a = 1
    · simp [A_exp, ha1]
    · have ha_ge2 : 2 ≤ a := by omega
      have ha_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
      have hlog_a_pos : 0 < Real.log (a : ℝ) := Real.log_pos ha_gt1
      have hA_eq : A_exp = Nat.floor (X_A / Real.log (a : ℝ)) := by simp [A_exp, ha1]
      rw [hA_eq]
      refine nat_floor_le_of_le_cast ?_
      rw [div_le_iff₀ hlog_a_pos]
      have hterm_lo : ∀ h : Fin (m + 2),
          (1 - μ) * Real.log (q h : ℝ) - Real.log (c * M_inv) ≤ (l h : ℝ) * Real.log (a : ℝ) := by
        intro h
        have hqh_pos : (0 : ℝ) < (q h : ℝ) := Nat.cast_pos.mpr (hq_pos h)
        have hph_pos : 0 < |(p h : ℝ)| := lt_of_lt_of_le (mul_pos (by linarith) hqh_pos) (hp_lo h)
        have hq_div_le : (q h : ℝ) / M_inv ≤ |(p h : ℝ)| := by
          rw [div_le_iff₀ hM_inv_pos]
          calc (q h : ℝ) = ((|α| / 2) * (q h : ℝ)) * (2 / |α|) := by
                field_simp [habs_pos.ne']
            _ ≤ |(p h : ℝ)| * M_inv := mul_le_mul (hp_lo h) h2_div_le (by positivity) (by positivity)
        have hp_eq_abs : |(p h : ℝ)| = |(u h : ℝ)| * (a : ℝ) ^ l h := by
          have hpR : (p h : ℝ) = (u h : ℝ) * (a : ℝ) ^ l h := by exact_mod_cast hp_eq h
          rw [hpR, abs_mul, abs_of_nonneg (pow_nonneg ha_pos.le _)]
        have hp_le_mul : |(p h : ℝ)| ≤ (c * |(p h : ℝ)| ^ μ) * (a : ℝ) ^ l h := by
          calc |(p h : ℝ)| = |(u h : ℝ)| * (a : ℝ) ^ l h := hp_eq_abs
            _ ≤ (c * |(p h : ℝ)| ^ μ) * (a : ℝ) ^ l h :=
                mul_le_mul_of_nonneg_right (hu_bd h) (by positivity)
        have hp_sub_le : |(p h : ℝ)| ^ (1 - μ) ≤ c * (a : ℝ) ^ l h := by
          have hp_rpow_pos : 0 < |(p h : ℝ)| ^ μ := Real.rpow_pos_of_pos hph_pos μ
          rw [Real.rpow_sub hph_pos, Real.rpow_one, div_le_iff₀ hp_rpow_pos]
          linarith [hp_le_mul]
        have hMinv_rpow_le : M_inv ^ (1 - μ) ≤ M_inv := by
          calc M_inv ^ (1 - μ) ≤ M_inv ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hM_inv_ge1 (by linarith)
            _ = M_inv := Real.rpow_one M_inv
        have hq_sub_le : (q h : ℝ) ^ (1 - μ) ≤ (c * M_inv) * (a : ℝ) ^ l h := by
          have h1 : ((q h : ℝ) / M_inv) ^ (1 - μ) ≤ |(p h : ℝ)| ^ (1 - μ) :=
            Real.rpow_le_rpow (by positivity) hq_div_le (sub_nonneg.mpr hμ1)
          rw [Real.div_rpow hqh_pos.le hM_inv_pos.le] at h1
          have h2 : (q h : ℝ) ^ (1 - μ) / M_inv ≤ (q h : ℝ) ^ (1 - μ) / M_inv ^ (1 - μ) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hqh_pos.le _)
              (Real.rpow_pos_of_pos hM_inv_pos _) hMinv_rpow_le
          have h3 : (q h : ℝ) ^ (1 - μ) / M_inv ≤ c * (a : ℝ) ^ l h :=
            h2.trans (h1.trans hp_sub_le)
          have h4 := (div_le_iff₀ hM_inv_pos).mp h3
          linarith [h4]
        have hlog_le : Real.log ((q h : ℝ) ^ (1 - μ)) ≤ Real.log ((c * M_inv) * (a : ℝ) ^ l h) :=
          Real.log_le_log (Real.rpow_pos_of_pos hqh_pos _) hq_sub_le
        rw [Real.log_rpow hqh_pos, Real.log_mul (mul_pos hc_pos hM_inv_pos).ne'
          (pow_pos ha_pos _).ne', Real.log_pow] at hlog_le
        linarith
      have hterm_hi : ∀ h : Fin (m + 2),
          (l h : ℝ) * Real.log (a : ℝ) ≤ Real.log (q h : ℝ) + Real.log Mα := by
        intro h
        have hqh_pos : (0 : ℝ) < (q h : ℝ) := Nat.cast_pos.mpr (hq_pos h)
        have hph_pos : 0 < |(p h : ℝ)| := lt_of_lt_of_le (mul_pos (by linarith) hqh_pos) (hp_lo h)
        have hp_eq_abs : |(p h : ℝ)| = |(u h : ℝ)| * (a : ℝ) ^ l h := by
          have hpR : (p h : ℝ) = (u h : ℝ) * (a : ℝ) ^ l h := by exact_mod_cast hp_eq h
          rw [hpR, abs_mul, abs_of_nonneg (pow_nonneg ha_pos.le _)]
        have hu_ne : u h ≠ 0 := by
          intro hu0
          rw [hu0, Int.cast_zero, abs_zero, zero_mul] at hp_eq_abs
          linarith
        have hu_ge1 : (1 : ℝ) ≤ |(u h : ℝ)| := by
          have : (1 : ℤ) ≤ |u h| := Int.one_le_abs hu_ne
          exact_mod_cast this
        have ha_pow_le : (a : ℝ) ^ l h ≤ Mα * (q h : ℝ) := by
          calc (a : ℝ) ^ l h ≤ |(u h : ℝ)| * (a : ℝ) ^ l h :=
                le_mul_of_one_le_left (by positivity) hu_ge1
            _ = |(p h : ℝ)| := hp_eq_abs.symm
            _ ≤ Mα * (q h : ℝ) := hp_hi h
        have hlog_le : Real.log ((a : ℝ) ^ l h) ≤ Real.log (Mα * (q h : ℝ)) :=
          Real.log_le_log (pow_pos ha_pos _) ha_pow_le
        rw [Real.log_pow, Real.log_mul hMα_pos.ne' hqh_pos.ne'] at hlog_le
        linarith
      have hterm_diff : ∀ h : Fin (m + 2),
          ((j h : ℝ) / (r h : ℝ)) * (1 - μ) * L_log - (r 0 : ℝ) * Real.log (c * M_inv) -
              ((i h : ℝ) / (r h : ℝ)) * (2 * L_log) - (i h : ℝ) * Real.log Mα ≤
            ((l h * (j h - i h) : ℕ) : ℝ) * Real.log (a : ℝ) := by
        intro h
        have hj_le : j h ≤ r h := le_trans (MvPolynomial.monomial_le_degreeOf h hj) (hdeg h)
        have hrh_pos : (0 : ℝ) < (r h : ℝ) := Nat.cast_pos.mpr (hr_pos h)
        have hj_le_r0 : (j h : ℝ) ≤ (r 0 : ℝ) := by exact_mod_cast le_trans hj_le (hr_le_r0 h)
        have hlog_cM_nonneg : 0 ≤ Real.log (c * M_inv) :=
          Real.log_nonneg (one_le_mul_of_one_le_of_one_le hc hM_inv_ge1)
        have hj_nonneg : (0 : ℝ) ≤ (j h : ℝ) := Nat.cast_nonneg _
        have hi_nonneg : (0 : ℝ) ≤ (i h : ℝ) := Nat.cast_nonneg _
        have hj_mul1 : (j h : ℝ) * ((1 - μ) * Real.log (q h : ℝ) - Real.log (c * M_inv)) ≤
            (j h : ℝ) * ((l h : ℝ) * Real.log (a : ℝ)) :=
          mul_le_mul_of_nonneg_left (hterm_lo h) hj_nonneg
        have hi_mul1 : (i h : ℝ) * ((l h : ℝ) * Real.log (a : ℝ)) ≤
            (i h : ℝ) * (Real.log (q h : ℝ) + Real.log Mα) :=
          mul_le_mul_of_nonneg_left (hterm_hi h) hi_nonneg
        have hj_mul2 : ((j h : ℝ) / (r h : ℝ)) * (1 - μ) * L_log ≤
            (j h : ℝ) * ((1 - μ) * Real.log (q h : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left (hlog_qh_lo h)
            (mul_nonneg (div_nonneg hj_nonneg hrh_pos.le) (sub_nonneg.mpr hμ1))
          have hid : (j h : ℝ) / (r h : ℝ) * (1 - μ) * ((r h : ℝ) * Real.log (q h : ℝ)) =
              (j h : ℝ) * ((1 - μ) * Real.log (q h : ℝ)) := by
            field_simp [hrh_pos.ne']
          linarith [h1, hid]
        have hj_mul3 : (j h : ℝ) * Real.log (c * M_inv) ≤ (r 0 : ℝ) * Real.log (c * M_inv) :=
          mul_le_mul_of_nonneg_right hj_le_r0 hlog_cM_nonneg
        have hi_mul2 : (i h : ℝ) * Real.log (q h : ℝ) ≤ ((i h : ℝ) / (r h : ℝ)) * (2 * L_log) := by
          have h1 := mul_le_mul_of_nonneg_left (hlog_qh_hi h)
            (div_nonneg hi_nonneg hrh_pos.le)
          have hid : (i h : ℝ) / (r h : ℝ) * ((r h : ℝ) * Real.log (q h : ℝ)) =
              (i h : ℝ) * Real.log (q h : ℝ) := by
            field_simp [hrh_pos.ne']
          linarith [h1, hid]
        have hdiff_nat : ((j h : ℝ) - (i h : ℝ)) * ((l h : ℝ) * Real.log (a : ℝ)) ≤
            ((l h * (j h - i h) : ℕ) : ℝ) * Real.log (a : ℝ) := by
          have h1 : ((j h : ℝ) - (i h : ℝ)) * ((l h : ℝ) * Real.log (a : ℝ)) ≤
              ((j h - i h : ℕ) : ℝ) * ((l h : ℝ) * Real.log (a : ℝ)) :=
            mul_le_mul_of_nonneg_right (cast_sub_le_nat_sub_cast (j h) (i h))
              (mul_nonneg (Nat.cast_nonneg _) hlog_a_pos.le)
          calc ((j h : ℝ) - (i h : ℝ)) * ((l h : ℝ) * Real.log (a : ℝ))
              ≤ ((j h - i h : ℕ) : ℝ) * ((l h : ℝ) * Real.log (a : ℝ)) := h1
            _ = ((l h * (j h - i h) : ℕ) : ℝ) * Real.log (a : ℝ) := by
              rw [Nat.cast_mul]; ring
        linarith
      have hi_sum_le_r0 : (∑ h : Fin (m + 2), (i h : ℝ)) ≤ (r 0 : ℝ) := by
        have h1 : ∀ h : Fin (m + 2), (i h : ℝ) ≤ (r 0 : ℝ) * ((i h : ℝ) / (r h : ℝ)) := by
          intro h
          have hrh_pos : (0 : ℝ) < (r h : ℝ) := Nat.cast_pos.mpr (hr_pos h)
          have hr_le : (r h : ℝ) ≤ (r 0 : ℝ) := by exact_mod_cast hr_le_r0 h
          calc (i h : ℝ) = (r h : ℝ) * ((i h : ℝ) / (r h : ℝ)) := by field_simp [hrh_pos.ne']
            _ ≤ (r 0 : ℝ) * ((i h : ℝ) / (r h : ℝ)) :=
              mul_le_mul_of_nonneg_right hr_le (div_nonneg (Nat.cast_nonneg _) hrh_pos.le)
        calc (∑ h : Fin (m + 2), (i h : ℝ))
            ≤ ∑ h : Fin (m + 2), (r 0 : ℝ) * ((i h : ℝ) / (r h : ℝ)) :=
              Finset.sum_le_sum fun h _ => h1 h
          _ = (r 0 : ℝ) * ∑ h : Fin (m + 2), (i h : ℝ) / (r h : ℝ) := by rw [← Finset.mul_sum]
          _ ≤ (r 0 : ℝ) * 1 := mul_le_mul_of_nonneg_left hi.le hr0_pos.le
          _ = (r 0 : ℝ) := mul_one _
      have hsum_le : X_A ≤ (∑ h : Fin (m + 2), ((l h * (j h - i h) : ℕ) : ℝ)) * Real.log (a : ℝ) := by
        have hj_term_le : (1 - μ) * t * L_log ≤
            (∑ h : Fin (m + 2), (j h : ℝ) / (r h : ℝ)) * (1 - μ) * L_log := by
          have h1 := mul_le_mul_of_nonneg_right (hslab j hj).1
            (mul_nonneg (sub_nonneg.mpr hμ1) hL_log_pos.le)
          linarith
        have hi_term_le : (∑ h : Fin (m + 2), (i h : ℝ) / (r h : ℝ)) * (2 * L_log) ≤ 2 * L_log :=
          (mul_le_mul_of_nonneg_right hi.le (by positivity : 0 ≤ 2 * L_log)).trans_eq (one_mul _)
        have hi_Mα_le : (∑ h : Fin (m + 2), (i h : ℝ)) * Real.log Mα ≤ (r 0 : ℝ) * Real.log Mα :=
          mul_le_mul_of_nonneg_right hi_sum_le_r0 (Real.log_nonneg hMα)
        have hX_le : X_A ≤ ∑ h : Fin (m + 2),
            (((j h : ℝ) / (r h : ℝ)) * (1 - μ) * L_log - (r 0 : ℝ) * Real.log (c * M_inv) -
              ((i h : ℝ) / (r h : ℝ)) * (2 * L_log) - (i h : ℝ) * Real.log Mα) := by
          simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          dsimp [X_A]
          linarith
        calc X_A ≤ ∑ h : Fin (m + 2),
              (((j h : ℝ) / (r h : ℝ)) * (1 - μ) * L_log - (r 0 : ℝ) * Real.log (c * M_inv) -
                ((i h : ℝ) / (r h : ℝ)) * (2 * L_log) - (i h : ℝ) * Real.log Mα) := hX_le
          _ ≤ ∑ h : Fin (m + 2), ((l h * (j h - i h) : ℕ) : ℝ) * Real.log (a : ℝ) :=
              Finset.sum_le_sum fun h _ => hterm_diff h
          _ = (∑ h : Fin (m + 2), ((l h * (j h - i h) : ℕ) : ℝ)) * Real.log (a : ℝ) := by
              rw [← Finset.sum_mul]
      simpa [Nat.cast_sum] using hsum_le
  have hA_lb : (q 0 : ℝ) ^ (((1 - μ) * t - 2) * (r 0 : ℝ)) ≤
      (a : ℝ) ^ (r 0) * (c * M_inv) ^ ((m + 2) * r 0) * Mα ^ (r 0) * (a : ℝ) ^ A_exp := by
    have hq_exp : (q 0 : ℝ) ^ (((1 - μ) * t - 2) * (r 0 : ℝ)) =
        Real.exp X_A * ((c * M_inv) ^ ((m + 2) * r 0) * Mα ^ (r 0)) := by
      have h1 : (q 0 : ℝ) ^ (((1 - μ) * t - 2) * (r 0 : ℝ)) =
          Real.exp (((1 - μ) * t - 2) * L_log) := by
        rw [Real.rpow_def_of_pos hq0_pos]
        congr 1
        dsimp [L_log]
        ring
      have h2 : (c * M_inv) ^ ((m + 2) * r 0) =
          Real.exp (((m + 2 : ℕ) : ℝ) * (r 0 : ℝ) * Real.log (c * M_inv)) := by
        rw [← Real.rpow_natCast (c * M_inv) ((m + 2) * r 0),
          Real.rpow_def_of_pos (mul_pos hc_pos hM_inv_pos)]
        congr 1
        push_cast
        ring
      have h3 : Mα ^ (r 0) = Real.exp ((r 0 : ℝ) * Real.log Mα) := by
        rw [← Real.rpow_natCast Mα (r 0), Real.rpow_def_of_pos hMα_pos]
        ring_nf
      rw [h1, h2, h3, ← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [X_A]
      ring
    have hexp_A : Real.exp X_A ≤ (a : ℝ) * (a : ℝ) ^ A_exp := by
      by_cases ha1 : a = 1
      · have hμ_eq : μ = 1 := ha_deg ha1
        have hX_le : X_A ≤ 0 := by
          have hlog_cM_nonneg : 0 ≤ Real.log (c * M_inv) :=
            Real.log_nonneg (one_le_mul_of_one_le_of_one_le hc hM_inv_ge1)
          have hlog_Mα_nonneg : 0 ≤ Real.log Mα := Real.log_nonneg hMα
          have hcM_term : 0 ≤ ((m + 2 : ℕ) : ℝ) * (r 0 : ℝ) * Real.log (c * M_inv) := by positivity
          have hMα_term : 0 ≤ (r 0 : ℝ) * Real.log Mα := by positivity
          have hμ_term : ((1 - μ) * t - 2) * L_log = (-2) * L_log := by rw [hμ_eq]; ring
          dsimp [X_A]
          linarith [hL_log_pos]
        have hexp_le1 : Real.exp X_A ≤ 1 := Real.exp_le_one_iff.mpr hX_le
        simpa [A_exp, ha1] using hexp_le1
      · have ha_ge2 : 2 ≤ a := by omega
        have ha_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
        have hlog_a_pos : 0 < Real.log (a : ℝ) := Real.log_pos ha_gt1
        have hA_eq : A_exp = Nat.floor (X_A / Real.log (a : ℝ)) := by simp [A_exp, ha1]
        have hlt_floor : X_A / Real.log (a : ℝ) < (A_exp : ℝ) + 1 := by
          rw [hA_eq]
          exact Nat.lt_floor_add_one _
        have hX_lt : X_A < ((A_exp : ℝ) + 1) * Real.log (a : ℝ) :=
          (div_lt_iff₀ hlog_a_pos).mp hlt_floor
        have hexp_lt : Real.exp X_A < Real.exp (((A_exp : ℝ) + 1) * Real.log (a : ℝ)) :=
          Real.exp_lt_exp.mpr hX_lt
        have hexp_eq : Real.exp (((A_exp : ℝ) + 1) * Real.log (a : ℝ)) =
            (a : ℝ) * (a : ℝ) ^ A_exp := by
          rw [mul_comm, ← Real.rpow_def_of_pos ha_pos, Real.rpow_add ha_pos, Real.rpow_one,
            Real.rpow_natCast]
          ring
        exact (hexp_lt.trans_eq hexp_eq).le
    have ha_le_pow : (a : ℝ) ≤ (a : ℝ) ^ (r 0) := le_self_pow₀ ha_ge1 (by omega : r 0 ≠ 0)
    rw [hq_exp]
    calc Real.exp X_A * ((c * M_inv) ^ ((m + 2) * r 0) * Mα ^ (r 0))
        ≤ ((a : ℝ) * (a : ℝ) ^ A_exp) * ((c * M_inv) ^ ((m + 2) * r 0) * Mα ^ (r 0)) :=
          mul_le_mul_of_nonneg_right hexp_A (by positivity)
      _ = (a : ℝ) * (c * M_inv) ^ ((m + 2) * r 0) * Mα ^ (r 0) * (a : ℝ) ^ A_exp := by ring
      _ ≤ (a : ℝ) ^ (r 0) * (c * M_inv) ^ ((m + 2) * r 0) * Mα ^ (r 0) * (a : ℝ) ^ A_exp := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ha_le_pow (by positivity)) (by positivity))
            (by positivity)
  let K_ab : ℝ := (a : ℝ) * (b : ℝ) * Mα * (c ^ 2 * M_inv) ^ (m + 2)
  have hK_ab_ge1 : 1 ≤ K_ab := by
    have h1 : 1 ≤ (a : ℝ) * (b : ℝ) := one_le_mul_of_one_le_of_one_le ha_ge1 hb_ge1
    have h2 : 1 ≤ c ^ 2 * M_inv :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) hM_inv_ge1
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hMα) (one_le_pow₀ h2)
  have hK_ab_pow_pos : 0 < K_ab ^ (r 0) := pow_pos (by linarith) _
  have hAB_lb : (q 0 : ℝ) ^ (((2 - μ - ν) * t - 2) * (r 0 : ℝ)) ≤
      K_ab ^ (r 0) * ((a : ℝ) ^ A_exp * (b : ℝ) ^ B_exp) := by
    have hmul := mul_le_mul hA_lb hB_lb (by positivity) (by positivity)
    have hlhs : (q 0 : ℝ) ^ (((1 - μ) * t - 2) * (r 0 : ℝ)) *
        (q 0 : ℝ) ^ ((1 - ν) * t * (r 0 : ℝ)) =
        (q 0 : ℝ) ^ (((2 - μ - ν) * t - 2) * (r 0 : ℝ)) := by
      rw [← Real.rpow_add hq0_pos]
      congr 1
      ring
    have hrhs : ((a : ℝ) ^ (r 0) * (c * M_inv) ^ ((m + 2) * r 0) * Mα ^ (r 0) * (a : ℝ) ^ A_exp) *
          ((b : ℝ) ^ (r 0) * c ^ ((m + 2) * r 0) * (b : ℝ) ^ B_exp) =
        K_ab ^ (r 0) * ((a : ℝ) ^ A_exp * (b : ℝ) ^ B_exp) := by
      have hc_id : (c * M_inv) ^ ((m + 2) * r 0) * c ^ ((m + 2) * r 0) =
          ((c ^ 2 * M_inv) ^ (m + 2)) ^ (r 0) := by
        rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
        congr 1
        ring
      calc ((a : ℝ) ^ (r 0) * (c * M_inv) ^ ((m + 2) * r 0) * Mα ^ (r 0) * (a : ℝ) ^ A_exp) *
            ((b : ℝ) ^ (r 0) * c ^ ((m + 2) * r 0) * (b : ℝ) ^ B_exp)
          = ((a : ℝ) ^ (r 0) * (b : ℝ) ^ (r 0) * Mα ^ (r 0) *
              ((c * M_inv) ^ ((m + 2) * r 0) * c ^ ((m + 2) * r 0))) *
              ((a : ℝ) ^ A_exp * (b : ℝ) ^ B_exp) := by ring
        _ = ((a : ℝ) ^ (r 0) * (b : ℝ) ^ (r 0) * Mα ^ (r 0) *
              ((c ^ 2 * M_inv) ^ (m + 2)) ^ (r 0)) *
              ((a : ℝ) ^ A_exp * (b : ℝ) ^ B_exp) := by rw [hc_id]
        _ = K_ab ^ (r 0) * ((a : ℝ) ^ A_exp * (b : ℝ) ^ B_exp) := by
            simp only [K_ab, mul_pow]
    calc (q 0 : ℝ) ^ (((2 - μ - ν) * t - 2) * (r 0 : ℝ))
        = (q 0 : ℝ) ^ (((1 - μ) * t - 2) * (r 0 : ℝ)) * (q 0 : ℝ) ^ ((1 - ν) * t * (r 0 : ℝ)) :=
          hlhs.symm
      _ ≤ ((a : ℝ) ^ (r 0) * (c * M_inv) ^ ((m + 2) * r 0) * Mα ^ (r 0) * (a : ℝ) ^ A_exp) *
            ((b : ℝ) ^ (r 0) * c ^ ((m + 2) * r 0) * (b : ℝ) ^ B_exp) := hmul
      _ = K_ab ^ (r 0) * ((a : ℝ) ^ A_exp * (b : ℝ) ^ B_exp) := hrhs
  let Δ : ℝ := κ * (t - 1) + (2 - μ - ν) * t - 2 - ((m : ℝ) + 3)
  have hC_pow : ((16 * Mα * (B : ℝ)) ^ (m + 2) * K_ab) ^ (r 0) < (q 0 : ℝ) ^ (Δ * (r 0 : ℝ)) := by
    have hC' : (16 * Mα * (B : ℝ)) ^ (m + 2) * K_ab < (q 0 : ℝ) ^ Δ := hC_all
    have hpow := pow_lt_pow_left₀ hC' (by positivity) (by omega : r 0 ≠ 0)
    rwa [← Real.rpow_natCast ((q 0 : ℝ) ^ Δ) (r 0), ← Real.rpow_mul hq0_pos.le] at hpow
  have hq_prod_cast :
      (∏ h : Fin (m + 2), (q h : ℝ) ^ (r h)) ≤ (q 0 : ℝ) ^ (((m : ℝ) + 3) * (r 0 : ℝ)) := by
    have hpow_eq : (q 0 : ℝ) ^ ((m + 3) * r 0) = (q 0 : ℝ) ^ (((m : ℝ) + 3) * (r 0 : ℝ)) := by
      rw [← Real.rpow_natCast (q 0 : ℝ) ((m + 3) * r 0)]
      congr 1
      push_cast
      ring
    exact hq_prod_hi.trans_eq hpow_eq
  have hden_lt : (∏ h : Fin (m + 2), (q h : ℝ) ^ (r h)) * |(rothShift P y).coeff i| <
      (a : ℝ) ^ A_exp * (b : ℝ) ^ B_exp := by
    have hmul_K : ((∏ h : Fin (m + 2), (q h : ℝ) ^ (r h)) * |(rothShift P y).coeff i|) *
          K_ab ^ (r 0) <
        ((a : ℝ) ^ A_exp * (b : ℝ) ^ B_exp) * K_ab ^ (r 0) := by
      have h1 : (16 * Mα * (B : ℝ)) ^ R * K_ab ^ (r 0) * (q 0 : ℝ) ^ (-κ * (t - 1) * (r 0 : ℝ)) <
          (q 0 : ℝ) ^ (Δ * (r 0 : ℝ)) * (q 0 : ℝ) ^ (-κ * (t - 1) * (r 0 : ℝ)) := by
        have hleft_le : (16 * Mα * (B : ℝ)) ^ R * K_ab ^ (r 0) ≤
            ((16 * Mα * (B : ℝ)) ^ (m + 2) * K_ab) ^ (r 0) :=
          (mul_le_mul_of_nonneg_right hpow_R_le hK_ab_pow_pos.le).trans_eq (mul_pow _ _ _).symm
        exact mul_lt_mul_of_pos_right (hleft_le.trans_lt hC_pow) (Real.rpow_pos_of_pos hq0_pos _)
      have h2 : ((∏ h : Fin (m + 2), (q h : ℝ) ^ (r h)) * |(rothShift P y).coeff i|) *
            K_ab ^ (r 0) <
          (q 0 : ℝ) ^ (((m : ℝ) + 3) * (r 0 : ℝ)) *
            ((q 0 : ℝ) ^ (Δ * (r 0 : ℝ)) * (q 0 : ℝ) ^ (-κ * (t - 1) * (r 0 : ℝ))) := by
        have hc_K : |(rothShift P y).coeff i| * K_ab ^ (r 0) <
            (q 0 : ℝ) ^ (Δ * (r 0 : ℝ)) * (q 0 : ℝ) ^ (-κ * (t - 1) * (r 0 : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hcoeff_ub hK_ab_pow_pos.le
          have hrearr : (16 * Mα * (B : ℝ)) ^ R * (q 0 : ℝ) ^ (-κ * (t - 1) * (r 0 : ℝ)) *
                K_ab ^ (r 0) =
              (16 * Mα * (B : ℝ)) ^ R * K_ab ^ (r 0) * (q 0 : ℝ) ^ (-κ * (t - 1) * (r 0 : ℝ)) := by
            ring
          rw [hrearr] at this
          exact this.trans_lt h1
        have hprod_pos : 0 < ∏ h : Fin (m + 2), (q h : ℝ) ^ (r h) :=
          Finset.prod_pos fun h _ => pow_pos (Nat.cast_pos.mpr (hq_pos h)) _
        calc ((∏ h : Fin (m + 2), (q h : ℝ) ^ (r h)) * |(rothShift P y).coeff i|) * K_ab ^ (r 0)
            = (∏ h : Fin (m + 2), (q h : ℝ) ^ (r h)) * (|(rothShift P y).coeff i| * K_ab ^ (r 0)) := by
              ring
          _ < (q 0 : ℝ) ^ (((m : ℝ) + 3) * (r 0 : ℝ)) *
                ((q 0 : ℝ) ^ (Δ * (r 0 : ℝ)) * (q 0 : ℝ) ^ (-κ * (t - 1) * (r 0 : ℝ))) :=
              mul_lt_mul' hq_prod_cast hc_K (mul_nonneg (abs_nonneg _) hK_ab_pow_pos.le)
                (Real.rpow_pos_of_pos hq0_pos _)
      have h3 : (q 0 : ℝ) ^ (((m : ℝ) + 3) * (r 0 : ℝ)) *
            ((q 0 : ℝ) ^ (Δ * (r 0 : ℝ)) * (q 0 : ℝ) ^ (-κ * (t - 1) * (r 0 : ℝ))) =
          (q 0 : ℝ) ^ (((2 - μ - ν) * t - 2) * (r 0 : ℝ)) := by
        rw [← Real.rpow_add hq0_pos, ← Real.rpow_add hq0_pos]
        congr 1
        dsimp [Δ]
        ring
      have h4 : (q 0 : ℝ) ^ (((2 - μ - ν) * t - 2) * (r 0 : ℝ)) ≤
          ((a : ℝ) ^ A_exp * (b : ℝ) ^ B_exp) * K_ab ^ (r 0) :=
        hAB_lb.trans_eq (mul_comm _ _)
      exact (h2.trans_eq h3).trans_le h4
    exact lt_of_mul_lt_mul_right hmul_K hK_ab_pow_pos.le
  obtain ⟨Z, hZ⟩ := rothShift_two_sided_divisibility (m + 2) P r k l u v a b A_exp B_exp
    ha hb hv_pos hdeg i hA_cond hB_cond
  have hy_eq : (fun h => ((u h : ℝ) * (a : ℝ) ^ l h) / ((v h : ℝ) * (b : ℝ) ^ k h)) = y := by
    ext h
    have hpR : (p h : ℝ) = (u h : ℝ) * (a : ℝ) ^ l h := by exact_mod_cast hp_eq h
    have hqR : (q h : ℝ) = (v h : ℝ) * (b : ℝ) ^ k h := by exact_mod_cast hq_eq h
    simp [y, hpR, hqR]
  have hprod_eq : (∏ h : Fin (m + 2), ((v h : ℝ) * (b : ℝ) ^ k h) ^ r h) =
      ∏ h : Fin (m + 2), (q h : ℝ) ^ (r h) := by
    refine Finset.prod_congr rfl fun h _ => ?_
    have hqR : (q h : ℝ) = (v h : ℝ) * (b : ℝ) ^ k h := by exact_mod_cast hq_eq h
    rw [hqR]
  rw [hy_eq, hprod_eq] at hZ
  have hprod_pos : 0 < ∏ h : Fin (m + 2), (q h : ℝ) ^ (r h) :=
    Finset.prod_pos fun h _ => pow_pos (Nat.cast_pos.mpr (hq_pos h)) _
  have hAB_pos : 0 < (a : ℝ) ^ A_exp * (b : ℝ) ^ B_exp :=
    mul_pos (pow_pos ha_pos _) (pow_pos hb_pos _)
  have hZ_abs_mul : |(Z : ℝ)| * ((a : ℝ) ^ A_exp * (b : ℝ) ^ B_exp) <
      1 * ((a : ℝ) ^ A_exp * (b : ℝ) ^ B_exp) := by
    calc |(Z : ℝ)| * ((a : ℝ) ^ A_exp * (b : ℝ) ^ B_exp)
        = |(Z : ℝ) * ((a : ℝ) ^ A_exp * (b : ℝ) ^ B_exp)| := by
          rw [abs_mul, abs_of_pos hAB_pos]
      _ = (∏ h : Fin (m + 2), (q h : ℝ) ^ (r h)) * |(rothShift P y).coeff i| := by
          rw [hZ, abs_mul, abs_of_pos hprod_pos]
      _ < (a : ℝ) ^ A_exp * (b : ℝ) ^ B_exp := hden_lt
      _ = 1 * ((a : ℝ) ^ A_exp * (b : ℝ) ^ B_exp) := by ring
  have hZ_abs : |(Z : ℝ)| < 1 := lt_of_mul_lt_mul_right hZ_abs_mul hAB_pos.le
  have hZ_int : |Z| < 1 := by exact_mod_cast hZ_abs
  have hZ_zero : Z = 0 := Int.abs_lt_one_iff.mp hZ_int
  rw [hZ_zero, Int.cast_zero, zero_mul] at hZ
  exact (mul_eq_zero.mp hZ.symm).resolve_left hprod_pos.ne'

/- Section 3: Chain Extraction and Two-Sided Ridout Core Theorem -/

private lemma finite_two_sided_le_denom
    (α : ℝ) (a b : ℕ) (μ ν c κ : ℝ) (hκ : 0 < κ) (Q₀ : ℕ) :
    {x : ℤ × ℕ | 1 ≤ x.2 ∧ IsCoprime x.1 (x.2 : ℤ) ∧
      (∃ (u : ℤ) (l : ℕ), x.1 = u * (a : ℤ) ^ l ∧ |(u : ℝ)| ≤ c * |(x.1 : ℝ)| ^ μ) ∧
      (∃ v k : ℕ, x.2 = v * b ^ k ∧ (v : ℝ) ≤ c * (x.2 : ℝ) ^ ν) ∧
      |α - (x.1 : ℝ) / (x.2 : ℝ)| < (x.2 : ℝ) ^ (-κ) ∧ x.2 ≤ Q₀}.Finite := by
  let M : ℕ := Nat.ceil ((|α| + 1) * (Q₀ : ℝ))
  let T : Finset (ℤ × ℕ) := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.range (Q₀ + 1)
  refine T.finite_toSet.subset ?_
  rintro ⟨p, q⟩ ⟨hq1, _, _, _, happrox, hq_le⟩
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hrpow_le1 : (q : ℝ) ^ (-κ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq_ge1 (by linarith)
  have hdiff_lt1 : |α - (p : ℝ) / (q : ℝ)| < 1 := happrox.trans_le hrpow_le1
  have hfrac_le : |(p : ℝ) / (q : ℝ)| ≤ |α| + 1 := by
    have h1 : |(p : ℝ) / (q : ℝ)| = |α - (α - (p : ℝ) / (q : ℝ))| := by congr 1; ring
    rw [h1]
    exact (abs_sub α _).trans (by linarith)
  have hp_le_real : |(p : ℝ)| ≤ (M : ℝ) := by
    have hp_div : |(p : ℝ)| / (q : ℝ) ≤ |α| + 1 := by rwa [abs_div, abs_of_pos hq_pos] at hfrac_le
    have hp_mul : |(p : ℝ)| ≤ (|α| + 1) * (q : ℝ) := (div_le_iff₀ hq_pos).mp hp_div
    have hq_leR : (q : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hq_le
    have hmul_mono : (|α| + 1) * (q : ℝ) ≤ (|α| + 1) * (Q₀ : ℝ) :=
      mul_le_mul_of_nonneg_left hq_leR (by positivity)
    exact hp_mul.trans (hmul_mono.trans (Nat.le_ceil _))
  have hp_le_int : -(M : ℤ) ≤ p ∧ p ≤ (M : ℤ) := by
    have hp_int : |p| ≤ (M : ℤ) := by exact_mod_cast hp_le_real
    exact abs_le.mp hp_int
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  exact ⟨hp_le_int, Nat.lt_succ_of_le hq_le⟩

private lemma exists_two_sided_gt
    (α : ℝ) (a b : ℕ) (μ ν c κ : ℝ) (hκ : 0 < κ)
    (hinf : {x : ℤ × ℕ | 1 ≤ x.2 ∧ IsCoprime x.1 (x.2 : ℤ) ∧
      (∃ (u : ℤ) (l : ℕ), x.1 = u * (a : ℤ) ^ l ∧ |(u : ℝ)| ≤ c * |(x.1 : ℝ)| ^ μ) ∧
      (∃ v k : ℕ, x.2 = v * b ^ k ∧ (v : ℝ) ≤ c * (x.2 : ℝ) ^ ν) ∧
      |α - (x.1 : ℝ) / (x.2 : ℝ)| < (x.2 : ℝ) ^ (-κ)}.Infinite)
    (Q₀ : ℕ) :
    ∃ (p u : ℤ) (q l v k : ℕ),
      Q₀ < q ∧ IsCoprime p (q : ℤ) ∧
      p = u * (a : ℤ) ^ l ∧ |(u : ℝ)| ≤ c * |(p : ℝ)| ^ μ ∧
      q = v * b ^ k ∧ (v : ℝ) ≤ c * (q : ℝ) ^ ν ∧
      |α - (p : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-κ) := by
  have hex : ∃ x ∈ {x : ℤ × ℕ | 1 ≤ x.2 ∧ IsCoprime x.1 (x.2 : ℤ) ∧
      (∃ (u : ℤ) (l : ℕ), x.1 = u * (a : ℤ) ^ l ∧ |(u : ℝ)| ≤ c * |(x.1 : ℝ)| ^ μ) ∧
      (∃ v k : ℕ, x.2 = v * b ^ k ∧ (v : ℝ) ≤ c * (x.2 : ℝ) ^ ν) ∧
      |α - (x.1 : ℝ) / (x.2 : ℝ)| < (x.2 : ℝ) ^ (-κ)}, Q₀ < x.2 := by
    by_contra hnone
    push Not at hnone
    exact hinf ((finite_two_sided_le_denom α a b μ ν c κ hκ Q₀).subset
      fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2, hnone x hx⟩)
  rcases hex with ⟨⟨p, q⟩, ⟨_, hcop, ⟨u, l, hp_eq, hu_bd⟩, ⟨v, k, hq_eq, hv_bd⟩, happrox⟩, hq_gt⟩
  exact ⟨p, u, q, l, v, k, hq_gt, hcop, hp_eq, hu_bd, hq_eq, hv_bd, happrox⟩

private lemma exists_two_sided_chain
    (α : ℝ) (a b : ℕ) (μ ν c κ : ℝ) (hκ : 0 < κ)
    (hinf : {x : ℤ × ℕ | 1 ≤ x.2 ∧ IsCoprime x.1 (x.2 : ℤ) ∧
      (∃ (u : ℤ) (l : ℕ), x.1 = u * (a : ℤ) ^ l ∧ |(u : ℝ)| ≤ c * |(x.1 : ℝ)| ^ μ) ∧
      (∃ v k : ℕ, x.2 = v * b ^ k ∧ (v : ℝ) ≤ c * (x.2 : ℝ) ^ ν) ∧
      |α - (x.1 : ℝ) / (x.2 : ℝ)| < (x.2 : ℝ) ^ (-κ)}.Infinite)
    (Q₀ K₁ n : ℕ) :
    ∃ (p u : Fin (n + 1) → ℤ) (q l v k : Fin (n + 1) → ℕ),
      Q₀ < q 0 ∧
      (∀ h : Fin n, q h.castSucc ^ K₁ < q h.succ) ∧
      (∀ h, IsCoprime (p h) (q h : ℤ)) ∧
      (∀ h, p h = u h * (a : ℤ) ^ l h ∧ |(u h : ℝ)| ≤ c * |(p h : ℝ)| ^ μ) ∧
      (∀ h, q h = v h * b ^ k h ∧ (v h : ℝ) ≤ c * (q h : ℝ) ^ ν) ∧
      (∀ h, |α - (p h : ℝ) / (q h : ℝ)| < (q h : ℝ) ^ (-κ)) := by
  induction n with
  | zero =>
    obtain ⟨p₀, u₀, q₀, l₀, v₀, k₀, hq₀, hcop₀, hp₀, hu₀, hq₀_fac, hv₀, happrox₀⟩ :=
      exists_two_sided_gt α a b μ ν c κ hκ hinf Q₀
    refine ⟨fun _ => p₀, fun _ => u₀, fun _ => q₀, fun _ => l₀, fun _ => v₀, fun _ => k₀,
      hq₀, fun h => Fin.elim0 h, fun _ => hcop₀, fun _ => ⟨hp₀, hu₀⟩,
      fun _ => ⟨hq₀_fac, hv₀⟩, fun _ => happrox₀⟩
  | succ m ih =>
    obtain ⟨p, u, q, l, v, k, hq0, hstep, hcop, hp_fac, hq_fac, happrox⟩ := ih
    obtain ⟨p_last, u_last, q_last, l_last, v_last, k_last,
        hq_last, hcop_last, hp_last, hu_last, hq_last_fac, hv_last, happrox_last⟩ :=
      exists_two_sided_gt α a b μ ν c κ hκ hinf (q (Fin.last m) ^ K₁)
    refine ⟨Fin.snoc p p_last, Fin.snoc u u_last, Fin.snoc q q_last,
      Fin.snoc l l_last, Fin.snoc v v_last, Fin.snoc k k_last, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
      rw [h0, Fin.snoc_castSucc]
      exact hq0
    · intro h
      refine Fin.lastCases ?_ (fun j => ?_) h
      · have hcast : (Fin.last m).castSucc = Fin.castSucc (Fin.last m) := rfl
        have hsucc : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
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
      · simpa using And.intro hp_last hu_last
      · simpa using hp_fac j
    · intro h
      refine Fin.lastCases ?_ (fun j => ?_) h
      · simpa using And.intro hq_last_fac hv_last
      · simpa using hq_fac j
    · intro h
      refine Fin.lastCases ?_ (fun j => ?_) h
      · simpa using happrox_last
      · simpa using happrox j

private lemma abs_num_bounds_of_approx {α κ : ℝ} (hα0 : α ≠ 0) (hκ : 0 < κ)
    {p : ℤ} {q : ℕ}
    (hq : max 2 (Nat.ceil ((2 / |α|) ^ (1 / κ)) + 1) ≤ q)
    (happrox : |α - (p : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-κ)) :
    (|α| / 2) * (q : ℝ) ≤ |(p : ℝ)| ∧ |(p : ℝ)| ≤ (|α| + 1) * (q : ℝ) := by
  have hq_ge2 : 2 ≤ q := (le_max_left _ _).trans hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have habs_pos : 0 < |α| := abs_pos.mpr hα0
  have hnt : Nat.ceil ((2 / |α|) ^ (1 / κ)) < q := by
    have h1 := (le_max_right 2 (Nat.ceil ((2 / |α|) ^ (1 / κ)) + 1)).trans hq
    omega
  have hlt : (2 / |α|) ^ (1 / κ) < (q : ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast hnt)
  have hrpow : 2 / |α| < (q : ℝ) ^ κ := by
    have h := Real.rpow_lt_rpow (by positivity) hlt hκ
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hκ.ne', Real.rpow_one] at h
  have hq_neg_lt : (q : ℝ) ^ (-κ) < |α| / 2 := by
    have hmul := mul_lt_mul_of_pos_left hrpow (by positivity : 0 < |α| / 2)
    have hid : (|α| / 2) * (2 / |α|) = 1 := by field_simp [habs_pos.ne']
    have hqκ_pos : 0 < (q : ℝ) ^ κ := Real.rpow_pos_of_pos hq_pos κ
    rw [Real.rpow_neg hq_pos.le, ← one_div, div_lt_iff₀ hqκ_pos]
    linarith [hmul, hid]
  have hdiff_lt : |α - (p : ℝ) / (q : ℝ)| < |α| / 2 := happrox.trans hq_neg_lt
  have htri : |α| ≤ |(p : ℝ) / (q : ℝ)| + |α - (p : ℝ) / (q : ℝ)| := by
    calc |α| = |(p : ℝ) / (q : ℝ) + (α - (p : ℝ) / (q : ℝ))| := by ring_nf
      _ ≤ |(p : ℝ) / (q : ℝ)| + |α - (p : ℝ) / (q : ℝ)| := abs_add_le _ _
  have hfrac_lo : |α| / 2 ≤ |(p : ℝ)| / (q : ℝ) := by
    have h1 : |α| / 2 ≤ |(p : ℝ) / (q : ℝ)| := by linarith
    rwa [abs_div, abs_of_pos hq_pos] at h1
  have hp_lo : (|α| / 2) * (q : ℝ) ≤ |(p : ℝ)| := (le_div_iff₀ hq_pos).mp hfrac_lo
  have hq_neg_le1 : (q : ℝ) ^ (-κ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq_ge1 (by linarith)
  have hfrac_hi : |(p : ℝ)| / (q : ℝ) ≤ |α| + 1 := by
    have h1 : |(p : ℝ) / (q : ℝ)| = |α - (α - (p : ℝ) / (q : ℝ))| := by congr 1; ring
    have h2 : |(p : ℝ) / (q : ℝ)| ≤ |α| + |α - (p : ℝ) / (q : ℝ)| := by
      rw [h1]; exact abs_sub α _
    rw [abs_div, abs_of_pos hq_pos] at h2
    linarith [happrox, hq_neg_le1]
  have hp_hi : |(p : ℝ)| ≤ (|α| + 1) * (q : ℝ) := (div_le_iff₀ hq_pos).mp hfrac_hi
  exact ⟨hp_lo, hp_hi⟩

/-- Two-sided Ridout core theorem for one pair of bases with free factors (including nonzero rationals). -/
theorem ridout_two_sided_core
    (α : ℝ) (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0)
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (μ ν c κ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hc : 1 ≤ c) (hκ : μ + ν < κ) :
    {x : ℤ × ℕ | 1 ≤ x.2 ∧ IsCoprime x.1 (x.2 : ℤ) ∧
      (∃ (u : ℤ) (l : ℕ), x.1 = u * (a : ℤ) ^ l ∧ |(u : ℝ)| ≤ c * |(x.1 : ℝ)| ^ μ) ∧
      (∃ v k : ℕ, x.2 = v * b ^ k ∧ (v : ℝ) ≤ c * (x.2 : ℝ) ^ ν) ∧
      |α - (x.1 : ℝ) / (x.2 : ℝ)| < (x.2 : ℝ) ^ (-κ)}.Finite := by
  have hκ_pos : 0 < κ := by linarith
  have habs_pos : 0 < |α| := abs_pos.mpr hα0
  let Q₁ : ℕ := max 2 (Nat.ceil ((2 / |α|) ^ (1 / κ)) + 1)
  by_cases hb1 : b = 1 ∧ ν < 1
  · rcases hb1 with ⟨hb_eq, hν_lt⟩
    let Q_b : ℕ := max 1 (Nat.ceil (c ^ (1 / (1 - ν))))
    refine (finite_two_sided_le_denom α a b μ ν c κ hκ_pos Q_b).subset ?_
    rintro ⟨p, q⟩ ⟨hq1, hcop, hp_fac, ⟨v, k, hq_eq, hv_bd⟩, happrox⟩
    refine ⟨hq1, hcop, hp_fac, ⟨v, k, hq_eq, hv_bd⟩, happrox, ?_⟩
    have hqv : q = v := by simpa [hb_eq] using hq_eq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hq_le_c : (q : ℝ) ≤ c * (q : ℝ) ^ ν := by
      have hvR : (q : ℝ) = (v : ℝ) := by exact_mod_cast hqv
      linarith [hv_bd, hvR]
    have hq_sub_le : (q : ℝ) ^ (1 - ν) ≤ c := by
      have hqν_pos : 0 < (q : ℝ) ^ ν := Real.rpow_pos_of_pos hq_pos ν
      rw [Real.rpow_sub hq_pos, Real.rpow_one, div_le_iff₀ hqν_pos]
      linarith
    have h1ν_pos : 0 < 1 - ν := by linarith
    have hq_le_ceil : (q : ℝ) ≤ c ^ (1 / (1 - ν)) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hq_pos.le _) hq_sub_le (by positivity : 0 ≤ 1 / (1 - ν))
      rwa [← Real.rpow_mul hq_pos.le, mul_one_div_cancel h1ν_pos.ne', Real.rpow_one] at h1
    have hq_le_Qb : (q : ℝ) ≤ (Q_b : ℝ) :=
      hq_le_ceil.trans ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _))
    exact_mod_cast hq_le_Qb
  · by_cases ha1 : a = 1 ∧ μ < 1
    · rcases ha1 with ⟨ha_eq, hμ_lt⟩
      let Q_a : ℕ := max Q₁ (Nat.ceil ((2 / |α|) * c ^ (1 / (1 - μ))))
      refine (finite_two_sided_le_denom α a b μ ν c κ hκ_pos Q_a).subset ?_
      rintro ⟨p, q⟩ ⟨hq1, hcop, ⟨u, l, hp_eq, hu_bd⟩, hq_fac, happrox⟩
      refine ⟨hq1, hcop, ⟨u, l, hp_eq, hu_bd⟩, hq_fac, happrox, ?_⟩
      by_contra hlt
      have hq_gt : Q_a < q := Nat.lt_of_not_ge hlt
      have hQ₁_le : Q₁ ≤ q := (le_max_left _ _).trans hq_gt.le
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hp_lo : (|α| / 2) * (q : ℝ) ≤ |(p : ℝ)| :=
        (abs_num_bounds_of_approx hα0 hκ_pos hQ₁_le happrox).1
      have hp_pos : 0 < |(p : ℝ)| := lt_of_lt_of_le (mul_pos (by linarith) hq_pos) hp_lo
      have hpu : p = u := by simpa [ha_eq] using hp_eq
      have hp_le_c : |(p : ℝ)| ≤ c * |(p : ℝ)| ^ μ := by
        have huR : |(p : ℝ)| = |(u : ℝ)| := by rw [hpu]
        linarith [hu_bd, huR]
      have hp_sub_le : |(p : ℝ)| ^ (1 - μ) ≤ c := by
        have hpμ_pos : 0 < |(p : ℝ)| ^ μ := Real.rpow_pos_of_pos hp_pos μ
        rw [Real.rpow_sub hp_pos, Real.rpow_one, div_le_iff₀ hpμ_pos]
        linarith
      have h1μ_pos : 0 < 1 - μ := by linarith
      have hp_le_ceil : |(p : ℝ)| ≤ c ^ (1 / (1 - μ)) := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hp_pos.le _) hp_sub_le (by positivity : 0 ≤ 1 / (1 - μ))
        rwa [← Real.rpow_mul hp_pos.le, mul_one_div_cancel h1μ_pos.ne', Real.rpow_one] at h1
      have hq_le_real : (q : ℝ) ≤ (2 / |α|) * c ^ (1 / (1 - μ)) := by
        have h1 : (q : ℝ) ≤ (2 / |α|) * |(p : ℝ)| := by
          have h2 := mul_le_mul_of_nonneg_left hp_lo (by positivity : 0 ≤ 2 / |α|)
          have hid : (2 / |α|) * ((|α| / 2) * (q : ℝ)) = (q : ℝ) := by field_simp [habs_pos.ne']
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left hp_le_ceil (by positivity))
      have hq_le_Qa : (q : ℝ) ≤ (Q_a : ℝ) :=
        hq_le_real.trans ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right Q₁ _))
      have hq_nat : q ≤ Q_a := by exact_mod_cast hq_le_Qa
      omega
    · have ha_deg : a = 1 → μ = 1 := fun ha_eq => by
        by_contra hne
        exact ha1 ⟨ha_eq, lt_of_le_of_ne hμ1 hne⟩
      have hb_deg : b = 1 → ν = 1 := fun hb_eq => by
        by_contra hne
        exact hb1 ⟨hb_eq, lt_of_le_of_ne hν1 hne⟩
      by_contra hinf
      have hinf_set : {x : ℤ × ℕ | 1 ≤ x.2 ∧ IsCoprime x.1 (x.2 : ℤ) ∧
          (∃ (u : ℤ) (l : ℕ), x.1 = u * (a : ℤ) ^ l ∧ |(u : ℝ)| ≤ c * |(x.1 : ℝ)| ^ μ) ∧
          (∃ v k : ℕ, x.2 = v * b ^ k ∧ (v : ℝ) ≤ c * (x.2 : ℝ) ^ ν) ∧
          |α - (x.1 : ℝ) / (x.2 : ℝ)| < (x.2 : ℝ) ^ (-κ)}.Infinite := hinf
      let d : ℕ := (minpoly ℚ α).natDegree
      have hd_pos : 0 < d := minpoly.natDegree_pos hα.isIntegral
      let ε₀ : ℝ := κ - (μ + ν)
      have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; linarith
      let ε' : ℝ := min (1 / 4) (ε₀ / (4 * (2 + ε₀)))
      have hε'0 : 0 < ε' := lt_min (by norm_num) (div_pos hε₀_pos (by linarith))
      have hε'1 : ε' < 1 := (min_le_left _ _).trans_lt (by norm_num)
      let γ : ℝ := 3 * ε₀ / 8
      have hγ_pos : 0 < γ := by dsimp [γ]; linarith
      let m : ℕ := max (Nat.ceil (16 * Real.log (8 * (d : ℝ)) / ε' ^ 2)) (Nat.ceil ((κ + 4) / γ))
      have hm_log : 16 * Real.log (8 * (d : ℝ)) ≤ ε' ^ 2 * ((m + 2 : ℕ) : ℝ) := by
        have h1 : 16 * Real.log (8 * (d : ℝ)) / ε' ^ 2 ≤ (m : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))
        have h2 : 16 * Real.log (8 * (d : ℝ)) ≤ ε' ^ 2 * (m : ℝ) := by
          have := (div_le_iff₀ (sq_pos_of_pos hε'0)).mp h1
          linarith
        have h3 : (m : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m 2
        nlinarith [sq_nonneg ε']
      let t : ℝ := ((m + 2 : ℕ) : ℝ) / 2 * (1 - ε')
      let Δ : ℝ := κ * (t - 1) + (2 - μ - ν) * t - 2 - ((m : ℝ) + 3)
      have hΔ_gt1 : 1 < Δ := by
        have hε'_le : ε' ≤ ε₀ / (4 * (2 + ε₀)) := min_le_right _ _
        have hmul_ε' : (2 + ε₀) * ε' ≤ ε₀ / 4 := by
          have h1 := mul_le_mul_of_nonneg_left hε'_le (by linarith : 0 ≤ 2 + ε₀)
          have h2 : (2 + ε₀) * (ε₀ / (4 * (2 + ε₀))) = ε₀ / 4 := by
            field_simp [show 2 + ε₀ ≠ 0 by linarith]
          exact h1.trans_eq h2
        have hγ_le : γ ≤ (2 + ε₀) * (1 - ε') / 2 - 1 := by
          dsimp [γ]
          linarith
        have hm_gt : (κ + 4) / γ < ((m + 2 : ℕ) : ℝ) := by
          have hceil : (κ + 4) / γ ≤ (m : ℝ) :=
            (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
          have hm2 : (m : ℝ) < ((m + 2 : ℕ) : ℝ) := by push_cast; linarith
          exact hceil.trans_lt hm2
        have hmul : κ + 4 < γ * ((m + 2 : ℕ) : ℝ) :=
          ((div_lt_iff₀ hγ_pos).mp hm_gt).trans_eq (mul_comm _ _)
        have hcoeff : γ * ((m + 2 : ℕ) : ℝ) ≤ ((2 + ε₀) * (1 - ε') / 2 - 1) * ((m + 2 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hγ_le (Nat.cast_nonneg _)
        have hid : Δ = ((2 + ε₀) * (1 - ε') / 2 - 1) * ((m + 2 : ℕ) : ℝ) - (κ + 3) := by
          dsimp [Δ, t, ε₀]
          push_cast
          ring
        linarith
      have hΔ_pos : 0 < Δ := by linarith
      obtain ⟨B, hB1, haux⟩ := roth_slab_index_two_sided α hα
      obtain ⟨ω, C, hω0, hω1, hroth⟩ := roth_lemma_m_var m 1 (by norm_num) le_rfl
      let Mα : ℝ := |α| + 1
      let M_inv : ℝ := max 1 (2 / |α|)
      let C_all : ℝ := (16 * Mα * (B : ℝ)) ^ (m + 2) *
        ((a : ℝ) * (b : ℝ) * Mα * (c ^ 2 * M_inv) ^ (m + 2))
      have hC_all_pos : 0 < C_all := by
        have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
        have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
        have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
        have hMα_pos : 0 < Mα := by dsimp [Mα]; positivity
        have hMinv_pos : 0 < M_inv := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        positivity
      let C₀ : ℝ := max 1 (max C ((B : ℝ) ^ (m + 2)))
      have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      let K₁ : ℕ := Nat.ceil (2 / ω) + 1
      let Q₀ : ℕ := max Q₁ (max (Nat.ceil (C₀ ^ (1 / ω)) + 1) (Nat.ceil (C_all ^ (1 / Δ)) + 1))
      obtain ⟨p, u, q, l, v, k, hq0_gt, hq_step, hcop, hp_fac, hq_fac, happrox⟩ :=
        exists_two_sided_chain α a b μ ν c κ hκ_pos hinf_set Q₀ K₁ (m + 1)
      have hQ₁_le_Q₀ : Q₁ ≤ Q₀ := le_max_left _ _
      have hq0_ge2 : 2 ≤ q 0 := by
        have h1 : 2 ≤ Q₁ := le_max_left _ _
        omega
      have hq_mono : ∀ i j : Fin (m + 2), i ≤ j → q i ≤ q j := by
        have haux_mono : ∀ s : ℕ, ∀ hs : s < m + 2, ∀ i : Fin (m + 2), i.val ≤ s → q i ≤ q ⟨s, hs⟩ := by
          intro s
          induction s with
          | zero =>
            intro hs i hi
            have hi0 : i = ⟨0, hs⟩ := Fin.ext (Nat.le_zero.mp hi)
            subst hi0
            exact le_rfl
          | succ s ih =>
            intro hs i hi
            rcases eq_or_lt_of_le hi with heq | hlt
            · have his : i = ⟨s + 1, hs⟩ := Fin.ext heq
              subst his
              exact le_rfl
            · have hs' : s < m + 1 := by omega
              have h1 := ih (Nat.lt_succ_of_lt hs') i (Nat.lt_succ_iff.mp hlt)
              have hstep_s := hq_step ⟨s, hs'⟩
              have hcast : (⟨s, hs'⟩ : Fin (m + 1)).castSucc = ⟨s, Nat.lt_succ_of_lt hs'⟩ := rfl
              have hsucc : (⟨s, hs'⟩ : Fin (m + 1)).succ = ⟨s + 1, hs⟩ := rfl
              rw [hcast, hsucc] at hstep_s
              have hpow : q ⟨s, Nat.lt_succ_of_lt hs'⟩ ≤ q ⟨s, Nat.lt_succ_of_lt hs'⟩ ^ K₁ :=
                Nat.le_self_pow (by omega : K₁ ≠ 0) _
              omega
        intro i j hij
        exact haux_mono j.val j.isLt i hij
      have hq_ge_Q₁ : ∀ h : Fin (m + 2), Q₁ ≤ q h := fun h => by
        have := hq_mono 0 h (Fin.zero_le h)
        omega
      have hq_ge2 : ∀ h : Fin (m + 2), 2 ≤ q h := fun h => by
        have := hq_ge_Q₁ h
        have h1 : 2 ≤ Q₁ := le_max_left _ _
        omega
      have hq_pos : ∀ h : Fin (m + 2), 1 ≤ q h := fun h => by have := hq_ge2 h; omega
      have hv_pos : ∀ h : Fin (m + 2), 1 ≤ v h := fun h => by
        have h1 : 1 ≤ q h := hq_pos h
        have h2 : q h = v h * b ^ k h := (hq_fac h).1
        rcases Nat.eq_zero_or_pos (v h) with hv0 | hv_gt
        · rw [hv0, zero_mul] at h2
          omega
        · exact hv_gt
      have hp_bounds : ∀ h : Fin (m + 2),
          (|α| / 2) * (q h : ℝ) ≤ |(p h : ℝ)| ∧ |(p h : ℝ)| ≤ (|α| + 1) * (q h : ℝ) :=
        fun h => abs_num_bounds_of_approx hα0 hκ_pos (hq_ge_Q₁ h) (happrox h)
      have hq0_C₀ : C₀ < (q 0 : ℝ) ^ ω := by
        have hnt : Nat.ceil (C₀ ^ (1 / ω)) < q 0 := by
          have h1 : Nat.ceil (C₀ ^ (1 / ω)) + 1 ≤ Q₀ :=
            ((le_max_left _ _).trans (le_max_right _ _))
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
      have hC_all_lt : C_all < (q 0 : ℝ) ^ Δ := by
        have hnt : Nat.ceil (C_all ^ (1 / Δ)) < q 0 := by
          have h1 : Nat.ceil (C_all ^ (1 / Δ)) + 1 ≤ Q₀ :=
            (le_max_right _ _).trans (le_max_right _ _)
          omega
        have hlt : C_all ^ (1 / Δ) < (q 0 : ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast hnt)
        have hrpow := Real.rpow_lt_rpow (by positivity) hlt hΔ_pos
        rwa [← Real.rpow_mul hC_all_pos.le, one_div_mul_cancel hΔ_pos.ne', Real.rpow_one] at hrpow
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
      have hQ_last_lt : Q_last < q 0 ^ r₀ := by
        have h1 : Q_last < q 0 ^ (Nat.log (q 0) Q_last + 1) :=
          Nat.lt_pow_succ_log_self (by omega : 1 < q 0) Q_last
        have h2 : Nat.log (q 0) Q_last + 1 ≤ r₀ := (le_max_left _ _).trans (le_max_right _ _)
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega : 0 < q 0) h2)
      have hqq_hi_nat : ∀ h : Fin (m + 2), q h ^ r h ≤ (q 0 ^ r₀) ^ 2 := by
        intro h
        by_cases h0 : h = 0
        · subst h0
          rw [hr_zero, sq]
          exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0 < q 0))
        · have hr_eq : r h = Nat.log (q h) (q 0 ^ r₀) + 1 := by simp [r, h0]
          have h1 : q h ^ r h = q h ^ (Nat.log (q h) (q 0 ^ r₀)) * q h := by
            rw [hr_eq, pow_succ]
          have h2 : q h ^ (Nat.log (q h) (q 0 ^ r₀)) ≤ q 0 ^ r₀ :=
            Nat.pow_log_le_self (q h) (pow_ne_zero r₀ (by omega))
          have h3 : q h ≤ q 0 ^ r₀ :=
            (hq_mono h (Fin.last (m + 1)) (Fin.le_last _)).trans hQ_last_lt.le
          rw [h1, sq]
          exact Nat.mul_le_mul h2 h3
      have hqq_hi : ∀ h : Fin (m + 2), (q h : ℝ) ^ (r h) ≤ ((q 0 : ℝ) ^ (r 0)) ^ 2 := by
        intro h
        rw [hr_zero]
        exact_mod_cast hqq_hi_nat h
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
      have hprod_hi : ∏ h : Fin (m + 2), (q h : ℝ) ^ (r h) ≤ (q 0 : ℝ) ^ ((m + 3) * r 0) := by
        rw [hr_zero]
        exact_mod_cast hprod_hi_nat
      have hr_ratio : ∀ h : Fin (m + 1), (r h.succ : ℝ) ≤ ω * (r h.castSucc : ℝ) := by
        intro h
        have hne : h.succ ≠ 0 := Fin.succ_ne_zero h
        let a_log : ℕ := Nat.log (q h.succ) (q 0 ^ r₀)
        have hr_succ : r h.succ = a_log + 1 := by simp [r, hne, a_log]
        have ha_pos : 1 ≤ a_log := by
          refine Nat.le_log_of_pow_le (by have := hq_ge2 h.succ; omega : 1 < q h.succ) ?_
          rw [pow_one]
          exact (hq_mono h.succ (Fin.last (m + 1)) (Fin.le_last _)).trans hQ_last_lt.le
        have hpow_le : q h.castSucc ^ (K₁ * a_log) ≤ q h.castSucc ^ (r h.castSucc) := by
          calc q h.castSucc ^ (K₁ * a_log) = (q h.castSucc ^ K₁) ^ a_log := pow_mul _ _ _
            _ ≤ q h.succ ^ a_log := Nat.pow_le_pow_left (hq_step h).le a_log
            _ ≤ q 0 ^ r₀ := Nat.pow_log_le_self (q h.succ) (pow_ne_zero r₀ (by omega))
            _ ≤ q h.castSucc ^ (r h.castSucc) := hqq_lo_nat h.castSucc
        have hKa_le : K₁ * a_log ≤ r h.castSucc :=
          (Nat.pow_le_pow_iff_right (by have := hq_ge2 h.castSucc; omega : 1 < q h.castSucc)).mp hpow_le
        have hr_le_2a : (r h.succ : ℝ) ≤ 2 * (a_log : ℝ) := by
          rw [hr_succ]
          exact_mod_cast (by omega : a_log + 1 ≤ 2 * a_log)
        have hK₁_real : 2 ≤ ω * (K₁ : ℝ) := by
          have hceil : 2 / ω ≤ (K₁ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
          have hmul := mul_le_mul_of_nonneg_left hceil hω0.le
          rwa [mul_div_cancel₀ _ hω0.ne'] at hmul
        calc (r h.succ : ℝ) ≤ 2 * (a_log : ℝ) := hr_le_2a
          _ ≤ (ω * (K₁ : ℝ)) * (a_log : ℝ) := mul_le_mul_of_nonneg_right hK₁_real (Nat.cast_nonneg a_log)
          _ = ω * ((K₁ * a_log : ℕ) : ℝ) := by push_cast; ring
          _ ≤ ω * (r h.castSucc : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hKa_le) hω0.le
      have hr_le_r0 : ∀ h : Fin (m + 2), r h ≤ r 0 := by
        have haux_r : ∀ s : ℕ, ∀ hs : s < m + 2, r ⟨s, hs⟩ ≤ r 0 := by
          intro s
          induction s with
          | zero => intro hs; exact le_rfl
          | succ s ih =>
            intro hs
            have hs' : s < m + 1 := by omega
            have hih := ih (Nat.lt_succ_of_lt hs')
            have hstep := hr_ratio ⟨s, hs'⟩
            have hcast : (⟨s, hs'⟩ : Fin (m + 1)).castSucc = ⟨s, Nat.lt_succ_of_lt hs'⟩ := rfl
            have hsucc : (⟨s, hs'⟩ : Fin (m + 1)).succ = ⟨s + 1, hs⟩ := rfl
            rw [hcast, hsucc] at hstep
            have hle_real : (r ⟨s + 1, hs⟩ : ℝ) ≤ (r ⟨s, Nat.lt_succ_of_lt hs'⟩ : ℝ) :=
              hstep.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hω1)
            exact le_trans (by exact_mod_cast hle_real) hih
        intro h
        exact haux_r h.val h.isLt
      obtain ⟨P, hP_ne, hP_deg, hP_coeff, hP_slab, hP_idx⟩ :=
        haux ε' hε'0 hε'1 (m + 2) hm_log r hr_pos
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
      have hP_slab' : ∀ j ∈ P.support,
          t ≤ (∑ h : Fin (m + 2), (j h : ℝ) / (r h : ℝ)) ∧
            (∑ h : Fin (m + 2), (j h : ℝ) / (r h : ℝ)) ≤ ((m + 2 : ℕ) : ℝ) - t := by
        intro j hj
        have hid : ((m + 2 : ℕ) : ℝ) - t = ((m + 2 : ℕ) : ℝ) / 2 * (1 + ε') := by
          dsimp [t]
          ring
        rw [hid]
        exact hP_slab j hj
      have hP_rat_idx : RothIndexGE P (fun h => (p h : ℝ) / (q h : ℝ)) r 1 :=
        rothIndexGE_two_sided_of_diag m P r k l p u q v a b B α μ ν c κ t
          hα0 ha hb hB1 hμ0 hμ1 hν0 hν1 hc hκ_pos ha_deg hb_deg
          hr_pos hr_le_r0 hq0_ge2 hq_pos hv_pos
          (fun h => (hp_fac h).1) (fun h => (hq_fac h).1)
          (fun h => (hp_bounds h).1) (fun h => (hp_bounds h).2)
          (fun h => (hp_fac h).2) (fun h => (hq_fac h).2)
          hqq_lo hqq_hi hprod_hi
          (fun h => by rw [abs_sub_comm]; exact happrox h)
          hP_deg hP_coeff hP_slab' hP_idx hC_all_lt
      exact hroth r p q P hr_pos hr_ratio hcop hq_C hqq_lo hP_ne hP_deg hP_coeff_roth hP_rat_idx

/- Section 4: O3 Necessity Controls -/

/-- O3 nonzero-alpha control: at `α = 0`, `x = (1, 2 ^ (k + 1))` gives infinitely many solutions. -/
theorem o3_ridout_two_sided_requires_alpha_ne_zero :
    ¬ {x : ℤ × ℕ | 1 ≤ x.2 ∧ IsCoprime x.1 (x.2 : ℤ) ∧
      (∃ (u : ℤ) (l : ℕ), x.1 = u * ((1 : ℕ) : ℤ) ^ l ∧ |(u : ℝ)| ≤ 1 * |(x.1 : ℝ)| ^ (0 : ℝ)) ∧
      (∃ v k : ℕ, x.2 = v * 2 ^ k ∧ (v : ℝ) ≤ 1 * (x.2 : ℝ) ^ (0 : ℝ)) ∧
      |(0 : ℝ) - (x.1 : ℝ) / (x.2 : ℝ)| < (x.2 : ℝ) ^ (-(1 / 2 : ℝ))}.Finite := by
  intro hfin
  let f : ℕ → ℤ × ℕ := fun k => (1, 2 ^ (k + 1))
  have hf_inj : Function.Injective f := fun k₁ k₂ h => by
    have hsnd : 2 ^ (k₁ + 1) = 2 ^ (k₂ + 1) := congr_arg Prod.snd h
    have hinj := Nat.pow_right_injective (le_refl 2) hsnd
    omega
  have hsub : Set.range f ⊆
      {x : ℤ × ℕ | 1 ≤ x.2 ∧ IsCoprime x.1 (x.2 : ℤ) ∧
        (∃ (u : ℤ) (l : ℕ), x.1 = u * ((1 : ℕ) : ℤ) ^ l ∧ |(u : ℝ)| ≤ 1 * |(x.1 : ℝ)| ^ (0 : ℝ)) ∧
        (∃ v k : ℕ, x.2 = v * 2 ^ k ∧ (v : ℝ) ≤ 1 * (x.2 : ℝ) ^ (0 : ℝ)) ∧
        |(0 : ℝ) - (x.1 : ℝ) / (x.2 : ℝ)| < (x.2 : ℝ) ^ (-(1 / 2 : ℝ))} := by
    rintro x ⟨k, rfl⟩
    dsimp only [f]
    have hpow_ge2 : 2 ≤ 2 ^ (k + 1) := by
      calc 2 = 2 ^ 1 := by ring
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_add_left 1 k)
    have hpow_gt1 : (1 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 ^ (k + 1))
    have hpow_pos : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by linarith
    refine ⟨by omega, isCoprime_one_left, ⟨1, 0, by simp, by simp⟩, ⟨1, k + 1, by simp, by simp⟩, ?_⟩
    change |(0 : ℝ) - (1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ)| < ((2 ^ (k + 1) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
    rw [zero_sub, abs_neg, abs_of_pos (one_div_pos.mpr hpow_pos), one_div, ← Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt hpow_gt1 (by norm_num)
  exact (Set.infinite_range_of_injective hf_inj) (hfin.subset hsub)

/-- O3 strict-exponent control: at `κ = μ + ν = 0`, `x = (2 ^ (k + 1), 3 ^ (k + 1))` gives infinitely many solutions for `α = 1`. -/
theorem o3_ridout_two_sided_requires_strict_kappa :
    ¬ {x : ℤ × ℕ | 1 ≤ x.2 ∧ IsCoprime x.1 (x.2 : ℤ) ∧
      (∃ (u : ℤ) (l : ℕ), x.1 = u * ((2 : ℕ) : ℤ) ^ l ∧ |(u : ℝ)| ≤ 1 * |(x.1 : ℝ)| ^ (0 : ℝ)) ∧
      (∃ v k : ℕ, x.2 = v * 3 ^ k ∧ (v : ℝ) ≤ 1 * (x.2 : ℝ) ^ (0 : ℝ)) ∧
      |(1 : ℝ) - (x.1 : ℝ) / (x.2 : ℝ)| < (x.2 : ℝ) ^ (-(0 : ℝ))}.Finite := by
  intro hfin
  let f : ℕ → ℤ × ℕ := fun k => (((2 ^ (k + 1) : ℕ) : ℤ), 3 ^ (k + 1))
  have hf_inj : Function.Injective f := fun k₁ k₂ h => by
    have hsnd : 3 ^ (k₁ + 1) = 3 ^ (k₂ + 1) := congr_arg Prod.snd h
    have hinj := Nat.pow_right_injective (by omega : 2 ≤ 3) hsnd
    omega
  have hsub : Set.range f ⊆
      {x : ℤ × ℕ | 1 ≤ x.2 ∧ IsCoprime x.1 (x.2 : ℤ) ∧
        (∃ (u : ℤ) (l : ℕ), x.1 = u * ((2 : ℕ) : ℤ) ^ l ∧ |(u : ℝ)| ≤ 1 * |(x.1 : ℝ)| ^ (0 : ℝ)) ∧
        (∃ v k : ℕ, x.2 = v * 3 ^ k ∧ (v : ℝ) ≤ 1 * (x.2 : ℝ) ^ (0 : ℝ)) ∧
        |(1 : ℝ) - (x.1 : ℝ) / (x.2 : ℝ)| < (x.2 : ℝ) ^ (-(0 : ℝ))} := by
    rintro x ⟨k, rfl⟩
    dsimp only [f]
    have hcop_nat : Nat.Coprime (2 ^ (k + 1)) (3 ^ (k + 1)) :=
      (by decide : Nat.Coprime 2 3).pow (k + 1) (k + 1)
    have hcop : IsCoprime (((2 ^ (k + 1) : ℕ) : ℤ)) ((3 ^ (k + 1) : ℕ) : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_natCast] using hcop_nat)
    have h3_pos : (0 : ℝ) < ((3 ^ (k + 1) : ℕ) : ℝ) := by positivity
    have h2_pos : (0 : ℝ) < (((2 ^ (k + 1) : ℕ) : ℤ) : ℝ) := by positivity
    have h2_lt_3 : (((2 ^ (k + 1) : ℕ) : ℤ) : ℝ) < ((3 ^ (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_lt_pow_left (by omega : 2 < 3) (Nat.succ_ne_zero k)
    have hfrac_pos : 0 < (((2 ^ (k + 1) : ℕ) : ℤ) : ℝ) / ((3 ^ (k + 1) : ℕ) : ℝ) :=
      div_pos h2_pos h3_pos
    have hfrac_lt1 : (((2 ^ (k + 1) : ℕ) : ℤ) : ℝ) / ((3 ^ (k + 1) : ℕ) : ℝ) < 1 :=
      (div_lt_one h3_pos).mpr h2_lt_3
    refine ⟨Nat.one_le_pow _ _ (by omega), hcop,
      ⟨1, k + 1, by simp, by simp⟩, ⟨1, k + 1, by simp, by simp⟩, ?_⟩
    change |(1 : ℝ) - (((2 ^ (k + 1) : ℕ) : ℤ) : ℝ) / ((3 ^ (k + 1) : ℕ) : ℝ)| <
      ((3 ^ (k + 1) : ℕ) : ℝ) ^ (-(0 : ℝ))
    rw [neg_zero, Real.rpow_zero, abs_of_nonneg (by linarith)]
    linarith
  exact (Set.infinite_range_of_injective hf_inj) (hfin.subset hsub)

end

end PiTower.Staging.W20B1RidoutTwoSidedCore
