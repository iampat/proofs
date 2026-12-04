import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Real.Irrational
import PiTower.Verified.Round8DysonGelfondApproximation
import PiTower.Verified.Round8RothLemmaBivariate
import PiTower.Verified.Round8RothLemmaMVar
import PiTower.Verified.Round8RothTheorem

/-
# Ridout's 1957 Prime-Power Theorem from `RothSlabIndex`

This module proves:
- `rothShift_prime_power_divisibility`: the prime-power shifted coefficient
  divisibility gate extracting a factor `ℓ ^ E` whenever every monomial in the
  support of `P` satisfies `E ≤ ∑ h, k h * (r h - j h)`.
- `ridout_prime_power_of_slab_index`: Ridout's 1957 prime-power theorem
  (`{x : ℤ × ℕ | |α - x.1 / ℓ ^ x.2| < (ℓ ^ x.2) ^ (-(1 + ε))}.Finite`)
  derived from `RothSlabIndex` and `roth_lemma_m_var`.
- O3 necessity controls at rational `α = 1` and at `ε = 0`.
-/

namespace PiTower.Staging.W19B2RidoutPrimePower

noncomputable section

open scoped Polynomial
open PiTower.Round8RothLemmaBivariate
open PiTower.Round8DysonGelfondApproximation
open PiTower.Round8RothLemmaMVar
open PiTower.Round8RothTheorem

/- Section 1: Verbatim Pinned Slab Interface -/

def RothSlabIndex : Prop := ∀ α : ℝ, IsAlgebraic ℚ α → ∃ B : ℕ, 1 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ m : ℕ, 16 * Real.log (8 * ((minpoly ℚ α).natDegree : ℝ)) ≤ ε ^ 2 * (m : ℝ) → ∀ r : Fin m → ℕ, (∀ h, 1 ≤ r h) → ∃ P : MvPolynomial (Fin m) ℤ, P ≠ 0 ∧ (∀ h, P.degreeOf h ≤ r h) ∧ (∀ j, |P.coeff j| ≤ (B : ℤ) ^ (∑ h, r h)) ∧ (∀ j ∈ P.support, (∑ h, (j h : ℝ) / (r h : ℝ)) ≤ (m : ℝ) / 2 * (1 + ε)) ∧ RothIndexGE P (fun _ => α) r ((m : ℝ) / 2 * (1 - ε))

/- Section 2: Prime-Power Shifted Coefficient Divisibility Gate -/

/-- Prime-power denominator clearing with extra `ℓ ^ E` divisibility from upper-slab degree headroom. -/
theorem rothShift_prime_power_divisibility
    (n : ℕ) (P : MvPolynomial (Fin n) ℤ) (r k : Fin n → ℕ) (p : Fin n → ℤ) (ℓ E : ℕ)
    (hℓ : 1 ≤ ℓ) (hdeg : ∀ h, P.degreeOf h ≤ r h)
    (hE : ∀ j ∈ P.support, E ≤ ∑ h, k h * (r h - j h))
    (i : Fin n →₀ ℕ) :
    ∃ Z : ℤ, (Z : ℝ) * (ℓ : ℝ) ^ E =
      (∏ h, ((ℓ : ℝ) ^ k h) ^ r h) * (rothShift P (fun h => (p h : ℝ) / (ℓ : ℝ) ^ k h)).coeff i := by
  let Z : ℤ := ∑ j ∈ P.support,
    (∏ h : Fin n, ((Nat.choose (j h) (i h) : ℤ) * (p h) ^ (j h - i h))) *
      (ℓ : ℤ) ^ ((∑ h : Fin n, k h * (r h - (j h - i h))) - E) * P.coeff j
  refine ⟨Z, ?_⟩
  rw [rothShift_coeff_eq_sum, Finset.mul_sum]
  dsimp [Z]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hE_le : E ≤ ∑ h : Fin n, k h * (r h - (j h - i h)) :=
    (hE j hj).trans (Finset.sum_le_sum fun h _ =>
      Nat.mul_le_mul_left (k h) (Nat.sub_le_sub_left (Nat.sub_le (j h) (i h)) (r h)))
  have hpow_E : (ℓ : ℝ) ^ ((∑ h : Fin n, k h * (r h - (j h - i h))) - E) * (ℓ : ℝ) ^ E =
      ∏ h : Fin n, (ℓ : ℝ) ^ (k h * (r h - (j h - i h))) := by
    rw [← pow_add, Nat.sub_add_cancel hE_le, Finset.prod_pow_eq_pow_sum Finset.univ _ (ℓ : ℝ)]
  calc ((∏ h : Fin n, ((Nat.choose (j h) (i h) : ℝ) * (p h : ℝ) ^ (j h - i h))) *
          (ℓ : ℝ) ^ ((∑ h : Fin n, k h * (r h - (j h - i h))) - E) * (P.coeff j : ℝ)) *
          (ℓ : ℝ) ^ E
      = ((∏ h : Fin n, ((Nat.choose (j h) (i h) : ℝ) * (p h : ℝ) ^ (j h - i h))) *
          ((ℓ : ℝ) ^ ((∑ h : Fin n, k h * (r h - (j h - i h))) - E) * (ℓ : ℝ) ^ E)) *
          (P.coeff j : ℝ) := by ring
    _ = ((∏ h : Fin n, ((Nat.choose (j h) (i h) : ℝ) * (p h : ℝ) ^ (j h - i h))) *
          (∏ h : Fin n, (ℓ : ℝ) ^ (k h * (r h - (j h - i h))))) * (P.coeff j : ℝ) := by
        rw [hpow_E]
    _ = (∏ h : Fin n, (((Nat.choose (j h) (i h) : ℝ) * (p h : ℝ) ^ (j h - i h)) *
          (ℓ : ℝ) ^ (k h * (r h - (j h - i h))))) * (P.coeff j : ℝ) := by
        rw [← Finset.prod_mul_distrib]
    _ = (∏ h : Fin n, ((ℓ : ℝ) ^ k h) ^ r h) *
          ((∏ h : Fin n, ((Nat.choose (j h) (i h) : ℝ) *
            ((p h : ℝ) / (ℓ : ℝ) ^ k h) ^ (j h - i h))) * (P.coeff j : ℝ)) := by
        rw [← mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun h _ => ?_
        have hj_le : j h - i h ≤ r h :=
          le_trans (Nat.sub_le _ _) (le_trans (MvPolynomial.monomial_le_degreeOf h hj) (hdeg h))
        have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hpow : ((ℓ : ℝ) ^ k h) ^ r h =
            (ℓ : ℝ) ^ (k h * (r h - (j h - i h))) * (ℓ : ℝ) ^ (k h * (j h - i h)) := by
          rw [← pow_mul, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hj_le]
        rw [div_pow, hpow, ← pow_mul]
        field_simp [hℓ_ne]

/- Section 3: Prime-Power Taylor Transfer -/

private theorem rothIndexGE_prime_power_of_diag
    (m : ℕ) (P : MvPolynomial (Fin (m + 1)) ℤ)
    (r k : Fin (m + 1) → ℕ) (p : Fin (m + 1) → ℤ)
    (ℓ B : ℕ) (α Mα t η μ' : ℝ)
    (hℓ : 2 ≤ ℓ)
    (hr_pos : ∀ h, 1 ≤ r h)
    (hr_le_r0 : ∀ h, r h ≤ r 0)
    (hk_pos : ∀ h, 1 ≤ k h)
    (hkr_lo : ∀ h, k 0 * r 0 ≤ k h * r h)
    (hkr_sum_hi : ∑ h, k h * r h ≤ (m + 2) * (k 0 * r 0))
    (hμ' : 0 < μ')
    (ht0 : 0 ≤ t)
    (hMα : 1 ≤ Mα) (hα : |α| ≤ Mα)
    (happrox : ∀ h, |(p h : ℝ) / (ℓ : ℝ) ^ k h - α| < ((ℓ : ℝ) ^ k h) ^ (-μ'))
    (hdeg : ∀ h, P.degreeOf h ≤ r h)
    (hB : ∀ j, |P.coeff j| ≤ (B : ℤ) ^ (∑ h, r h))
    (hsupp : ∀ j ∈ P.support, (∑ h, (j h : ℝ) / (r h : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) - t)
    (hidx : RothIndexGE P (fun _ => α) r t)
    (hCT : (16 * Mα * (B : ℝ)) ^ (m + 1) <
      ((ℓ ^ k 0 : ℕ) : ℝ) ^ ((μ' * (t - η) + t - ((m : ℝ) + 2)) / 2))
    (hr0_big : 1 < ((μ' * (t - η) + t - ((m : ℝ) + 2)) / 2) * ((k 0 * r 0 : ℕ) : ℝ)) :
    RothIndexGE P (fun h => (p h : ℝ) / ((ℓ ^ k h : ℕ) : ℝ)) r η := by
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
    let q : Fin (m + 1) → ℕ := fun h => ℓ ^ k h
    let L : ℕ := k 0 * r 0
    let E : ℕ := Nat.floor ((L : ℝ) * t)
    have hℓ_gt1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith
    have hq_pos : ∀ h : Fin (m + 1), 1 ≤ q h := fun h => Nat.one_le_pow _ _ (by omega)
    have hq0_ge2 : 2 ≤ q 0 := by
      calc 2 ≤ ℓ := hℓ
        _ ≤ ℓ ^ k 0 := Nat.le_self_pow (by have := hk_pos 0; omega) ℓ
    have hqq_lo : ∀ h : Fin (m + 1), (q 0 : ℝ) ^ (r 0) ≤ (q h : ℝ) ^ (r h) := by
      intro h
      have hnat : q 0 ^ r 0 ≤ q h ^ r h := by
        dsimp [q]
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (hkr_lo h)
      exact_mod_cast hnat
    have hq_approx : ∀ h : Fin (m + 1), |(p h : ℝ) / (q h : ℝ) - α| < (q h : ℝ) ^ (-μ') := by
      intro h
      simpa [q, Nat.cast_pow] using happrox h
    have hq0_pos : (0 : ℝ) < (q 0 : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq0_eq : (q 0 : ℝ) = (ℓ : ℝ) ^ (k 0 : ℝ) := by
      dsimp [q]
      rw [Nat.cast_pow, Real.rpow_natCast]
    have hq0_pow_eq : ∀ c : ℝ, (q 0 : ℝ) ^ (c * (r 0 : ℝ)) = (ℓ : ℝ) ^ (c * (L : ℝ)) := by
      intro c
      rw [hq0_eq, ← Real.rpow_mul hℓ_pos.le]
      congr 1
      dsimp [L]
      push_cast
      ring
    intro i hi
    let x : Fin (m + 1) → ℝ := fun _ => α
    let y : Fin (m + 1) → ℝ := fun h => (p h : ℝ) / ((ℓ ^ k h : ℕ) : ℝ)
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
          have hy_bd : |y h - x h| ≤ (q h : ℝ) ^ (-μ') := by
            simpa [y, x, q] using (hq_approx h).le
          have h1 : |y h - x h| ^ (j h - i h) ≤ ((q h : ℝ) ^ (-μ')) ^ (j h - i h) :=
            pow_le_pow_left₀ (abs_nonneg _) hy_bd _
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
          have hq0_gt1 : (1 : ℝ) < (q 0 : ℝ) := by exact_mod_cast (by omega : 1 < q 0)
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
    let δ : ℝ := (μ' * (t - η) + t - ((m : ℝ) + 2)) / 2
    have hCT_pow : ((16 * Mα * (B : ℝ)) ^ (m + 1)) ^ (r 0) < (ℓ : ℝ) ^ (δ * (L : ℝ)) := by
      have hCT' : (16 * Mα * (B : ℝ)) ^ (m + 1) < (q 0 : ℝ) ^ δ := hCT
      have hpow := pow_lt_pow_left₀ hCT' (by positivity) (by omega : r 0 ≠ 0)
      rw [← Real.rpow_natCast ((q 0 : ℝ) ^ δ) (r 0), ← Real.rpow_mul hq0_pos.le] at hpow
      exact hpow.trans_eq (hq0_pow_eq δ)
    have hprod_hi_ℓ :
        (∏ h : Fin (m + 1), ((ℓ : ℝ) ^ k h) ^ r h) ≤ (ℓ : ℝ) ^ (((m : ℝ) + 2) * (L : ℝ)) := by
      have hpow_nat : ∏ h : Fin (m + 1), ((ℓ : ℝ) ^ k h) ^ r h = (ℓ : ℝ) ^ (∑ h, k h * r h) := by
        calc ∏ h : Fin (m + 1), ((ℓ : ℝ) ^ k h) ^ r h
            = ∏ h : Fin (m + 1), (ℓ : ℝ) ^ (k h * r h) := by
              refine Finset.prod_congr rfl fun h _ => ?_
              rw [← pow_mul]
          _ = (ℓ : ℝ) ^ (∑ h, k h * r h) := Finset.prod_pow_eq_pow_sum Finset.univ _ (ℓ : ℝ)
      have hle_nat : (ℓ : ℝ) ^ (∑ h, k h * r h) ≤ (ℓ : ℝ) ^ ((m + 2) * L) :=
        pow_le_pow_right₀ hℓ_gt1.le hkr_sum_hi
      have hcast : (ℓ : ℝ) ^ ((m + 2) * L) = (ℓ : ℝ) ^ (((m : ℝ) + 2) * (L : ℝ)) := by
        rw [← Real.rpow_natCast (ℓ : ℝ) ((m + 2) * L)]
        congr 1
        push_cast
        ring
      exact hpow_nat.symm ▸ hle_nat.trans_eq hcast
    have hden_lt : (∏ h : Fin (m + 1), ((ℓ : ℝ) ^ k h) ^ r h) * |(rothShift P y).coeff i| <
        (ℓ : ℝ) ^ E := by
      have h1 : (16 * Mα * (B : ℝ)) ^ R * (q 0 : ℝ) ^ (-μ' * (t - η) * (r 0 : ℝ)) <
          (ℓ : ℝ) ^ (δ * (L : ℝ)) * (ℓ : ℝ) ^ (-μ' * (t - η) * (L : ℝ)) := by
        rw [← hq0_pow_eq (-μ' * (t - η))]
        exact mul_lt_mul_of_pos_right (hpow_R_le.trans_lt hCT_pow) (Real.rpow_pos_of_pos hq0_pos _)
      have h2 : (∏ h : Fin (m + 1), ((ℓ : ℝ) ^ k h) ^ r h) * |(rothShift P y).coeff i| <
          (ℓ : ℝ) ^ (((m : ℝ) + 2) * (L : ℝ)) *
            ((ℓ : ℝ) ^ (δ * (L : ℝ)) * (ℓ : ℝ) ^ (-μ' * (t - η) * (L : ℝ))) :=
        mul_lt_mul' hprod_hi_ℓ (hcoeff_ub.trans_lt h1) (abs_nonneg _) (by positivity)
      have h3 : (ℓ : ℝ) ^ (((m : ℝ) + 2) * (L : ℝ)) *
            ((ℓ : ℝ) ^ (δ * (L : ℝ)) * (ℓ : ℝ) ^ (-μ' * (t - η) * (L : ℝ))) =
          (ℓ : ℝ) ^ ((t - δ) * (L : ℝ)) := by
        rw [← Real.rpow_add hℓ_pos, ← Real.rpow_add hℓ_pos]
        congr 1
        dsimp [δ]
        ring
      have h4 : (ℓ : ℝ) ^ ((t - δ) * (L : ℝ)) ≤ (ℓ : ℝ) ^ E := by
        have hlt_floor : (L : ℝ) * t < (E : ℝ) + 1 := Nat.lt_floor_add_one ((L : ℝ) * t)
        have hexp_le : (t - δ) * (L : ℝ) ≤ (E : ℝ) := by
          have hr_big : 1 < δ * (L : ℝ) := hr0_big
          linarith
        rw [← Real.rpow_natCast (ℓ : ℝ) E]
        exact Real.rpow_le_rpow_of_exponent_le hℓ_gt1.le hexp_le
      exact (h2.trans_eq h3).trans_le h4
    have hE_cond : ∀ j ∈ P.support, E ≤ ∑ h, k h * (r h - j h) := by
      intro j hj
      have hE_real : (E : ℝ) ≤ (L : ℝ) * t := Nat.floor_le (mul_nonneg (Nat.cast_nonneg L) ht0)
      have hterm_ge : ∀ h : Fin (m + 1),
          (L : ℝ) * (1 - (j h : ℝ) / (r h : ℝ)) ≤ ((k h * (r h - j h) : ℕ) : ℝ) := by
        intro h
        have hj_le : j h ≤ r h := le_trans (MvPolynomial.monomial_le_degreeOf h hj) (hdeg h)
        have hrh_pos : (0 : ℝ) < (r h : ℝ) := Nat.cast_pos.mpr (hr_pos h)
        have hL_le : (L : ℝ) ≤ ((k h * r h : ℕ) : ℝ) := by exact_mod_cast hkr_lo h
        have h1_nonneg : 0 ≤ 1 - (j h : ℝ) / (r h : ℝ) := by
          rw [sub_nonneg, div_le_one hrh_pos]
          exact_mod_cast hj_le
        have hmul_le : (L : ℝ) * (1 - (j h : ℝ) / (r h : ℝ)) ≤
            ((k h * r h : ℕ) : ℝ) * (1 - (j h : ℝ) / (r h : ℝ)) :=
          mul_le_mul_of_nonneg_right hL_le h1_nonneg
        have heq_real : ((k h * r h : ℕ) : ℝ) * (1 - (j h : ℝ) / (r h : ℝ)) =
            ((k h * (r h - j h) : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj_le]
          field_simp [hrh_pos.ne']
        exact hmul_le.trans_eq heq_real
      have hsum_ge : (E : ℝ) ≤ ((∑ h, k h * (r h - j h) : ℕ) : ℝ) := by
        have hL_sum : (L : ℝ) * t ≤ ∑ h : Fin (m + 1), (L : ℝ) * (1 - (j h : ℝ) / (r h : ℝ)) := by
          have hsum_id : ∑ h : Fin (m + 1), (L : ℝ) * (1 - (j h : ℝ) / (r h : ℝ)) =
              (L : ℝ) * (((m + 1 : ℕ) : ℝ) - ∑ h : Fin (m + 1), (j h : ℝ) / (r h : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one]
          rw [hsum_id]
          exact mul_le_mul_of_nonneg_left (by linarith [hsupp j hj]) (Nat.cast_nonneg L)
        have hsum_cast : (∑ h : Fin (m + 1), ((k h * (r h - j h) : ℕ) : ℝ)) =
            ((∑ h : Fin (m + 1), k h * (r h - j h) : ℕ) : ℝ) := by
          push_cast; rfl
        exact hE_real.trans (hL_sum.trans ((Finset.sum_le_sum fun h _ => hterm_ge h).trans_eq hsum_cast))
      exact_mod_cast hsum_ge
    obtain ⟨Z, hZ⟩ := rothShift_prime_power_divisibility (m + 1) P r k p ℓ E (by omega) hdeg hE_cond i
    have hy_eq : (fun h => (p h : ℝ) / (ℓ : ℝ) ^ k h) = y := by
      ext h
      simp [y, Nat.cast_pow]
    rw [hy_eq] at hZ
    have hprod_pos : 0 < ∏ h : Fin (m + 1), ((ℓ : ℝ) ^ k h) ^ r h :=
      Finset.prod_pos fun h _ => pow_pos (pow_pos hℓ_pos _) _
    have hℓE_pos : (0 : ℝ) < (ℓ : ℝ) ^ E := pow_pos hℓ_pos E
    have hZ_abs_mul : |(Z : ℝ)| * (ℓ : ℝ) ^ E < 1 * (ℓ : ℝ) ^ E := by
      calc |(Z : ℝ)| * (ℓ : ℝ) ^ E = |(Z : ℝ) * (ℓ : ℝ) ^ E| := by
            rw [abs_mul, abs_of_pos hℓE_pos]
        _ = (∏ h : Fin (m + 1), ((ℓ : ℝ) ^ k h) ^ r h) * |(rothShift P y).coeff i| := by
            rw [hZ, abs_mul, abs_of_pos hprod_pos]
        _ < (ℓ : ℝ) ^ E := hden_lt
        _ = 1 * (ℓ : ℝ) ^ E := by ring
    have hZ_abs : |(Z : ℝ)| < 1 := lt_of_mul_lt_mul_right hZ_abs_mul hℓE_pos.le
    have hZ_int : |Z| < 1 := by exact_mod_cast hZ_abs
    have hZ_zero : Z = 0 := Int.abs_lt_one_iff.mp hZ_int
    rw [hZ_zero, Int.cast_zero, zero_mul] at hZ
    exact (mul_eq_zero.mp hZ.symm).resolve_left hprod_pos.ne'

/- Section 4: Coprime Prime-Power Chain and Ridout's Theorem -/

private lemma irrational_of_deg_ge_two {α : ℝ} (hd : 2 ≤ (minpoly ℚ α).natDegree) : Irrational α := by
  rintro ⟨q, rfl⟩
  let lin : ℚ[X] := Polynomial.X - Polynomial.C q
  have hlin_ne : lin ≠ 0 := Polynomial.X_sub_C_ne_zero q
  have hlin_eval : Polynomial.aeval (q : ℝ) lin = 0 := by simp [lin]
  have hdvd : minpoly ℚ (q : ℝ) ∣ lin := minpoly.dvd ℚ (q : ℝ) hlin_eval
  have hdeg_le : (minpoly ℚ (q : ℝ)).natDegree ≤ lin.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hlin_ne
  have hlin_deg : lin.natDegree = 1 := Polynomial.natDegree_X_sub_C q
  omega

private lemma reduce_prime_power_frac (ℓ : ℕ) (hℓ : ℓ.Prime) (p : ℤ) (k : ℕ) :
    ∃ (p' : ℤ) (k' : ℕ), k' ≤ k ∧ IsCoprime p' ((ℓ ^ k' : ℕ) : ℤ) ∧
      (p : ℝ) / (ℓ : ℝ) ^ k = (p' : ℝ) / (ℓ : ℝ) ^ k' := by
  induction k generalizing p with
  | zero =>
    refine ⟨p, 0, le_rfl, ?_, rfl⟩
    simp [isCoprime_one_right]
  | succ k ih =>
    by_cases hdvd : (ℓ : ℤ) ∣ p
    · rcases hdvd with ⟨p₁, rfl⟩
      obtain ⟨p', k', hk'_le, hcop', heq⟩ := ih p₁
      refine ⟨p', k', Nat.le_succ_of_le hk'_le, hcop', ?_⟩
      have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
      rw [← heq, Int.cast_mul, Int.cast_natCast, pow_succ]
      field_simp [hℓ_ne]
    · refine ⟨p, k + 1, le_rfl, ?_, rfl⟩
      have hndvd_nat : ¬ ℓ ∣ p.natAbs := fun h => hdvd (Int.natCast_dvd.mpr h)
      have hcop_nat : Nat.Coprime p.natAbs ℓ := (hℓ.coprime_iff_not_dvd.mpr hndvd_nat).symm
      have hcop_pow : Nat.Coprime p.natAbs (ℓ ^ (k + 1)) := hcop_nat.pow_right (k + 1)
      exact Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_natCast] using hcop_pow)

private lemma exists_coprime_prime_power_approx_gt {α ε : ℝ} {ℓ : ℕ}
    (hα_irr : Irrational α) (hℓ : ℓ.Prime) (hε : 0 < ε)
    (hinf : {x : ℤ × ℕ | |α - (x.1 : ℝ) / (ℓ : ℝ) ^ x.2| < ((ℓ : ℝ) ^ x.2) ^ (-(1 + ε))}.Infinite)
    (K₀ : ℕ) :
    ∃ (p' : ℤ) (k' : ℕ), K₀ < k' ∧ IsCoprime p' ((ℓ ^ k' : ℕ) : ℤ) ∧
      |α - (p' : ℝ) / (ℓ : ℝ) ^ k'| < ((ℓ : ℝ) ^ k') ^ (-(1 + ε)) := by
  let S : Set (ℤ × ℕ) :=
    {x : ℤ × ℕ | |α - (x.1 : ℝ) / (ℓ : ℝ) ^ x.2| < ((ℓ : ℝ) ^ x.2) ^ (-(1 + ε))}
  let Q : ℕ := ℓ ^ K₀
  have hQ_pos_nat : 1 ≤ Q := Nat.one_le_pow _ _ hℓ.pos
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos_nat
  let δ : ℝ :=
    min (α - (⌊α * (Q : ℝ)⌋ : ℝ) / (Q : ℝ))
      (((⌊α * (Q : ℝ)⌋ + 1 : ℤ) : ℝ) / (Q : ℝ) - α)
  have hδ_pos : 0 < δ := by
    have hne1 : α ≠ ((⌊α * (Q : ℝ)⌋ : ℚ) / (Q : ℚ) : ℝ) := by
      simpa using hα_irr.ne_rat ((⌊α * (Q : ℝ)⌋ : ℚ) / (Q : ℚ))
    have hne2 : α ≠ (((⌊α * (Q : ℝ)⌋ + 1 : ℤ) : ℚ) / (Q : ℚ) : ℝ) := by
      simpa using hα_irr.ne_rat (((⌊α * (Q : ℝ)⌋ + 1 : ℤ) : ℚ) / (Q : ℚ))
    have hle1 : (⌊α * (Q : ℝ)⌋ : ℝ) / (Q : ℝ) ≤ α :=
      (div_le_iff₀ hQ_pos).mpr (Int.floor_le (α * (Q : ℝ)))
    have hle2 : α ≤ ((⌊α * (Q : ℝ)⌋ + 1 : ℤ) : ℝ) / (Q : ℝ) := by
      rw [le_div_iff₀ hQ_pos, Int.cast_add, Int.cast_one]
      exact (Int.lt_floor_add_one (α * (Q : ℝ))).le
    have hlt1 : (⌊α * (Q : ℝ)⌋ : ℝ) / (Q : ℝ) < α :=
      lt_of_le_of_ne hle1 (by simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using hne1.symm)
    have hlt2 : α < ((⌊α * (Q : ℝ)⌋ + 1 : ℤ) : ℝ) / (Q : ℝ) :=
      lt_of_le_of_ne hle2 (by simpa [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using hne2)
    exact lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2)
  have hδ_le_Q : ∀ m : ℤ, δ ≤ |α - (m : ℝ) / (Q : ℝ)| := by
    intro m
    rcases le_or_gt m ⌊α * (Q : ℝ)⌋ with hm | hm
    · have hm_le : (m : ℝ) / (Q : ℝ) ≤ (⌊α * (Q : ℝ)⌋ : ℝ) / (Q : ℝ) :=
        div_le_div_of_nonneg_right (Int.cast_le.mpr hm) hQ_pos.le
      have h1 : α - (⌊α * (Q : ℝ)⌋ : ℝ) / (Q : ℝ) ≤ α - (m : ℝ) / (Q : ℝ) := by linarith
      exact (min_le_left _ _).trans (h1.trans (le_abs_self _))
    · have hm_ge : ⌊α * (Q : ℝ)⌋ + 1 ≤ m := hm
      have hm_geR : ((⌊α * (Q : ℝ)⌋ + 1 : ℤ) : ℝ) / (Q : ℝ) ≤ (m : ℝ) / (Q : ℝ) :=
        div_le_div_of_nonneg_right (Int.cast_le.mpr hm_ge) hQ_pos.le
      have h2 : ((⌊α * (Q : ℝ)⌋ + 1 : ℤ) : ℝ) / (Q : ℝ) - α ≤ (m : ℝ) / (Q : ℝ) - α := by linarith
      exact (min_le_right _ _).trans
        (h2.trans (neg_le_abs (α - (m : ℝ) / (Q : ℝ)) |>.trans_eq' (by ring)))
  have hδ_le_pow : ∀ (p' : ℤ) (k' : ℕ), k' ≤ K₀ → δ ≤ |α - (p' : ℝ) / (ℓ : ℝ) ^ k'| := by
    intro p' k' hk'
    let m : ℤ := p' * ((ℓ ^ (K₀ - k') : ℕ) : ℤ)
    have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
    have hfrac : (p' : ℝ) / (ℓ : ℝ) ^ k' = (m : ℝ) / (Q : ℝ) := by
      dsimp [m, Q]
      push_cast
      have hQ_eq : (ℓ : ℝ) ^ K₀ = (ℓ : ℝ) ^ k' * (ℓ : ℝ) ^ (K₀ - k') := by
        rw [← pow_add, Nat.add_sub_of_le hk']
      rw [hQ_eq]
      field_simp [hℓ_ne]
    rw [hfrac]
    exact hδ_le_Q m
  let K₁ : ℕ := Nat.ceil (1 / δ) + 1
  have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.one_lt.le
  have hℓK₁_gt1 : (1 : ℝ) < (ℓ : ℝ) ^ K₁ := by
    have hnat : 1 < ℓ ^ K₁ := one_lt_pow₀ hℓ.one_lt (by omega)
    exact_mod_cast hnat
  have hK₁_tail : ((ℓ : ℝ) ^ K₁) ^ (-(1 + ε)) < δ := by
    have hlt_K₁ : 1 / δ < (K₁ : ℝ) :=
      (Nat.le_ceil (1 / δ)).trans_lt (by exact_mod_cast Nat.lt_succ_self (Nat.ceil (1 / δ)))
    have hlt_pow : (K₁ : ℝ) < (ℓ : ℝ) ^ K₁ := by
      have h1 : K₁ < 2 ^ K₁ := Nat.lt_two_pow_self
      have h2 : 2 ^ K₁ ≤ ℓ ^ K₁ := Nat.pow_le_pow_left hℓ.two_le K₁
      exact_mod_cast lt_of_lt_of_le h1 h2
    have h1_lt : 1 / δ < (ℓ : ℝ) ^ K₁ := hlt_K₁.trans hlt_pow
    have hinv_lt : ((ℓ : ℝ) ^ K₁)⁻¹ < δ := by
      rw [inv_lt_comm₀ (by positivity) hδ_pos]
      simpa [one_div] using h1_lt
    have hrpow_le : ((ℓ : ℝ) ^ K₁) ^ (-(1 + ε)) ≤ ((ℓ : ℝ) ^ K₁) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hℓK₁_gt1.le (by linarith)
    rw [Real.rpow_neg_one] at hrpow_le
    exact hrpow_le.trans_lt hinv_lt
  have hfin_le : {x : ℤ × ℕ | x ∈ S ∧ x.2 ≤ K₁}.Finite := by
    let M : ℕ := Nat.ceil ((|α| + 1) * (ℓ : ℝ) ^ K₁)
    let T : Finset (ℤ × ℕ) := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.range (K₁ + 1)
    refine T.finite_toSet.subset ?_
    rintro ⟨p, k⟩ ⟨hxS, hk_le⟩
    change |α - (p : ℝ) / (ℓ : ℝ) ^ k| < ((ℓ : ℝ) ^ k) ^ (-(1 + ε)) at hxS
    have hℓk_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) ^ k := one_le_pow₀ hℓ_ge1
    have hℓk_pos : (0 : ℝ) < (ℓ : ℝ) ^ k := by linarith
    have hrpow_le1 : ((ℓ : ℝ) ^ k) ^ (-(1 + ε)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hℓk_ge1 (by linarith)
    have hdiff_lt1 : |α - (p : ℝ) / (ℓ : ℝ) ^ k| < 1 := hxS.trans_le hrpow_le1
    have hfrac_le : |(p : ℝ) / (ℓ : ℝ) ^ k| ≤ |α| + 1 := by
      have h1 : |(p : ℝ) / (ℓ : ℝ) ^ k| = |α - (α - (p : ℝ) / (ℓ : ℝ) ^ k)| := by
        congr 1; ring
      rw [h1]
      exact (abs_sub α _).trans (by linarith)
    have hp_le_real : |(p : ℝ)| ≤ (M : ℝ) := by
      have hp_div : |(p : ℝ)| / (ℓ : ℝ) ^ k ≤ |α| + 1 := by
        rwa [abs_div, abs_of_pos hℓk_pos] at hfrac_le
      have hp_mul : |(p : ℝ)| ≤ (|α| + 1) * (ℓ : ℝ) ^ k :=
        (div_le_iff₀ hℓk_pos).mp hp_div
      have hpow_mono : (ℓ : ℝ) ^ k ≤ (ℓ : ℝ) ^ K₁ := pow_le_pow_right₀ hℓ_ge1 hk_le
      have hmul_mono : (|α| + 1) * (ℓ : ℝ) ^ k ≤ (|α| + 1) * (ℓ : ℝ) ^ K₁ :=
        mul_le_mul_of_nonneg_left hpow_mono (by positivity)
      exact hp_mul.trans (hmul_mono.trans (Nat.le_ceil _))
    have hp_le_int : -(M : ℤ) ≤ p ∧ p ≤ (M : ℤ) := by
      have hp_int : |p| ≤ (M : ℤ) := by exact_mod_cast hp_le_real
      exact abs_le.mp hp_int
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    exact ⟨hp_le_int, Nat.lt_succ_of_le hk_le⟩
  have hex : ∃ x ∈ S, K₁ < x.2 := by
    by_contra hnone
    push Not at hnone
    exact hinf (hfin_le.subset fun x hx => ⟨hx, hnone x hx⟩)
  rcases hex with ⟨⟨p, k⟩, hxS, hk_gt⟩
  change |α - (p : ℝ) / (ℓ : ℝ) ^ k| < ((ℓ : ℝ) ^ k) ^ (-(1 + ε)) at hxS
  obtain ⟨p', k', hk'_le, hcop', heq⟩ := reduce_prime_power_frac ℓ hℓ p k
  have hk'_gt : K₀ < k' := by
    by_contra hle
    have hk'_le_K₀ : k' ≤ K₀ := Nat.le_of_not_lt hle
    have hlb : δ ≤ |α - (p' : ℝ) / (ℓ : ℝ) ^ k'| := hδ_le_pow p' k' hk'_le_K₀
    have hub1 : |α - (p' : ℝ) / (ℓ : ℝ) ^ k'| < ((ℓ : ℝ) ^ k) ^ (-(1 + ε)) := by
      rw [← heq]; exact hxS
    have hpow_le : (ℓ : ℝ) ^ K₁ ≤ (ℓ : ℝ) ^ k := pow_le_pow_right₀ hℓ_ge1 hk_gt.le
    have hub2 : ((ℓ : ℝ) ^ k) ^ (-(1 + ε)) ≤ ((ℓ : ℝ) ^ K₁) ^ (-(1 + ε)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hpow_le (by linarith)
    linarith [hlb, hub1, hub2, hK₁_tail]
  have happrox' : |α - (p' : ℝ) / (ℓ : ℝ) ^ k'| < ((ℓ : ℝ) ^ k') ^ (-(1 + ε)) := by
    have hℓk'_pos : (0 : ℝ) < (ℓ : ℝ) ^ k' := pow_pos (by linarith) k'
    have hpow_le : (ℓ : ℝ) ^ k' ≤ (ℓ : ℝ) ^ k := pow_le_pow_right₀ hℓ_ge1 hk'_le
    have hrpow_le : ((ℓ : ℝ) ^ k) ^ (-(1 + ε)) ≤ ((ℓ : ℝ) ^ k') ^ (-(1 + ε)) :=
      Real.rpow_le_rpow_of_nonpos hℓk'_pos hpow_le (by linarith)
    rw [← heq]
    exact hxS.trans_le hrpow_le
  exact ⟨p', k', hk'_gt, hcop', happrox'⟩

private lemma exists_coprime_prime_power_chain {α ε : ℝ} {ℓ : ℕ}
    (hα_irr : Irrational α) (hℓ : ℓ.Prime) (hε : 0 < ε)
    (hinf : {x : ℤ × ℕ | |α - (x.1 : ℝ) / (ℓ : ℝ) ^ x.2| < ((ℓ : ℝ) ^ x.2) ^ (-(1 + ε))}.Infinite)
    (K₀ K₁ : ℕ) (n : ℕ) :
    ∃ (p : Fin (n + 1) → ℤ) (k : Fin (n + 1) → ℕ),
      K₀ < k 0 ∧
      (∀ h : Fin n, K₁ * k h.castSucc < k h.succ) ∧
      (∀ h, IsCoprime (p h) ((ℓ ^ k h : ℕ) : ℤ)) ∧
      (∀ h, |α - (p h : ℝ) / (ℓ : ℝ) ^ k h| < ((ℓ : ℝ) ^ k h) ^ (-(1 + ε))) := by
  induction n with
  | zero =>
    obtain ⟨p₀, k₀, hk₀, hcop₀, happrox₀⟩ :=
      exists_coprime_prime_power_approx_gt hα_irr hℓ hε hinf K₀
    refine ⟨fun _ => p₀, fun _ => k₀, hk₀, fun h => Fin.elim0 h, fun _ => hcop₀, fun _ => happrox₀⟩
  | succ m ih =>
    obtain ⟨p, k, hk0, hstep, hcop, happrox⟩ := ih
    obtain ⟨p_last, k_last, hk_last, hcop_last, happrox_last⟩ :=
      exists_coprime_prime_power_approx_gt hα_irr hℓ hε hinf (K₁ * k (Fin.last m))
    refine ⟨Fin.snoc p p_last, Fin.snoc k k_last, ?_, ?_, ?_, ?_⟩
    · have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
      rw [h0, Fin.snoc_castSucc]
      exact hk0
    · intro h
      refine Fin.lastCases ?_ (fun j => ?_) h
      · have hcast : (Fin.last m).castSucc = Fin.castSucc (Fin.last m) := rfl
        have hsucc : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
        rw [hcast, Fin.snoc_castSucc, hsucc, Fin.snoc_last]
        exact hk_last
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

/-- Ridout's 1957 prime-power theorem derived from `RothSlabIndex`. -/
theorem ridout_prime_power_of_slab_index :
    RothSlabIndex →
    ∀ α : ℝ, IsAlgebraic ℚ α → 2 ≤ (minpoly ℚ α).natDegree →
    ∀ ℓ : ℕ, ℓ.Prime →
    ∀ ε : ℝ, 0 < ε →
      {x : ℤ × ℕ | |α - (x.1 : ℝ) / (ℓ : ℝ) ^ x.2| < ((ℓ : ℝ) ^ x.2) ^ (-(1 + ε))}.Finite := by
  intro hSlab α hα hd ℓ hℓ ε hε
  by_contra hfin
  have hinf :
      {x : ℤ × ℕ | |α - (x.1 : ℝ) / (ℓ : ℝ) ^ x.2| < ((ℓ : ℝ) ^ x.2) ^ (-(1 + ε))}.Infinite := hfin
  have hα_irr : Irrational α := irrational_of_deg_ge_two hd
  let d : ℕ := (minpoly ℚ α).natDegree
  let ε' : ℝ := min (1 / 4) (ε / (4 * (2 + ε)))
  have hε'0 : 0 < ε' := lt_min (by norm_num) (div_pos hε (by linarith))
  have hε'1 : ε' < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let γ : ℝ := 3 * ε / 8
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  let m : ℕ := max (Nat.ceil (16 * Real.log (8 * (d : ℝ)) / ε' ^ 2)) (Nat.ceil ((4 + ε) / γ))
  have hm_log : 16 * Real.log (8 * (d : ℝ)) ≤ ε' ^ 2 * ((m + 2 : ℕ) : ℝ) := by
    have h1 : 16 * Real.log (8 * (d : ℝ)) / ε' ^ 2 ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))
    have h2 : 16 * Real.log (8 * (d : ℝ)) ≤ ε' ^ 2 * (m : ℝ) := by
      have := (div_le_iff₀ (sq_pos_of_pos hε'0)).mp h1
      linarith
    have h3 : (m : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m 2
    nlinarith [sq_nonneg ε']
  let t : ℝ := ((m + 2 : ℕ) : ℝ) / 2 * (1 - ε')
  have ht0 : 0 ≤ t := by
    dsimp [t]
    exact mul_nonneg (by positivity) (by linarith)
  let δ : ℝ := ((1 + ε) * (t - 1) + t - (((m + 1 : ℕ) : ℝ) + 2)) / 2
  have hδ_gt1 : 1 < δ := by
    have hε'_le : ε' ≤ ε / (4 * (2 + ε)) := min_le_right _ _
    have hmul_ε' : (2 + ε) * ε' ≤ ε / 4 := by
      have h1 := mul_le_mul_of_nonneg_left hε'_le (by linarith : 0 ≤ 2 + ε)
      have h2 : (2 + ε) * (ε / (4 * (2 + ε))) = ε / 4 := by
        field_simp [show 2 + ε ≠ 0 by linarith]
      exact h1.trans_eq h2
    have hγ_le : γ ≤ (2 + ε) * (1 - ε') / 2 - 1 := by
      dsimp [γ]
      linarith
    have hm_gt : (4 + ε) / γ < ((m + 2 : ℕ) : ℝ) := by
      have hceil : (4 + ε) / γ ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
      have hm2 : (m : ℝ) < ((m + 2 : ℕ) : ℝ) := by push_cast; linarith
      exact hceil.trans_lt hm2
    have hmul : 4 + ε < γ * ((m + 2 : ℕ) : ℝ) :=
      ((div_lt_iff₀ hγ_pos).mp hm_gt).trans_eq (mul_comm _ _)
    have hm2_nonneg : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hcoeff : γ * ((m + 2 : ℕ) : ℝ) ≤ ((2 + ε) * (1 - ε') / 2 - 1) * ((m + 2 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hγ_le hm2_nonneg
    have hid : (1 + ε) * (t - 1) + t - (((m + 1 : ℕ) : ℝ) + 2) =
        ((2 + ε) * (1 - ε') / 2 - 1) * ((m + 2 : ℕ) : ℝ) - (2 + ε) := by
      dsimp [t]
      push_cast
      ring
    dsimp [δ]
    linarith
  obtain ⟨B, hB1, haux⟩ := hSlab α hα
  obtain ⟨ω, C, hω0, hω1, hroth⟩ := roth_lemma_m_var m 1 (by norm_num) le_rfl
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
  let K₀ : ℕ := max 2 (max (Nat.ceil (C₀ ^ (1 / ω)) + 1) (Nat.ceil (C_T ^ (1 / δ)) + 1))
  obtain ⟨p, k, hk0_gt, hk_step, hcop, happrox⟩ :=
    exists_coprime_prime_power_chain hα_irr hℓ hε hinf K₀ K₁ (m + 1)
  have hk0_ge2 : 2 ≤ k 0 := by
    have h1 : 2 ≤ K₀ := le_max_left _ _
    omega
  have hk_pos : ∀ h : Fin (m + 2), 1 ≤ k h := by
    have haux_k : ∀ j : ℕ, ∀ hj : j < m + 2, 1 ≤ k ⟨j, hj⟩ := by
      intro j
      induction j with
      | zero => intro hj; exact le_trans (by omega : 1 ≤ 2) hk0_ge2
      | succ j ih =>
        intro hj
        have hj' : j < m + 1 := by omega
        have hih := ih (Nat.lt_succ_of_lt hj')
        have hstep_j := hk_step ⟨j, hj'⟩
        have hcast : (⟨j, hj'⟩ : Fin (m + 1)).castSucc = ⟨j, Nat.lt_succ_of_lt hj'⟩ := rfl
        have hsucc : (⟨j, hj'⟩ : Fin (m + 1)).succ = ⟨j + 1, hj⟩ := rfl
        rw [hcast, hsucc] at hstep_j
        have hmul_ge : k ⟨j, Nat.lt_succ_of_lt hj'⟩ ≤ K₁ * k ⟨j, Nat.lt_succ_of_lt hj'⟩ :=
          Nat.le_mul_of_pos_left _ hK₁_ge1
        omega
    intro h
    exact haux_k h.val h.isLt
  have hk_mono : ∀ i j : Fin (m + 2), i ≤ j → k i ≤ k j := by
    have haux_mono : ∀ t' : ℕ, ∀ ht' : t' < m + 2, ∀ i : Fin (m + 2), i.val ≤ t' → k i ≤ k ⟨t', ht'⟩ := by
      intro t'
      induction t' with
      | zero =>
        intro ht' i hi
        have hi0 : i = ⟨0, ht'⟩ := Fin.ext (Nat.le_zero.mp hi)
        subst hi0
        exact le_rfl
      | succ t' ih =>
        intro ht' i hi
        rcases eq_or_lt_of_le hi with heq | hlt
        · have hit : i = ⟨t' + 1, ht'⟩ := Fin.ext heq
          subst hit
          exact le_rfl
        · have ht'' : t' < m + 1 := by omega
          have h1 := ih (Nat.lt_succ_of_lt ht'') i (Nat.lt_succ_iff.mp hlt)
          have hstep_t := hk_step ⟨t', ht''⟩
          have hcast : (⟨t', ht''⟩ : Fin (m + 1)).castSucc = ⟨t', Nat.lt_succ_of_lt ht''⟩ := rfl
          have hsucc : (⟨t', ht''⟩ : Fin (m + 1)).succ = ⟨t' + 1, ht'⟩ := rfl
          rw [hcast, hsucc] at hstep_t
          have hmul_ge : k ⟨t', Nat.lt_succ_of_lt ht''⟩ ≤ K₁ * k ⟨t', Nat.lt_succ_of_lt ht''⟩ :=
            Nat.le_mul_of_pos_left _ hK₁_ge1
          omega
    intro i j hij
    exact haux_mono j.val j.isLt i hij
  let q : Fin (m + 2) → ℕ := fun h => ℓ ^ k h
  have hq0_gt_K₀ : K₀ < q 0 := by
    have hk_lt_pow : k 0 < 2 ^ k 0 := Nat.lt_two_pow_self
    have hpow_le : 2 ^ k 0 ≤ ℓ ^ k 0 := Nat.pow_le_pow_left hℓ.two_le (k 0)
    exact lt_of_lt_of_le (hk0_gt.trans hk_lt_pow) hpow_le
  have hq_mono : ∀ i j : Fin (m + 2), i ≤ j → q i ≤ q j := fun i j hij =>
    Nat.pow_le_pow_right hℓ.pos (hk_mono i j hij)
  have hq0_C₀ : C₀ < (q 0 : ℝ) ^ ω := by
    have hnt : Nat.ceil (C₀ ^ (1 / ω)) < q 0 := by
      have h1 : Nat.ceil (C₀ ^ (1 / ω)) + 1 ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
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
      have h1 : Nat.ceil (C_T ^ (1 / δ)) + 1 ≤ K₀ := (le_max_right _ _).trans (le_max_right _ _)
      omega
    have hlt : C_T ^ (1 / δ) < (q 0 : ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast hnt)
    have hrpow := Real.rpow_lt_rpow (by positivity) hlt (by linarith : 0 < δ)
    rwa [← Real.rpow_mul hCT_pos.le, one_div_mul_cancel (by linarith : δ ≠ 0), Real.rpow_one] at hrpow
  let k_last : ℕ := k (Fin.last (m + 1))
  let S_tail : ℕ := ∑ h : Fin (m + 1), k h.succ
  let r₀ : ℕ := max 1 (max k_last S_tail)
  have hr₀_ge1 : 1 ≤ r₀ := le_max_left _ _
  let r : Fin (m + 2) → ℕ := fun h => if h = 0 then r₀ else (k 0 * r₀) / k h + 1
  have hr_zero : r 0 = r₀ := by simp [r]
  have hr_pos : ∀ h : Fin (m + 2), 1 ≤ r h := by
    intro h
    by_cases h0 : h = 0
    · subst h0; simpa [r] using hr₀_ge1
    · simp [r, h0]
  have hkr_lo : ∀ h : Fin (m + 2), k 0 * r 0 ≤ k h * r h := by
    intro h
    by_cases h0 : h = 0
    · subst h0; exact le_rfl
    · have hr_eq : r h = (k 0 * r₀) / k h + 1 := by simp [r, h0]
      rw [hr_zero, hr_eq]
      have hdm := Nat.div_add_mod (k 0 * r₀) (k h)
      have hmod := Nat.mod_lt (k 0 * r₀) (hk_pos h)
      rw [mul_add, mul_one]
      omega
  have hqq_lo : ∀ h : Fin (m + 2), (q 0 : ℝ) ^ (r 0) ≤ (q h : ℝ) ^ (r h) := by
    intro h
    have hnat : q 0 ^ r 0 ≤ q h ^ r h := by
      dsimp [q]
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right hℓ.pos (hkr_lo h)
    exact_mod_cast hnat
  have hkr_sum_hi : ∑ h : Fin (m + 2), k h * r h ≤ (m + 3) * (k 0 * r 0) := by
    rw [Fin.sum_univ_succ, hr_zero]
    have htail_fac : ∀ h : Fin (m + 1), k h.succ * r h.succ ≤ k 0 * r₀ + k h.succ := by
      intro h
      have hne : h.succ ≠ 0 := Fin.succ_ne_zero h
      have hr_eq : r h.succ = (k 0 * r₀) / k h.succ + 1 := by simp [r, hne]
      rw [hr_eq, mul_add, mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le (k 0 * r₀) (k h.succ)) (k h.succ)
    have htail_sum :
        ∑ h : Fin (m + 1), k h.succ * r h.succ ≤ (m + 1) * (k 0 * r₀) + S_tail := by
      calc ∑ h : Fin (m + 1), k h.succ * r h.succ
          ≤ ∑ h : Fin (m + 1), (k 0 * r₀ + k h.succ) := Finset.sum_le_sum fun h _ => htail_fac h
        _ = (∑ _h : Fin (m + 1), k 0 * r₀) + S_tail := Finset.sum_add_distrib
        _ = (m + 1) * (k 0 * r₀) + S_tail := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hS_le : S_tail ≤ k 0 * r₀ := by
      have h1 : S_tail ≤ r₀ := (le_max_right _ _).trans (le_max_right _ _)
      have h2 : r₀ ≤ k 0 * r₀ := Nat.le_mul_of_pos_left r₀ (hk_pos 0)
      exact h1.trans h2
    calc k 0 * r₀ + ∑ h : Fin (m + 1), k h.succ * r h.succ
        ≤ k 0 * r₀ + ((m + 1) * (k 0 * r₀) + k 0 * r₀) :=
          Nat.add_le_add_left (htail_sum.trans (Nat.add_le_add_left hS_le _)) _
      _ = (m + 3) * (k 0 * r₀) := by ring
  have hr_ratio : ∀ h : Fin (m + 1), (r h.succ : ℝ) ≤ ω * (r h.castSucc : ℝ) := by
    intro h
    have hne : h.succ ≠ 0 := Fin.succ_ne_zero h
    let a : ℕ := (k 0 * r₀) / k h.succ
    have hr_succ : r h.succ = a + 1 := by simp [r, hne, a]
    have ha_pos : 1 ≤ a := by
      have hk_le_last : k h.succ ≤ k_last := hk_mono h.succ (Fin.last (m + 1)) (Fin.le_last _)
      have hlast_le_r0 : k_last ≤ r₀ := (le_max_left _ _).trans (le_max_right _ _)
      have hr0_le_mul : r₀ ≤ k 0 * r₀ := Nat.le_mul_of_pos_left r₀ (hk_pos 0)
      exact Nat.div_pos (hk_le_last.trans (hlast_le_r0.trans hr0_le_mul)) (hk_pos h.succ)
    have hmul_le : k h.castSucc * (K₁ * a) ≤ k h.castSucc * r h.castSucc := by
      calc k h.castSucc * (K₁ * a) = (K₁ * k h.castSucc) * a := by ring
        _ ≤ k h.succ * a := Nat.mul_le_mul_right a (hk_step h).le
        _ ≤ k 0 * r₀ := Nat.mul_div_le (k 0 * r₀) (k h.succ)
        _ = k 0 * r 0 := by rw [hr_zero]
        _ ≤ k h.castSucc * r h.castSucc := hkr_lo h.castSucc
    have hKa_le : K₁ * a ≤ r h.castSucc := Nat.le_of_mul_le_mul_left hmul_le (hk_pos h.castSucc)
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
    have haux_r : ∀ t' : ℕ, ∀ ht' : t' < m + 2, r ⟨t', ht'⟩ ≤ r 0 := by
      intro t'
      induction t' with
      | zero => intro ht'; exact le_rfl
      | succ t' ih =>
        intro ht'
        have ht'' : t' < m + 1 := by omega
        have hih := ih (Nat.lt_succ_of_lt ht'')
        have hstep := hr_ratio ⟨t', ht''⟩
        have hcast : (⟨t', ht''⟩ : Fin (m + 1)).castSucc = ⟨t', Nat.lt_succ_of_lt ht''⟩ := rfl
        have hsucc : (⟨t', ht''⟩ : Fin (m + 1)).succ = ⟨t' + 1, ht'⟩ := rfl
        rw [hcast, hsucc] at hstep
        have hle_real : (r ⟨t' + 1, ht'⟩ : ℝ) ≤ (r ⟨t', Nat.lt_succ_of_lt ht''⟩ : ℝ) :=
          hstep.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hω1)
        exact le_trans (by exact_mod_cast hle_real) hih
    intro h
    exact haux_r h.val h.isLt
  have hr0_big : 1 < δ * ((k 0 * r 0 : ℕ) : ℝ) := by
    have hkr_real : (1 : ℝ) ≤ ((k 0 * r 0 : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (hk_pos 0) (hr_pos 0)
    nlinarith
  obtain ⟨P, hP_ne, hP_deg, hP_coeff, hP_supp, hP_idx⟩ := haux ε' hε'0 hε'1 (m + 2) hm_log r hr_pos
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
  have hP_supp' : ∀ j ∈ P.support, (∑ h : Fin (m + 2), (j h : ℝ) / (r h : ℝ)) ≤ ((m + 2 : ℕ) : ℝ) - t := by
    intro j hj
    have hid : ((m + 2 : ℕ) : ℝ) - t = ((m + 2 : ℕ) : ℝ) / 2 * (1 + ε') := by
      dsimp [t]
      ring
    rw [hid]
    exact hP_supp j hj
  have hP_rat_idx : RothIndexGE P (fun h => (p h : ℝ) / (q h : ℝ)) r 1 :=
    rothIndexGE_prime_power_of_diag (m + 1) P r k p ℓ B α Mα t 1 (1 + ε) hℓ.two_le
      hr_pos hr_le_r0 hk_pos hkr_lo hkr_sum_hi (by linarith) ht0 hMα hα_le
      (fun h => by rw [abs_sub_comm]; exact happrox h)
      hP_deg hP_coeff hP_supp' hP_idx hCT_lt hr0_big
  exact hroth r p q P hr_pos hr_ratio hcop hq_C hqq_lo hP_ne hP_deg hP_coeff_roth hP_rat_idx

/- Section 5: O3 Necessity Controls -/

/-- O3 rational control: at `α = 1`, `x = (ℓ ^ k, k)` gives infinitely many solutions for `κ = 2`. -/
theorem o3_rational_one_fails_ridout :
    ∀ ℓ : ℕ, 2 ≤ ℓ →
      ¬ {x : ℤ × ℕ | |(1 : ℝ) - (x.1 : ℝ) / (ℓ : ℝ) ^ x.2| < ((ℓ : ℝ) ^ x.2) ^ (-(2 : ℝ))}.Finite := by
  intro ℓ hℓ hfin
  let f : ℕ → ℤ × ℕ := fun k => (((ℓ ^ k : ℕ) : ℤ), k)
  have hf_inj : Function.Injective f := fun k₁ k₂ h => congr_arg Prod.snd h
  have hsub : Set.range f ⊆
      {x : ℤ × ℕ | |(1 : ℝ) - (x.1 : ℝ) / (ℓ : ℝ) ^ x.2| < ((ℓ : ℝ) ^ x.2) ^ (-(2 : ℝ))} := by
    rintro x ⟨k, rfl⟩
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
    have hpow_pos : (0 : ℝ) < (ℓ : ℝ) ^ k := pow_pos hℓ_pos k
    have hfrac : (((ℓ ^ k : ℕ) : ℤ) : ℝ) / (ℓ : ℝ) ^ k = 1 := by
      push_cast
      exact div_self hpow_pos.ne'
    have hpos : 0 < ((ℓ : ℝ) ^ k) ^ (-(2 : ℝ)) := Real.rpow_pos_of_pos hpow_pos (-(2 : ℝ))
    change |(1 : ℝ) - (((ℓ ^ k : ℕ) : ℤ) : ℝ) / (ℓ : ℝ) ^ k| < ((ℓ : ℝ) ^ k) ^ (-(2 : ℝ))
    rw [hfrac, sub_self, abs_zero]
    exact hpos
  exact (Set.infinite_range_of_injective hf_inj) (hfin.subset hsub)

/-- O3 exponent control: at `ε = 0` (`κ = 1`), `x = (⌊α * ℓ ^ k⌋, k)` gives infinitely many solutions. -/
theorem o3_eps_zero_fails_ridout :
    ∀ (α : ℝ) (ℓ : ℕ), 2 ≤ ℓ →
      ¬ {x : ℤ × ℕ | |α - (x.1 : ℝ) / (ℓ : ℝ) ^ x.2| ≤ ((ℓ : ℝ) ^ x.2) ^ (-(1 : ℝ))}.Finite := by
  intro α ℓ hℓ hfin
  let f : ℕ → ℤ × ℕ := fun k => (⌊α * (ℓ : ℝ) ^ k⌋, k)
  have hf_inj : Function.Injective f := fun k₁ k₂ h => congr_arg Prod.snd h
  have hsub : Set.range f ⊆
      {x : ℤ × ℕ | |α - (x.1 : ℝ) / (ℓ : ℝ) ^ x.2| ≤ ((ℓ : ℝ) ^ x.2) ^ (-(1 : ℝ))} := by
    rintro x ⟨k, rfl⟩
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
    have hpow_pos : (0 : ℝ) < (ℓ : ℝ) ^ k := pow_pos hℓ_pos k
    have h1 : (⌊α * (ℓ : ℝ) ^ k⌋ : ℝ) ≤ α * (ℓ : ℝ) ^ k := Int.floor_le _
    have h2 : α * (ℓ : ℝ) ^ k < (⌊α * (ℓ : ℝ) ^ k⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hnonneg : 0 ≤ α - (⌊α * (ℓ : ℝ) ^ k⌋ : ℝ) / (ℓ : ℝ) ^ k := by
      rw [sub_nonneg, div_le_iff₀ hpow_pos]
      exact h1
    have hle_inv : α - (⌊α * (ℓ : ℝ) ^ k⌋ : ℝ) / (ℓ : ℝ) ^ k ≤ 1 / (ℓ : ℝ) ^ k := by
      rw [le_div_iff₀ hpow_pos, sub_mul, div_mul_cancel₀ _ hpow_pos.ne']
      linarith
    change |α - (⌊α * (ℓ : ℝ) ^ k⌋ : ℝ) / (ℓ : ℝ) ^ k| ≤ ((ℓ : ℝ) ^ k) ^ (-(1 : ℝ))
    rw [abs_of_nonneg hnonneg, Real.rpow_neg_one, inv_eq_one_div]
    exact hle_inv
  exact (Set.infinite_range_of_injective hf_inj) (hfin.subset hsub)

end

end PiTower.Staging.W19B2RidoutPrimePower
