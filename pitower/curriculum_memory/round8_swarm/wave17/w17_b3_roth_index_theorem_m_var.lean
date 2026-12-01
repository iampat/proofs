import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import PiTower.Verified.Round8RothLemmaBivariate
import PiTower.Verified.Round8ThueApproximation
import PiTower.Verified.SiegelAndSubharmonicBounds

/-
# Multivariate Roth Index Theorem

This module proves the `m`-variable Roth index theorem `roth_index_theorem_m_var`
via a Chernoff subsimplex counting bound `roth_subsimplex_card_le`, multivariate
binomial expansion of `rothShift`, power-reduction via `powCoeff`, and Siegel's
sharp integer pigeonhole lemma, together with `m = 1` and zero-polynomial controls.
-/

namespace PiTower.Staging.W17B3RothIndexTheoremMVar

noncomputable section

open scoped Polynomial
open PiTower.Round8RothLemmaBivariate
open PiTower.Round8ThueApproximation
open PiTower.SiegelAndSubharmonicBounds

/- Section 1: Chernoff Subsimplex Counting Bound -/

private lemma cosh_subsimplex_factor_le (t : ℝ) (r₀ : ℕ) (hr₀ : 1 ≤ r₀) :
    ∑ k ∈ Finset.range (r₀ + 1), Real.exp (t * (1 / 2 - (k : ℝ) / (r₀ : ℝ))) ≤
      ((r₀ : ℝ) + 1) * Real.exp (t ^ 2 / 8) := by
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := Nat.cast_pos.mpr hr₀
  let f : ℕ → ℝ := fun k => Real.exp (t * (1 / 2 - (k : ℝ) / (r₀ : ℝ)))
  have hrefl : ∑ k ∈ Finset.range (r₀ + 1), f (r₀ - k) = ∑ k ∈ Finset.range (r₀ + 1), f k := by
    simpa [Nat.add_sub_cancel] using Finset.sum_range_reflect f (r₀ + 1)
  have hpair : ∀ k ∈ Finset.range (r₀ + 1),
      f k + f (r₀ - k) ≤ 2 * Real.exp (t ^ 2 / 8) := by
    intro k hk
    have hk_le : k ≤ r₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hk_cast : ((r₀ - k : ℕ) : ℝ) = (r₀ : ℝ) - (k : ℝ) := Nat.cast_sub hk_le
    have hneg : t * (1 / 2 - ((r₀ - k : ℕ) : ℝ) / (r₀ : ℝ)) =
        -(t * (1 / 2 - (k : ℝ) / (r₀ : ℝ))) := by
      rw [hk_cast]
      field_simp [hr₀_pos.ne']
      ring
    let y : ℝ := t * (1 / 2 - (k : ℝ) / (r₀ : ℝ))
    have hcosh : f k + f (r₀ - k) = 2 * Real.cosh y := by
      dsimp [f]
      rw [hneg, Real.cosh_eq]
      ring
    have hk_real : (k : ℝ) ≤ (r₀ : ℝ) := Nat.cast_le.mpr hk_le
    have hfrac0 : 0 ≤ (k : ℝ) / (r₀ : ℝ) := div_nonneg (Nat.cast_nonneg k) hr₀_pos.le
    have hfrac1 : (k : ℝ) / (r₀ : ℝ) ≤ 1 := (div_le_one hr₀_pos).mpr hk_real
    have hmid_sq : (1 / 2 - (k : ℝ) / (r₀ : ℝ)) ^ 2 ≤ 1 / 4 := by nlinarith
    have hy_sq : y ^ 2 / 2 ≤ t ^ 2 / 8 := by
      dsimp [y]
      nlinarith [sq_nonneg t]
    calc f k + f (r₀ - k) = 2 * Real.cosh y := hcosh
      _ ≤ 2 * Real.exp (y ^ 2 / 2) := mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq y) (by norm_num)
      _ ≤ 2 * Real.exp (t ^ 2 / 8) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy_sq) (by norm_num)
  have hsum2 : 2 * ∑ k ∈ Finset.range (r₀ + 1), f k ≤
      2 * (((r₀ : ℝ) + 1) * Real.exp (t ^ 2 / 8)) := by
    calc 2 * ∑ k ∈ Finset.range (r₀ + 1), f k
        = (∑ k ∈ Finset.range (r₀ + 1), f k) + ∑ k ∈ Finset.range (r₀ + 1), f (r₀ - k) := by
            rw [hrefl]; ring
      _ = ∑ k ∈ Finset.range (r₀ + 1), (f k + f (r₀ - k)) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ _k ∈ Finset.range (r₀ + 1), 2 * Real.exp (t ^ 2 / 8) := Finset.sum_le_sum hpair
      _ = ((r₀ + 1 : ℕ) : ℝ) * (2 * Real.exp (t ^ 2 / 8)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = 2 * (((r₀ : ℝ) + 1) * Real.exp (t ^ 2 / 8)) := by push_cast; ring
  linarith

/-- Chernoff upper bound on the subsimplex of lattice points below `(m / 2) * (1 - ε)`. -/
theorem roth_subsimplex_card_le :
    ∀ (m : ℕ) (r : Fin m → ℕ), (∀ h, 1 ≤ r h) →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        (((Fintype.piFinset fun h => Finset.range (r h + 1)).filter fun i =>
            (∑ h, (i h : ℝ) / (r h : ℝ)) < (m : ℝ) / 2 * (1 - ε)).card : ℝ) ≤
          (∏ h, ((r h : ℝ) + 1)) * Real.exp (-(ε ^ 2 * (m : ℝ) / 16)) := by
  intro m r hr ε hε0 hε1
  let Bbox := Fintype.piFinset fun h => Finset.range (r h + 1)
  let S := Bbox.filter fun i => (∑ h, (i h : ℝ) / (r h : ℝ)) < (m : ℝ) / 2 * (1 - ε)
  let t : ℝ := 2 * ε
  have ht0 : 0 < t := by dsimp [t]; linarith
  have hpoint : ∀ i ∈ S, Real.exp (t * (ε * (m : ℝ) / 2)) ≤
      ∏ h : Fin m, Real.exp (t * (1 / 2 - (i h : ℝ) / (r h : ℝ))) := by
    intro i hi
    have hi_lt : (∑ h : Fin m, (i h : ℝ) / (r h : ℝ)) < (m : ℝ) / 2 * (1 - ε) :=
      (Finset.mem_filter.mp hi).2
    have hsum_diff : ε * (m : ℝ) / 2 < ∑ h : Fin m, (1 / 2 - (i h : ℝ) / (r h : ℝ)) := by
      have hconst : ∑ _h : Fin m, (1 / 2 : ℝ) = (m : ℝ) / 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [Finset.sum_sub_distrib, hconst]
      linarith
    rw [← Real.exp_sum, ← Finset.mul_sum]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_diff.le ht0.le)
  have hS_mul : (S.card : ℝ) * Real.exp (t * (ε * (m : ℝ) / 2)) ≤
      ∏ h : Fin m, ((r h : ℝ) + 1) * Real.exp (t ^ 2 / 8) := by
    calc (S.card : ℝ) * Real.exp (t * (ε * (m : ℝ) / 2))
        = ∑ _i ∈ S, Real.exp (t * (ε * (m : ℝ) / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, ∏ h : Fin m, Real.exp (t * (1 / 2 - (i h : ℝ) / (r h : ℝ))) :=
            Finset.sum_le_sum hpoint
      _ ≤ ∑ i ∈ Bbox, ∏ h : Fin m, Real.exp (t * (1 / 2 - (i h : ℝ) / (r h : ℝ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun i _ _ => Finset.prod_nonneg fun h _ => (Real.exp_pos _).le
      _ = ∏ h : Fin m, ∑ k ∈ Finset.range (r h + 1), Real.exp (t * (1 / 2 - (k : ℝ) / (r h : ℝ))) :=
            (Finset.prod_univ_sum (fun h => Finset.range (r h + 1))
              (fun h k => Real.exp (t * (1 / 2 - (k : ℝ) / (r h : ℝ))))).symm
      _ ≤ ∏ h : Fin m, ((r h : ℝ) + 1) * Real.exp (t ^ 2 / 8) :=
            Finset.prod_le_prod₀
              (fun h _ => Finset.sum_nonneg fun k _ => (Real.exp_pos _).le)
              (fun h _ => cosh_subsimplex_factor_le t (r h) (hr h))
  have hprod_split : (∏ h : Fin m, ((r h : ℝ) + 1) * Real.exp (t ^ 2 / 8)) =
      (∏ h : Fin m, ((r h : ℝ) + 1)) * Real.exp ((m : ℝ) * (t ^ 2 / 8)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_nat_mul]
  rw [hprod_split] at hS_mul
  have hexp_pos : 0 < Real.exp (t * (ε * (m : ℝ) / 2)) := Real.exp_pos _
  have hdiv : (S.card : ℝ) ≤ (∏ h : Fin m, ((r h : ℝ) + 1)) *
      (Real.exp ((m : ℝ) * (t ^ 2 / 8)) / Real.exp (t * (ε * (m : ℝ) / 2))) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hexp_pos).mpr hS_mul
  have hexp_sub : Real.exp ((m : ℝ) * (t ^ 2 / 8)) / Real.exp (t * (ε * (m : ℝ) / 2)) ≤
      Real.exp (-(ε ^ 2 * (m : ℝ) / 16)) := by
    rw [← Real.exp_sub]
    refine Real.exp_le_exp.mpr ?_
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hε2m : 0 ≤ ε ^ 2 * (m : ℝ) := mul_nonneg (sq_nonneg ε) hm0
    have hid : (m : ℝ) * (t ^ 2 / 8) - t * (ε * (m : ℝ) / 2) = -(ε ^ 2 * (m : ℝ) / 2) := by
      dsimp [t]; ring
    rw [hid]
    linarith
  exact le_trans hdiv (mul_le_mul_of_nonneg_left hexp_sub
    (Finset.prod_nonneg fun h _ => by positivity))

/- Section 2: Multivariate Binomial Expansion for `rothShift` -/

private def boxToFinsupp {m : ℕ} (r : Fin m → ℕ) (j : (h : Fin m) → Fin (r h + 1)) :
    Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun h => (j h : ℕ))

private lemma boxToFinsupp_apply {m : ℕ} (r : Fin m → ℕ)
    (j : (h : Fin m) → Fin (r h + 1)) (h : Fin m) :
    boxToFinsupp r j h = (j h : ℕ) := rfl

private lemma boxToFinsupp_injective {m : ℕ} (r : Fin m → ℕ) :
    Function.Injective (boxToFinsupp r) := by
  intro j₁ j₂ h
  ext k
  have hk := congr_arg (fun f : Fin m →₀ ℕ => f k) h
  simpa [boxToFinsupp_apply] using hk

private def polyOfBox {m : ℕ} (r : Fin m → ℕ)
    (v : ((h : Fin m) → Fin (r h + 1)) → ℤ) : MvPolynomial (Fin m) ℤ :=
  ∑ j : (h : Fin m) → Fin (r h + 1), MvPolynomial.monomial (boxToFinsupp r j) (v j)

private lemma coeff_polyOfBox {m : ℕ} (r : Fin m → ℕ)
    (v : ((h : Fin m) → Fin (r h + 1)) → ℤ) (a : Fin m →₀ ℕ) :
    (polyOfBox r v).coeff a =
      if h : ∀ k : Fin m, a k < r k + 1 then v (fun k => ⟨a k, h k⟩) else 0 := by
  classical
  unfold polyOfBox
  rw [MvPolynomial.coeff_sum]
  split_ifs with ha
  · let j₀ : (k : Fin m) → Fin (r k + 1) := fun k => ⟨a k, ha k⟩
    rw [Finset.sum_eq_single j₀]
    · have hj₀ : boxToFinsupp r j₀ = a := by
        ext k; simp [boxToFinsupp_apply, j₀]
      rw [hj₀, MvPolynomial.coeff_monomial, ite_eq_left_iff]
      intro hne; exact absurd rfl hne
    · intro j _ hj
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      intro heq
      exfalso
      apply hj
      apply boxToFinsupp_injective r
      rw [heq]
      ext k; simp [boxToFinsupp_apply, j₀]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro heq
    exfalso
    apply ha
    intro k
    have hk : (j k : ℕ) = a k := by
      have := congr_arg (fun f : Fin m →₀ ℕ => f k) heq
      simpa [boxToFinsupp_apply] using this
    rw [← hk]
    exact (j k).isLt

private lemma coeff_rothShift_monomial {m : ℕ} (a : Fin m →₀ ℕ) (c : ℤ) (α : ℝ)
    (i : Fin m →₀ ℕ) :
    (rothShift (MvPolynomial.monomial a c) (fun _ => α)).coeff i =
      (c : ℝ) * (∏ h : Fin m, ((a h).choose (i h) : ℝ)) * α ^ (∑ h : Fin m, (a h - i h)) := by
  classical
  have hmon : MvPolynomial.monomial a c =
      MvPolynomial.C c * ∏ h : Fin m, (MvPolynomial.X h : MvPolynomial (Fin m) ℤ) ^ (a h) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
    intro _; simp
  have hshift : rothShift (MvPolynomial.monomial a c) (fun _ => α) =
      MvPolynomial.C (c : ℝ) * ∏ h : Fin m,
        ∑ k ∈ Finset.range (a h + 1),
          MvPolynomial.C (((a h).choose k : ℝ) * α ^ (a h - k)) * (MvPolynomial.X h) ^ k := by
    rw [hmon, rothShift, map_mul, MvPolynomial.aeval_C, eq_intCast, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun h _ => ?_
    rw [map_pow, MvPolynomial.aeval_X, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_natCast (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ),
      ← MvPolynomial.C_pow, mul_assoc, ← MvPolynomial.C_mul, mul_comm (MvPolynomial.X h ^ k)]
    ring_nf
  have hexpand : (∏ h : Fin m, ∑ k ∈ Finset.range (a h + 1),
        MvPolynomial.C (((a h).choose k : ℝ) * α ^ (a h - k)) * (MvPolynomial.X h) ^ k) =
      ∑ f ∈ Fintype.piFinset (fun h => Finset.range (a h + 1)),
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f)
          (∏ h : Fin m, ((a h).choose (f h) : ℝ) * α ^ (a h - f h)) := by
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hprod_C : (∏ h : Fin m, MvPolynomial.C (((a h).choose (f h) : ℝ) * α ^ (a h - f h)) *
          (MvPolynomial.X h : MvPolynomial (Fin m) ℝ) ^ (f h)) =
        MvPolynomial.C (∏ h : Fin m, ((a h).choose (f h) : ℝ) * α ^ (a h - f h)) *
          ∏ h : Fin m, (MvPolynomial.X h : MvPolynomial (Fin m) ℝ) ^ (f h) := by
      rw [Finset.prod_mul_distrib, map_prod]
    have hmon_f : MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f)
          (∏ h : Fin m, ((a h).choose (f h) : ℝ) * α ^ (a h - f h)) =
        MvPolynomial.C (∏ h : Fin m, ((a h).choose (f h) : ℝ) * α ^ (a h - f h)) *
          ∏ h : Fin m, (MvPolynomial.X h : MvPolynomial (Fin m) ℝ) ^ (f h) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
      · simp
      · intro _; simp
    rw [hprod_C, hmon_f]
  rw [hshift, hexpand, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
  by_cases hi : ∀ h : Fin m, i h < a h + 1
  · have hi_mem : (fun h => i h) ∈ Fintype.piFinset (fun h => Finset.range (a h + 1)) :=
      Fintype.mem_piFinset.mpr fun h => Finset.mem_range.mpr (hi h)
    rw [Finset.sum_eq_single (fun h => i h)]
    · have hsymm : Finsupp.equivFunOnFinite.symm (fun h => i h) = i :=
        Finsupp.equivFunOnFinite_symm_coe i
      rw [hsymm, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h),
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]
    · intro f _ hf
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      intro heq
      exfalso
      apply hf
      ext h
      have := congr_arg (fun g : Fin m →₀ ℕ => g h) heq
      simpa using this
    · intro hmem; exact (hmem hi_mem).elim
  · push Not at hi
    obtain ⟨h₀, hh₀⟩ := hi
    have hsum0 : (∑ f ∈ Fintype.piFinset (fun h => Finset.range (a h + 1)),
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f)
          (∏ h : Fin m, ((a h).choose (f h) : ℝ) * α ^ (a h - f h))).coeff i) = 0 := by
      refine Finset.sum_eq_zero fun f hf => ?_
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      intro heq
      have hf_lt : f h₀ < a h₀ + 1 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hf h₀)
      have heq_h₀ : f h₀ = i h₀ := by
        have := congr_arg (fun g : Fin m →₀ ℕ => g h₀) heq
        simpa using this
      omega
    have hch0 : ((a h₀).choose (i h₀) : ℝ) = 0 := by
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    have hprod0 : (∏ h : Fin m, ((a h).choose (i h) : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ h₀) hch0
    rw [hsum0, mul_zero, hprod0, mul_zero, zero_mul]

private lemma coeff_rothShift_polyOfBox {m : ℕ} (r : Fin m → ℕ)
    (v : ((h : Fin m) → Fin (r h + 1)) → ℤ) (α : ℝ) (i : Fin m →₀ ℕ) :
    (rothShift (polyOfBox r v) (fun _ => α)).coeff i =
      ∑ j : (h : Fin m) → Fin (r h + 1),
        (v j : ℝ) * (∏ h : Fin m, ((j h : ℕ).choose (i h) : ℝ)) *
          α ^ (∑ h : Fin m, ((j h : ℕ) - i h)) := by
  unfold polyOfBox rothShift
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa [rothShift, boxToFinsupp_apply] using coeff_rothShift_monomial (boxToFinsupp r j) (v j) α i

/- Section 3: Multivariate Roth Index Theorem -/

private lemma succ_le_two_pow_of_pos (r : ℕ) (hr : 1 ≤ r) : r + 1 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ']
    omega

/-- Existence of a nonzero bounded-height multivariate polynomial with large Roth index at an algebraic point. -/
theorem roth_index_theorem_m_var :
    ∀ α : ℝ, IsAlgebraic ℚ α →
      ∃ B : ℕ, 1 ≤ B ∧
        ∀ ε : ℝ, 0 < ε → ε < 1 →
          ∀ m : ℕ, 16 * Real.log (4 * ((minpoly ℚ α).natDegree : ℝ)) ≤ ε ^ 2 * (m : ℝ) →
            ∀ r : Fin m → ℕ, (∀ h, 1 ≤ r h) →
              ∃ P : MvPolynomial (Fin m) ℤ,
                P ≠ 0 ∧
                (∀ h, P.degreeOf h ≤ r h) ∧
                (∀ j, |P.coeff j| ≤ (B : ℤ) ^ (∑ h, r h)) ∧
                RothIndexGE P (fun _ => α) r ((m : ℝ) / 2 * (1 - ε)) := by
  intro α hα
  let f := minpoly ℚ α
  let d := f.natDegree
  have hd0 : 0 < d := minpoly.natDegree_pos hα.isIntegral
  obtain ⟨c₀, fZ, hc₀, hfZ⟩ := clear_rat_poly_denoms f
  have hc₀_pos : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hfZ_coeff : ∀ i, (fZ.coeff i : ℚ) = (c₀ : ℚ) * f.coeff i := fun i => by
    simpa [Polynomial.coeff_map, Polynomial.coeff_C_mul] using
      congrArg (fun p : ℚ[X] => p.coeff i) hfZ
  have hfZ_d : fZ.coeff d = (c₀ : ℤ) := by
    have hmon : f.coeff d = 1 := (minpoly.monic hα.isIntegral).leadingCoeff
    have h := hfZ_coeff d
    rw [hmon, mul_one] at h
    exact_mod_cast h
  have hfZ_gt : ∀ i, d < i → fZ.coeff i = 0 := fun i hi => by
    have h := hfZ_coeff i
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, mul_zero] at h
    exact_mod_cast h
  have hfZ_deg : fZ.natDegree < d + 1 :=
    lt_of_le_of_lt (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hfZ_gt) (Nat.lt_succ_self d)
  have hfZ_aeval : fZ.aeval α = 0 := by
    have hmap : (fZ.map (algebraMap ℤ ℚ)).aeval α = fZ.aeval α := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℝ,
        ← Polynomial.aeval_def]
    rw [← hmap, hfZ, map_mul, minpoly.aeval, mul_zero]
  let a : ℕ → ℤ := fun i => fZ.coeff i
  have hrel : (c₀ : ℝ) * α ^ d = - ∑ i ∈ Finset.range d, (a i : ℝ) * α ^ i := by
    have hsum : fZ.aeval α = ∑ i ∈ Finset.range (d + 1), (fZ.coeff i : ℝ) * α ^ i := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ hfZ_deg]; rfl
    rw [hfZ_aeval, Finset.sum_range_succ, hfZ_d, Int.cast_natCast] at hsum
    linarith
  let Mf : ℕ := c₀ + ∑ i ∈ Finset.range d, (a i).natAbs
  have hMf_pos : 1 ≤ Mf := by omega
  have hc₀_le_Mf : c₀ ≤ Mf := Nat.le_add_right _ _
  have hMf_bound : ∀ l : Fin d, (c₀ : ℤ) + |a l.val| ≤ (Mf : ℤ) := fun l => by
    have h1 : |a l.val| ≤ ((∑ i ∈ Finset.range d, (a i).natAbs : ℕ) : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast Finset.single_le_sum (f := fun i => (a i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr l.isLt)
    have h2 : (Mf : ℤ) = (c₀ : ℤ) + ((∑ i ∈ Finset.range d, (a i).natAbs : ℕ) : ℤ) :=
      Nat.cast_add c₀ _
    omega
  refine ⟨4 * Mf, by omega, fun ε hε0 hε1 m hm r hr => ?_⟩
  let κ := (h : Fin m) → Fin (r h + 1)
  let Bbox := Fintype.piFinset fun h => Finset.range (r h + 1)
  let S := Bbox.filter fun i => (∑ h, (i h : ℝ) / (r h : ℝ)) < (m : ℝ) / 2 * (1 - ε)
  let S_idx := { i : κ // (∑ h : Fin m, ((i h : ℕ) : ℝ) / (r h : ℝ)) < (m : ℝ) / 2 * (1 - ε) }
  have hS_idx_le : (Fintype.card S_idx : ℝ) ≤ (S.card : ℝ) := by
    let toS : S_idx → S := fun i => ⟨fun h => (i.1 h : ℕ), Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun h => Finset.mem_range.mpr (i.1 h).isLt, i.2⟩⟩
    have htoS_inj : Function.Injective toS := by
      intro i₁ i₂ h
      refine Subtype.ext (funext fun k => Fin.ext ?_)
      exact congr_fun (congr_arg Subtype.val h) k
    have hcard_le : Fintype.card S_idx ≤ S.card := by
      simpa [Fintype.card_coe] using Fintype.card_le_of_injective toS htoS_inj
    exact_mod_cast hcard_le
  have hS_bound : (S.card : ℝ) ≤ (∏ h, ((r h : ℝ) + 1)) * Real.exp (-(ε ^ 2 * (m : ℝ) / 16)) :=
    roth_subsimplex_card_le m r hr ε hε0 hε1
  have h4d_exp : 4 * (d : ℝ) ≤ Real.exp (ε ^ 2 * (m : ℝ) / 16) := by
    have hlog_le : Real.log (4 * (d : ℝ)) ≤ ε ^ 2 * (m : ℝ) / 16 := by linarith
    have h4d_pos : (0 : ℝ) < 4 * (d : ℝ) := by positivity
    calc 4 * (d : ℝ) = Real.exp (Real.log (4 * (d : ℝ))) := (Real.exp_log h4d_pos).symm
      _ ≤ Real.exp (ε ^ 2 * (m : ℝ) / 16) := Real.exp_le_exp.mpr hlog_le
  have hd_exp : (d : ℝ) * Real.exp (-(ε ^ 2 * (m : ℝ) / 16)) ≤ 1 / 4 := by
    rw [Real.exp_neg]
    have hexp_pos : 0 < Real.exp (ε ^ 2 * (m : ℝ) / 16) := Real.exp_pos _
    rw [mul_inv_le_iff₀ hexp_pos]
    linarith
  let M : ℕ := Fintype.card (S_idx × Fin d)
  let N : ℕ := Fintype.card κ
  have hN_eq : N = ∏ h : Fin m, (r h + 1) := by simp [N, κ, Fintype.card_pi]
  have hN_pos : 1 ≤ N := by
    rw [hN_eq]
    exact Finset.prod_pos fun h _ => Nat.succ_pos _
  have hN_cast : (N : ℝ) = ∏ h : Fin m, ((r h : ℝ) + 1) := by
    rw [hN_eq]; push_cast; rfl
  have h4M_le_N : 4 * M ≤ N := by
    have hM_real : (M : ℝ) = (d : ℝ) * (Fintype.card S_idx : ℝ) := by
      dsimp [M]; rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]; push_cast; rfl
    have hM_le : (M : ℝ) ≤ (N : ℝ) / 4 := by
      calc (M : ℝ) = (d : ℝ) * (Fintype.card S_idx : ℝ) := hM_real
        _ ≤ (d : ℝ) * (S.card : ℝ) := mul_le_mul_of_nonneg_left hS_idx_le (Nat.cast_nonneg d)
        _ ≤ (d : ℝ) * ((∏ h, ((r h : ℝ) + 1)) * Real.exp (-(ε ^ 2 * (m : ℝ) / 16))) :=
              mul_le_mul_of_nonneg_left hS_bound (Nat.cast_nonneg d)
        _ = (N : ℝ) * ((d : ℝ) * Real.exp (-(ε ^ 2 * (m : ℝ) / 16))) := by
              rw [← hN_cast]; ring
        _ ≤ (N : ℝ) * (1 / 4) := mul_le_mul_of_nonneg_left hd_exp (Nat.cast_nonneg N)
        _ = (N : ℝ) / 4 := by ring
    exact_mod_cast (by linarith : (4 * (M : ℝ) ≤ (N : ℝ)))
  have hMN : M < N := by omega
  have hexp_le_one : (M + (N - M) - 1) / (N - M) ≤ 1 := by
    have hlt : M + (N - M) - 1 < 2 * (N - M) := by omega
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt))
  let R : ℕ := ∑ h : Fin m, r h
  let mat : (S_idx × Fin d) → κ → ℤ := fun il j =>
    let s := ∑ h : Fin m, ((j h : ℕ) - (il.1.1 h : ℕ))
    (∏ h : Fin m, ((j h : ℕ).choose (il.1.1 h : ℕ) : ℤ)) *
      (c₀ : ℤ) ^ (R - s) * powCoeff d c₀ hd0 a s il.2
  let Bnd : ℕ := (2 * Mf) ^ R
  have hBnd_pos : 1 ≤ Bnd := Nat.one_le_pow _ _ (by omega)
  have hmat_bound : ∀ il j, |mat il j| ≤ (Bnd : ℤ) := by
    rintro ⟨⟨i, hi⟩, l⟩ j
    let s : ℕ := ∑ h : Fin m, ((j h : ℕ) - (i h : ℕ))
    have hs_le_R : s ≤ R := Finset.sum_le_sum fun h _ =>
      le_trans (Nat.sub_le _ _) (Nat.lt_succ_iff.mp (j h).isLt)
    have hc₀_le_Z : (c₀ : ℤ) ≤ (Mf : ℤ) := by exact_mod_cast hc₀_le_Mf
    have hch_le : |∏ h : Fin m, ((j h : ℕ).choose (i h : ℕ) : ℤ)| ≤ (2 : ℤ) ^ R := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun h _ => Int.natCast_nonneg _)]
      have hprod : (∏ h : Fin m, ((j h : ℕ).choose (i h : ℕ) : ℤ)) ≤ ∏ h : Fin m, (2 : ℤ) ^ (r h) := by
        refine Finset.prod_le_prod₀ (fun h _ => Int.natCast_nonneg _) fun h _ => ?_
        have hch : (j h : ℕ).choose (i h : ℕ) ≤ 2 ^ (r h) :=
          le_trans (Nat.choose_le_two_pow _ _)
            (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (j h).isLt))
        exact_mod_cast hch
      rwa [Finset.prod_pow_eq_pow_sum] at hprod
    have hpow_le : (c₀ : ℤ) ^ (R - s) * |powCoeff d c₀ hd0 a s l| ≤ (Mf : ℤ) ^ R := by
      have h1 := pow_le_pow_left₀ (Int.natCast_nonneg c₀) hc₀_le_Z (R - s)
      have h2 := powCoeff_abs_le d c₀ Mf hd0 a hMf_bound s l
      have hmul := mul_le_mul h1 h2 (abs_nonneg _) (pow_nonneg (Int.natCast_nonneg Mf) _)
      rwa [← pow_add, Nat.sub_add_cancel hs_le_R] at hmul
    have hBnd_eq : (Bnd : ℤ) = (2 : ℤ) ^ R * (Mf : ℤ) ^ R := by
      dsimp [Bnd]; exact_mod_cast mul_pow 2 Mf R
    dsimp [mat]
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (Int.natCast_nonneg c₀) _), mul_assoc, hBnd_eq]
    exact mul_le_mul hch_le hpow_le (by positivity) (by positivity)
  let H : ℕ := (N * Bnd) ^ ((M + (N - M) - 1) / (N - M))
  have hcard : (Fintype.card κ * Bnd * H + 1) ^ Fintype.card (S_idx × Fin d) <
      (H + 1) ^ Fintype.card κ := by
    have hcard0 := siegel_sharp_height_ok hMN hBnd_pos
    change (N * Bnd * H + 1) ^ M < (H + 1) ^ N at hcard0
    exact hcard0
  obtain ⟨v, hv_nz, hv_H, hv_eq⟩ := siegel_pigeonhole_int mat Bnd H hmat_bound hcard
  have hN_le_twoR : N ≤ 2 ^ R := by
    rw [hN_eq]
    calc ∏ h : Fin m, (r h + 1) ≤ ∏ h : Fin m, 2 ^ (r h) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            fun h _ => succ_le_two_pow_of_pos (r h) (hr h)
      _ = 2 ^ R := Finset.prod_pow_eq_pow_sum Finset.univ r 2
  have hH_le : H ≤ (4 * Mf) ^ R := by
    have hNB_pos : 1 ≤ N * Bnd := Nat.mul_pos hN_pos hBnd_pos
    calc H ≤ (N * Bnd) ^ 1 := Nat.pow_le_pow_right hNB_pos hexp_le_one
      _ = N * Bnd := pow_one _
      _ ≤ 2 ^ R * (2 * Mf) ^ R := Nat.mul_le_mul_right Bnd hN_le_twoR
      _ = (4 * Mf) ^ R := by rw [← mul_pow]; ring_nf
  let P : MvPolynomial (Fin m) ℤ := polyOfBox r v
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · obtain ⟨j₀, hj₀⟩ := hv_nz
    intro hP0
    have hc := congr_arg (fun q : MvPolynomial (Fin m) ℤ => q.coeff (boxToFinsupp r j₀)) hP0
    rw [coeff_polyOfBox] at hc
    split_ifs at hc with h_in
    · have hj_eq : (fun k => (⟨boxToFinsupp r j₀ k, h_in k⟩ : Fin (r k + 1))) = j₀ := by
        ext k; rfl
      rw [hj_eq, AddMonoidAlgebra.coeff_zero] at hc
      exact hj₀ hc
    · exact absurd (fun k => (j₀ k).isLt) h_in
  · intro h
    rw [MvPolynomial.degreeOf_le_iff]
    intro a ha
    have ha_ne : P.coeff a ≠ 0 := MvPolynomial.mem_support_iff.mp ha
    by_contra hnot
    have hlt : ¬ ∀ k : Fin m, a k < r k + 1 := fun hall => hnot (Nat.lt_succ_iff.mp (hall h))
    have hc0 : P.coeff a = 0 := by
      dsimp [P]
      rw [coeff_polyOfBox]
      exact dite_eq_right_iff.mpr (fun hall => absurd hall hlt)
    exact ha_ne hc0
  · intro a
    dsimp [P]
    rw [coeff_polyOfBox]
    split_ifs with ha
    · exact le_trans (hv_H _) (by exact_mod_cast hH_le)
    · rw [abs_zero]; positivity
  · intro i hi
    by_cases hi_box : ∀ h : Fin m, i h < r h + 1
    · let i' : S_idx := ⟨fun h => ⟨i h, hi_box h⟩, by simpa using hi⟩
      have hc₀R_ne : (c₀ : ℝ) ^ R ≠ 0 := pow_ne_zero R hc₀_pos.ne'
      have hmul_eq : (c₀ : ℝ) ^ R * (rothShift P (fun _ => α)).coeff i =
          ∑ l : Fin d, (∑ j : κ, (mat (i', l) j : ℝ) * (v j : ℝ)) * α ^ (l : ℕ) := by
        dsimp [P]
        rw [coeff_rothShift_polyOfBox, Finset.mul_sum]
        have hterm : ∀ j : κ,
            (c₀ : ℝ) ^ R * ((v j : ℝ) * (∏ h : Fin m, ((j h : ℕ).choose (i h) : ℝ)) *
              α ^ (∑ h : Fin m, ((j h : ℕ) - i h))) =
            ∑ l : Fin d, ((mat (i', l) j : ℝ) * (v j : ℝ)) * α ^ (l : ℕ) := by
          intro j
          let s : ℕ := ∑ h : Fin m, ((j h : ℕ) - i h)
          have hs_le : s ≤ R := Finset.sum_le_sum fun h _ =>
            le_trans (Nat.sub_le _ _) (Nat.lt_succ_iff.mp (j h).isLt)
          have hc₀_split : (c₀ : ℝ) ^ R * α ^ s =
              (c₀ : ℝ) ^ (R - s) * ∑ l : Fin d, (powCoeff d c₀ hd0 a s l : ℝ) * α ^ (l : ℕ) := by
            rw [← powCoeff_eval d c₀ hd0 a α hrel s, ← mul_assoc, ← pow_add,
              Nat.sub_add_cancel hs_le]
          have hdist : (v j : ℝ) * (∏ h : Fin m, ((j h : ℕ).choose (i h) : ℝ)) *
                ((c₀ : ℝ) ^ (R - s) * ∑ l : Fin d, (powCoeff d c₀ hd0 a s l : ℝ) * α ^ (l : ℕ)) =
              ∑ l : Fin d, (v j : ℝ) * (∏ h : Fin m, ((j h : ℕ).choose (i h) : ℝ)) *
                ((c₀ : ℝ) ^ (R - s) * ((powCoeff d c₀ hd0 a s l : ℝ) * α ^ (l : ℕ))) := by
            rw [Finset.mul_sum, Finset.mul_sum]
          calc (c₀ : ℝ) ^ R * ((v j : ℝ) * (∏ h : Fin m, ((j h : ℕ).choose (i h) : ℝ)) *
                  α ^ s)
              = (v j : ℝ) * (∏ h : Fin m, ((j h : ℕ).choose (i h) : ℝ)) *
                  ((c₀ : ℝ) ^ R * α ^ s) := by ring
            _ = (v j : ℝ) * (∏ h : Fin m, ((j h : ℕ).choose (i h) : ℝ)) *
                  ((c₀ : ℝ) ^ (R - s) * ∑ l : Fin d, (powCoeff d c₀ hd0 a s l : ℝ) * α ^ (l : ℕ)) := by
                    rw [hc₀_split]
            _ = ∑ l : Fin d, (v j : ℝ) * (∏ h : Fin m, ((j h : ℕ).choose (i h) : ℝ)) *
                  ((c₀ : ℝ) ^ (R - s) * ((powCoeff d c₀ hd0 a s l : ℝ) * α ^ (l : ℕ))) := hdist
            _ = ∑ l : Fin d, ((mat (i', l) j : ℝ) * (v j : ℝ)) * α ^ (l : ℕ) := by
                  refine Finset.sum_congr rfl fun l _ => ?_
                  have hi'_apply : ∀ h, (i'.1 h : ℕ) = i h := fun _ => rfl
                  simp only [mat, hi'_apply, Int.cast_mul, Int.cast_prod, Int.cast_natCast,
                    Int.cast_pow]
                  ring
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
      have hzero_rhs : (∑ l : Fin d, (∑ j : κ, (mat (i', l) j : ℝ) * (v j : ℝ)) * α ^ (l : ℕ)) = 0 := by
        refine Finset.sum_eq_zero fun l _ => ?_
        have hZ : (∑ j : κ, mat (i', l) j * v j) = 0 := hv_eq (i', l)
        have hR : (∑ j : κ, (mat (i', l) j : ℝ) * (v j : ℝ)) = 0 := by
          exact_mod_cast hZ
        rw [hR, zero_mul]
      rw [hzero_rhs] at hmul_eq
      exact (mul_eq_zero.mp hmul_eq).resolve_left hc₀R_ne
    · push Not at hi_box
      obtain ⟨h₀, hh₀⟩ := hi_box
      dsimp [P]
      rw [coeff_rothShift_polyOfBox]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj_lt : (j h₀ : ℕ) < i h₀ := Nat.lt_of_lt_of_le (j h₀).isLt hh₀
      have hch0 : ((j h₀ : ℕ).choose (i h₀) : ℝ) = 0 := by
        rw [Nat.choose_eq_zero_of_lt hj_lt]; simp
      have hprod0 : (∏ h : Fin m, ((j h : ℕ).choose (i h) : ℝ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ h₀) hch0
      rw [hprod0, mul_zero, zero_mul]

/- Section 4: O3 Hypothesis-Necessity Controls -/

/-- Cube root of `2` is algebraic of degree `3` over `ℚ`. -/
theorem cube_root_two_isAlgebraic_and_degree :
    let α : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
    IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree = 3 := by
  intro α
  let fZ : ℤ[X] := Polynomial.X ^ 3 - Polynomial.C 2
  let fQ : ℚ[X] := Polynomial.X ^ 3 - Polynomial.C 2
  have hfZ_map : fZ.map (algebraMap ℤ ℚ) = fQ := by
    dsimp [fZ, fQ]
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    simp
  have hα_pow : α ^ 3 = 2 := by
    dsimp [α]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hα_root : Polynomial.aeval α fQ = 0 := by
    simp [fQ, hα_pow]
  have hprime2 : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
  have hfZ_monic : fZ.Monic := Polynomial.monic_X_pow_sub_C 2 (by norm_num)
  have hfZ_deg : fZ.natDegree = 3 := Polynomial.natDegree_X_pow_sub_C (2 : ℤ)
  have hfZ_irr : Irreducible fZ := by
    refine Polynomial.irreducible_of_eisenstein_criterion hprime2 ?_ ?_ ?_ ?_ hfZ_monic.isPrimitive
    · rw [hfZ_monic.leadingCoeff, Ideal.mem_span_singleton]
      norm_num
    · intro n hn
      have hn3 : n < 3 := by
        rw [Polynomial.degree_eq_natDegree hfZ_monic.ne_zero, hfZ_deg] at hn
        exact_mod_cast hn
      rw [Ideal.mem_span_singleton]
      interval_cases n <;> simp [fZ]
    · rw [Polynomial.degree_eq_natDegree hfZ_monic.ne_zero, hfZ_deg]
      norm_num
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simp [fZ]
  have hfQ_irr : Irreducible fQ := by
    rw [← hfZ_map]
    exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      hfZ_monic.isPrimitive).mp hfZ_irr
  have hfQ_monic : fQ.Monic := Polynomial.monic_X_pow_sub_C 2 (by norm_num)
  have hmin : minpoly ℚ α = fQ :=
    (minpoly.eq_of_irreducible_of_monic hfQ_irr hα_root hfQ_monic).symm
  have halg : IsAlgebraic ℚ α := ⟨fQ, hfQ_monic.ne_zero, hα_root⟩
  refine ⟨halg, ?_⟩
  rw [hmin]
  exact Polynomial.natDegree_X_pow_sub_C (2 : ℚ)

private lemma eval_zero_rothShift {m : ℕ} (P : MvPolynomial (Fin m) ℤ) (x : Fin m → ℝ) :
    MvPolynomial.eval 0 (rothShift P x) = MvPolynomial.aeval x P := by
  rw [rothShift]
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_add,
      MvPolynomial.eval_X, MvPolynomial.eval_C, Pi.zero_apply, zero_add, hp]

/-- O3 `m = 1` lower-bound control: for `m = 1`, `r 0 = 1`, and any algebraic `α` of degree at least `2`, no nonzero univariate integer polynomial of degree at most `1` can achieve Roth index `1 / 2`. -/
theorem o3_m1_impossible_at_half (α : ℝ) (_hα : IsAlgebraic ℚ α)
    (hd : 2 ≤ (minpoly ℚ α).natDegree) :
    ¬ ∃ P : MvPolynomial (Fin 1) ℤ,
        P ≠ 0 ∧
        (∀ h, P.degreeOf h ≤ (![1] : Fin 1 → ℕ) h) ∧
        RothIndexGE P (fun _ => α) ![1] (1 / 2) := by
  rintro ⟨P, hP_nz, hdeg, hidx⟩
  have hcoeff0 : (rothShift P (fun _ => α)).coeff 0 = 0 := by
    refine hidx 0 ?_
    simp
  have heval : MvPolynomial.aeval (fun _ : Fin 1 => α) P = 0 := by
    have h0 : MvPolynomial.eval 0 (rothShift P (fun _ => α)) = (rothShift P (fun _ => α)).coeff 0 := by
      rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
    rw [← eval_zero_rothShift, h0, hcoeff0]
  let c₀ : ℤ := P.coeff 0
  let c₁ : ℤ := P.coeff (Finsupp.single 0 1)
  have hP_eq : P = MvPolynomial.C c₀ + MvPolynomial.C c₁ * MvPolynomial.X 0 := by
    ext a
    by_cases ha_le : a 0 ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha_le with ha0 | ha1
      · have ha_zero : a = 0 := Finsupp.ext fun k => by fin_cases k; exact ha0
        subst ha_zero
        have hne : Finsupp.single (0 : Fin 1) 1 ≠ 0 := by
          intro h
          have := congr_arg (fun f : Fin 1 →₀ ℕ => f 0) h
          simp at this
        dsimp [c₀]
        rw [MvPolynomial.coeff_C, ite_eq_left_iff.mpr (fun h => absurd rfl h),
          MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
          ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero, add_zero]
      · have ha_one : a = Finsupp.single 0 1 := Finsupp.ext fun k => by fin_cases k; simp [ha1]
        subst ha_one
        have hne : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := by
          intro h
          have := congr_arg (fun f : Fin 1 →₀ ℕ => f 0) h
          simp at this
        rw [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, MvPolynomial.coeff_C,
          ite_eq_right_iff.mpr (fun h => absurd h hne), zero_add, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_X, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one]
    · have ha_not_supp : a ∉ P.support := fun hmem =>
        ha_le (le_trans (MvPolynomial.degreeOf_le_iff.mp (hdeg 0) a hmem) (by simp))
      have ha_zero : P.coeff a = 0 := MvPolynomial.notMem_support_iff.mp ha_not_supp
      have hne0 : a ≠ 0 := fun h => by subst h; simp at ha_le
      have hne1 : a ≠ Finsupp.single 0 1 := fun h => by subst h; simp at ha_le
      rw [ha_zero, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, MvPolynomial.coeff_C,
        ite_eq_right_iff.mpr (fun h => absurd h.symm hne0), zero_add,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        ite_eq_right_iff.mpr (fun h => absurd h.symm hne1), mul_zero]
  let p : ℤ[X] := Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X
  have hp_nz : p ≠ 0 := by
    intro hp0
    have hc0 : c₀ = 0 := by
      have := congr_arg (fun q : ℤ[X] => q.coeff 0) hp0
      simpa [p] using this
    have hc1 : c₁ = 0 := by
      have := congr_arg (fun q : ℤ[X] => q.coeff 1) hp0
      simp only [p, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        one_ne_zero, ↓reduceIte, zero_add, Polynomial.coeff_zero] at this
      exact this
    apply hP_nz
    rw [hP_eq, hc0, hc1]
    simp
  have hp_root : Polynomial.aeval α (p.map (algebraMap ℤ ℚ)) = 0 := by
    have hp_eval : Polynomial.aeval α p = MvPolynomial.aeval (fun _ : Fin 1 => α) P := by
      conv_rhs => rw [hP_eq]
      simp [p]
    have hmap : Polynomial.aeval α (p.map (algebraMap ℤ ℚ)) = Polynomial.aeval α p := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℝ,
        ← Polynomial.aeval_def]
    rw [hmap, hp_eval, heval]
  have hpQ_nz : p.map (algebraMap ℤ ℚ) ≠ 0 :=
    (Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective).ne hp_nz
  have hdvd : minpoly ℚ α ∣ p.map (algebraMap ℤ ℚ) := minpoly.dvd ℚ α hp_root
  have hdeg_le : (minpoly ℚ α).natDegree ≤ (p.map (algebraMap ℤ ℚ)).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hpQ_nz
  have hpQ_deg : (p.map (algebraMap ℤ ℚ)).natDegree ≤ 1 := by
    refine Polynomial.natDegree_map_le.trans ?_
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  exact absurd (hdeg_le.trans hpQ_deg) (by omega)

/-- O3 `m = 1` concrete control at `α = 2 ^ (1 / 3)`. -/
theorem o3_m1_cube_root_two_control :
    let α : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
    ∃ r : Fin 1 → ℕ, (∀ h, 1 ≤ r h) ∧
      ¬ ∃ P : MvPolynomial (Fin 1) ℤ,
        P ≠ 0 ∧ (∀ h, P.degreeOf h ≤ r h) ∧ RothIndexGE P (fun _ => α) r (1 / 2) := by
  intro α
  obtain ⟨halg, hdeg⟩ := cube_root_two_isAlgebraic_and_degree
  refine ⟨![1], fun h => by fin_cases h; simp, ?_⟩
  exact o3_m1_impossible_at_half α halg (by rw [hdeg]; decide)

/-- O3 nonzero-hypothesis control: the zero polynomial has arbitrarily large Roth index. -/
theorem o3_zero_poly_arbitrary_roth_index :
    ∀ (m : ℕ) (x : Fin m → ℝ) (r : Fin m → ℕ) (t : ℝ), RothIndexGE 0 x r t :=
  fun _ x r t => rothIndexGE_zero x r t

end

end PiTower.Staging.W17B3RothIndexTheoremMVar
