import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Interval
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import PiTower.Verified.Round8ThueEquationFiniteness
import PiTower.Verified.Round8RothTheorem
import PiTower.Verified.Round8RidoutPrimePower

/-
# Roth-Thue Inequality Finiteness and Prime-Power Norm Form Finiteness

This module proves:
1. `roth_thue_inequality_finite`: for irreducible `F : ℤ[X]` over `ℚ` of degree `d ≥ 3`
   and `κ < d - 2`, the Roth-Thue inequality `|F_hom(x, y)| ≤ c * (max |x| |y|) ^ κ`
   has only finitely many integer solutions `(x, y) : ℤ × ℤ`.
2. `prime_power_norm_form_finite`: for irreducible `F : ℤ[X]` over `ℚ` of degree `d ≥ 2`,
   prime `ℓ`, and `κ < d - 1`, the prime-power norm form inequality
   `|F_hom(x, ℓ ^ k)| ≤ C * (ℓ ^ k) ^ κ` has only finitely many solutions `(x, k) : ℤ × ℕ`.
3. O3 controls `o3_roth_thue_sharp_at_cubic` (infinite solutions for `|x^3 - 2 y^3| ≤ 6 max |x| |y|`)
   and `o3_pell_degree_two_infinite_control` (infinite solutions for `|x^2 - 2 y^2| ≤ 1`).
-/

namespace PiTower.Round8RothThueAndPrimePowerNorm

noncomputable section

open Polynomial
open PiTower.Round8ThueEquationFiniteness
open PiTower.Round8RothTheorem
open PiTower.Round8RidoutPrimePower

/- ## Section 1: Leading-Term Dominance for `thueEval` -/

/-- Threshold ratio ensuring the leading term `F.leadingCoeff * x ^ d` dominates all lower terms. -/
def leadDomConst (F : Polynomial ℤ) : ℝ :=
  2 * (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) + 1

lemma leadDomConst_ge_one (F : Polynomial ℤ) : 1 ≤ leadDomConst F := by
  dsimp [leadDomConst]
  have hsum : 0 ≤ ∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith

/-- When `|x| ≥ leadDomConst F * |y|`, `|thueEval F x y|` is at least `(1 / 2) * |x| ^ d`. -/
lemma thueEval_lead_dominance (F : Polynomial ℤ) (hd : 1 ≤ F.natDegree) (x y : ℤ)
    (hxy : leadDomConst F * |(y : ℝ)| ≤ |(x : ℝ)|) :
    (1 / 2 : ℝ) * |(x : ℝ)| ^ F.natDegree ≤ |((thueEval F x y : ℤ) : ℝ)| := by
  let d : ℕ := F.natDegree
  let S : ℝ := ∑ i ∈ Finset.range d, |(F.coeff i : ℝ)|
  have hM1 : 1 ≤ leadDomConst F := leadDomConst_ge_one F
  have hyx : |(y : ℝ)| ≤ |(x : ℝ)| := by
    calc |(y : ℝ)| = 1 * |(y : ℝ)| := (one_mul _).symm
      _ ≤ leadDomConst F * |(y : ℝ)| := mul_le_mul_of_nonneg_right hM1 (abs_nonneg _)
      _ ≤ |(x : ℝ)| := hxy
  let tail : ℝ := ∑ i ∈ Finset.range d, (F.coeff i : ℝ) * (x : ℝ) ^ i * (y : ℝ) ^ (d - i)
  have hsplit : ((thueEval F x y : ℤ) : ℝ) = tail + (F.leadingCoeff : ℝ) * (x : ℝ) ^ d := by
    dsimp [thueEval, tail, d]
    push_cast
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Polynomial.leadingCoeff]
  have htail_term : ∀ i ∈ Finset.range d,
      |(F.coeff i : ℝ) * (x : ℝ) ^ i * (y : ℝ) ^ (d - i)| ≤
        |(F.coeff i : ℝ)| * (|(x : ℝ)| ^ (d - 1) * |(y : ℝ)|) := by
    intro i hi
    have hi_lt : i < d := Finset.mem_range.mp hi
    have hpow_y : |(y : ℝ)| ^ (d - i) ≤ |(x : ℝ)| ^ (d - 1 - i) * |(y : ℝ)| := by
      have hsub : d - i = (d - 1 - i) + 1 := by omega
      rw [hsub, pow_succ]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) hyx (d - 1 - i)) (abs_nonneg _)
    have hpow_xy : |(x : ℝ)| ^ i * |(y : ℝ)| ^ (d - i) ≤ |(x : ℝ)| ^ (d - 1) * |(y : ℝ)| := by
      calc |(x : ℝ)| ^ i * |(y : ℝ)| ^ (d - i)
          ≤ |(x : ℝ)| ^ i * (|(x : ℝ)| ^ (d - 1 - i) * |(y : ℝ)|) :=
            mul_le_mul_of_nonneg_left hpow_y (pow_nonneg (abs_nonneg _) i)
        _ = (|(x : ℝ)| ^ i * |(x : ℝ)| ^ (d - 1 - i)) * |(y : ℝ)| := by ring
        _ = |(x : ℝ)| ^ (i + (d - 1 - i)) * |(y : ℝ)| := by rw [← pow_add]
        _ = |(x : ℝ)| ^ (d - 1) * |(y : ℝ)| := by
            rw [show i + (d - 1 - i) = d - 1 by omega]
    rw [abs_mul, abs_mul, abs_pow, abs_pow]
    calc |(F.coeff i : ℝ)| * |(x : ℝ)| ^ i * |(y : ℝ)| ^ (d - i)
        = |(F.coeff i : ℝ)| * (|(x : ℝ)| ^ i * |(y : ℝ)| ^ (d - i)) := by ring
      _ ≤ |(F.coeff i : ℝ)| * (|(x : ℝ)| ^ (d - 1) * |(y : ℝ)|) :=
          mul_le_mul_of_nonneg_left hpow_xy (abs_nonneg _)
  have htail_le : |tail| ≤ (1 / 2 : ℝ) * |(x : ℝ)| ^ d := by
    have hsum1 : |tail| ≤ ∑ i ∈ Finset.range d, |(F.coeff i : ℝ) * (x : ℝ) ^ i * (y : ℝ) ^ (d - i)| :=
      Finset.abs_sum_le_sum_abs _ _
    have hsum2 : ∑ i ∈ Finset.range d, |(F.coeff i : ℝ) * (x : ℝ) ^ i * (y : ℝ) ^ (d - i)| ≤
        S * (|(x : ℝ)| ^ (d - 1) * |(y : ℝ)|) := by
      calc ∑ i ∈ Finset.range d, |(F.coeff i : ℝ) * (x : ℝ) ^ i * (y : ℝ) ^ (d - i)|
          ≤ ∑ i ∈ Finset.range d, |(F.coeff i : ℝ)| * (|(x : ℝ)| ^ (d - 1) * |(y : ℝ)|) :=
            Finset.sum_le_sum htail_term
        _ = S * (|(x : ℝ)| ^ (d - 1) * |(y : ℝ)|) := by
            rw [← Finset.sum_mul]
    have hS_bd : S * |(y : ℝ)| ≤ (1 / 2 : ℝ) * |(x : ℝ)| := by
      have hM_def : leadDomConst F = 2 * S + 1 := rfl
      have h2S : 2 * (S * |(y : ℝ)|) ≤ leadDomConst F * |(y : ℝ)| := by
        rw [hM_def]
        have hy_nn : 0 ≤ |(y : ℝ)| := abs_nonneg _
        linarith
      linarith
    have hpow_d : |(x : ℝ)| * |(x : ℝ)| ^ (d - 1) = |(x : ℝ)| ^ d := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hd]
    calc |tail| ≤ S * (|(x : ℝ)| ^ (d - 1) * |(y : ℝ)|) := hsum1.trans hsum2
      _ = (S * |(y : ℝ)|) * |(x : ℝ)| ^ (d - 1) := by ring
      _ ≤ ((1 / 2 : ℝ) * |(x : ℝ)|) * |(x : ℝ)| ^ (d - 1) :=
          mul_le_mul_of_nonneg_right hS_bd (pow_nonneg (abs_nonneg _) _)
      _ = (1 / 2 : ℝ) * (|(x : ℝ)| * |(x : ℝ)| ^ (d - 1)) := by ring
      _ = (1 / 2 : ℝ) * |(x : ℝ)| ^ d := by rw [hpow_d]
  have hF_ne : F ≠ 0 := by
    intro h0
    rw [h0] at hd
    simp at hd
  have hlead_ge1 : (1 : ℝ) ≤ |(F.leadingCoeff : ℝ)| := by
    exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hF_ne)
  have hmain_ge : |(x : ℝ)| ^ d ≤ |(F.leadingCoeff : ℝ) * (x : ℝ) ^ d| := by
    rw [abs_mul, abs_pow]
    calc |(x : ℝ)| ^ d = 1 * |(x : ℝ)| ^ d := (one_mul _).symm
      _ ≤ |(F.leadingCoeff : ℝ)| * |(x : ℝ)| ^ d :=
          mul_le_mul_of_nonneg_right hlead_ge1 (pow_nonneg (abs_nonneg _) _)
  have htri : |(F.leadingCoeff : ℝ) * (x : ℝ) ^ d| ≤ |((thueEval F x y : ℤ) : ℝ)| + |tail| := by
    have heq : (F.leadingCoeff : ℝ) * (x : ℝ) ^ d = ((thueEval F x y : ℤ) : ℝ) - tail := by linarith
    rw [heq]
    exact abs_sub _ _
  linarith

/-- In the leading-term-dominant region, `|thueEval F x y| ≤ C * |x| ^ κ` with `κ < d - 1`
forces `|x| ≤ 2 * C` and `|y| ≤ 2 * C`. -/
lemma abs_x_le_of_lead_dom_rpow (F : Polynomial ℤ) (hd : 2 ≤ F.natDegree)
    {C κ : ℝ} (hC : 1 ≤ C) (hκ : κ < (F.natDegree : ℝ) - 1)
    {x y : ℤ} (hdom : leadDomConst F * |(y : ℝ)| ≤ |(x : ℝ)|)
    (heval : |((thueEval F x y : ℤ) : ℝ)| ≤ C * |(x : ℝ)| ^ κ) :
    |(x : ℝ)| ≤ 2 * C ∧ |(y : ℝ)| ≤ 2 * C := by
  have hyx : |(y : ℝ)| ≤ |(x : ℝ)| := by
    calc |(y : ℝ)| = 1 * |(y : ℝ)| := (one_mul _).symm
      _ ≤ leadDomConst F * |(y : ℝ)| := mul_le_mul_of_nonneg_right (leadDomConst_ge_one F) (abs_nonneg _)
      _ ≤ |(x : ℝ)| := hdom
  have hx_bd : |(x : ℝ)| ≤ 2 * C := by
    by_cases hx0 : x = 0
    · subst hx0; simp; linarith
    · have hx_ge1 : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast Int.one_le_abs hx0
      have hx_pos : (0 : ℝ) < |(x : ℝ)| := by linarith
      have hexp : κ ≤ ((F.natDegree - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ F.natDegree), Nat.cast_one]
        exact hκ.le
      have hrpow_le : |(x : ℝ)| ^ κ ≤ |(x : ℝ)| ^ (F.natDegree - 1) := by
        calc |(x : ℝ)| ^ κ ≤ |(x : ℝ)| ^ ((F.natDegree - 1 : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hx_ge1 hexp
          _ = |(x : ℝ)| ^ (F.natDegree - 1) := Real.rpow_natCast _ _
      have hdom_lb := thueEval_lead_dominance F (by omega) x y hdom
      have hpow_d : |(x : ℝ)| ^ F.natDegree = |(x : ℝ)| ^ (F.natDegree - 1) * |(x : ℝ)| := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ F.natDegree)]
      have hpow_pos : (0 : ℝ) < |(x : ℝ)| ^ (F.natDegree - 1) := pow_pos hx_pos _
      have hmul_le : (1 / 2 : ℝ) * (|(x : ℝ)| ^ (F.natDegree - 1) * |(x : ℝ)|) ≤
          C * |(x : ℝ)| ^ (F.natDegree - 1) := by
        calc (1 / 2 : ℝ) * (|(x : ℝ)| ^ (F.natDegree - 1) * |(x : ℝ)|)
            = (1 / 2 : ℝ) * |(x : ℝ)| ^ F.natDegree := by rw [hpow_d]
          _ ≤ |((thueEval F x y : ℤ) : ℝ)| := hdom_lb
          _ ≤ C * |(x : ℝ)| ^ κ := heval
          _ ≤ C * |(x : ℝ)| ^ (F.natDegree - 1) :=
              mul_le_mul_of_nonneg_left hrpow_le (by linarith)
      have hmul_pos : |(x : ℝ)| ^ (F.natDegree - 1) * ((1 / 2 : ℝ) * |(x : ℝ)|) ≤
          |(x : ℝ)| ^ (F.natDegree - 1) * C := by linarith
      have hdiv := le_of_mul_le_mul_left hmul_pos hpow_pos
      linarith
  exact ⟨hx_bd, hyx.trans hx_bd⟩

/- ## Section 2: Root-Distance Extraction and Real Algebraic Root Properties -/

private lemma map_int_eq_map_rat_complex (F : Polynomial ℤ) :
    F.map (Int.castRingHom ℂ) = (F.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
  rw [Polynomial.map_map]
  congr 1

private lemma map_rat_eval_ne_zero {F : Polynomial ℤ}
    (hF_irr : Irreducible (F.map (Int.castRingHom ℚ)))
    (hd : 2 ≤ F.natDegree) (q : ℚ) :
    (F.map (Int.castRingHom ℚ)).eval q ≠ 0 := by
  intro h0
  let FQ := F.map (Int.castRingHom ℚ)
  have hdeg_eq : FQ.natDegree = F.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective F
  rcases dvd_iff_isRoot.mpr h0 with ⟨g, hg⟩
  change FQ = (X - C q) * g at hg
  rcases hF_irr.isUnit_or_isUnit hg with hu | hu
  · have h1 := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_sub_C] at h1
    omega
  · have hdeg : FQ.natDegree = (X - C q).natDegree := by
      rw [hg, natDegree_mul (X_sub_C_ne_zero q) hu.ne_zero, natDegree_eq_zero_of_isUnit hu, add_zero]
    rw [natDegree_X_sub_C, hdeg_eq] at hdeg
    omega

/-- A real complex root `z` of `F` gives an algebraic real number `z.re` with minimal polynomial
of degree `F.natDegree`, avoiding all rationals `x / y`. -/
lemma real_root_isAlgebraic_and_minpoly_deg (F : Polynomial ℤ)
    (hF_irr : Irreducible (F.map (Int.castRingHom ℚ)))
    (hd : 2 ≤ F.natDegree) {z : ℂ} (him : z.im = 0)
    (hroot : (F.map (Int.castRingHom ℂ)).IsRoot z) :
    IsAlgebraic ℚ z.re ∧
      (minpoly ℚ z.re).natDegree = F.natDegree ∧
      (∀ (x : ℤ) (y : ℕ), 1 ≤ y → z.re ≠ (x : ℝ) / (y : ℝ)) ∧
      (∀ (x : ℤ) (y : ℕ), |z.re - (x : ℝ) / (y : ℝ)| = ‖(x : ℂ) / (y : ℂ) - z‖) := by
  let r : ℝ := z.re
  let FQ : Polynomial ℚ := F.map (Int.castRingHom ℚ)
  let FC : Polynomial ℂ := F.map (Int.castRingHom ℂ)
  have hz_eq : z = (r : ℂ) := Complex.ext_iff.mpr ⟨rfl, him⟩
  have haeval : Polynomial.aeval r FQ = 0 := by
    have hFC_eval : FC.eval (r : ℂ) = 0 := by
      rw [← hz_eq]
      exact hroot
    have hhom : Complex.ofRealHom (Polynomial.aeval r FQ) = FC.eval (r : ℂ) := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
      have hcomp : Complex.ofRealHom.comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ := by
        ext q
        simp
      rw [hcomp, ← Polynomial.eval_map, ← map_int_eq_map_rat_complex F]
      rfl
    rw [hFC_eval] at hhom
    exact Complex.ofReal_eq_zero.mp hhom
  have hα_alg : IsAlgebraic ℚ r := ⟨FQ, hF_irr.ne_zero, haeval⟩
  have hmin_eq : FQ * C FQ.leadingCoeff⁻¹ = minpoly ℚ r :=
    minpoly.eq_of_irreducible hF_irr haeval
  have hleadQ_ne : FQ.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF_irr.ne_zero
  have hmin_deg : (minpoly ℚ r).natDegree = F.natDegree := by
    rw [← hmin_eq, Polynomial.natDegree_mul_C (inv_ne_zero hleadQ_ne)]
    exact Polynomial.natDegree_map_eq_of_injective Int.cast_injective F
  refine ⟨hα_alg, hmin_deg, ?_, ?_⟩
  · intro x y _ heq
    let q : ℚ := (x : ℚ) / (y : ℚ)
    have hrat_eq : r = (q : ℝ) := by
      dsimp [q, r]
      rw [heq]
      push_cast
      rfl
    have hevalR : ((FQ.eval q : ℚ) : ℝ) = 0 := by
      have h1 : ((FQ.eval q : ℚ) : ℝ) = Polynomial.aeval r FQ := by
        rw [hrat_eq, Polynomial.aeval_def, Polynomial.eval_eq_sum_range,
          Polynomial.eval₂_eq_sum_range]
        push_cast
        rfl
      rw [h1, haeval]
    exact map_rat_eval_ne_zero hF_irr hd q (Rat.cast_eq_zero.mp hevalR)
  · intro x y
    have hsub : ((x : ℂ) / (y : ℂ) - z) = (((x : ℝ) / (y : ℝ) - r : ℝ) : ℂ) := by
      rw [hz_eq]
      push_cast
      rfl
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]

/-- Root-distance extraction: if `|thueEval F x y| ≤ C₁ * y ^ κ` with `y ≥ 1`, then `x / y`
is within `(C₁ / rootSepProd α i₀) / y ^ (d - κ)` of the nearest root `α i₀`. -/
lemma exists_root_approx_of_thueEval_le_rpow (F : Polynomial ℤ) (hd : 1 ≤ F.natDegree)
    {α : Fin F.natDegree → ℂ} (hα_inj : Function.Injective α)
    (hFC_norm : ∀ z : ℂ, ‖(F.map (Int.castRingHom ℂ)).eval z‖ =
      ‖(F.leadingCoeff : ℂ)‖ * ∏ i : Fin F.natDegree, ‖z - α i‖)
    {C₁ κ : ℝ} {x : ℤ} {y : ℕ} (hy1 : 1 ≤ y)
    (hle : |((thueEval F x (y : ℤ) : ℤ) : ℝ)| ≤ C₁ * (y : ℝ) ^ κ) :
    ∃ i₀ : Fin F.natDegree,
      ‖(x : ℂ) / (y : ℂ) - α i₀‖ ≤
        (C₁ / rootSepProd α i₀) / (y : ℝ) ^ ((F.natDegree : ℝ) - κ) := by
  let d : ℕ := F.natDegree
  let FC : Polynomial ℂ := F.map (Int.castRingHom ℂ)
  have hd_pos : 0 < d := by omega
  have hF_ne : F ≠ 0 := by
    intro h0
    rw [h0] at hd
    simp at hd
  have hlead_ge1 : (1 : ℝ) ≤ ‖(F.leadingCoeff : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hF_ne)
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy1
  have hyC_ne : ((y : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : y ≠ 0)
  let z : ℂ := (x : ℂ) / (y : ℂ)
  obtain ⟨i₀, _, hi₀_min⟩ :=
    Finset.exists_min_image Finset.univ (fun i : Fin d => ‖z - α i‖)
      ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
  have hsep_pos : 0 < rootSepProd α i₀ := rootSepProd_pos hα_inj i₀
  have hmul_le : ‖z - α i₀‖ * rootSepProd α i₀ ≤ ‖FC.eval z‖ := by
    calc
      ‖z - α i₀‖ * rootSepProd α i₀
          ≤ ∏ j : Fin d, ‖z - α j‖ :=
            mul_rootSepProd_le_prod_dist α i₀ z fun j => hi₀_min j (Finset.mem_univ j)
      _ = 1 * ∏ j : Fin d, ‖z - α j‖ := (one_mul _).symm
      _ ≤ ‖(F.leadingCoeff : ℂ)‖ * ∏ j : Fin d, ‖z - α j‖ :=
            mul_le_mul_of_nonneg_right hlead_ge1 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ = ‖FC.eval z‖ := (hFC_norm z).symm
  have hcast_eq : ((thueEval F x (y : ℤ) : ℤ) : ℂ) = ((y : ℂ) ^ d) * FC.eval z := by
    simpa [z, d] using cast_thueEval_eq_pow_mul_eval (K := ℂ) F x (y : ℤ) hyC_ne
  have hnorm_thue : |((thueEval F x (y : ℤ) : ℤ) : ℝ)| = (y : ℝ) ^ d * ‖FC.eval z‖ := by
    have hnorm := congrArg norm hcast_eq
    rw [Complex.norm_intCast, norm_mul, norm_pow, Complex.norm_natCast] at hnorm
    exact hnorm
  have hy_pow_split : (y : ℝ) ^ d = (y : ℝ) ^ κ * (y : ℝ) ^ ((d : ℝ) - κ) := by
    rw [← Real.rpow_add hy_pos, add_sub_cancel, Real.rpow_natCast]
  have hyk_pos : (0 : ℝ) < (y : ℝ) ^ κ := Real.rpow_pos_of_pos hy_pos κ
  have hymu_pos : (0 : ℝ) < (y : ℝ) ^ ((d : ℝ) - κ) := Real.rpow_pos_of_pos hy_pos _
  have hFC_le : ‖FC.eval z‖ ≤ C₁ / (y : ℝ) ^ ((d : ℝ) - κ) := by
    rw [le_div_iff₀ hymu_pos, mul_comm]
    have hmul : (y : ℝ) ^ κ * ((y : ℝ) ^ ((d : ℝ) - κ) * ‖FC.eval z‖) ≤ (y : ℝ) ^ κ * C₁ := by
      calc (y : ℝ) ^ κ * ((y : ℝ) ^ ((d : ℝ) - κ) * ‖FC.eval z‖)
          = (y : ℝ) ^ d * ‖FC.eval z‖ := by rw [hy_pow_split]; ring
        _ = |((thueEval F x (y : ℤ) : ℤ) : ℝ)| := hnorm_thue.symm
        _ ≤ C₁ * (y : ℝ) ^ κ := hle
        _ = (y : ℝ) ^ κ * C₁ := by ring
    exact le_of_mul_le_mul_left hmul hyk_pos
  refine ⟨i₀, ?_⟩
  have hdiv_sep : ‖z - α i₀‖ ≤ ‖FC.eval z‖ / rootSepProd α i₀ :=
    (le_div_iff₀ hsep_pos).mpr hmul_le
  calc
    ‖z - α i₀‖ ≤ ‖FC.eval z‖ / rootSepProd α i₀ := hdiv_sep
    _ ≤ (C₁ / (y : ℝ) ^ ((d : ℝ) - κ)) / rootSepProd α i₀ :=
          div_le_div_of_nonneg_right hFC_le hsep_pos.le
    _ = (C₁ / rootSepProd α i₀) / (y : ℝ) ^ ((d : ℝ) - κ) := by ring

/- ## Section 3: Roth-Thue Inequality Finiteness (`κ < d - 2`) -/

lemma exists_pos_y_bound_rpow (F : Polynomial ℤ)
    (hF_irr : Irreducible (F.map (Int.castRingHom ℚ)))
    (hd : 3 ≤ F.natDegree) (C₁ κ : ℝ)
    (hκ : κ < (F.natDegree : ℝ) - 2) :
    ∃ B : ℕ, ∀ x : ℤ, ∀ y : ℕ, B ≤ y →
      C₁ * (y : ℝ) ^ κ < |((thueEval F x (y : ℤ) : ℤ) : ℝ)| := by
  by_contra hnot
  push Not at hnot
  let d : ℕ := F.natDegree
  let μ : ℝ := (d : ℝ) - κ
  have hμ_gt2 : 2 < μ := by
    dsimp [μ, d]
    linarith
  obtain ⟨α, hα_inj, hα_root, hFC_norm⟩ := complex_root_factorization F hF_irr
  let P : Fin d → ℕ → Prop := fun i B =>
    ∃ x : ℤ, ∃ y : ℕ, B ≤ y ∧ 1 ≤ y ∧
      ‖(x : ℂ) / (y : ℂ) - α i‖ ≤ (C₁ / rootSepProd α i) / (y : ℝ) ^ μ
  have hP_mono : ∀ i {a b : ℕ}, a ≤ b → P i b → P i a := by
    rintro i a b hab ⟨x, y, hby, hy1, hdist⟩
    exact ⟨x, y, hab.trans hby, hy1, hdist⟩
  have hP_all : ∀ B : ℕ, ∃ i : Fin d, P i B := by
    intro B
    obtain ⟨x, y, hBy, hleC⟩ := hnot (max B 1)
    have hB_le : B ≤ y := (le_max_left B 1).trans hBy
    have hy1 : 1 ≤ y := (le_max_right B 1).trans hBy
    obtain ⟨i₀, hi₀⟩ := exists_root_approx_of_thueEval_le_rpow F (by omega) hα_inj hFC_norm hy1 hleC
    exact ⟨i₀, x, y, hB_le, hy1, hi₀⟩
  obtain ⟨i₀, hi₀⟩ := fin_pigeonhole_unbounded P hP_mono hP_all
  let C₀ : ℝ := max 1 (C₁ / rootSepProd α i₀)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hi₀' : ∀ B : ℕ, ∃ x : ℤ, ∃ y : ℕ, B ≤ y ∧ 1 ≤ y ∧
      ‖(x : ℂ) / (y : ℂ) - α i₀‖ ≤ C₀ / (y : ℝ) ^ μ := by
    intro B
    obtain ⟨x, y, hBy, hy1, hdist⟩ := hi₀ B
    have hy_pow_pos : (0 : ℝ) < (y : ℝ) ^ μ := Real.rpow_pos_of_pos (by exact_mod_cast hy1) μ
    refine ⟨x, y, hBy, hy1, hdist.trans ?_⟩
    exact div_le_div_of_nonneg_right (le_max_right _ _) hy_pow_pos.le
  by_cases him : (α i₀).im = 0
  · let r : ℝ := (α i₀).re
    obtain ⟨hα_alg, hmin_deg, hrat_ne, hnorm_eq⟩ :=
      real_root_isAlgebraic_and_minpoly_deg F hF_irr (by omega) him (hα_root i₀)
    have hd_min : 2 ≤ (minpoly ℚ r).natDegree := by
      change 2 ≤ (minpoly ℚ (α i₀).re).natDegree
      omega
    have hnotL := PiTower.Round8RothTheorem.roth_not_liouvilleWith r hα_alg hd_min μ hμ_gt2
    apply hnotL
    refine ⟨C₀ + 1, Filter.frequently_atTop.mpr fun N => ?_⟩
    obtain ⟨x, y, hNy, hy1, hdist⟩ := hi₀' N
    have hy_pow_pos : (0 : ℝ) < (y : ℝ) ^ μ := Real.rpow_pos_of_pos (by exact_mod_cast hy1) μ
    refine ⟨y, hNy, x, hrat_ne x y hy1, ?_⟩
    rw [hnorm_eq x y]
    calc
      ‖(x : ℂ) / (y : ℂ) - α i₀‖ ≤ C₀ / (y : ℝ) ^ μ := hdist
      _ < (C₀ + 1) / (y : ℝ) ^ μ := div_lt_div_of_pos_right (by linarith) hy_pow_pos
  · let B : ℕ := Nat.ceil (C₀ / |(α i₀).im|) + 1
    obtain ⟨x, y, hBy, hy1, hdist⟩ := hi₀' B
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy1
    have hy1_R : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy1
    have hym : |(α i₀).im| ≤ ‖(x : ℂ) / (y : ℂ) - α i₀‖ := by
      have him_eq : ((x : ℂ) / (y : ℂ) - α i₀).im = - (α i₀).im := by
        have hreal : (x : ℂ) / (y : ℂ) = (((x : ℝ) / (y : ℝ) : ℝ) : ℂ) := by push_cast; rfl
        rw [Complex.sub_im, hreal, Complex.ofReal_im, zero_sub]
      calc
        |(α i₀).im| = |- (α i₀).im| := (abs_neg _).symm
        _ = |((x : ℂ) / (y : ℂ) - α i₀).im| := by rw [him_eq]
        _ ≤ ‖(x : ℂ) / (y : ℂ) - α i₀‖ := Complex.abs_im_le_norm _
    have hy_le_pow : (y : ℝ) ≤ (y : ℝ) ^ μ := by
      calc (y : ℝ) = (y : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (y : ℝ) ^ μ := Real.rpow_le_rpow_of_exponent_le hy1_R (by linarith)
    have hdiv_le : C₀ / (y : ℝ) ^ μ ≤ C₀ / (y : ℝ) :=
      div_le_div_of_nonneg_left hC₀_pos.le hy_pos hy_le_pow
    have him_pos : 0 < |(α i₀).im| := abs_pos.mpr him
    have hy_le_ceil : (y : ℝ) ≤ C₀ / |(α i₀).im| := by
      have h1 : |(α i₀).im| ≤ C₀ / (y : ℝ) := hym.trans (hdist.trans hdiv_le)
      exact (le_div_iff₀ him_pos).mpr (by rwa [le_div_iff₀ hy_pos, mul_comm] at h1)
    have hB_lt : C₀ / |(α i₀).im| < (B : ℝ) := by
      have hceil := Nat.le_ceil (C₀ / |(α i₀).im|)
      dsimp [B]
      push_cast
      linarith
    have hBy_R : (B : ℝ) ≤ (y : ℝ) := by exact_mod_cast hBy
    linarith

private lemma roth_thue_inequality_finite_nonneg
    (F : Polynomial ℤ) (hF : Irreducible (F.map (Int.castRingHom ℚ)))
    (hd : 3 ≤ F.natDegree) {κ c : ℝ} (hc : 1 ≤ c) (hκ0 : 0 ≤ κ)
    (hκ : κ < (F.natDegree : ℝ) - 2) :
    {p : ℤ × ℤ | |((thueEval F p.1 p.2 : ℤ) : ℝ)| ≤ c * (max |(p.1 : ℝ)| |(p.2 : ℝ)|) ^ κ}.Finite := by
  let M : ℝ := leadDomConst F
  have hM1 : 1 ≤ M := leadDomConst_ge_one F
  let C₁ : ℝ := c * M ^ κ
  have hM_rpow : 1 ≤ M ^ κ := Real.one_le_rpow hM1 hκ0
  have hC₁ : 1 ≤ C₁ := by
    dsimp [C₁]
    nlinarith
  obtain ⟨B, hB⟩ := exists_pos_y_bound_rpow F hF hd C₁ κ hκ
  let K : ℤ := ⌈max (2 * c) (M * (B : ℝ))⌉ + (B : ℤ)
  let T : Finset (ℤ × ℤ) := Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K
  refine T.finite_toSet.subset ?_
  rintro ⟨x, y⟩ hmem
  change |((thueEval F x y : ℤ) : ℝ)| ≤ c * (max |(x : ℝ)| |(y : ℝ)|) ^ κ at hmem
  have hxy_bd : |(x : ℝ)| ≤ max (2 * c) (M * (B : ℝ)) ∧
      |(y : ℝ)| ≤ max (2 * c) (M * (B : ℝ)) := by
    by_cases hdom : M * |(y : ℝ)| ≤ |(x : ℝ)|
    · have hyx : |(y : ℝ)| ≤ |(x : ℝ)| := by
        calc |(y : ℝ)| = 1 * |(y : ℝ)| := (one_mul _).symm
          _ ≤ M * |(y : ℝ)| := mul_le_mul_of_nonneg_right hM1 (abs_nonneg _)
          _ ≤ |(x : ℝ)| := hdom
      have hmax : max |(x : ℝ)| |(y : ℝ)| = |(x : ℝ)| := max_eq_left hyx
      rw [hmax] at hmem
      have ⟨hx, hy⟩ := abs_x_le_of_lead_dom_rpow F (by omega) hc (by linarith) hdom hmem
      exact ⟨hx.trans (le_max_left _ _), hy.trans (le_max_left _ _)⟩
    · have hx_lt : |(x : ℝ)| < M * |(y : ℝ)| := lt_of_not_ge hdom
      have hy_pos : 0 < |(y : ℝ)| := by
        by_contra hnot
        have hy0 : |(y : ℝ)| = 0 := le_antisymm (le_of_not_gt hnot) (abs_nonneg _)
        rw [hy0, mul_zero] at hx_lt
        linarith [abs_nonneg (x : ℝ)]
      have hy_ne : y ≠ 0 := fun h0 => by simp [h0] at hy_pos
      have hy_le_M : |(y : ℝ)| ≤ M * |(y : ℝ)| :=
        le_mul_of_one_le_left (abs_nonneg _) hM1
      have hmax_le : max |(x : ℝ)| |(y : ℝ)| ≤ M * |(y : ℝ)| := max_le hx_lt.le hy_le_M
      have hrpow_le : (max |(x : ℝ)| |(y : ℝ)|) ^ κ ≤ M ^ κ * |(y : ℝ)| ^ κ := by
        calc (max |(x : ℝ)| |(y : ℝ)|) ^ κ
            ≤ (M * |(y : ℝ)|) ^ κ :=
              Real.rpow_le_rpow (le_max_of_le_right (abs_nonneg _)) hmax_le hκ0
          _ = M ^ κ * |(y : ℝ)| ^ κ := Real.mul_rpow (by linarith) (abs_nonneg _)
      have hmem' : |((thueEval F x y : ℤ) : ℝ)| ≤ C₁ * |(y : ℝ)| ^ κ := by
        calc |((thueEval F x y : ℤ) : ℝ)| ≤ c * (max |(x : ℝ)| |(y : ℝ)|) ^ κ := hmem
          _ ≤ c * (M ^ κ * |(y : ℝ)| ^ κ) := mul_le_mul_of_nonneg_left hrpow_le (by linarith)
          _ = C₁ * |(y : ℝ)| ^ κ := by dsimp [C₁]; ring
      have hnat_lt : y.natAbs < B := by
        by_contra hge
        have hBy : B ≤ y.natAbs := Nat.le_of_not_lt hge
        have hy_abs : |(y : ℝ)| = (y.natAbs : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs y]
          rfl
        by_cases hy0 : 0 ≤ y
        · have hy_eq : (y.natAbs : ℤ) = y := Int.natAbs_of_nonneg hy0
          have hlt := hB x y.natAbs hBy
          rw [hy_eq] at hlt
          rw [hy_abs] at hmem'
          linarith
        · have hy_neg : y < 0 := lt_of_not_ge hy0
          have hy_eq : (y.natAbs : ℤ) = -y := Int.ofNat_natAbs_of_nonpos hy_neg.le
          have hneg : |((thueEval F (-x) (y.natAbs : ℤ) : ℤ) : ℝ)| =
              |((thueEval F x y : ℤ) : ℝ)| := by
            rw [hy_eq, thueEval_neg, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
              abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have hlt := hB (-x) y.natAbs hBy
          rw [hneg] at hlt
          rw [hy_abs] at hmem'
          linarith
      have hy_R : |(y : ℝ)| ≤ (B : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs y]
        exact_mod_cast hnat_lt.le
      have hx_R : |(x : ℝ)| ≤ M * (B : ℝ) :=
        hx_lt.le.trans (mul_le_mul_of_nonneg_left hy_R (by linarith))
      have hy_MR : |(y : ℝ)| ≤ M * (B : ℝ) :=
        hy_R.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hM1)
      exact ⟨hx_R.trans (le_max_right _ _), hy_MR.trans (le_max_right _ _)⟩
  have hK_ge : max (2 * c) (M * (B : ℝ)) ≤ (K : ℝ) := by
    dsimp [K]
    push_cast
    linarith [Int.le_ceil (max (2 * c) (M * (B : ℝ))), (Nat.cast_nonneg B : (0 : ℝ) ≤ (B : ℝ))]
  have hx_int : -K ≤ x ∧ x ≤ K := abs_le.mp (by exact_mod_cast hxy_bd.1.trans hK_ge)
  have hy_int : -K ≤ y ∧ y ≤ K := abs_le.mp (by exact_mod_cast hxy_bd.2.trans hK_ge)
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  exact ⟨hx_int, hy_int⟩

/-- Roth-Thue inequality finiteness: for any `F : ℤ[X]` irreducible over `ℚ`
with `d ≥ 3` and any `κ < d - 2`, `c : ℝ`, the set of integer solutions to
`|F_hom(x, y)| ≤ c * (max |x| |y|) ^ κ` is finite. -/
theorem roth_thue_inequality_finite
    (F : Polynomial ℤ) (hF : Irreducible (F.map (Int.castRingHom ℚ)))
    (hd : 3 ≤ F.natDegree) (κ c : ℝ) (hκ : κ < (F.natDegree : ℝ) - 2) :
    {p : ℤ × ℤ | |((thueEval F p.1 p.2 : ℤ) : ℝ)| ≤ c * (max |(p.1 : ℝ)| |(p.2 : ℝ)|) ^ κ}.Finite := by
  let c' : ℝ := max c 1
  let κ' : ℝ := max κ 0
  have hc' : 1 ≤ c' := le_max_right c 1
  have hκ'0 : 0 ≤ κ' := le_max_right κ 0
  have hκ' : κ' < (F.natDegree : ℝ) - 2 := by
    refine max_lt hκ ?_
    have hdR : (3 : ℝ) ≤ (F.natDegree : ℝ) := by exact_mod_cast hd
    linarith
  have hfin := roth_thue_inequality_finite_nonneg F hF hd hc' hκ'0 hκ'
  refine ((Set.finite_singleton ((0 : ℤ), (0 : ℤ))).union hfin).subset ?_
  rintro ⟨x, y⟩ hmem
  by_cases h0 : x = 0 ∧ y = 0
  · left
    exact Prod.ext h0.1 h0.2
  · right
    change |((thueEval F x y : ℤ) : ℝ)| ≤ c * (max |(x : ℝ)| |(y : ℝ)|) ^ κ at hmem
    change |((thueEval F x y : ℤ) : ℝ)| ≤ c' * (max |(x : ℝ)| |(y : ℝ)|) ^ κ'
    have hmax1 : (1 : ℝ) ≤ max |(x : ℝ)| |(y : ℝ)| := by
      by_cases hx : x = 0
      · have hy : y ≠ 0 := fun hy => h0 ⟨hx, hy⟩
        exact le_max_of_le_right (by exact_mod_cast Int.one_le_abs hy)
      · exact le_max_of_le_left (by exact_mod_cast Int.one_le_abs hx)
    have hrpow_pos : (0 : ℝ) ≤ (max |(x : ℝ)| |(y : ℝ)|) ^ κ :=
      Real.rpow_nonneg (by linarith) κ
    have hrpow_le : (max |(x : ℝ)| |(y : ℝ)|) ^ κ ≤ (max |(x : ℝ)| |(y : ℝ)|) ^ κ' :=
      Real.rpow_le_rpow_of_exponent_le hmax1 (le_max_left κ 0)
    calc |((thueEval F x y : ℤ) : ℝ)| ≤ c * (max |(x : ℝ)| |(y : ℝ)|) ^ κ := hmem
      _ ≤ c' * (max |(x : ℝ)| |(y : ℝ)|) ^ κ :=
          mul_le_mul_of_nonneg_right (le_max_left c 1) hrpow_pos
      _ ≤ c' * (max |(x : ℝ)| |(y : ℝ)|) ^ κ' :=
          mul_le_mul_of_nonneg_left hrpow_le (by linarith)

/- ## Section 4: Prime-Power Norm Form Finiteness (`κ < d - 1`) -/

lemma exists_prime_power_k_bound (F : Polynomial ℤ)
    (hF_irr : Irreducible (F.map (Int.castRingHom ℚ)))
    (hd : 2 ≤ F.natDegree) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (C₁ κ : ℝ) (hκ : κ < (F.natDegree : ℝ) - 1) :
    ∃ B : ℕ, ∀ x : ℤ, ∀ k : ℕ, B ≤ k →
      C₁ * ((ℓ ^ k : ℕ) : ℝ) ^ κ < |((thueEval F x ((ℓ ^ k : ℕ) : ℤ) : ℤ) : ℝ)| := by
  by_contra hnot
  push Not at hnot
  let d : ℕ := F.natDegree
  let μ : ℝ := (d : ℝ) - κ
  have hμ_gt1 : 1 < μ := by
    dsimp [μ, d]
    linarith
  obtain ⟨α, hα_inj, hα_root, hFC_norm⟩ := complex_root_factorization F hF_irr
  let P : Fin d → ℕ → Prop := fun i B =>
    ∃ x : ℤ, ∃ k : ℕ, B ≤ k ∧
      ‖(x : ℂ) / ((ℓ ^ k : ℕ) : ℂ) - α i‖ ≤ (C₁ / rootSepProd α i) / ((ℓ ^ k : ℕ) : ℝ) ^ μ
  have hP_mono : ∀ i {a b : ℕ}, a ≤ b → P i b → P i a := by
    rintro i a b hab ⟨x, k, hbk, hdist⟩
    exact ⟨x, k, hab.trans hbk, hdist⟩
  have hP_all : ∀ B : ℕ, ∃ i : Fin d, P i B := by
    intro B
    obtain ⟨x, k, hBk, hleC⟩ := hnot B
    have hy1 : 1 ≤ ℓ ^ k := Nat.one_le_pow k ℓ hℓ.pos
    obtain ⟨i₀, hi₀⟩ := exists_root_approx_of_thueEval_le_rpow F (by omega) hα_inj hFC_norm hy1 hleC
    exact ⟨i₀, x, k, hBk, hi₀⟩
  obtain ⟨i₀, hi₀⟩ := fin_pigeonhole_unbounded P hP_mono hP_all
  let C₀ : ℝ := max 1 (C₁ / rootSepProd α i₀)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hi₀' : ∀ B : ℕ, ∃ x : ℤ, ∃ k : ℕ, B ≤ k ∧
      ‖(x : ℂ) / ((ℓ ^ k : ℕ) : ℂ) - α i₀‖ ≤ C₀ / ((ℓ ^ k : ℕ) : ℝ) ^ μ := by
    intro B
    obtain ⟨x, k, hBk, hdist⟩ := hi₀ B
    have hy1 : 1 ≤ ℓ ^ k := Nat.one_le_pow k ℓ hℓ.pos
    have hy_pow_pos : (0 : ℝ) < ((ℓ ^ k : ℕ) : ℝ) ^ μ :=
      Real.rpow_pos_of_pos (by exact_mod_cast hy1) μ
    refine ⟨x, k, hBk, hdist.trans ?_⟩
    exact div_le_div_of_nonneg_right (le_max_right _ _) hy_pow_pos.le
  by_cases him : (α i₀).im = 0
  · let r : ℝ := (α i₀).re
    obtain ⟨hα_alg, hmin_deg, _, hnorm_eq⟩ :=
      real_root_isAlgebraic_and_minpoly_deg F hF_irr hd him (hα_root i₀)
    have hd_min : 2 ≤ (minpoly ℚ r).natDegree := by
      change 2 ≤ (minpoly ℚ (α i₀).re).natDegree
      omega
    let ε : ℝ := (μ - 1) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hS_fin := PiTower.Round8RidoutPrimePower.ridout_prime_power r hα_alg hd_min ℓ hℓ ε hε
    let B₀ : ℕ := max (Nat.ceil (C₀ ^ (1 / ε)) + 1) (hS_fin.toFinset.sup Prod.snd + 1)
    obtain ⟨x, k, hBk, hdist⟩ := hi₀' B₀
    have hk_lt_pow : k < ℓ ^ k :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hℓ.two_le k)
    have hk_gt_ceil : C₀ ^ (1 / ε) < ((ℓ ^ k : ℕ) : ℝ) := by
      have h1 : Nat.ceil (C₀ ^ (1 / ε)) + 1 ≤ B₀ := le_max_left _ _
      have h2 : Nat.ceil (C₀ ^ (1 / ε)) < ℓ ^ k := by omega
      exact (Nat.le_ceil _).trans_lt (by exact_mod_cast h2)
    have hC₀_lt : C₀ < ((ℓ : ℝ) ^ k) ^ ε := by
      have h1 : C₀ ^ (1 / ε) < (ℓ : ℝ) ^ k := by simpa [Nat.cast_pow] using hk_gt_ceil
      have h2 := Real.rpow_lt_rpow (by positivity) h1 hε
      rwa [← Real.rpow_mul hC₀_pos.le, one_div_mul_cancel hε.ne', Real.rpow_one] at h2
    have hpow_pos : (0 : ℝ) < (ℓ : ℝ) ^ k := pow_pos (by exact_mod_cast hℓ.pos) k
    have hdist_lt : |r - (x : ℝ) / (ℓ : ℝ) ^ k| < ((ℓ : ℝ) ^ k) ^ (-(1 + ε)) := by
      have hnorm_cast : |r - (x : ℝ) / (ℓ : ℝ) ^ k| = ‖(x : ℂ) / ((ℓ ^ k : ℕ) : ℂ) - α i₀‖ := by
        simpa [Nat.cast_pow] using hnorm_eq x (ℓ ^ k)
      have hdiv_lt : C₀ / ((ℓ : ℝ) ^ k) ^ μ < ((ℓ : ℝ) ^ k) ^ ε / ((ℓ : ℝ) ^ k) ^ μ :=
        div_lt_div_of_pos_right hC₀_lt (Real.rpow_pos_of_pos hpow_pos μ)
      have hexp : ((ℓ : ℝ) ^ k) ^ ε / ((ℓ : ℝ) ^ k) ^ μ = ((ℓ : ℝ) ^ k) ^ (-(1 + ε)) := by
        rw [← Real.rpow_sub hpow_pos]
        congr 1
        dsimp [ε]
        ring
      have hdist' : ‖(x : ℂ) / ((ℓ ^ k : ℕ) : ℂ) - α i₀‖ ≤ C₀ / ((ℓ : ℝ) ^ k) ^ μ := by
        simpa [Nat.cast_pow] using hdist
      rw [hnorm_cast]
      exact hdist'.trans_lt (hdiv_lt.trans_eq hexp)
    have hmem_S : (x, k) ∈ hS_fin.toFinset := hS_fin.mem_toFinset.mpr hdist_lt
    have hk_le_sup : k ≤ hS_fin.toFinset.sup Prod.snd :=
      Finset.le_sup (f := Prod.snd) hmem_S
    have hsup_lt : hS_fin.toFinset.sup Prod.snd + 1 ≤ B₀ := le_max_right _ _
    omega
  · let B : ℕ := Nat.ceil (C₀ / |(α i₀).im|) + 1
    obtain ⟨x, k, hBk, hdist⟩ := hi₀' B
    have hy1 : 1 ≤ ℓ ^ k := Nat.one_le_pow k ℓ hℓ.pos
    have hy_pos : (0 : ℝ) < ((ℓ ^ k : ℕ) : ℝ) := by exact_mod_cast hy1
    have hy1_R : (1 : ℝ) ≤ ((ℓ ^ k : ℕ) : ℝ) := by exact_mod_cast hy1
    have hym : |(α i₀).im| ≤ ‖(x : ℂ) / ((ℓ ^ k : ℕ) : ℂ) - α i₀‖ := by
      have him_eq : ((x : ℂ) / ((ℓ ^ k : ℕ) : ℂ) - α i₀).im = - (α i₀).im := by
        have hreal : (x : ℂ) / ((ℓ ^ k : ℕ) : ℂ) =
            (((x : ℝ) / ((ℓ ^ k : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
        rw [Complex.sub_im, hreal, Complex.ofReal_im, zero_sub]
      calc
        |(α i₀).im| = |- (α i₀).im| := (abs_neg _).symm
        _ = |((x : ℂ) / ((ℓ ^ k : ℕ) : ℂ) - α i₀).im| := by rw [him_eq]
        _ ≤ ‖(x : ℂ) / ((ℓ ^ k : ℕ) : ℂ) - α i₀‖ := Complex.abs_im_le_norm _
    have hy_le_pow : ((ℓ ^ k : ℕ) : ℝ) ≤ ((ℓ ^ k : ℕ) : ℝ) ^ μ := by
      calc ((ℓ ^ k : ℕ) : ℝ) = ((ℓ ^ k : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ((ℓ ^ k : ℕ) : ℝ) ^ μ := Real.rpow_le_rpow_of_exponent_le hy1_R (by linarith)
    have hdiv_le : C₀ / ((ℓ ^ k : ℕ) : ℝ) ^ μ ≤ C₀ / ((ℓ ^ k : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left hC₀_pos.le hy_pos hy_le_pow
    have him_pos : 0 < |(α i₀).im| := abs_pos.mpr him
    have hy_le_ceil : ((ℓ ^ k : ℕ) : ℝ) ≤ C₀ / |(α i₀).im| := by
      have h1 : |(α i₀).im| ≤ C₀ / ((ℓ ^ k : ℕ) : ℝ) := hym.trans (hdist.trans hdiv_le)
      exact (le_div_iff₀ him_pos).mpr (by rwa [le_div_iff₀ hy_pos, mul_comm] at h1)
    have hk_lt_pow : (k : ℝ) < ((ℓ ^ k : ℕ) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hℓ.two_le k)
    have hB_lt : C₀ / |(α i₀).im| < (B : ℝ) := by
      have hceil := Nat.le_ceil (C₀ / |(α i₀).im|)
      dsimp [B]
      push_cast
      linarith
    have hBk_R : (B : ℝ) ≤ (k : ℝ) := by exact_mod_cast hBk
    linarith

/-- Prime-power norm form finiteness, degree 2 included: for any `F : ℤ[X]`
irreducible over `ℚ` with `d ≥ 2`, prime `ℓ`, and `κ < d - 1`, `C : ℝ`, the set of solutions
`(x, k) : ℤ × ℕ` to `|F_hom(x, ℓ ^ k)| ≤ C * (ℓ ^ k) ^ κ` is finite. -/
theorem prime_power_norm_form_finite
    (F : Polynomial ℤ) (hF : Irreducible (F.map (Int.castRingHom ℚ)))
    (hd : 2 ≤ F.natDegree) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (C κ : ℝ) (hκ : κ < (F.natDegree : ℝ) - 1) :
    {xk : ℤ × ℕ | |(thueEval F xk.1 ((ℓ ^ xk.2 : ℕ) : ℤ) : ℝ)| ≤ C * ((ℓ ^ xk.2 : ℕ) : ℝ) ^ κ}.Finite := by
  let C' : ℝ := max C 1
  let κ' : ℝ := max κ 0
  have hC' : 1 ≤ C' := le_max_right C 1
  have hκ'0 : 0 ≤ κ' := le_max_right κ 0
  have hκ' : κ' < (F.natDegree : ℝ) - 1 := by
    refine max_lt hκ ?_
    have hdR : (2 : ℝ) ≤ (F.natDegree : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨B, hB⟩ := exists_prime_power_k_bound F hF hd ℓ hℓ C' κ' hκ'
  let M : ℝ := leadDomConst F
  have hM1 : 1 ≤ M := leadDomConst_ge_one F
  let K : ℤ := ⌈max (2 * C') (M * ((ℓ ^ B : ℕ) : ℝ))⌉
  let T : Finset (ℤ × ℕ) := Finset.Icc (-K) K ×ˢ Finset.range B
  refine T.finite_toSet.subset ?_
  rintro ⟨x, k⟩ hmem
  change |((thueEval F x ((ℓ ^ k : ℕ) : ℤ) : ℤ) : ℝ)| ≤ C * ((ℓ ^ k : ℕ) : ℝ) ^ κ at hmem
  have hy1_nat : 1 ≤ ℓ ^ k := Nat.one_le_pow k ℓ hℓ.pos
  have hy1 : (1 : ℝ) ≤ ((ℓ ^ k : ℕ) : ℝ) := by exact_mod_cast hy1_nat
  have hmem' : |((thueEval F x ((ℓ ^ k : ℕ) : ℤ) : ℤ) : ℝ)| ≤ C' * ((ℓ ^ k : ℕ) : ℝ) ^ κ' := by
    have hrpow_nn : (0 : ℝ) ≤ ((ℓ ^ k : ℕ) : ℝ) ^ κ := Real.rpow_nonneg (by linarith) κ
    have hrpow_le : ((ℓ ^ k : ℕ) : ℝ) ^ κ ≤ ((ℓ ^ k : ℕ) : ℝ) ^ κ' :=
      Real.rpow_le_rpow_of_exponent_le hy1 (le_max_left κ 0)
    calc |((thueEval F x ((ℓ ^ k : ℕ) : ℤ) : ℤ) : ℝ)| ≤ C * ((ℓ ^ k : ℕ) : ℝ) ^ κ := hmem
      _ ≤ C' * ((ℓ ^ k : ℕ) : ℝ) ^ κ :=
          mul_le_mul_of_nonneg_right (le_max_left C 1) hrpow_nn
      _ ≤ C' * ((ℓ ^ k : ℕ) : ℝ) ^ κ' :=
          mul_le_mul_of_nonneg_left hrpow_le (by linarith)
  have hk_lt : k < B := by
    by_contra hge
    exact absurd hmem' (not_le_of_gt (hB x k (Nat.le_of_not_lt hge)))
  have hy_abs : |(((ℓ ^ k : ℕ) : ℤ) : ℝ)| = ((ℓ ^ k : ℕ) : ℝ) := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  have hx_bd : |(x : ℝ)| ≤ max (2 * C') (M * ((ℓ ^ B : ℕ) : ℝ)) := by
    by_cases hdom : M * ((ℓ ^ k : ℕ) : ℝ) ≤ |(x : ℝ)|
    · have hy_le_x : ((ℓ ^ k : ℕ) : ℝ) ≤ |(x : ℝ)| := by
        calc ((ℓ ^ k : ℕ) : ℝ) = 1 * ((ℓ ^ k : ℕ) : ℝ) := (one_mul _).symm
          _ ≤ M * ((ℓ ^ k : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hM1 (Nat.cast_nonneg _)
          _ ≤ |(x : ℝ)| := hdom
      have hrpow_x : ((ℓ ^ k : ℕ) : ℝ) ^ κ' ≤ |(x : ℝ)| ^ κ' :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hy_le_x hκ'0
      have heval_x : |((thueEval F x ((ℓ ^ k : ℕ) : ℤ) : ℤ) : ℝ)| ≤ C' * |(x : ℝ)| ^ κ' :=
        hmem'.trans (mul_le_mul_of_nonneg_left hrpow_x (by linarith))
      have hdom' : leadDomConst F * |(((ℓ ^ k : ℕ) : ℤ) : ℝ)| ≤ |(x : ℝ)| := by
        rwa [hy_abs]
      exact (abs_x_le_of_lead_dom_rpow F hd hC' hκ' hdom' heval_x).1.trans (le_max_left _ _)
    · have hx_lt : |(x : ℝ)| < M * ((ℓ ^ k : ℕ) : ℝ) := lt_of_not_ge hdom
      have hpow_le : ((ℓ ^ k : ℕ) : ℝ) ≤ ((ℓ ^ B : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right hℓ.pos hk_lt.le
      have hx_le : |(x : ℝ)| ≤ M * ((ℓ ^ B : ℕ) : ℝ) :=
        hx_lt.le.trans (mul_le_mul_of_nonneg_left hpow_le (by linarith))
      exact hx_le.trans (le_max_right _ _)
  have hx_int : -K ≤ x ∧ x ≤ K :=
    abs_le.mp (by exact_mod_cast hx_bd.trans (Int.le_ceil _))
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  exact ⟨hx_int, hk_lt⟩

/- ## Section 5: O3 Controls -/

private lemma cube_root_two_irrational :
    Irrational ((2 : ℝ) ^ ((1 : ℝ) / 3)) := by
  obtain ⟨_, hdeg⟩ := PiTower.Round8RothIndexTheoremMVar.cube_root_two_isAlgebraic_and_degree
  rintro ⟨q, hq⟩
  let lin : Polynomial ℚ := Polynomial.X - Polynomial.C q
  have hlin_ne : lin ≠ 0 := Polynomial.X_sub_C_ne_zero q
  have hlin_eval : Polynomial.aeval ((2 : ℝ) ^ ((1 : ℝ) / 3)) lin = 0 := by
    simp [lin, hq]
  have hdvd := minpoly.dvd ℚ ((2 : ℝ) ^ ((1 : ℝ) / 3)) hlin_eval
  have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hlin_ne
  rw [hdeg, Polynomial.natDegree_X_sub_C] at hdeg_le
  omega

private lemma o3_cubic_ineq_aux (p d α : ℝ) (hd_ge1 : 1 ≤ d) (hα_pos : 0 < α)
    (hα_pow : α ^ 3 = 2) (hα_le : α ≤ 4 / 3) (hα_sq_le : α ^ 2 ≤ 2)
    (hq : |α - p / d| < 1 / d ^ 2) :
    |p ^ 3 - 2 * d ^ 3| ≤ 6 * max |p| d := by
  have hd_pos : 0 < d := by linarith
  have hd_sq_ge1 : 1 ≤ d ^ 2 := one_le_pow₀ hd_ge1
  have hq_lt1 : |α - p / d| < 1 :=
    hq.trans_le (div_le_one_of_le₀ hd_sq_ge1 (sq_nonneg d))
  have hp_div_le : |p| / d ≤ 7 / 3 := by
    have h1 : |p / d| ≤ α + 1 := by
      have htri : |p / d| = |α - (α - p / d)| := by congr 1; ring
      rw [htri]
      exact (abs_sub α _).trans (by rw [abs_of_pos hα_pos]; linarith)
    rw [abs_div, abs_of_pos hd_pos] at h1
    linarith
  have hdiff_le : |p - α * d| ≤ 1 / d := by
    have hmul : |p - α * d| = d * |α - p / d| := by
      have hid : p - α * d = -(d * (α - p / d)) := by
        field_simp [hd_pos.ne']
        ring
      rw [hid, abs_neg, abs_mul, abs_of_pos hd_pos]
    rw [hmul]
    calc d * |α - p / d| ≤ d * (1 / d ^ 2) := mul_le_mul_of_nonneg_left hq.le hd_pos.le
      _ = 1 / d := by field_simp [hd_pos.ne']
  have hpM : |p| ≤ max |p| d := le_max_left _ _
  have hdM : d ≤ max |p| d := le_max_right _ _
  have hM_nn : 0 ≤ max |p| d := le_trans hd_pos.le hdM
  have hfac : p ^ 3 - 2 * d ^ 3 = (p - α * d) * (p ^ 2 + p * d * α + d ^ 2 * α ^ 2) := by
    calc p ^ 3 - 2 * d ^ 3 = p ^ 3 - α ^ 3 * d ^ 3 := by rw [hα_pow]
      _ = (p - α * d) * (p ^ 2 + p * d * α + d ^ 2 * α ^ 2) := by ring
  have hpoly_bd : |p ^ 2 + p * d * α + d ^ 2 * α ^ 2| ≤
      |p| ^ 2 + |p| * d * α + d ^ 2 * α ^ 2 := by
    have h1 : |p ^ 2 + p * d * α + d ^ 2 * α ^ 2| ≤ |p ^ 2 + p * d * α| + |d ^ 2 * α ^ 2| :=
      abs_add_le _ _
    have h2 : |p ^ 2 + p * d * α| ≤ |p ^ 2| + |p * d * α| := abs_add_le _ _
    have h3 : |p ^ 2| = |p| ^ 2 := abs_pow p 2
    have h4 : |p * d * α| = |p| * d * α := by
      rw [abs_mul, abs_mul, abs_of_pos hd_pos, abs_of_pos hα_pos]
    have h5 : |d ^ 2 * α ^ 2| = d ^ 2 * α ^ 2 := by
      rw [abs_mul, abs_pow, abs_pow, abs_of_pos hd_pos, abs_of_pos hα_pos]
    linarith
  have hmul_poly : |p ^ 3 - 2 * d ^ 3| ≤
      (1 / d) * (|p| ^ 2 + |p| * d * α + d ^ 2 * α ^ 2) := by
    rw [hfac, abs_mul]
    exact mul_le_mul hdiff_le hpoly_bd (abs_nonneg _) (by positivity)
  have hid_sum : (1 / d) * (|p| ^ 2 + |p| * d * α + d ^ 2 * α ^ 2) =
      |p| * (|p| / d) + |p| * α + d * α ^ 2 := by
    field_simp [hd_pos.ne']
  have ht1 : |p| * (|p| / d) ≤ max |p| d * (7 / 3) :=
    mul_le_mul hpM hp_div_le (by positivity) hM_nn
  have ht2 : |p| * α ≤ max |p| d * (4 / 3) :=
    mul_le_mul hpM hα_le hα_pos.le hM_nn
  have ht3 : d * α ^ 2 ≤ max |p| d * 2 :=
    mul_le_mul hdM hα_sq_le (sq_nonneg α) hM_nn
  linarith

/-- O3 sharpness control for `roth_thue_inequality_finite`: at `d = 3` and critical exponent
`κ = d - 2 = 1`, `|x^3 - 2 y^3| ≤ 6 * max |x| |y|` has infinitely many integer solutions. -/
theorem o3_roth_thue_sharp_at_cubic :
    ¬ {p : ℤ × ℤ | |((p.1 ^ 3 - 2 * p.2 ^ 3 : ℤ) : ℝ)| ≤ 6 * max |(p.1 : ℝ)| |(p.2 : ℝ)|}.Finite := by
  let α : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have hα_irr : Irrational α := cube_root_two_irrational
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (by norm_num) _
  have hα_pow : α ^ 3 = 2 := by
    dsimp [α]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hα_le : α ≤ 4 / 3 := by
    by_contra hlt
    have hlt' : (4 / 3 : ℝ) < α := lt_of_not_ge hlt
    have hpow := pow_lt_pow_left₀ hlt' (by norm_num) (by norm_num : 3 ≠ 0)
    rw [hα_pow] at hpow
    norm_num at hpow
  have hα_sq_le : α ^ 2 ≤ 2 := by nlinarith
  let S : Set ℚ := {q : ℚ | |α - (q : ℝ)| < 1 / (q.den : ℝ) ^ 2}
  have hS_inf : S.Infinite := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hα_irr
  let f : ℚ → ℤ × ℤ := fun q => (q.num, (q.den : ℤ))
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ heq
    have hnum : q₁.num = q₂.num := congrArg Prod.fst heq
    have hden : q₁.den = q₂.den := Int.ofNat.inj (congrArg Prod.snd heq)
    exact Rat.ext hnum hden
  have hfin_sub : f '' S ⊆
      {p : ℤ × ℤ | |((p.1 ^ 3 - 2 * p.2 ^ 3 : ℤ) : ℝ)| ≤ 6 * max |(p.1 : ℝ)| |(p.2 : ℝ)|} := by
    rintro _ ⟨q, hq, rfl⟩
    change |α - (q : ℝ)| < 1 / (q.den : ℝ) ^ 2 at hq
    have hd_ge1 : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast Nat.succ_le_of_lt q.pos
    have hq_cast : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
    rw [hq_cast] at hq
    have haux := o3_cubic_ineq_aux (q.num : ℝ) (q.den : ℝ) α hd_ge1 hα_pos hα_pow hα_le hα_sq_le hq
    change |(((q.num : ℤ) ^ 3 - 2 * (q.den : ℤ) ^ 3 : ℤ) : ℝ)| ≤
        6 * max |(q.num : ℝ)| |((q.den : ℤ) : ℝ)|
    have hden_abs : |((q.den : ℤ) : ℝ)| = (q.den : ℝ) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hden_abs]
    simpa using haux
  intro hfin
  exact (hS_inf.image hf_inj.injOn) (hfin.subset hfin_sub)

private lemma thueEval_X_sq_sub_two (x y : ℤ) :
    thueEval (Polynomial.X ^ 2 - 2) x y = x ^ 2 - 2 * y ^ 2 := by
  have hdeg : ((Polynomial.X ^ 2 - 2 : Polynomial ℤ)).natDegree = 2 := by
    simpa using Polynomial.natDegree_X_pow_sub_C (2 : ℤ) (n := 2)
  have hc0 : ((Polynomial.X ^ 2 - 2 : Polynomial ℤ)).coeff 0 = -2 := by simp
  have hc1 : ((Polynomial.X ^ 2 - 2 : Polynomial ℤ)).coeff 1 = 0 := by simp
  have hc2 : ((Polynomial.X ^ 2 - 2 : Polynomial ℤ)).coeff 2 = 1 := by simp
  unfold thueEval
  rw [hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [hc0, hc1, hc2]
  ring

/-- O3 degree-2 control contrasting free `y` against prime-power `y = ℓ ^ k` in
`prime_power_norm_form_finite`: Pell's inequality `|x^2 - 2 y^2| ≤ 1` has infinitely many solutions. -/
theorem o3_pell_degree_two_infinite_control :
    ¬ {p : ℤ × ℤ | |((thueEval (Polynomial.X ^ 2 - 2) p.1 p.2 : ℤ) : ℝ)| ≤ 1}.Finite := by
  have hsub : {p : ℤ × ℤ | p.1 ^ 2 - 2 * p.2 ^ 2 = 1} ⊆
      {p : ℤ × ℤ | |((thueEval (Polynomial.X ^ 2 - 2) p.1 p.2 : ℤ) : ℝ)| ≤ 1} := by
    intro p hp
    change |((thueEval (Polynomial.X ^ 2 - 2) p.1 p.2 : ℤ) : ℝ)| ≤ 1
    rw [thueEval_X_sq_sub_two, hp]
    norm_num
  exact fun hfin => o3_pell_degree_two_infinite (hfin.subset hsub)

/-- The homogenization of `X ^ 3 - 2` is `x ^ 3 - 2 * y ^ 3`. -/
theorem thueEval_X_cube_sub_two (x y : ℤ) :
    thueEval (X ^ 3 - 2 : Polynomial ℤ) x y = x ^ 3 - 2 * y ^ 3 := by
  have hdeg : ((X ^ 3 - 2 : Polynomial ℤ)).natDegree = 3 := by
    simpa using Polynomial.natDegree_X_pow_sub_C (2 : ℤ) (n := 3)
  have hc0 : ((X ^ 3 - 2 : Polynomial ℤ)).coeff 0 = -2 := by simp
  have hc1 : ((X ^ 3 - 2 : Polynomial ℤ)).coeff 1 = 0 := by simp
  have hc2 : ((X ^ 3 - 2 : Polynomial ℤ)).coeff 2 = 0 := by simp
  have hc3 : ((X ^ 3 - 2 : Polynomial ℤ)).coeff 3 = 1 := by simp
  unfold thueEval
  rw [hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hc0, hc1, hc2, hc3]
  ring

/-- O3 control: at `κ = d - 2 = 1` and `c = 6` the set of `roth_thue_inequality_finite`
for `X ^ 3 - 2` is infinite. -/
theorem o3_roth_thue_sharp_at_cubic_thueEval :
    ¬ {p : ℤ × ℤ | |((thueEval (X ^ 3 - 2 : Polynomial ℤ) p.1 p.2 : ℤ) : ℝ)| ≤
      6 * (max |(p.1 : ℝ)| |(p.2 : ℝ)|) ^ (1 : ℝ)}.Finite := by
  have h := o3_roth_thue_sharp_at_cubic
  simpa only [thueEval_X_cube_sub_two, Real.rpow_one] using h

end

end PiTower.Round8RothThueAndPrimePowerNorm
