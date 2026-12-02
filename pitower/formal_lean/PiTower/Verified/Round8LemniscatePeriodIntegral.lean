import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Order.IntermediateValue
import PiTower.Verified.Round8BetaIntegralsAndGammaQuarter
import PiTower.Verified.Round8EllipticValenceAndComplexMultiplication
import PiTower.Verified.Round8SchneiderEllipticExponential
import PiTower.Verified.Round8SchneiderEllipticFoundation
import PiTower.Verified.Round8SchneiderLatticePeriods
import PiTower.Verified.Round8WeierstrassDifferentialRing

/-
# Lemniscate Period Integral and Transcendence

Formalizes the square-lattice Weierstrass elliptic curve `g₂ = 4, g₃ = 0` with real period
`ϖ = 2 ∫₀¹ dt / √(1 - t⁴)`, real-valuedness of `℘` on `ℝ`, transcendence of the lemniscate
integral and of `π` divided by it via Schneider's theorem, and O3 numerical and necessity controls.
-/

namespace PiTower.Round8LemniscatePeriodIntegral

open Complex Real Filter Topology MeasureTheory Set
open scoped Interval
open PiTower.Round8SchneiderEllipticFoundation
  (omega1_ne_zero weierstrassP_half_omega1_cubic derivWeierstrassP_half_omega1)
open PiTower.Round8SchneiderLatticePeriods
  (squarePeriodPair squarePeriodPair_g3_eq_zero
   schneider_all_nonzero_lattice_periods_transcendental)
open PiTower.Round8EllipticValenceAndComplexMultiplication
  (exists_periodPair_homothety half_period_values_distinct o3_square_lattice_cm_identity
   derivWeierstrassP_eq_zero_iff)
open PiTower.Round8WeierstrassDifferentialRing
  (hasDerivAt_weierstrassP hasDerivAt_derivWeierstrassP)
open PiTower.Round8SchneiderEllipticExponential
  (transcendental_pi_div_lattice_point)

private lemma star_mem_lattice (L : PeriodPair) (ϖ : ℝ) (hω₁ : L.ω₁ = (ϖ : ℂ))
    (hω₂ : L.ω₂ = Complex.I * L.ω₁) {l : ℂ} (hl : l ∈ L.lattice) : star l ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hl
  refine PeriodPair.mem_lattice.mpr ⟨m, -n, ?_⟩
  rw [hω₂, hω₁]
  simp only [Complex.star_def, map_add, map_mul, map_intCast, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private noncomputable def conjLatticeEquiv (L : PeriodPair) (ϖ : ℝ) (hω₁ : L.ω₁ = (ϖ : ℂ))
    (hω₂ : L.ω₂ = Complex.I * L.ω₁) : L.lattice ≃ L.lattice where
  toFun l := ⟨star (l : ℂ), star_mem_lattice L ϖ hω₁ hω₂ l.2⟩
  invFun l := ⟨star (l : ℂ), star_mem_lattice L ϖ hω₁ hω₂ l.2⟩
  left_inv l := Subtype.ext (star_star (l : ℂ))
  right_inv l := Subtype.ext (star_star (l : ℂ))

/-- For a square lattice with positive real first period `ω₁ = ϖ` and `ω₂ = i * ω₁`,
the Weierstrass function `℘` is real-valued on `ℝ`. -/
theorem weierstrassP_ofReal_im_eq_zero :
    ∀ L : PeriodPair, (∃ ϖ : ℝ, 0 < ϖ ∧ L.ω₁ = (ϖ : ℂ)) → L.ω₂ = Complex.I * L.ω₁ → ∀ x : ℝ, (PeriodPair.weierstrassP L (x : ℂ)).im = 0 := by
  rintro L ⟨ϖ, -, hω₁⟩ hω₂ x
  have hstar : star (PeriodPair.weierstrassP L (x : ℂ)) = PeriodPair.weierstrassP L (x : ℂ) := by
    unfold PeriodPair.weierstrassP
    rw [tsum_star, ← (conjLatticeEquiv L ϖ hω₁ hω₂).tsum_eq]
    refine tsum_congr fun l => ?_
    simp only [conjLatticeEquiv, Equiv.coe_fn_mk, Complex.star_def, map_sub, map_div₀, map_one,
      map_pow, Complex.conj_ofReal, Complex.conj_conj]
  have him := congrArg Complex.im hstar
  rw [Complex.star_def, Complex.conj_im] at him
  linarith

private lemma derivWeierstrassP_ofReal_im_eq_zero (L : PeriodPair) (ϖ : ℝ)
    (hω₁ : L.ω₁ = (ϖ : ℂ)) (hω₂ : L.ω₂ = Complex.I * L.ω₁) (x : ℝ) :
    (PeriodPair.derivWeierstrassP L (x : ℂ)).im = 0 := by
  have hstar :
      star (PeriodPair.derivWeierstrassP L (x : ℂ)) = PeriodPair.derivWeierstrassP L (x : ℂ) := by
    unfold PeriodPair.derivWeierstrassP
    rw [star_neg, tsum_star, neg_inj, ← (conjLatticeEquiv L ϖ hω₁ hω₂).tsum_eq]
    refine tsum_congr fun l => ?_
    simp only [conjLatticeEquiv, Equiv.coe_fn_mk, Complex.star_def, map_div₀, map_ofNat,
      map_pow, map_sub, Complex.conj_ofReal, Complex.conj_conj]
  have him := congrArg Complex.im hstar
  rw [Complex.star_def, Complex.conj_im] at him
  linarith

/-- There exists a square period lattice with `g₂ = 4`, `g₃ = 0`, positive real first period `ϖ`,
and second period `i * ϖ`. -/
theorem exists_periodPair_g2_four_g3_zero_real :
    ∃ L : PeriodPair, L.g₂ = 4 ∧ L.g₃ = 0 ∧ (∃ ϖ : ℝ, 0 < ϖ ∧ L.ω₁ = (ϖ : ℂ)) ∧ L.ω₂ = Complex.I * L.ω₁ := by
  let e₁ : ℂ := PeriodPair.weierstrassP squarePeriodPair (squarePeriodPair.ω₁ / 2)
  have hw1 : squarePeriodPair.ω₁ / 2 = ((1 / 2 : ℝ) : ℂ) := by
    simp [squarePeriodPair]
  have hw2 : squarePeriodPair.ω₂ / 2 = Complex.I * ((1 / 2 : ℝ) : ℂ) := by
    simp [squarePeriodPair, div_eq_mul_inv]
  have he₁_im : e₁.im = 0 := by
    dsimp [e₁]
    rw [hw1]
    exact weierstrassP_ofReal_im_eq_zero squarePeriodPair ⟨1, zero_lt_one, rfl⟩
      (by simp [squarePeriodPair]) (1 / 2 : ℝ)
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    have hdist := (half_period_values_distinct squarePeriodPair).1
    have hcm := o3_square_lattice_cm_identity (1 / 2 : ℂ)
    have he2 : PeriodPair.weierstrassP squarePeriodPair (squarePeriodPair.ω₂ / 2) = -e₁ := by
      dsimp [e₁]
      rw [hw1, hw2]
      simpa using hcm
    apply hdist
    change e₁ = PeriodPair.weierstrassP squarePeriodPair (squarePeriodPair.ω₂ / 2)
    rw [he2, h0, neg_zero]
  have hcub := weierstrassP_half_omega1_cubic squarePeriodPair
  rw [squarePeriodPair_g3_eq_zero, sub_zero] at hcub
  have hg₂_eq : squarePeriodPair.g₂ = 4 * e₁ ^ 2 := by
    have hfac : e₁ * (4 * e₁ ^ 2 - squarePeriodPair.g₂) = 0 := by
      dsimp [e₁]
      linear_combination hcub
    have hsub : 4 * e₁ ^ 2 - squarePeriodPair.g₂ = 0 :=
      (mul_eq_zero.mp hfac).resolve_left he₁_ne
    linear_combination -hsub
  have he₁_coe : (e₁.re : ℂ) = e₁ := Complex.ext rfl he₁_im.symm
  have he₁_re_ne : e₁.re ≠ 0 := by
    intro h0
    apply he₁_ne
    rw [← he₁_coe, h0, Complex.ofReal_zero]
  let ϖ : ℝ := Real.sqrt |e₁.re|
  have hϖ_pos : 0 < ϖ := Real.sqrt_pos.mpr (abs_pos.mpr he₁_re_ne)
  have hϖ_pow4 : ϖ ^ 4 = e₁.re ^ 2 := by
    have hsq : ϖ ^ 2 = |e₁.re| := Real.sq_sqrt (abs_nonneg _)
    calc
      ϖ ^ 4 = (ϖ ^ 2) ^ 2 := by ring
      _ = |e₁.re| ^ 2 := by rw [hsq]
      _ = e₁.re ^ 2 := sq_abs _
  have hϖC_pow4 : (ϖ : ℂ) ^ 4 = e₁ ^ 2 := by
    rw [← Complex.ofReal_pow, hϖ_pow4, Complex.ofReal_pow, he₁_coe]
  obtain ⟨L, hL1, hL2, hLg2, hLg3, -⟩ :=
    exists_periodPair_homothety squarePeriodPair (ϖ : ℂ) (Complex.ofReal_ne_zero.mpr hϖ_pos.ne')
  refine ⟨L, ?_, ?_, ⟨ϖ, hϖ_pos, ?_⟩, ?_⟩
  · rw [hLg2, hg₂_eq, hϖC_pow4]
    field_simp
  · rw [hLg3, squarePeriodPair_g3_eq_zero, zero_div]
  · simpa [squarePeriodPair] using hL1
  · rw [hL1, hL2]
    simp only [squarePeriodPair, mul_one]
    ring

private lemma ofReal_notMem_lattice_Ioo (L : PeriodPair) (ϖ : ℝ) (hϖ : 0 < ϖ)
    (hω₁ : L.ω₁ = (ϖ : ℂ)) (hω₂ : L.ω₂ = Complex.I * L.ω₁) {x : ℝ} (hx : x ∈ Ioo 0 ϖ) :
    (x : ℂ) ∉ L.lattice := by
  intro hmem
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hmem
  have him : ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂).im = (x : ℂ).im := congrArg Complex.im hmn
  rw [hω₂, hω₁] at him
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.ofReal_im, mul_zero,
    Complex.intCast_im, Complex.ofReal_re, zero_mul, add_zero, Complex.I_re, Complex.I_im,
    one_mul, zero_add] at him
  have hn : n = 0 := by
    have : (n : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right hϖ.ne'
    exact_mod_cast this
  have hre : ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂).re = (x : ℂ).re := congrArg Complex.re hmn
  rw [hn, hω₁] at hre
  simp only [Int.cast_zero, zero_mul, add_zero, Complex.mul_re, Complex.intCast_re,
    Complex.ofReal_re, Complex.intCast_im, Complex.ofReal_im, mul_zero, sub_zero] at hre
  have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith [hx.1]
  have hm_lt : (m : ℝ) < 1 := by nlinarith [hx.2]
  have hm1 : (0 : ℤ) < m := by exact_mod_cast hm_pos
  have hm2 : m < 1 := by exact_mod_cast hm_lt
  omega

private lemma ofReal_notMem_lattice_Ioc_half (L : PeriodPair) (ϖ : ℝ) (hϖ : 0 < ϖ)
    (hω₁ : L.ω₁ = (ϖ : ℂ)) (hω₂ : L.ω₂ = Complex.I * L.ω₁) {x : ℝ}
    (hx : x ∈ Ioc 0 (ϖ / 2)) : (x : ℂ) ∉ L.lattice :=
  ofReal_notMem_lattice_Ioo L ϖ hϖ hω₁ hω₂ ⟨hx.1, lt_of_le_of_lt hx.2 (half_lt_self hϖ)⟩

private lemma derivWeierstrassP_re_ne_zero_Ioo (L : PeriodPair) (ϖ : ℝ) (hϖ : 0 < ϖ)
    (hω₁ : L.ω₁ = (ϖ : ℂ)) (hω₂ : L.ω₂ = Complex.I * L.ω₁) {x : ℝ}
    (hx : x ∈ Ioo 0 (ϖ / 2)) : (PeriodPair.derivWeierstrassP L (x : ℂ)).re ≠ 0 := by
  have hx_not := ofReal_notMem_lattice_Ioc_half L ϖ hϖ hω₁ hω₂ ⟨hx.1, hx.2.le⟩
  have h2x_not : (2 : ℂ) * (x : ℂ) ∉ L.lattice := by
    have h2x_mem : 2 * x ∈ Ioo 0 ϖ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hcast : (2 : ℂ) * (x : ℂ) = ((2 * x : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    exact ofReal_notMem_lattice_Ioo L ϖ hϖ hω₁ hω₂ h2x_mem
  have hne : PeriodPair.derivWeierstrassP L (x : ℂ) ≠ 0 :=
    (derivWeierstrassP_eq_zero_iff L (x : ℂ) hx_not).not.mpr h2x_not
  have him := derivWeierstrassP_ofReal_im_eq_zero L ϖ hω₁ hω₂ x
  intro hre
  apply hne
  exact Complex.ext hre him

private lemma real_ode_Ioc_half (L : PeriodPair) (hg₂ : L.g₂ = 4) (hg₃ : L.g₃ = 0)
    (ϖ : ℝ) (hϖ : 0 < ϖ) (hω₁ : L.ω₁ = (ϖ : ℂ)) (hω₂ : L.ω₂ = Complex.I * L.ω₁) {x : ℝ}
    (hx : x ∈ Ioc 0 (ϖ / 2)) :
    (PeriodPair.derivWeierstrassP L (x : ℂ)).re ^ 2 =
      4 * (PeriodPair.weierstrassP L (x : ℂ)).re ^ 3 -
        4 * (PeriodPair.weierstrassP L (x : ℂ)).re := by
  have hx_not := ofReal_notMem_lattice_Ioc_half L ϖ hϖ hω₁ hω₂ hx
  have hsq := L.derivWeierstrassP_sq (x : ℂ) hx_not
  rw [hg₂, hg₃, sub_zero] at hsq
  have hp_im := weierstrassP_ofReal_im_eq_zero L ⟨ϖ, hϖ, hω₁⟩ hω₂ x
  have hq_im := derivWeierstrassP_ofReal_im_eq_zero L ϖ hω₁ hω₂ x
  have hp_coe : ((PeriodPair.weierstrassP L (x : ℂ)).re : ℂ) = PeriodPair.weierstrassP L (x : ℂ) :=
    Complex.ext rfl hp_im.symm
  have hq_coe :
      ((PeriodPair.derivWeierstrassP L (x : ℂ)).re : ℂ) = PeriodPair.derivWeierstrassP L (x : ℂ) :=
    Complex.ext rfl hq_im.symm
  rw [← hp_coe, ← hq_coe] at hsq
  exact_mod_cast hsq

private lemma weierstrassP_re_eq_except_add_inv_sq (L : PeriodPair) (x : ℝ) :
    (PeriodPair.weierstrassP L (x : ℂ)).re =
      (L.weierstrassPExcept 0 (x : ℂ)).re + 1 / x ^ 2 := by
  have h := L.weierstrassPExcept_add (0 : L.lattice) (x : ℂ)
  have hc := congrArg Complex.re h
  simp only [ZeroMemClass.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, Complex.add_re] at hc
  have h1 : (1 / (x : ℂ) ^ 2).re = 1 / x ^ 2 := by
    rw [show (1 / (x : ℂ) ^ 2) = ((1 / x ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  linarith [hc, h1]

private lemma derivWeierstrassP_re_eq_except_sub_two_div_cube (L : PeriodPair) (x : ℝ) :
    (PeriodPair.derivWeierstrassP L (x : ℂ)).re =
      (L.derivWeierstrassPExcept 0 (x : ℂ)).re - 2 / x ^ 3 := by
  have h := L.derivWeierstrassPExcept_sub (0 : L.lattice) (x : ℂ)
  have hc := congrArg Complex.re h
  simp only [ZeroMemClass.coe_zero, sub_zero, Complex.sub_re] at hc
  have h2 : (2 / (x : ℂ) ^ 3).re = 2 / x ^ 3 := by
    rw [show (2 / (x : ℂ) ^ 3) = ((2 / x ^ 3 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  linarith [hc, h2]

private lemma continuousAt_re_weierstrassPExcept_zero (L : PeriodPair) :
    ContinuousAt (fun y : ℝ => (L.weierstrassPExcept 0 (y : ℂ)).re) 0 := by
  have hc : ContinuousAt (fun z : ℂ => (L.weierstrassPExcept 0 z).re) ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]
    exact Complex.continuous_re.continuousAt.comp (L.analyticAt_weierstrassPExcept 0).continuousAt
  exact hc.comp Complex.continuous_ofReal.continuousAt

private lemma continuousAt_re_derivWeierstrassPExcept_zero (L : PeriodPair) :
    ContinuousAt (fun y : ℝ => (L.derivWeierstrassPExcept 0 (y : ℂ)).re) 0 := by
  have hc : ContinuousAt (fun z : ℂ => (L.derivWeierstrassPExcept 0 z).re) ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]
    exact Complex.continuous_re.continuousAt.comp
      (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  exact hc.comp Complex.continuous_ofReal.continuousAt

private lemma derivWeierstrassP_re_neg_Ioo (L : PeriodPair) (ϖ : ℝ) (hϖ : 0 < ϖ)
    (hω₁ : L.ω₁ = (ϖ : ℂ)) (hω₂ : L.ω₂ = Complex.I * L.ω₁) {x : ℝ}
    (hx : x ∈ Ioo 0 (ϖ / 2)) : (PeriodPair.derivWeierstrassP L (x : ℂ)).re < 0 := by
  let q : ℝ → ℝ := fun y => (PeriodPair.derivWeierstrassP L (y : ℂ)).re
  change q x < 0
  have hval0 : (L.derivWeierstrassPExcept 0 ((0 : ℝ) : ℂ)).re = 0 := by
    simp [L.derivWeierstrassPExcept_zero_zero]
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (continuousAt_re_derivWeierstrassPExcept_zero L) 1 zero_lt_one
  let x₀ : ℝ := min (δ / 2) (min (ϖ / 4) 1)
  have hx₀_pos : 0 < x₀ := lt_min (half_pos hδ_pos) (lt_min (by linarith) zero_lt_one)
  have hx₀_mem : x₀ ∈ Ioo 0 (ϖ / 2) :=
    ⟨hx₀_pos, lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt (min_le_left _ _) (by linarith))⟩
  have hx₀_lt_δ : dist x₀ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx₀_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hexc_lt : (L.derivWeierstrassPExcept 0 (x₀ : ℂ)).re < 1 := by
    have hball := hδ hx₀_lt_δ
    rw [hval0, Real.dist_eq, sub_zero] at hball
    exact (abs_lt.mp hball).2
  have hx₀_le1 : x₀ ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hx₀_cube : x₀ ^ 3 ≤ 1 := by nlinarith [sq_nonneg x₀]
  have hdiv_ge : 2 ≤ 2 / x₀ ^ 3 := by
    rw [le_div_iff₀ (pow_pos hx₀_pos 3)]
    linarith
  have hqx₀ : q x₀ < 0 := by
    dsimp [q]
    rw [derivWeierstrassP_re_eq_except_sub_two_div_cube L x₀]
    linarith
  have hcont_Ioo : ∀ y ∈ Ioo 0 (ϖ / 2), ContinuousAt q y := by
    intro y hy
    have hy_not := ofReal_notMem_lattice_Ioc_half L ϖ hϖ hω₁ hω₂ ⟨hy.1, hy.2.le⟩
    exact (hasDerivAt_derivWeierstrassP L (y : ℂ) hy_not).real_of_complex.continuousAt
  by_contra hnot
  have hqx_nonneg : 0 ≤ q x := not_lt.mp hnot
  rcases le_total x₀ x with hle | hle
  · have hsub : Icc x₀ x ⊆ Ioo 0 (ϖ / 2) := fun y hy =>
      ⟨lt_of_lt_of_le hx₀_pos hy.1, lt_of_le_of_lt hy.2 hx.2⟩
    have hcont_Icc : ContinuousOn q (Icc x₀ x) := fun y hy =>
      (hcont_Ioo y (hsub hy)).continuousWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ :=
      intermediate_value_Icc hle hcont_Icc ⟨hqx₀.le, hqx_nonneg⟩
    exact derivWeierstrassP_re_ne_zero_Ioo L ϖ hϖ hω₁ hω₂ (hsub hc_mem) hc_eq
  · have hsub : Icc x x₀ ⊆ Ioo 0 (ϖ / 2) := fun y hy =>
      ⟨lt_of_lt_of_le hx.1 hy.1, lt_of_le_of_lt hy.2 hx₀_mem.2⟩
    have hcont_Icc : ContinuousOn q (Icc x x₀) := fun y hy =>
      (hcont_Ioo y (hsub hy)).continuousWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ :=
      intermediate_value_Icc' hle hcont_Icc ⟨hqx₀.le, hqx_nonneg⟩
    exact derivWeierstrassP_re_ne_zero_Ioo L ϖ hϖ hω₁ hω₂ (hsub hc_mem) hc_eq

private lemma weierstrassP_re_gt_one_Ioo (L : PeriodPair) (hg₂ : L.g₂ = 4) (hg₃ : L.g₃ = 0)
    (ϖ : ℝ) (hϖ : 0 < ϖ) (hω₁ : L.ω₁ = (ϖ : ℂ)) (hω₂ : L.ω₂ = Complex.I * L.ω₁) {x : ℝ}
    (hx : x ∈ Ioo 0 (ϖ / 2)) : 1 < (PeriodPair.weierstrassP L (x : ℂ)).re := by
  let p : ℝ → ℝ := fun y => (PeriodPair.weierstrassP L (y : ℂ)).re
  change 1 < p x
  have hp_ne_one : ∀ y ∈ Ioo 0 (ϖ / 2), p y ≠ 1 := by
    intro y hy hpy
    have hode := real_ode_Ioc_half L hg₂ hg₃ ϖ hϖ hω₁ hω₂ ⟨hy.1, hy.2.le⟩
    change (PeriodPair.derivWeierstrassP L (y : ℂ)).re ^ 2 = 4 * p y ^ 3 - 4 * p y at hode
    rw [hpy] at hode
    have hq0 : (PeriodPair.derivWeierstrassP L (y : ℂ)).re = 0 := by nlinarith
    exact derivWeierstrassP_re_ne_zero_Ioo L ϖ hϖ hω₁ hω₂ hy hq0
  have hval0 : (L.weierstrassPExcept 0 ((0 : ℝ) : ℂ)).re = 0 := by
    simp [L.weierstrassPExcept_zero 0]
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (continuousAt_re_weierstrassPExcept_zero L) 1 zero_lt_one
  let x₀ : ℝ := min (δ / 2) (min (ϖ / 4) (1 / 2))
  have hx₀_pos : 0 < x₀ := lt_min (half_pos hδ_pos) (lt_min (by linarith) (by norm_num))
  have hx₀_mem : x₀ ∈ Ioo 0 (ϖ / 2) :=
    ⟨hx₀_pos, lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt (min_le_left _ _) (by linarith))⟩
  have hx₀_lt_δ : dist x₀ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx₀_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hexc_gt : -1 < (L.weierstrassPExcept 0 (x₀ : ℂ)).re := by
    have hball := hδ hx₀_lt_δ
    rw [hval0, Real.dist_eq, sub_zero] at hball
    exact (abs_lt.mp hball).1
  have hx₀_le : x₀ ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hx₀_sq : x₀ ^ 2 ≤ 1 / 4 := by nlinarith
  have hdiv_ge : 4 ≤ 1 / x₀ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hx₀_pos)]
    linarith
  have hpx₀ : 1 < p x₀ := by
    dsimp [p]
    rw [weierstrassP_re_eq_except_add_inv_sq L x₀]
    linarith
  have hcont_Ioo : ∀ y ∈ Ioo 0 (ϖ / 2), ContinuousAt p y := by
    intro y hy
    have hy_not := ofReal_notMem_lattice_Ioc_half L ϖ hϖ hω₁ hω₂ ⟨hy.1, hy.2.le⟩
    exact (hasDerivAt_weierstrassP L hy_not).real_of_complex.continuousAt
  by_contra hnot
  have hpx_le : p x ≤ 1 := not_lt.mp hnot
  rcases le_total x₀ x with hle | hle
  · have hsub : Icc x₀ x ⊆ Ioo 0 (ϖ / 2) := fun y hy =>
      ⟨lt_of_lt_of_le hx₀_pos hy.1, lt_of_le_of_lt hy.2 hx.2⟩
    have hcont_Icc : ContinuousOn p (Icc x₀ x) := fun y hy =>
      (hcont_Ioo y (hsub hy)).continuousWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ :=
      intermediate_value_Icc' hle hcont_Icc ⟨hpx_le, hpx₀.le⟩
    exact hp_ne_one c (hsub hc_mem) hc_eq
  · have hsub : Icc x x₀ ⊆ Ioo 0 (ϖ / 2) := fun y hy =>
      ⟨lt_of_lt_of_le hx.1 hy.1, lt_of_le_of_lt hy.2 hx₀_mem.2⟩
    have hcont_Icc : ContinuousOn p (Icc x x₀) := fun y hy =>
      (hcont_Ioo y (hsub hy)).continuousWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ :=
      intermediate_value_Icc hle hcont_Icc ⟨hpx_le, hpx₀.le⟩
    exact hp_ne_one c (hsub hc_mem) hc_eq

private lemma weierstrassP_re_half_omega1_eq_one (L : PeriodPair) (hg₂ : L.g₂ = 4) (hg₃ : L.g₃ = 0)
    (ϖ : ℝ) (hϖ : 0 < ϖ) (hω₁ : L.ω₁ = (ϖ : ℂ)) (hω₂ : L.ω₂ = Complex.I * L.ω₁) :
    (PeriodPair.weierstrassP L ((ϖ / 2 : ℝ) : ℂ)).re = 1 := by
  let p : ℝ → ℝ := fun y => (PeriodPair.weierstrassP L (y : ℂ)).re
  change p (ϖ / 2) = 1
  have hhalf_mem : ϖ / 2 ∈ Ioc 0 (ϖ / 2) := ⟨half_pos hϖ, le_rfl⟩
  have hcont : ContinuousAt p (ϖ / 2) :=
    (hasDerivAt_weierstrassP L (ofReal_notMem_lattice_Ioc_half L ϖ hϖ hω₁ hω₂ hhalf_mem)).real_of_complex.continuousAt
  have hge1 : 1 ≤ p (ϖ / 2) := by
    refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (ϖ / 2)))) ?_
    filter_upwards [Ioo_mem_nhdsLT (half_pos hϖ)] with y hy
    exact (weierstrassP_re_gt_one_Ioo L hg₂ hg₃ ϖ hϖ hω₁ hω₂ hy).le
  have hq0 : (PeriodPair.derivWeierstrassP L ((ϖ / 2 : ℝ) : ℂ)).re = 0 := by
    have hcoe : ((ϖ / 2 : ℝ) : ℂ) = L.ω₁ / 2 := by
      rw [hω₁]
      push_cast
      ring
    rw [hcoe, derivWeierstrassP_half_omega1 L, Complex.zero_re]
  have hode := real_ode_Ioc_half L hg₂ hg₃ ϖ hϖ hω₁ hω₂ hhalf_mem
  change (PeriodPair.derivWeierstrassP L ((ϖ / 2 : ℝ) : ℂ)).re ^ 2 = 4 * p (ϖ / 2) ^ 3 - 4 * p (ϖ / 2) at hode
  rw [hq0, zero_pow (by decide : 2 ≠ 0)] at hode
  have h1_pos : 0 < 4 * p (ϖ / 2) * (p (ϖ / 2) + 1) :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hprod : (4 * p (ϖ / 2) * (p (ϖ / 2) + 1)) * (p (ϖ / 2) - 1) = 0 := by
    linear_combination -hode
  have hsub : p (ϖ / 2) - 1 = 0 := (mul_eq_zero.mp hprod).resolve_left h1_pos.ne'
  linarith

private noncomputable def lemSubFn (L : PeriodPair) (x : ℝ) : ℝ :=
  if x = 0 then 0 else 1 / Real.sqrt (PeriodPair.weierstrassP L (x : ℂ)).re

private lemma lemSubFn_zero (L : PeriodPair) : lemSubFn L 0 = 0 := by
  simp [lemSubFn]

private lemma lemSubFn_of_pos (L : PeriodPair) {x : ℝ} (hx : 0 < x) :
    lemSubFn L x = 1 / Real.sqrt (PeriodPair.weierstrassP L (x : ℂ)).re := by
  simp [lemSubFn, hx.ne']

private noncomputable def lemSubDeriv (L : PeriodPair) (x : ℝ) : ℝ :=
  Real.sqrt (1 - lemSubFn L x ^ 4)

private lemma lemniscate_sub_data (L : PeriodPair) (hg₂ : L.g₂ = 4) (hg₃ : L.g₃ = 0)
    (ϖ : ℝ) (hϖ : 0 < ϖ) (hω₁ : L.ω₁ = (ϖ : ℂ)) (hω₂ : L.ω₂ = Complex.I * L.ω₁) :
    ContinuousOn (lemSubFn L) [[0, ϖ / 2]] ∧
      (∀ x ∈ Ioo (min 0 (ϖ / 2)) (max 0 (ϖ / 2)), HasDerivAt (lemSubFn L) (lemSubDeriv L x) x) ∧
      (∀ x ∈ Ioo (min 0 (ϖ / 2)) (max 0 (ϖ / 2)), 0 ≤ lemSubDeriv L x) ∧
      (∀ x ∈ Ioo 0 (ϖ / 2), (1 / Real.sqrt (1 - lemSubFn L x ^ 4)) * lemSubDeriv L x = 1) ∧
      lemSubFn L 0 = 0 ∧ lemSubFn L (ϖ / 2) = 1 := by
  have hhalf_pos : 0 < ϖ / 2 := half_pos hϖ
  have hp_ge1 : ∀ x ∈ Ioc 0 (ϖ / 2), 1 ≤ (PeriodPair.weierstrassP L (x : ℂ)).re := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · exact (weierstrassP_re_half_omega1_eq_one L hg₂ hg₃ ϖ hϖ hω₁ hω₂).ge
    · exact (weierstrassP_re_gt_one_Ioo L hg₂ hg₃ ϖ hϖ hω₁ hω₂ ⟨hx.1, hlt⟩).le
  have hcont : ContinuousOn (lemSubFn L) [[0, ϖ / 2]] := by
    rw [uIcc_of_le hhalf_pos.le]
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hval0 : (L.weierstrassPExcept 0 ((0 : ℝ) : ℂ)).re = 0 := by
        simp [L.weierstrassPExcept_zero 0]
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
        Metric.continuousAt_iff.mp (continuousAt_re_weierstrassPExcept_zero L) 1 zero_lt_one
      let M : ℝ := 1 / ε ^ 2 + 2
      have hM_pos : 0 < M := by positivity
      let δ : ℝ := min δ₁ (1 / Real.sqrt M)
      have hδ_pos : 0 < δ := lt_min hδ₁_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hM_pos))
      refine ⟨δ, hδ_pos, fun y hy hyd => ?_⟩
      rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
      · simpa using hε
      · have hy_lt_δ : y < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos] at hyd
          exact hyd
        have hy_lt_δ₁ : dist y 0 < δ₁ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos]
          exact lt_of_lt_of_le hy_lt_δ (min_le_left _ _)
        have hexc_gt : -1 < (L.weierstrassPExcept 0 (y : ℂ)).re := by
          have hball := hδ₁ hy_lt_δ₁
          rw [hval0, Real.dist_eq, sub_zero] at hball
          exact (abs_lt.mp hball).1
        have hy_lt_sqrt : y < 1 / Real.sqrt M := lt_of_lt_of_le hy_lt_δ (min_le_right _ _)
        have hy_mul : y * Real.sqrt M < 1 := (lt_div_iff₀ (Real.sqrt_pos.mpr hM_pos)).mp hy_lt_sqrt
        have hy_sq_mul : y ^ 2 * M < 1 := by
          have hsq : (y * Real.sqrt M) ^ 2 < 1 ^ 2 :=
            sq_lt_sq' (by nlinarith [Real.sqrt_nonneg M]) hy_mul
          rw [mul_pow, Real.sq_sqrt hM_pos.le, one_pow] at hsq
          exact hsq
        have hinv_gt : M < 1 / y ^ 2 := by
          rw [lt_div_iff₀ (sq_pos_of_pos hy_pos)]
          linarith
        have hp_gt : (1 / ε) ^ 2 < (PeriodPair.weierstrassP L (y : ℂ)).re := by
          rw [weierstrassP_re_eq_except_add_inv_sq L y]
          have h1e : (1 / ε) ^ 2 = 1 / ε ^ 2 := by ring
          linarith
        have hsqrt_gt : 1 / ε < Real.sqrt (PeriodPair.weierstrassP L (y : ℂ)).re := by
          have h1 : 1 / ε = Real.sqrt ((1 / ε) ^ 2) := (Real.sqrt_sq (one_div_pos.mpr hε).le).symm
          rw [h1]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) hp_gt
        have hsqrt_pos : 0 < Real.sqrt (PeriodPair.weierstrassP L (y : ℂ)).re :=
          lt_trans (one_div_pos.mpr hε) hsqrt_gt
        have hfy_pos : 0 < lemSubFn L y := by
          rw [lemSubFn_of_pos L hy_pos]
          exact one_div_pos.mpr hsqrt_pos
        have hfy_lt : lemSubFn L y < ε := by
          rw [lemSubFn_of_pos L hy_pos, div_lt_iff₀ hsqrt_pos]
          have hmul1 : 1 < Real.sqrt (PeriodPair.weierstrassP L (y : ℂ)).re * ε :=
            (div_lt_iff₀ hε).mp hsqrt_gt
          linarith
        rw [lemSubFn_zero, Real.dist_eq, sub_zero, abs_of_pos hfy_pos]
        exact hfy_lt
    · have hx_not := ofReal_notMem_lattice_Ioc_half L ϖ hϖ hω₁ hω₂ ⟨hx_pos, hx.2⟩
      have hp_cont : ContinuousAt (fun y : ℝ => (PeriodPair.weierstrassP L (y : ℂ)).re) x :=
        (hasDerivAt_weierstrassP L hx_not).real_of_complex.continuousAt
      have hp_pos : 0 < (PeriodPair.weierstrassP L (x : ℂ)).re :=
        lt_of_lt_of_le zero_lt_one (hp_ge1 x ⟨hx_pos, hx.2⟩)
      have hsqrt_ne : Real.sqrt (PeriodPair.weierstrassP L (x : ℂ)).re ≠ 0 :=
        (Real.sqrt_pos.mpr hp_pos).ne'
      have hrat_cont :
          ContinuousAt (fun y : ℝ => 1 / Real.sqrt (PeriodPair.weierstrassP L (y : ℂ)).re) x :=
        continuousAt_const.div (hp_cont.sqrt) hsqrt_ne
      have hev : lemSubFn L =ᶠ[𝓝 x] fun y : ℝ =>
          1 / Real.sqrt (PeriodPair.weierstrassP L (y : ℂ)).re := by
        filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hx_pos] with y hy
        exact lemSubFn_of_pos L hy
      exact (hrat_cont.congr hev.symm).continuousWithinAt
  have hderiv : ∀ x ∈ Ioo (min 0 (ϖ / 2)) (max 0 (ϖ / 2)),
      HasDerivAt (lemSubFn L) (lemSubDeriv L x) x := by
    intro x hx
    rw [min_eq_left hhalf_pos.le, max_eq_right hhalf_pos.le] at hx
    have hx_not := ofReal_notMem_lattice_Ioc_half L ϖ hϖ hω₁ hω₂ ⟨hx.1, hx.2.le⟩
    have hp_deriv :
        HasDerivAt (fun y : ℝ => (PeriodPair.weierstrassP L (y : ℂ)).re)
          (PeriodPair.derivWeierstrassP L (x : ℂ)).re x :=
      (hasDerivAt_weierstrassP L hx_not).real_of_complex
    have hp_gt : 1 < (PeriodPair.weierstrassP L (x : ℂ)).re :=
      weierstrassP_re_gt_one_Ioo L hg₂ hg₃ ϖ hϖ hω₁ hω₂ hx
    have hp_pos : 0 < (PeriodPair.weierstrassP L (x : ℂ)).re := lt_trans zero_lt_one hp_gt
    have hsqrt_pos : 0 < Real.sqrt (PeriodPair.weierstrassP L (x : ℂ)).re := Real.sqrt_pos.mpr hp_pos
    have hinv_deriv := (hp_deriv.sqrt hp_pos.ne').inv hsqrt_pos.ne'
    have hev : lemSubFn L =ᶠ[𝓝 x] fun y : ℝ =>
        (Real.sqrt (PeriodPair.weierstrassP L (y : ℂ)).re)⁻¹ := by
      filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hx.1] with y hy
      rw [lemSubFn_of_pos L hy, one_div]
    have hder_eq :
        -((PeriodPair.derivWeierstrassP L (x : ℂ)).re /
            (2 * Real.sqrt (PeriodPair.weierstrassP L (x : ℂ)).re)) /
          Real.sqrt (PeriodPair.weierstrassP L (x : ℂ)).re ^ 2 = lemSubDeriv L x := by
      let pval := (PeriodPair.weierstrassP L (x : ℂ)).re
      let qval := (PeriodPair.derivWeierstrassP L (x : ℂ)).re
      change -(qval / (2 * Real.sqrt pval)) / Real.sqrt pval ^ 2 = lemSubDeriv L x
      have hq_neg : qval < 0 := derivWeierstrassP_re_neg_Ioo L ϖ hϖ hω₁ hω₂ hx
      have hnum_nonneg : 0 ≤ -(qval / (2 * Real.sqrt pval)) :=
        neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hq_neg.le (by positivity))
      have hlhs_nonneg : 0 ≤ -(qval / (2 * Real.sqrt pval)) / Real.sqrt pval ^ 2 :=
        div_nonneg hnum_nonneg (sq_nonneg _)
      have hfx_eq : lemSubFn L x = 1 / Real.sqrt pval := lemSubFn_of_pos L hx.1
      have h1sub_nonneg : 0 ≤ 1 - lemSubFn L x ^ 4 := by
        rw [hfx_eq, one_div, inv_pow]
        have hsqrt_pow4 : Real.sqrt pval ^ 4 = pval ^ 2 := by
          calc
            Real.sqrt pval ^ 4 = (Real.sqrt pval ^ 2) ^ 2 := by ring
            _ = pval ^ 2 := by rw [Real.sq_sqrt hp_pos.le]
        rw [hsqrt_pow4]
        have hp_sq_gt : 1 < pval ^ 2 := by nlinarith
        have hinv_lt : (pval ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_sq_gt
        linarith
      have hsq_eq :
          (-(qval / (2 * Real.sqrt pval)) / Real.sqrt pval ^ 2) ^ 2 = lemSubDeriv L x ^ 2 := by
        dsimp [lemSubDeriv]
        rw [Real.sq_sqrt h1sub_nonneg, hfx_eq]
        have hode := real_ode_Ioc_half L hg₂ hg₃ ϖ hϖ hω₁ hω₂ ⟨hx.1, hx.2.le⟩
        change qval ^ 2 = 4 * pval ^ 3 - 4 * pval at hode
        have hsqrt_sq : Real.sqrt pval ^ 2 = pval := Real.sq_sqrt hp_pos.le
        have hp_ne : pval ≠ 0 := hp_pos.ne'
        calc
          (-(qval / (2 * Real.sqrt pval)) / Real.sqrt pval ^ 2) ^ 2
              = qval ^ 2 / (4 * (Real.sqrt pval ^ 2) ^ 3) := by ring
          _ = qval ^ 2 / (4 * pval ^ 3) := by rw [hsqrt_sq]
          _ = (4 * pval ^ 3 - 4 * pval) / (4 * pval ^ 3) := by rw [hode]
          _ = 1 - 1 / pval ^ 2 := by field_simp
          _ = 1 - 1 / (Real.sqrt pval ^ 2) ^ 2 := by rw [hsqrt_sq]
          _ = 1 - (1 / Real.sqrt pval) ^ 4 := by ring
      exact (sq_eq_sq₀ hlhs_nonneg (Real.sqrt_nonneg _)).mp hsq_eq
    exact (hinv_deriv.congr_of_eventuallyEq hev).congr_deriv hder_eq
  refine ⟨hcont, hderiv, fun _ _ => Real.sqrt_nonneg _, ?_, lemSubFn_zero L, ?_⟩
  · intro x hx
    have hp_gt : 1 < (PeriodPair.weierstrassP L (x : ℂ)).re :=
      weierstrassP_re_gt_one_Ioo L hg₂ hg₃ ϖ hϖ hω₁ hω₂ hx
    have hp_pos : 0 < (PeriodPair.weierstrassP L (x : ℂ)).re := lt_trans zero_lt_one hp_gt
    have hfx_eq : lemSubFn L x = 1 / Real.sqrt (PeriodPair.weierstrassP L (x : ℂ)).re :=
      lemSubFn_of_pos L hx.1
    have hsqrt_pos : 0 < 1 - lemSubFn L x ^ 4 := by
      rw [hfx_eq, one_div, inv_pow]
      have hsqrt_pow4 : Real.sqrt (PeriodPair.weierstrassP L (x : ℂ)).re ^ 4 =
          (PeriodPair.weierstrassP L (x : ℂ)).re ^ 2 := by
        calc
          Real.sqrt (PeriodPair.weierstrassP L (x : ℂ)).re ^ 4
              = (Real.sqrt (PeriodPair.weierstrassP L (x : ℂ)).re ^ 2) ^ 2 := by ring
          _ = (PeriodPair.weierstrassP L (x : ℂ)).re ^ 2 := by rw [Real.sq_sqrt hp_pos.le]
      rw [hsqrt_pow4]
      have hp_sq_gt : 1 < (PeriodPair.weierstrassP L (x : ℂ)).re ^ 2 := by nlinarith
      have hinv_lt : ((PeriodPair.weierstrassP L (x : ℂ)).re ^ 2)⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ hp_sq_gt
      linarith
    have hf'_ne : lemSubDeriv L x ≠ 0 := (Real.sqrt_pos.mpr hsqrt_pos).ne'
    dsimp [lemSubDeriv]
    exact div_mul_cancel₀ 1 hf'_ne
  · rw [lemSubFn_of_pos L hhalf_pos,
      weierstrassP_re_half_omega1_eq_one L hg₂ hg₃ ϖ hϖ hω₁ hω₂, Real.sqrt_one, div_one]

/-- For a square lattice with `g₂ = 4`, `g₃ = 0`, positive real first period `ϖ`, and
`ω₂ = i * ω₁`, the real period equals twice the lemniscate integral. -/
theorem omega1_eq_two_mul_lemniscate_integral :
    ∀ L : PeriodPair, L.g₂ = 4 → L.g₃ = 0 → ∀ ϖ : ℝ, 0 < ϖ → L.ω₁ = (ϖ : ℂ) → L.ω₂ = Complex.I * L.ω₁ →
      ϖ = 2 * ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4) := by
  intro L hg₂ hg₃ ϖ hϖ hω₁ hω₂
  obtain ⟨hcont, hderiv, hnonneg, hmul_one, hf0, hf_half⟩ :=
    lemniscate_sub_data L hg₂ hg₃ ϖ hϖ hω₁ hω₂
  let g : ℝ → ℝ := fun t => 1 / Real.sqrt (1 - t ^ 4)
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := 0) (b := ϖ / 2)
    (g := g) hcont hderiv hnonneg
  rw [hf0, hf_half] at hsub
  have hlhs : (∫ x in (0 : ℝ)..(ϖ / 2), (g ∘ lemSubFn L) x * lemSubDeriv L x) = ϖ / 2 := by
    have hae : ∀ᵐ (x : ℝ) ∂volume, x ∈ Ι (0 : ℝ) (ϖ / 2) →
        (g ∘ lemSubFn L) x * lemSubDeriv L x = (1 : ℝ) := by
      have hne_end : ∀ᵐ (x : ℝ) ∂volume, x ≠ ϖ / 2 := by
        rw [ae_iff]
        simp
      filter_upwards [hne_end] with x hne hx
      rw [uIoc_of_le (half_pos hϖ).le] at hx
      have hx_Ioo : x ∈ Ioo 0 (ϖ / 2) := ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩
      exact hmul_one x hx_Ioo
    rw [intervalIntegral.integral_congr_ae hae, integral_one, sub_zero]
  have hint : ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4) = ϖ / 2 := hsub.symm.trans hlhs
  rw [hint]
  ring

private lemma intervalIntegrable_lemniscate :
    IntervalIntegrable (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4)) volume 0 1 := by
  obtain ⟨L, hg₂, hg₃, ⟨ϖ, hϖ, hω₁⟩, hω₂⟩ := exists_periodPair_g2_four_g3_zero_real
  obtain ⟨hcont, hderiv, hnonneg, hmul_one, hf0, hf_half⟩ :=
    lemniscate_sub_data L hg₂ hg₃ ϖ hϖ hω₁ hω₂
  let g : ℝ → ℝ := fun t => 1 / Real.sqrt (1 - t ^ 4)
  have hiff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg (a := 0) (b := ϖ / 2)
    (g := g) hcont hderiv hnonneg
  rw [hf0, hf_half] at hiff
  refine hiff.mp ?_
  refine (intervalIntegrable_const (c := (1 : ℝ))).congr_uIoo ?_
  intro x hx
  rw [uIoo_of_le (half_pos hϖ).le] at hx
  exact (hmul_one x hx).symm

private lemma transcendental_of_ofReal {r : ℝ} (h : Transcendental ℚ (r : ℂ)) :
    Transcendental ℚ r :=
  Transcendental.of_ringHom_of_comp_eq (f := RingHom.id ℚ) (g := Complex.ofRealHom) h
    Function.injective_id (by ext; simp)

private lemma transcendental_of_two_mul_period (L : PeriodPair) (hg₂ : L.g₂ = 4) (hg₃ : L.g₃ = 0)
    (ϖ : ℝ) (hω₁ : L.ω₁ = (ϖ : ℂ)) (I : ℝ) (hϖ_eq : ϖ = 2 * I) :
    Transcendental ℚ I ∧ Transcendental ℚ (Real.pi / I) := by
  have hg₂_alg : IsAlgebraic ℚ L.g₂ := by
    rw [hg₂, show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num]
    exact isAlgebraic_natCast 4
  have hg₃_alg : IsAlgebraic ℚ L.g₃ := by
    rw [hg₃]
    exact isAlgebraic_zero
  have h2_alg : IsAlgebraic ℚ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num]
    exact isAlgebraic_natCast 2
  refine ⟨?_, ?_⟩
  · have hω₁_tr : Transcendental ℚ L.ω₁ :=
      schneider_all_nonzero_lattice_periods_transcendental L hg₂_alg hg₃_alg L.ω₁
        L.ω₁_mem_lattice (omega1_ne_zero L)
    rw [hω₁, hϖ_eq] at hω₁_tr
    have h2I_tr : Transcendental ℚ (2 * I) := transcendental_of_ofReal hω₁_tr
    intro hI_alg
    exact h2I_tr (h2_alg.mul hI_alg)
  · have hpi_tr : Transcendental ℚ ((Real.pi : ℂ) / L.ω₁) :=
      transcendental_pi_div_lattice_point L hg₂_alg hg₃_alg L.ω₁
        L.ω₁_mem_lattice (omega1_ne_zero L)
    have hcast : (Real.pi : ℂ) / L.ω₁ = ((Real.pi / (2 * I) : ℝ) : ℂ) := by
      rw [hω₁, hϖ_eq]
      push_cast
      rfl
    rw [hcast] at hpi_tr
    have hhalf_tr : Transcendental ℚ (Real.pi / (2 * I)) := transcendental_of_ofReal hpi_tr
    intro hpi_alg
    apply hhalf_tr
    have heq : Real.pi / (2 * I) = (2 : ℝ)⁻¹ * (Real.pi / I) := by ring
    rw [heq]
    exact h2_alg.inv.mul hpi_alg

/-- The lemniscate integral `∫₀¹ dt / √(1 - t⁴)` is transcendental over `ℚ`. -/
theorem transcendental_lemniscate_integral :
    Transcendental ℚ (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) := by
  obtain ⟨L, hg₂, hg₃, ⟨ϖ, hϖ, hω₁⟩, hω₂⟩ := exists_periodPair_g2_four_g3_zero_real
  exact (transcendental_of_two_mul_period L hg₂ hg₃ ϖ hω₁ _
    (omega1_eq_two_mul_lemniscate_integral L hg₂ hg₃ ϖ hϖ hω₁ hω₂)).1

/-- The ratio `π / ∫₀¹ dt / √(1 - t⁴)` is transcendental over `ℚ`. -/
theorem transcendental_pi_div_lemniscate_integral :
    Transcendental ℚ (Real.pi / ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) := by
  obtain ⟨L, hg₂, hg₃, ⟨ϖ, hϖ, hω₁⟩, hω₂⟩ := exists_periodPair_g2_four_g3_zero_real
  exact (transcendental_of_two_mul_period L hg₂ hg₃ ϖ hω₁ _
    (omega1_eq_two_mul_lemniscate_integral L hg₂ hg₃ ϖ hϖ hω₁ hω₂)).2

/-- O3 numerical bracket: the lemniscate integral lies strictly between `1` and `2`. -/
theorem o3_lemniscate_integral_bracket :
    1 < ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4) ∧ ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4) < 2 := by
  let g : ℝ → ℝ := fun t => 1 / Real.sqrt (1 - t ^ 4)
  let h : ℝ → ℝ := fun t => 1 / Real.sqrt (1 - t)
  have hg_int : IntervalIntegrable g volume 0 1 := intervalIntegrable_lemniscate
  have hrpow : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hh_eq : ∀ t : ℝ, t ≤ 1 → h t = (1 - t) ^ (-(1 / 2 : ℝ)) := by
    intro t ht
    have hnn : 0 ≤ 1 - t := sub_nonneg.mpr ht
    dsimp [h]
    rw [Real.rpow_neg hnn, ← Real.sqrt_eq_rpow, one_div]
  have hh_int : IntervalIntegrable h volume 0 1 := by
    have hsub := (hrpow.comp_sub_left 1).symm
    simp only [sub_zero, sub_self] at hsub
    refine hsub.congr ?_
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    exact (hh_eq t ht.2).symm
  have hh_val : ∫ t in (0 : ℝ)..1, h t = 2 := by
    have hcon : ∫ t in (0 : ℝ)..1, h t = ∫ t in (0 : ℝ)..1, (1 - t) ^ (-(1 / 2 : ℝ)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      exact hh_eq t ht.2
    rw [hcon, intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) 1]
    simp only [sub_self, sub_zero]
    rw [integral_rpow (Or.inl (by norm_num))]
    norm_num
  have h1_int_L : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (1 / 2) :=
    intervalIntegrable_const
  have h1_int_R : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (1 / 2) 1 :=
    intervalIntegrable_const
  have hg_int_L : IntervalIntegrable g volume 0 (1 / 2) :=
    hg_int.mono_set (uIcc_subset_uIcc_left (by norm_num))
  have hg_int_R : IntervalIntegrable g volume (1 / 2) 1 :=
    hg_int.mono_set (uIcc_subset_uIcc_right (by norm_num))
  have hh_int_L : IntervalIntegrable h volume 0 (1 / 2) :=
    hh_int.mono_set (uIcc_subset_uIcc_left (by norm_num))
  have hh_int_R : IntervalIntegrable h volume (1 / 2) 1 :=
    hh_int.mono_set (uIcc_subset_uIcc_right (by norm_num))
  have hg_cont_L : ContinuousOn g (Icc 0 (1 / 2)) := by
    refine continuousOn_const.div (ContinuousOn.sqrt ?_) ?_
    · exact continuousOn_const.sub (continuousOn_id.pow 4)
    · intro t ht
      have ht4 : t ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ ht.1 ht.2 4
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
  have hh_cont_L : ContinuousOn h (Icc 0 (1 / 2)) := by
    refine continuousOn_const.div (ContinuousOn.sqrt ?_) ?_
    · exact continuousOn_const.sub continuousOn_id
    · intro t ht
      exact (Real.sqrt_pos.mpr (by linarith [ht.2])).ne'
  have hineq : ∀ t : ℝ, t ∈ Ioo 0 1 → 1 < g t ∧ g t < h t := by
    intro t ht
    have h1mt_pos : 0 < 1 - t := by linarith [ht.2]
    have h1mt_lt1 : 1 - t < 1 := by linarith [ht.1]
    have ht4_pos : 0 < t ^ 4 := pow_pos ht.1 4
    have ht4_lt : t ^ 4 < t := by
      have ht3_lt : t ^ 3 < 1 := pow_lt_one₀ ht.1.le ht.2 (by decide)
      nlinarith [ht.1]
    have h1mt4_lt1 : 1 - t ^ 4 < 1 := by linarith
    have h1mt_lt_1mt4 : 1 - t < 1 - t ^ 4 := by linarith
    have hs1_pos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1mt_pos
    have hs4_pos : 0 < Real.sqrt (1 - t ^ 4) := Real.sqrt_pos.mpr (by linarith)
    have hs4_lt1 : Real.sqrt (1 - t ^ 4) < 1 := by
      simpa using Real.sqrt_lt_sqrt (by linarith) h1mt4_lt1
    have hs1_lt_hs4 : Real.sqrt (1 - t) < Real.sqrt (1 - t ^ 4) :=
      Real.sqrt_lt_sqrt h1mt_pos.le h1mt_lt_1mt4
    refine ⟨?_, ?_⟩
    · dsimp [g]
      exact one_lt_one_div hs4_pos hs4_lt1
    · dsimp [g, h]
      exact one_div_lt_one_div_of_lt hs1_pos hs1_lt_hs4
  have hL_1_lt_g : (∫ _ in (0 : ℝ)..(1 / 2), (1 : ℝ)) < ∫ t in (0 : ℝ)..(1 / 2), g t := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by norm_num) continuousOn_const hg_cont_L ?_ ?_
    · intro t ht
      have ht_Ioo : t ∈ Ioo 0 1 := ⟨ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩
      exact (hineq t ht_Ioo).1.le
    · refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
      exact (hineq (1 / 4) ⟨by norm_num, by norm_num⟩).1
  have hL_g_lt_h : (∫ t in (0 : ℝ)..(1 / 2), g t) < ∫ t in (0 : ℝ)..(1 / 2), h t := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by norm_num) hg_cont_L hh_cont_L ?_ ?_
    · intro t ht
      have ht_Ioo : t ∈ Ioo 0 1 := ⟨ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩
      exact (hineq t ht_Ioo).2.le
    · refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
      exact (hineq (1 / 4) ⟨by norm_num, by norm_num⟩).2
  have hae_R : ∀ᵐ t ∂volume.restrict (Icc (1 / 2 : ℝ) 1), t ∈ Ioo 0 1 := by
    have hne1 : ∀ᵐ (t : ℝ) ∂volume, t ≠ 1 := by
      rw [ae_iff]
      simp
    have hne1_res : ∀ᵐ t ∂volume.restrict (Icc (1 / 2 : ℝ) 1), t ≠ 1 :=
      ae_restrict_of_ae hne1
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne1_res] with t ht hne
    exact ⟨lt_of_lt_of_le (by norm_num) ht.1, lt_of_le_of_ne ht.2 hne⟩
  have hR_1_le_g : (∫ _ in (1 / 2 : ℝ)..1, (1 : ℝ)) ≤ ∫ t in (1 / 2 : ℝ)..1, g t := by
    refine intervalIntegral.integral_mono_ae_restrict (by norm_num) h1_int_R hg_int_R ?_
    filter_upwards [hae_R] with t ht
    exact (hineq t ht).1.le
  have hR_g_le_h : (∫ t in (1 / 2 : ℝ)..1, g t) ≤ ∫ t in (1 / 2 : ℝ)..1, h t := by
    refine intervalIntegral.integral_mono_ae_restrict (by norm_num) hg_int_R hh_int_R ?_
    filter_upwards [hae_R] with t ht
    exact (hineq t ht).2.le
  have hsum_1 : (∫ _ in (0 : ℝ)..(1 / 2), (1 : ℝ)) + (∫ _ in (1 / 2 : ℝ)..1, (1 : ℝ)) = 1 := by
    rw [intervalIntegral.integral_add_adjacent_intervals h1_int_L h1_int_R, integral_one, sub_zero]
  have hsum_g : (∫ t in (0 : ℝ)..(1 / 2), g t) + (∫ t in (1 / 2 : ℝ)..1, g t) =
      ∫ t in (0 : ℝ)..1, g t :=
    intervalIntegral.integral_add_adjacent_intervals hg_int_L hg_int_R
  have hsum_h : (∫ t in (0 : ℝ)..(1 / 2), h t) + (∫ t in (1 / 2 : ℝ)..1, h t) = 2 := by
    rw [intervalIntegral.integral_add_adjacent_intervals hh_int_L hh_int_R, hh_val]
  exact ⟨by linarith, by linarith⟩

/-- O3 necessity control: dropping `L.g₂ = 4` breaks the period formula, as witnessed by
rescaling the `g₂ = 4, g₃ = 0` square lattice by `2`. -/
theorem o3_period_formula_needs_g2_eq_four :
    ¬ (∀ L : PeriodPair, L.g₃ = 0 → ∀ ϖ : ℝ, 0 < ϖ → L.ω₁ = (ϖ : ℂ) → L.ω₂ = Complex.I * L.ω₁ →
      ϖ = 2 * ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) := by
  intro hall
  obtain ⟨L, hg₂, hg₃, ⟨ϖ, hϖ, hω₁⟩, hω₂⟩ := exists_periodPair_g2_four_g3_zero_real
  have h1 := omega1_eq_two_mul_lemniscate_integral L hg₂ hg₃ ϖ hϖ hω₁ hω₂
  obtain ⟨L', hL'1, hL'2, -, hL'g3, -⟩ :=
    exists_periodPair_homothety L (2 : ℂ) (by norm_num)
  have hg₃' : L'.g₃ = 0 := by
    rw [hL'g3, hg₃, zero_div]
  have hω₁' : L'.ω₁ = ((2 * ϖ : ℝ) : ℂ) := by
    rw [hL'1, hω₁]
    push_cast
    ring
  have hω₂' : L'.ω₂ = Complex.I * L'.ω₁ := by
    rw [hL'2, hω₂, hL'1]
    ring
  have h2 := hall L' hg₃' (2 * ϖ) (by linarith) hω₁' hω₂'
  linarith

/-- Transcendence of `Γ(1 / 4) ^ 4 / π`, combining the lemniscate period formula with the
Beta-Gamma identity `Γ(1 / 4) ^ 2 / √π = 4 √2 ∫₀¹ dt / √(1 - t⁴)`. -/
theorem transcendental_gamma_quarter_pow_four_div_pi :
    Transcendental ℚ (Real.Gamma (1 / 4) ^ 4 / Real.pi) := by
  intro halg
  have hsq : Real.Gamma (1 / 4) ^ 4 / Real.pi =
      32 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) ^ 2 := by
    have h0 := PiTower.Round8BetaIntegralsAndGammaQuarter.gamma_quarter_sq_div_sqrt_pi_eq
    have hsq0 := congrArg (fun x : ℝ => x ^ 2) h0
    have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
    rw [div_pow, ← pow_mul, Real.sq_sqrt hpi, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq0
    linarith
  have h32 : IsAlgebraic ℚ ((1 / 32 : ℚ) : ℝ) := isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (1 / 32 : ℚ)
  have hI2 : IsAlgebraic ℚ ((∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) ^ 2) := by
    have heq : (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) ^ 2 =
        ((1 / 32 : ℚ) : ℝ) * (Real.Gamma (1 / 4) ^ 4 / Real.pi) := by
      rw [hsq]
      push_cast
      ring
    rw [heq]
    exact h32.mul halg
  exact transcendental_lemniscate_integral (hI2.of_pow (by decide : 0 < 2))

/-- Transcendence of `Γ(1 / 4) ^ 2 / √π` over `ℚ`. -/
theorem transcendental_gamma_quarter_sq_div_sqrt_pi :
    Transcendental ℚ (Real.Gamma (1 / 4) ^ 2 / Real.sqrt Real.pi) := by
  intro halg
  have hsq : (Real.Gamma (1 / 4) ^ 2 / Real.sqrt Real.pi) ^ 2 = Real.Gamma (1 / 4) ^ 4 / Real.pi := by
    rw [div_pow, ← pow_mul, Real.sq_sqrt Real.pi_pos.le]
  exact transcendental_gamma_quarter_pow_four_div_pi (hsq ▸ halg.pow 2)

/-- Transcendence of `π * √π / Γ(1 / 4) ^ 2` over `ℚ`. -/
theorem transcendental_pi_mul_sqrt_pi_div_gamma_quarter_sq :
    Transcendental ℚ (Real.pi * Real.sqrt Real.pi / Real.Gamma (1 / 4) ^ 2) := by
  intro halg
  have hI_pos : 0 < ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4) :=
    lt_trans zero_lt_one o3_lemniscate_integral_bracket.1
  have hsq : (Real.pi * Real.sqrt Real.pi / Real.Gamma (1 / 4) ^ 2) ^ 2 =
      (Real.pi / ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) ^ 2 / 32 := by
    have h0 := PiTower.Round8BetaIntegralsAndGammaQuarter.gamma_quarter_sq_div_sqrt_pi_eq
    have hsq0 := congrArg (fun x : ℝ => x ^ 2) h0
    rw [div_pow, ← pow_mul, Real.sq_sqrt Real.pi_pos.le, mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq0
    have hG4 : Real.Gamma (1 / 4) ^ 4 =
        32 * Real.pi * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) ^ 2 := by
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi_ne] at hsq0
      linarith
    rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, ← pow_mul, hG4]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hI_ne : (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) ≠ 0 := hI_pos.ne'
    field_simp [hpi_ne, hI_ne]
  have h32 : IsAlgebraic ℚ ((32 : ℚ) : ℝ) := isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (32 : ℚ)
  have hpiI2 : IsAlgebraic ℚ ((Real.pi / ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) ^ 2) := by
    have heq : (Real.pi / ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4)) ^ 2 =
        ((32 : ℚ) : ℝ) * (Real.pi * Real.sqrt Real.pi / Real.Gamma (1 / 4) ^ 2) ^ 2 := by
      rw [hsq]
      push_cast
      ring
    rw [heq]
    exact h32.mul (halg.pow 2)
  exact transcendental_pi_div_lemniscate_integral (hpiI2.of_pow (by decide : 0 < 2))

end PiTower.Round8LemniscatePeriodIntegral
