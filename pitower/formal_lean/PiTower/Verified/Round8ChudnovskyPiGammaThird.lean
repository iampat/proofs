import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Order.IntermediateValue
import PiTower.Verified.Round8CMQuasiPeriodsAndChudnovskyReduction
import PiTower.Verified.Round8ChudnovskyPiGammaQuarter
import PiTower.Verified.Round8EllipticValenceAndComplexMultiplication
import PiTower.Verified.Round8SchneiderEllipticExponential
import PiTower.Verified.Round8SchneiderEllipticFoundation
import PiTower.Verified.Round8SchneiderLatticePeriods
import PiTower.Verified.Round8WeierstrassDifferentialRing
import PiTower.Verified.Round8WeierstrassZetaAndLegendre

/-
# Equianharmonic / Hexagonal Period Integral, Quasi-Periods, and Chudnovsky Reduction for `Γ(1/3)`

Formalizes the hexagonal (`g₂ = 0, g₃ = 4`) Weierstrass elliptic lattice with real first period
`ω = 2 ∫₀¹ dt / √(1 - t⁶) = Γ(1/3)³ / (2^(4/3) π)` and `ω₂ = exp(2 π i / 3) * ω₁`:
1. Existence of the real `g₂ = 0, g₃ = 4` hexagonal `PeriodPair`.
2. Exact evaluation `ω = Γ(1/3)³ / (2^(4/3) * π)` via change of variables and Beta/Gamma identities.
3. Hexagonal CM transformation of `weierstrassZeta`, quasi-period ratio `η₂ = ζ₃² * η₁`, and
   exact Legendre identity `η₁ * ω₁ = 2 * π / √3`.
4. Unconditional transcendence of `Γ(1/3)³ / π` and `Γ(1/3)³ / π²` via Schneider's theorem.
5. Exact Chudnovsky reduction from algebraic independence of `(π / ω₁, η₁ / ω₁)` to algebraic
   independence of `(π, Γ(1/3))` and transcendence of `Γ(1/3)`.
6. O3 numerical bracket `2 < ω < 3` and necessity of the hexagonal condition for `η₁ * ω₁ = 2 π / √3`.
-/

namespace PiTower.Round8ChudnovskyPiGammaThird

open Complex Real Filter Topology MeasureTheory Set
open scoped Interval
open PiTower.Round8CMQuasiPeriodsAndChudnovskyReduction
  (weierstrassEta1_mul_omega1_eq_pi_of_square)
open PiTower.Round8EllipticValenceAndComplexMultiplication
  (periodPairHomothety periodPairHomothety_weierstrassP periodPair_weierstrassP_eq_of_lattice_eq
   exists_periodPair_homothety derivWeierstrassP_eq_zero_iff)
open PiTower.Round8SchneiderEllipticExponential (transcendental_pi_div_lattice_point)
open PiTower.Round8SchneiderEllipticFoundation
  (omega1_ne_zero weierstrassP_half_omega1_cubic derivWeierstrassP_half_omega1)
open PiTower.Round8SchneiderLatticePeriods
  (squarePeriodPair hexagonalPeriodPair hexagonalPeriodPair_g2_eq_zero hexagonalPeriodPair_g3_ne_zero
   schneider_all_nonzero_lattice_periods_transcendental)
open PiTower.Round8WeierstrassDifferentialRing
  (hasDerivAt_weierstrassP hasDerivAt_derivWeierstrassP isPreconnected_compl_lattice)
open PiTower.Round8WeierstrassZetaAndLegendre
  (weierstrassZeta weierstrassEta1 weierstrassEta2 legendre_relation hasDerivAt_weierstrassZeta
   weierstrassZeta_neg)

noncomputable section

section HexagonalSymmetry

private def zeta3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

private lemma zeta3_arg :
    (2 * (Real.pi : ℂ) * Complex.I / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
  push_cast; ring

private lemma zeta3_re : zeta3.re = -(1 / 2 : ℝ) := by
  unfold zeta3; rw [zeta3_arg, Complex.exp_ofReal_mul_I_re,
    show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma zeta3_im : zeta3.im = Real.sqrt 3 / 2 := by
  unfold zeta3; rw [zeta3_arg, Complex.exp_ofReal_mul_I_im,
    show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma zeta3_im_pos : 0 < zeta3.im := by rw [zeta3_im]; positivity
private lemma zeta3_ne_zero : zeta3 ≠ 0 := Complex.exp_ne_zero _

private lemma zeta3_ne_one : zeta3 ≠ 1 := fun h1 => by
  have him := congrArg Complex.im h1; rw [Complex.one_im] at him; linarith [zeta3_im_pos]

private lemma zeta3_cube : zeta3 ^ 3 = 1 := by
  unfold zeta3; rw [← Complex.exp_nat_mul, show ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) =
    2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]

private lemma zeta3_quad : zeta3 ^ 2 + zeta3 + 1 = 0 :=
  (mul_eq_zero.mp (by calc (zeta3 - 1) * (zeta3 ^ 2 + zeta3 + 1) = zeta3 ^ 3 - 1 := by ring
    _ = 0 := by rw [zeta3_cube, sub_self])).resolve_left (sub_ne_zero.mpr zeta3_ne_one)

private lemma zeta3_sq : zeta3 ^ 2 = -1 - zeta3 := by linear_combination zeta3_quad

private lemma star_zeta3 : star zeta3 = -1 - zeta3 :=
  Complex.ext (by simp [zeta3_re]; norm_num) (by simp [zeta3_im])

private lemma zeta3_sub_sq : zeta3 - zeta3 ^ 2 = ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I :=
  Complex.ext (by rw [zeta3_sq]; simp [zeta3_re]; ring) (by rw [zeta3_sq]; simp [zeta3_im])

private lemma star_mem_lattice_hex (L : PeriodPair) (ω : ℝ) (hω₁ : L.ω₁ = (ω : ℂ))
    (hω₂ : L.ω₂ = zeta3 * L.ω₁) {l : ℂ} (hl : l ∈ L.lattice) : star l ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hl
  refine PeriodPair.mem_lattice.mpr ⟨m - n, -n, ?_⟩
  rw [hω₂, hω₁]
  simp only [Complex.star_def, map_add, map_mul, map_intCast, Complex.conj_ofReal]
  have hsz : starRingEnd ℂ zeta3 = -1 - zeta3 := star_zeta3
  rw [hsz]; push_cast; ring

private noncomputable def conjLatticeEquivHex (L : PeriodPair) (ω : ℝ) (hω₁ : L.ω₁ = (ω : ℂ))
    (hω₂ : L.ω₂ = zeta3 * L.ω₁) : L.lattice ≃ L.lattice where
  toFun l := ⟨star (l : ℂ), star_mem_lattice_hex L ω hω₁ hω₂ l.2⟩
  invFun l := ⟨star (l : ℂ), star_mem_lattice_hex L ω hω₁ hω₂ l.2⟩
  left_inv l := Subtype.ext (star_star (l : ℂ))
  right_inv l := Subtype.ext (star_star (l : ℂ))

private lemma star_weierstrassP_hex (L : PeriodPair) (ω : ℝ) (hω₁ : L.ω₁ = (ω : ℂ))
    (hω₂ : L.ω₂ = zeta3 * L.ω₁) (z : ℂ) :
    star (PeriodPair.weierstrassP L z) = PeriodPair.weierstrassP L (star z) := by
  unfold PeriodPair.weierstrassP; rw [tsum_star, ← (conjLatticeEquivHex L ω hω₁ hω₂).tsum_eq]
  exact tsum_congr fun l => by
    simp only [conjLatticeEquivHex, Equiv.coe_fn_mk, Complex.star_def, map_sub, map_div₀, map_one,
      map_pow, Complex.conj_conj]

private lemma star_derivWeierstrassP_hex (L : PeriodPair) (ω : ℝ) (hω₁ : L.ω₁ = (ω : ℂ))
    (hω₂ : L.ω₂ = zeta3 * L.ω₁) (z : ℂ) :
    star (PeriodPair.derivWeierstrassP L z) = PeriodPair.derivWeierstrassP L (star z) := by
  unfold PeriodPair.derivWeierstrassP
  rw [star_neg, tsum_star, neg_inj, ← (conjLatticeEquivHex L ω hω₁ hω₂).tsum_eq]
  exact tsum_congr fun l => by
    simp only [conjLatticeEquivHex, Equiv.coe_fn_mk, Complex.star_def, map_div₀, map_ofNat,
      map_pow, map_sub, Complex.conj_conj]

private lemma weierstrassP_ofReal_im_eq_zero_hex (L : PeriodPair) (ω : ℝ) (hω₁ : L.ω₁ = (ω : ℂ))
    (hω₂ : L.ω₂ = zeta3 * L.ω₁) (x : ℝ) : (PeriodPair.weierstrassP L (x : ℂ)).im = 0 := by
  have hstar := star_weierstrassP_hex L ω hω₁ hω₂ (x : ℂ)
  rw [Complex.star_def, Complex.conj_ofReal] at hstar
  have him := congrArg Complex.im hstar; rw [Complex.conj_im] at him; linarith

private lemma derivWeierstrassP_ofReal_im_eq_zero_hex (L : PeriodPair) (ω : ℝ)
    (hω₁ : L.ω₁ = (ω : ℂ)) (hω₂ : L.ω₂ = zeta3 * L.ω₁) (x : ℝ) :
    (PeriodPair.derivWeierstrassP L (x : ℂ)).im = 0 := by
  have hstar := star_derivWeierstrassP_hex L ω hω₁ hω₂ (x : ℂ)
  rw [Complex.star_def, Complex.conj_ofReal] at hstar
  have him := congrArg Complex.im hstar; rw [Complex.conj_im] at him; linarith

private lemma mul_zeta3_mem_lattice (L : PeriodPair) (hω₂ : L.ω₂ = zeta3 * L.ω₁)
    {z : ℂ} (hz : z ∈ L.lattice) : zeta3 * z ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
  refine PeriodPair.mem_lattice.mpr ⟨-n, m - n, ?_⟩
  rw [hω₂]
  have hsq : zeta3 * zeta3 = -1 - zeta3 := by rw [← sq, zeta3_sq]
  push_cast
  calc
    (-(n : ℂ)) * L.ω₁ + ((m : ℂ) - (n : ℂ)) * (zeta3 * L.ω₁)
        = (m : ℂ) * (zeta3 * L.ω₁) + (n : ℂ) * ((-1 - zeta3) * L.ω₁) := by ring
    _ = (m : ℂ) * (zeta3 * L.ω₁) + (n : ℂ) * ((zeta3 * zeta3) * L.ω₁) := by rw [hsq]
    _ = zeta3 * ((m : ℂ) * L.ω₁ + (n : ℂ) * (zeta3 * L.ω₁)) := by ring

private lemma mul_zeta3_mem_lattice_iff (L : PeriodPair) (hω₂ : L.ω₂ = zeta3 * L.ω₁) (z : ℂ) :
    zeta3 * z ∈ L.lattice ↔ z ∈ L.lattice := by
  refine ⟨fun hz => ?_, mul_zeta3_mem_lattice L hω₂⟩
  have hcube : zeta3 * (zeta3 * (zeta3 * z)) = z := by
    calc zeta3 * (zeta3 * (zeta3 * z)) = zeta3 ^ 3 * z := by ring
      _ = z := by rw [zeta3_cube, one_mul]
  rw [← hcube]
  exact mul_zeta3_mem_lattice L hω₂ (mul_zeta3_mem_lattice L hω₂ hz)

private lemma weierstrassP_mul_zeta3_of_hexagonal (L : PeriodPair) (hω₂ : L.ω₂ = zeta3 * L.ω₁)
    (z : ℂ) : PeriodPair.weierstrassP L (zeta3 * z) = zeta3 * PeriodPair.weierstrassP L z := by
  let L' : PeriodPair := periodPairHomothety L zeta3 zeta3_ne_zero
  have hlat : L'.lattice = L.lattice := by
    refine le_antisymm ?_ ?_
    · rw [PeriodPair.lattice, Submodule.span_le]
      rintro x (rfl | rfl)
      · exact PeriodPair.mem_lattice.mpr ⟨0, 1, by simp [L', periodPairHomothety, hω₂]⟩
      · refine PeriodPair.mem_lattice.mpr ⟨-1, -1, ?_⟩
        simp only [L', periodPairHomothety, hω₂, Int.cast_neg, Int.cast_one]
        rw [show zeta3 * (zeta3 * L.ω₁) = zeta3 ^ 2 * L.ω₁ by ring, zeta3_sq]; ring
    · rw [PeriodPair.lattice, Submodule.span_le]
      rintro x (rfl | rfl)
      · refine PeriodPair.mem_lattice.mpr ⟨-1, -1, ?_⟩
        simp only [L', periodPairHomothety, hω₂, Int.cast_neg, Int.cast_one]
        rw [show -1 * (zeta3 * L.ω₁) + -1 * (zeta3 * (zeta3 * L.ω₁)) =
          -(zeta3 + zeta3 ^ 2) * L.ω₁ by ring,
          show zeta3 + zeta3 ^ 2 = -1 by linear_combination zeta3_quad]; ring
      · exact PeriodPair.mem_lattice.mpr ⟨1, 0, by simp [L', periodPairHomothety, hω₂]⟩
  rw [← periodPair_weierstrassP_eq_of_lattice_eq L' L hlat (zeta3 * z)]
  change PeriodPair.weierstrassP (periodPairHomothety L zeta3 zeta3_ne_zero) (zeta3 * z) =
    zeta3 * PeriodPair.weierstrassP L z
  rw [periodPairHomothety_weierstrassP]
  have hinv : (zeta3 ^ 2)⁻¹ = zeta3 := inv_eq_of_mul_eq_one_right (by
    calc zeta3 ^ 2 * zeta3 = zeta3 ^ 3 := by ring
      _ = 1 := zeta3_cube)
  rw [div_eq_mul_inv, hinv, mul_comm]

end HexagonalSymmetry

section RealHexagonalWitness

/-- There exists a hexagonal period lattice with `g₂ = 0`, `g₃ = 4`, positive real first period `ω`,
and second period `exp (2 * pi * i / 3) * ω`. -/
theorem exists_periodPair_g2_zero_g3_four_real :
    ∃ (L : PeriodPair) (ω : ℝ),
      0 < ω ∧ L.ω₁ = (ω : ℂ) ∧
      L.ω₂ = Complex.exp (2 * Real.pi * Complex.I / 3) * L.ω₁ ∧
      L.g₂ = 0 ∧ L.g₃ = 4 := by
  let L₀ : PeriodPair := hexagonalPeriodPair
  have hL₀_1 : L₀.ω₁ = (1 : ℝ) := rfl
  have hL₀_2 : L₀.ω₂ = zeta3 * L₀.ω₁ := by simp [L₀, hexagonalPeriodPair, zeta3]
  set e₁ : ℂ := PeriodPair.weierstrassP L₀ (L₀.ω₁ / 2)
  have he₁_im : e₁.im = 0 := by
    have hw1 : L₀.ω₁ / 2 = ((1 / 2 : ℝ) : ℂ) := by simp [L₀, hexagonalPeriodPair]
    rw [show e₁ = PeriodPair.weierstrassP L₀ (L₀.ω₁ / 2) from rfl, hw1]
    exact weierstrassP_ofReal_im_eq_zero_hex L₀ 1 hL₀_1 hL₀_2 (1 / 2 : ℝ)
  have he₁_coe : (e₁.re : ℂ) = e₁ := Complex.ext rfl he₁_im.symm
  have hcub := weierstrassP_half_omega1_cubic L₀
  rw [show L₀.g₂ = 0 from hexagonalPeriodPair_g2_eq_zero, zero_mul, sub_zero] at hcub
  have hg₃_eq : L₀.g₃ = 4 * e₁ ^ 3 := by
    change L₀.g₃ = 4 * PeriodPair.weierstrassP L₀ (L₀.ω₁ / 2) ^ 3
    linear_combination -hcub
  have he₁_ne : e₁ ≠ 0 := fun h0 => hexagonalPeriodPair_g3_ne_zero (by
    change L₀.g₃ = 0; rw [hg₃_eq, h0]; norm_num)
  have he₁_re_ne : e₁.re ≠ 0 := fun h0 => he₁_ne (by rw [← he₁_coe, h0, Complex.ofReal_zero])
  let z₃ : ℂ := (1 + 2 * zeta3) / 3
  have hz₃_not : z₃ ∉ L₀.lattice := by
    have h := (L₀.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 3) (β := 2 / 3)).not.mpr (by simp)
    rwa [show ((1 / 3 : ℚ) : ℂ) * L₀.ω₁ + ((2 / 3 : ℚ) : ℂ) * L₀.ω₂ = z₃ by
      dsimp [z₃, L₀, hexagonalPeriodPair, zeta3]; push_cast; ring] at h
  have hz₃_shift : zeta3 * z₃ = z₃ + ((-1 : ℤ) * L₀.ω₁ + (-1 : ℤ) * L₀.ω₂) := by
    dsimp [z₃]; rw [hL₀_2, hL₀_1]
    rw [show zeta3 * ((1 + 2 * zeta3) / 3) = (zeta3 + 2 * zeta3 ^ 2) / 3 by ring, zeta3_sq]
    push_cast; ring
  have hp_z₃_mul := weierstrassP_mul_zeta3_of_hexagonal L₀ hL₀_2 z₃
  have hp_z₃_per : PeriodPair.weierstrassP L₀ (zeta3 * z₃) = PeriodPair.weierstrassP L₀ z₃ := by
    rw [hz₃_shift]; exact L₀.weierstrassP_add_coe z₃ ⟨_, PeriodPair.mem_lattice.mpr ⟨-1, -1, rfl⟩⟩
  have hp_z₃_zero : PeriodPair.weierstrassP L₀ z₃ = 0 :=
    (mul_eq_zero.mp (by linear_combination hp_z₃_mul.symm.trans hp_z₃_per :
      (zeta3 - 1) * PeriodPair.weierstrassP L₀ z₃ = 0)).resolve_left (sub_ne_zero.mpr zeta3_ne_one)
  have hstar_z₃ : star z₃ = -z₃ := by
    dsimp [z₃]; simp only [map_div₀, map_add, map_one, map_mul, map_ofNat]
    have hsz : starRingEnd ℂ zeta3 = -1 - zeta3 := star_zeta3
    rw [hsz]; ring
  have hq_star : star (PeriodPair.derivWeierstrassP L₀ z₃) = -PeriodPair.derivWeierstrassP L₀ z₃ := by
    rw [star_derivWeierstrassP_hex L₀ 1 hL₀_1 hL₀_2 z₃, hstar_z₃, L₀.derivWeierstrassP_neg]
  have hq_re : (PeriodPair.derivWeierstrassP L₀ z₃).re = 0 := by
    have hre := congrArg Complex.re hq_star
    rw [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
    linarith
  have hq_sq := L₀.derivWeierstrassP_sq z₃ hz₃_not
  rw [hp_z₃_zero, show L₀.g₂ = 0 from hexagonalPeriodPair_g2_eq_zero, hg₃_eq, ← he₁_coe] at hq_sq
  let y : ℝ := (PeriodPair.derivWeierstrassP L₀ z₃).im
  have hq_coe : PeriodPair.derivWeierstrassP L₀ z₃ = (y : ℂ) * Complex.I :=
    Complex.ext (by simp [hq_re]) (by simp [y])
  rw [hq_coe] at hq_sq
  have hylhs : ((y : ℂ) * Complex.I) ^ 2 = ((-(y ^ 2) : ℝ) : ℂ) := by rw [mul_pow, Complex.I_sq]; push_cast; ring
  have hrrhs : 4 * (0 : ℂ) ^ 3 - 0 * 0 - 4 * (e₁.re : ℂ) ^ 3 = ((-(4 * e₁.re ^ 3) : ℝ) : ℂ) := by push_cast; ring
  rw [hylhs, hrrhs] at hq_sq
  have h4r3 : -(y ^ 2) = -(4 * e₁.re ^ 3) := Complex.ofReal_inj.mp hq_sq
  have he₁_pos : 0 < e₁.re := (lt_or_gt_of_ne he₁_re_ne).elim (fun hlt => by
    have hsq_pos : 0 < e₁.re ^ 2 := sq_pos_of_ne_zero he₁_re_ne
    nlinarith [h4r3, hsq_pos, hlt, sq_nonneg y]) id
  let ω : ℝ := Real.sqrt e₁.re
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr he₁_pos
  have hωC_pow6 : (ω : ℂ) ^ 6 = e₁ ^ 3 := by
    rw [← Complex.ofReal_pow, show ω ^ 6 = e₁.re ^ 3 by
      calc ω ^ 6 = (ω ^ 2) ^ 3 := by ring
        _ = e₁.re ^ 3 := by rw [Real.sq_sqrt he₁_pos.le], Complex.ofReal_pow, he₁_coe]
  obtain ⟨L, hL1, hL2, hLg2, hLg3, -⟩ :=
    exists_periodPair_homothety L₀ (ω : ℂ) (Complex.ofReal_ne_zero.mpr hω_pos.ne')
  refine ⟨L, ω, hω_pos, by simpa [L₀, hexagonalPeriodPair] using hL1, ?_, ?_, ?_⟩
  · rw [hL1, hL2, hL₀_2]; change (ω : ℂ) * (zeta3 * L₀.ω₁) = zeta3 * ((ω : ℂ) * L₀.ω₁); ring
  · rw [hLg2, show L₀.g₂ = 0 from hexagonalPeriodPair_g2_eq_zero, zero_div]
  · rw [hLg3, hg₃_eq, hωC_pow6]; field_simp [pow_ne_zero 3 he₁_ne]

end RealHexagonalWitness

section HexagonalPeriodIntegral

private lemma ofReal_notMem_lattice_Ioo_hex (L : PeriodPair) (ω : ℝ) (hω : 0 < ω)
    (hω₁ : L.ω₁ = (ω : ℂ)) (hω₂ : L.ω₂ = zeta3 * L.ω₁) {x : ℝ} (hx : x ∈ Ioo 0 ω) :
    (x : ℂ) ∉ L.lattice := by
  intro hmem
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hmem
  have him : ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂).im = (x : ℂ).im := congrArg Complex.im hmn
  rw [hω₂, hω₁] at him
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.ofReal_im, mul_zero,
    Complex.intCast_im, Complex.ofReal_re, zero_mul, add_zero, zero_add] at him
  have hn : n = 0 := by
    exact_mod_cast (mul_eq_zero.mp (by linarith : (n : ℝ) * (zeta3.im * ω) = 0)).resolve_right
      (mul_pos zeta3_im_pos hω).ne'
  have hre : ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂).re = (x : ℂ).re := congrArg Complex.re hmn
  rw [hn, hω₁] at hre
  simp only [Int.cast_zero, zero_mul, add_zero, Complex.mul_re, Complex.intCast_re,
    Complex.ofReal_re, Complex.intCast_im, Complex.ofReal_im, mul_zero, sub_zero] at hre
  have hm1 : (0 : ℤ) < m := by exact_mod_cast (by nlinarith [hx.1] : (0 : ℝ) < (m : ℝ))
  have hm2 : m < 1 := by exact_mod_cast (by nlinarith [hx.2] : (m : ℝ) < 1)
  omega

private lemma ofReal_notMem_lattice_Ioc_half_hex (L : PeriodPair) (ω : ℝ) (hω : 0 < ω)
    (hω₁ : L.ω₁ = (ω : ℂ)) (hω₂ : L.ω₂ = zeta3 * L.ω₁) {x : ℝ}
    (hx : x ∈ Ioc 0 (ω / 2)) : (x : ℂ) ∉ L.lattice :=
  ofReal_notMem_lattice_Ioo_hex L ω hω hω₁ hω₂ ⟨hx.1, lt_of_le_of_lt hx.2 (half_lt_self hω)⟩

private lemma derivWeierstrassP_re_ne_zero_Ioo_hex (L : PeriodPair) (ω : ℝ) (hω : 0 < ω)
    (hω₁ : L.ω₁ = (ω : ℂ)) (hω₂ : L.ω₂ = zeta3 * L.ω₁) {x : ℝ}
    (hx : x ∈ Ioo 0 (ω / 2)) : (PeriodPair.derivWeierstrassP L (x : ℂ)).re ≠ 0 := by
  have hx_not := ofReal_notMem_lattice_Ioc_half_hex L ω hω hω₁ hω₂ ⟨hx.1, hx.2.le⟩
  have h2x_not : (2 : ℂ) * (x : ℂ) ∉ L.lattice := by
    rw [show (2 : ℂ) * (x : ℂ) = ((2 * x : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_notMem_lattice_Ioo_hex L ω hω hω₁ hω₂ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hne := (derivWeierstrassP_eq_zero_iff L (x : ℂ) hx_not).not.mpr h2x_not
  exact fun hre => hne (Complex.ext hre (derivWeierstrassP_ofReal_im_eq_zero_hex L ω hω₁ hω₂ x))

private lemma real_ode_Ioc_half_hex (L : PeriodPair) (hg₂ : L.g₂ = 0) (hg₃ : L.g₃ = 4)
    (ω : ℝ) (hω : 0 < ω) (hω₁ : L.ω₁ = (ω : ℂ)) (hω₂ : L.ω₂ = zeta3 * L.ω₁) {x : ℝ}
    (hx : x ∈ Ioc 0 (ω / 2)) :
    (PeriodPair.derivWeierstrassP L (x : ℂ)).re ^ 2 =
      4 * (PeriodPair.weierstrassP L (x : ℂ)).re ^ 3 - 4 := by
  have hsq := L.derivWeierstrassP_sq (x : ℂ) (ofReal_notMem_lattice_Ioc_half_hex L ω hω hω₁ hω₂ hx)
  rw [hg₂, hg₃, zero_mul, sub_zero] at hsq
  have hp_coe : ((PeriodPair.weierstrassP L (x : ℂ)).re : ℂ) = PeriodPair.weierstrassP L (x : ℂ) :=
    Complex.ext rfl (weierstrassP_ofReal_im_eq_zero_hex L ω hω₁ hω₂ x).symm
  have hq_coe :
      ((PeriodPair.derivWeierstrassP L (x : ℂ)).re : ℂ) = PeriodPair.derivWeierstrassP L (x : ℂ) :=
    Complex.ext rfl (derivWeierstrassP_ofReal_im_eq_zero_hex L ω hω₁ hω₂ x).symm
  rw [← hp_coe, ← hq_coe] at hsq
  exact_mod_cast hsq

private lemma exists_near_zero_weierstrassP_gt (L : PeriodPair) (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Ioo (0 : ℝ) δ, B < (PeriodPair.weierstrassP L (y : ℂ)).re := by
  have hval0 : (L.weierstrassPExcept 0 ((0 : ℝ) : ℂ)).re = 0 := by simp [L.weierstrassPExcept_zero 0]
  have hcont0 : ContinuousAt (fun y : ℝ => (L.weierstrassPExcept 0 (y : ℂ)).re) 0 :=
    (Complex.continuous_re.continuousAt.comp
      (by simpa using (L.analyticAt_weierstrassPExcept 0).continuousAt)).comp
      Complex.continuous_ofReal.continuousAt
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont0 1 zero_lt_one
  let M : ℝ := max B 0 + 2
  have hM_pos : 0 < M := by positivity
  refine ⟨min δ₁ (1 / Real.sqrt M), lt_min hδ₁_pos (by positivity), fun y hy => ?_⟩
  have hexc_gt : -1 < (L.weierstrassPExcept 0 (y : ℂ)).re := by
    have hball := hδ₁ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]
      exact lt_of_lt_of_le hy.2 (min_le_left _ _))
    rw [hval0, Real.dist_eq, sub_zero] at hball
    exact (abs_lt.mp hball).1
  have hy_mul : y * Real.sqrt M < 1 :=
    (lt_div_iff₀ (Real.sqrt_pos.mpr hM_pos)).mp (lt_of_lt_of_le hy.2 (min_le_right _ _))
  have hy_sq_mul : y ^ 2 * M < 1 := by
    have hsq : (y * Real.sqrt M) ^ 2 < 1 ^ 2 :=
      sq_lt_sq' (by nlinarith [hy.1, Real.sqrt_nonneg M]) hy_mul
    rw [mul_pow, Real.sq_sqrt hM_pos.le, one_pow] at hsq
    exact hsq
  have hinv_gt : M < 1 / y ^ 2 := (lt_div_iff₀ (sq_pos_of_pos hy.1)).mpr (by linarith)
  have hc := congrArg Complex.re (L.weierstrassPExcept_add (0 : L.lattice) (y : ℂ))
  simp only [ZeroMemClass.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, Complex.add_re] at hc
  have h1 : (1 / (y : ℂ) ^ 2).re = 1 / y ^ 2 := by
    rw [show (1 / (y : ℂ) ^ 2) = ((1 / y ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  linarith [hc, h1, le_max_left B 0]

private lemma ivt_avoid_on_Ioo {f : ℝ → ℝ} {b v : ℝ} (hcont : ∀ y ∈ Ioo 0 b, ContinuousAt f y)
    (hne : ∀ y ∈ Ioo 0 b, f y ≠ v) {x₀ x : ℝ} (hx₀ : x₀ ∈ Ioo 0 b) (hx : x ∈ Ioo 0 b) :
    (v < f x₀ → v < f x) ∧ (f x₀ < v → f x < v) := by
  have hle_x_all : ∀ {a₁ b₁ : ℝ}, Icc a₁ b₁ ⊆ Ioo 0 b → a₁ ≤ b₁ →
      (v ≤ f a₁ ∧ f b₁ ≤ v ∨ f a₁ ≤ v ∧ v ≤ f b₁) → False := by
    intro a₁ b₁ hsub hab hcases
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain ⟨c, hc, hc_eq⟩ := intermediate_value_Icc' hab
        (fun y hy => (hcont y (hsub hy)).continuousWithinAt) ⟨hb, ha⟩
      exact hne c (hsub hc) hc_eq
    · obtain ⟨c, hc, hc_eq⟩ := intermediate_value_Icc hab
        (fun y hy => (hcont y (hsub hy)).continuousWithinAt) ⟨ha, hb⟩
      exact hne c (hsub hc) hc_eq
  refine ⟨fun hlt => by_contra fun hnot => ?_, fun hlt => by_contra fun hnot => ?_⟩
  · have hle_x : f x ≤ v := not_lt.mp hnot
    rcases le_total x₀ x with hle | hle
    · exact hle_x_all (fun y hy => ⟨lt_of_lt_of_le hx₀.1 hy.1, lt_of_le_of_lt hy.2 hx.2⟩) hle (Or.inl ⟨hlt.le, hle_x⟩)
    · exact hle_x_all (fun y hy => ⟨lt_of_lt_of_le hx.1 hy.1, lt_of_le_of_lt hy.2 hx₀.2⟩) hle (Or.inr ⟨hle_x, hlt.le⟩)
  · have hle_x : v ≤ f x := not_lt.mp hnot
    rcases le_total x₀ x with hle | hle
    · exact hle_x_all (fun y hy => ⟨lt_of_lt_of_le hx₀.1 hy.1, lt_of_le_of_lt hy.2 hx.2⟩) hle (Or.inr ⟨hlt.le, hle_x⟩)
    · exact hle_x_all (fun y hy => ⟨lt_of_lt_of_le hx.1 hy.1, lt_of_le_of_lt hy.2 hx₀.2⟩) hle (Or.inl ⟨hle_x, hlt.le⟩)

private lemma derivWeierstrassP_re_neg_Ioo_hex (L : PeriodPair) (ω : ℝ) (hω : 0 < ω)
    (hω₁ : L.ω₁ = (ω : ℂ)) (hω₂ : L.ω₂ = zeta3 * L.ω₁) {x : ℝ}
    (hx : x ∈ Ioo 0 (ω / 2)) : (PeriodPair.derivWeierstrassP L (x : ℂ)).re < 0 := by
  let q : ℝ → ℝ := fun y => (PeriodPair.derivWeierstrassP L (y : ℂ)).re
  have hcont0 : ContinuousAt (fun y : ℝ => (L.derivWeierstrassPExcept 0 (y : ℂ)).re) 0 :=
    (Complex.continuous_re.continuousAt.comp
      (by simpa using (L.analyticAt_derivWeierstrassPExcept 0).continuousAt)).comp Complex.continuous_ofReal.continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont0 1 zero_lt_one
  let x₀ : ℝ := min (δ / 2) (min (ω / 4) 1)
  have hx₀_pos : 0 < x₀ := lt_min (half_pos hδ_pos) (lt_min (by linarith) zero_lt_one)
  have hx₀_mem : x₀ ∈ Ioo 0 (ω / 2) :=
    ⟨hx₀_pos, lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt (min_le_left _ _) (by linarith))⟩
  have hexc_lt : (L.derivWeierstrassPExcept 0 (x₀ : ℂ)).re < 1 := by
    have hball := hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hx₀_pos]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
    have hval0 : (L.derivWeierstrassPExcept 0 ((0 : ℝ) : ℂ)).re = 0 := by simp [L.derivWeierstrassPExcept_zero_zero]
    rw [hval0, Real.dist_eq, sub_zero] at hball; exact (abs_lt.mp hball).2
  have hx₀_le1 : x₀ ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hdiv_ge : 2 ≤ 2 / x₀ ^ 3 := (le_div_iff₀ (pow_pos hx₀_pos 3)).mpr (by nlinarith [hx₀_le1, sq_nonneg x₀])
  have hqx₀ : q x₀ < 0 := by
    have hc := congrArg Complex.re (L.derivWeierstrassPExcept_sub (0 : L.lattice) (x₀ : ℂ))
    simp only [ZeroMemClass.coe_zero, sub_zero, Complex.sub_re] at hc
    have h2 : (2 / (x₀ : ℂ) ^ 3).re = 2 / x₀ ^ 3 := by
      rw [show (2 / (x₀ : ℂ) ^ 3) = ((2 / x₀ ^ 3 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    dsimp [q]; linarith [hc, h2, hexc_lt, hdiv_ge]
  exact (ivt_avoid_on_Ioo (fun y hy => (hasDerivAt_derivWeierstrassP L (y : ℂ)
      (ofReal_notMem_lattice_Ioc_half_hex L ω hω hω₁ hω₂ ⟨hy.1, hy.2.le⟩)).real_of_complex.continuousAt)
    (fun y hy => derivWeierstrassP_re_ne_zero_Ioo_hex L ω hω hω₁ hω₂ hy) hx₀_mem hx).2 hqx₀

private lemma weierstrassP_re_gt_one_Ioo_hex (L : PeriodPair) (hg₂ : L.g₂ = 0) (hg₃ : L.g₃ = 4)
    (ω : ℝ) (hω : 0 < ω) (hω₁ : L.ω₁ = (ω : ℂ)) (hω₂ : L.ω₂ = zeta3 * L.ω₁) {x : ℝ}
    (hx : x ∈ Ioo 0 (ω / 2)) : 1 < (PeriodPair.weierstrassP L (x : ℂ)).re := by
  let p : ℝ → ℝ := fun y => (PeriodPair.weierstrassP L (y : ℂ)).re
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_near_zero_weierstrassP_gt L 1
  let x₀ : ℝ := min (δ / 2) (ω / 4)
  have hx₀_pos : 0 < x₀ := lt_min (half_pos hδ_pos) (by linarith)
  have hx₀_mem : x₀ ∈ Ioo 0 (ω / 2) := ⟨hx₀_pos, lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
  have hpx₀ : 1 < p x₀ := hδ x₀ ⟨hx₀_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)⟩
  exact (ivt_avoid_on_Ioo (fun y hy => (hasDerivAt_weierstrassP L
      (ofReal_notMem_lattice_Ioc_half_hex L ω hω hω₁ hω₂ ⟨hy.1, hy.2.le⟩)).real_of_complex.continuousAt)
    (fun y hy hpy => by
      have hode := real_ode_Ioc_half_hex L hg₂ hg₃ ω hω hω₁ hω₂ ⟨hy.1, hy.2.le⟩
      rw [hpy] at hode
      exact derivWeierstrassP_re_ne_zero_Ioo_hex L ω hω hω₁ hω₂ hy (by nlinarith)) hx₀_mem hx).1 hpx₀

private lemma weierstrassP_re_half_omega1_eq_one_hex (L : PeriodPair) (hg₂ : L.g₂ = 0)
    (hg₃ : L.g₃ = 4) (ω : ℝ) (hω : 0 < ω) (hω₁ : L.ω₁ = (ω : ℂ)) (hω₂ : L.ω₂ = zeta3 * L.ω₁) :
    (PeriodPair.weierstrassP L ((ω / 2 : ℝ) : ℂ)).re = 1 := by
  let p : ℝ → ℝ := fun y => (PeriodPair.weierstrassP L (y : ℂ)).re
  have hhalf_mem : ω / 2 ∈ Ioc 0 (ω / 2) := ⟨half_pos hω, le_rfl⟩
  have hcont : ContinuousAt p (ω / 2) :=
    (hasDerivAt_weierstrassP L
      (ofReal_notMem_lattice_Ioc_half_hex L ω hω hω₁ hω₂ hhalf_mem)).real_of_complex.continuousAt
  have hge1 : 1 ≤ p (ω / 2) := by
    refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (ω / 2)))) ?_
    filter_upwards [Ioo_mem_nhdsLT (half_pos hω)] with y hy
    exact (weierstrassP_re_gt_one_Ioo_hex L hg₂ hg₃ ω hω hω₁ hω₂ hy).le
  have hq0 : (PeriodPair.derivWeierstrassP L ((ω / 2 : ℝ) : ℂ)).re = 0 := by
    rw [show ((ω / 2 : ℝ) : ℂ) = L.ω₁ / 2 by rw [hω₁]; push_cast; ring,
      derivWeierstrassP_half_omega1 L, Complex.zero_re]
  have hode := real_ode_Ioc_half_hex L hg₂ hg₃ ω hω hω₁ hω₂ hhalf_mem
  change (PeriodPair.derivWeierstrassP L ((ω / 2 : ℝ) : ℂ)).re ^ 2 = 4 * p (ω / 2) ^ 3 - 4 at hode
  rw [hq0, zero_pow (by decide : 2 ≠ 0)] at hode
  have h1_pos : 0 < 4 * (p (ω / 2) ^ 2 + p (ω / 2) + 1) := by nlinarith
  have hprod : 4 * (p (ω / 2) ^ 2 + p (ω / 2) + 1) * (p (ω / 2) - 1) = 0 := by
    linear_combination -hode
  linarith [(mul_eq_zero.mp hprod).resolve_left h1_pos.ne']

private noncomputable def hexSubFn (L : PeriodPair) (x : ℝ) : ℝ :=
  if x = 0 then 0 else 1 / Real.sqrt (PeriodPair.weierstrassP L (x : ℂ)).re

private noncomputable def hexSubDeriv (L : PeriodPair) (x : ℝ) : ℝ :=
  Real.sqrt (1 - hexSubFn L x ^ 6)

private lemma hex_sub_data (L : PeriodPair) (hg₂ : L.g₂ = 0) (hg₃ : L.g₃ = 4)
    (ω : ℝ) (hω : 0 < ω) (hω₁ : L.ω₁ = (ω : ℂ)) (hω₂ : L.ω₂ = zeta3 * L.ω₁) :
    ContinuousOn (hexSubFn L) [[0, ω / 2]] ∧
      (∀ x ∈ Ioo (min 0 (ω / 2)) (max 0 (ω / 2)), HasDerivAt (hexSubFn L) (hexSubDeriv L x) x) ∧
      (∀ x ∈ Ioo (min 0 (ω / 2)) (max 0 (ω / 2)), 0 ≤ hexSubDeriv L x) ∧
      (∀ x ∈ Ioo 0 (ω / 2), (1 / Real.sqrt (1 - hexSubFn L x ^ 6)) * hexSubDeriv L x = 1) ∧
      hexSubFn L 0 = 0 ∧ hexSubFn L (ω / 2) = 1 := by
  have hhalf_pos : 0 < ω / 2 := half_pos hω
  have hpos_eq : ∀ {x : ℝ}, 0 < x →
      hexSubFn L x = 1 / Real.sqrt (PeriodPair.weierstrassP L (x : ℂ)).re := fun hx => by
    simp [hexSubFn, hx.ne']
  have hp_ge1 : ∀ x ∈ Ioc 0 (ω / 2), 1 ≤ (PeriodPair.weierstrassP L (x : ℂ)).re := fun x hx =>
    (eq_or_lt_of_le hx.2).elim
      (fun h => h ▸ (weierstrassP_re_half_omega1_eq_one_hex L hg₂ hg₃ ω hω hω₁ hω₂).ge)
      (fun hlt => (weierstrassP_re_gt_one_Ioo_hex L hg₂ hg₃ ω hω hω₁ hω₂ ⟨hx.1, hlt⟩).le)
  have hcont : ContinuousOn (hexSubFn L) [[0, ω / 2]] := by
    rw [uIcc_of_le hhalf_pos.le]
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := exists_near_zero_weierstrassP_gt L ((1 / ε) ^ 2)
      refine ⟨δ, hδ_pos, fun y hy hyd => ?_⟩
      rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
      · simpa using hε
      · have hsqrt_gt : 1 / ε < Real.sqrt (PeriodPair.weierstrassP L (y : ℂ)).re := by
          rw [show 1 / ε = Real.sqrt ((1 / ε) ^ 2) from (Real.sqrt_sq (one_div_pos.mpr hε).le).symm]
          exact Real.sqrt_lt_sqrt (sq_nonneg _)
            (hδ y ⟨hy_pos, by rwa [Real.dist_eq, sub_zero, abs_of_pos hy_pos] at hyd⟩)
        have hsqrt_pos : 0 < Real.sqrt (PeriodPair.weierstrassP L (y : ℂ)).re :=
          lt_trans (one_div_pos.mpr hε) hsqrt_gt
        have hfy_pos : 0 < hexSubFn L y := by rw [hpos_eq hy_pos]; exact one_div_pos.mpr hsqrt_pos
        have hfy_lt : hexSubFn L y < ε := by
          rw [hpos_eq hy_pos, div_lt_iff₀ hsqrt_pos]; linarith [(div_lt_iff₀ hε).mp hsqrt_gt]
        rwa [show hexSubFn L 0 = 0 by simp [hexSubFn], Real.dist_eq, sub_zero, abs_of_pos hfy_pos]
    · have hp_cont : ContinuousAt (fun y : ℝ => (PeriodPair.weierstrassP L (y : ℂ)).re) x :=
        (hasDerivAt_weierstrassP L
          (ofReal_notMem_lattice_Ioc_half_hex L ω hω hω₁ hω₂ ⟨hx_pos, hx.2⟩)).real_of_complex.continuousAt
      have hp_pos : 0 < (PeriodPair.weierstrassP L (x : ℂ)).re :=
        lt_of_lt_of_le zero_lt_one (hp_ge1 x ⟨hx_pos, hx.2⟩)
      have hrat_cont :
          ContinuousAt (fun y : ℝ => 1 / Real.sqrt (PeriodPair.weierstrassP L (y : ℂ)).re) x :=
        continuousAt_const.div hp_cont.sqrt (Real.sqrt_pos.mpr hp_pos).ne'
      have hev : hexSubFn L =ᶠ[𝓝 x] fun y : ℝ =>
          1 / Real.sqrt (PeriodPair.weierstrassP L (y : ℂ)).re := by
        filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hx_pos] with y hy; exact hpos_eq hy
      exact (hrat_cont.congr hev.symm).continuousWithinAt
  have hderiv : ∀ x ∈ Ioo (min 0 (ω / 2)) (max 0 (ω / 2)),
      HasDerivAt (hexSubFn L) (hexSubDeriv L x) x := by
    intro x hx
    rw [min_eq_left hhalf_pos.le, max_eq_right hhalf_pos.le] at hx
    have hp_deriv := (hasDerivAt_weierstrassP L
      (ofReal_notMem_lattice_Ioc_half_hex L ω hω hω₁ hω₂ ⟨hx.1, hx.2.le⟩)).real_of_complex
    have hp_gt := weierstrassP_re_gt_one_Ioo_hex L hg₂ hg₃ ω hω hω₁ hω₂ hx
    have hp_pos : 0 < (PeriodPair.weierstrassP L (x : ℂ)).re := lt_trans zero_lt_one hp_gt
    have hinv_deriv := (hp_deriv.sqrt hp_pos.ne').inv (Real.sqrt_pos.mpr hp_pos).ne'
    have hev : hexSubFn L =ᶠ[𝓝 x] fun y : ℝ =>
        (Real.sqrt (PeriodPair.weierstrassP L (y : ℂ)).re)⁻¹ := by
      filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hx.1] with y hy; rw [hpos_eq hy, one_div]
    refine (hinv_deriv.congr_of_eventuallyEq hev).congr_deriv ?_
    let pval := (PeriodPair.weierstrassP L (x : ℂ)).re
    let qval := (PeriodPair.derivWeierstrassP L (x : ℂ)).re
    change -(qval / (2 * Real.sqrt pval)) / Real.sqrt pval ^ 2 = hexSubDeriv L x
    have hq_neg : qval < 0 := derivWeierstrassP_re_neg_Ioo_hex L ω hω hω₁ hω₂ hx
    have hlhs_nonneg : 0 ≤ -(qval / (2 * Real.sqrt pval)) / Real.sqrt pval ^ 2 :=
      div_nonneg (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hq_neg.le (by positivity)))
        (sq_nonneg _)
    have hsqrt_sq : Real.sqrt pval ^ 2 = pval := Real.sq_sqrt hp_pos.le
    have hsqrt_pow6 : Real.sqrt pval ^ 6 = pval ^ 3 := by
      calc Real.sqrt pval ^ 6 = (Real.sqrt pval ^ 2) ^ 3 := by ring
        _ = pval ^ 3 := by rw [hsqrt_sq]
    have h1sub_nonneg : 0 ≤ 1 - hexSubFn L x ^ 6 := by
      rw [hpos_eq hx.1, one_div, inv_pow, hsqrt_pow6]
      linarith [inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp_gt (by decide : 3 ≠ 0))]
    refine (sq_eq_sq₀ hlhs_nonneg (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt h1sub_nonneg, hpos_eq hx.1]
    have hode := real_ode_Ioc_half_hex L hg₂ hg₃ ω hω hω₁ hω₂ ⟨hx.1, hx.2.le⟩
    change qval ^ 2 = 4 * pval ^ 3 - 4 at hode
    calc (-(qval / (2 * Real.sqrt pval)) / Real.sqrt pval ^ 2) ^ 2
        = qval ^ 2 / (4 * (Real.sqrt pval ^ 2) ^ 3) := by ring
      _ = (4 * pval ^ 3 - 4) / (4 * pval ^ 3) := by rw [hsqrt_sq, hode]
      _ = 1 - 1 / pval ^ 3 := by
          rw [sub_div, div_self (by positivity), show (4 : ℝ) / (4 * pval ^ 3) = 1 / pval ^ 3 by ring]
      _ = 1 - (1 / Real.sqrt pval) ^ 6 := by rw [div_pow, one_pow, hsqrt_pow6]
  refine ⟨hcont, hderiv, fun _ _ => Real.sqrt_nonneg _, fun x hx => ?_, by simp [hexSubFn],
    by rw [hpos_eq hhalf_pos, weierstrassP_re_half_omega1_eq_one_hex L hg₂ hg₃ ω hω hω₁ hω₂,
      Real.sqrt_one, div_one]⟩
  have hp_gt := weierstrassP_re_gt_one_Ioo_hex L hg₂ hg₃ ω hω hω₁ hω₂ hx
  have hp_pos : 0 < (PeriodPair.weierstrassP L (x : ℂ)).re := lt_trans zero_lt_one hp_gt
  have hsqrt_pow6 : Real.sqrt (PeriodPair.weierstrassP L (x : ℂ)).re ^ 6 =
      (PeriodPair.weierstrassP L (x : ℂ)).re ^ 3 := by
    calc Real.sqrt (PeriodPair.weierstrassP L (x : ℂ)).re ^ 6
        = (Real.sqrt (PeriodPair.weierstrassP L (x : ℂ)).re ^ 2) ^ 3 := by ring
      _ = (PeriodPair.weierstrassP L (x : ℂ)).re ^ 3 := by rw [Real.sq_sqrt hp_pos.le]
  have hsqrt_pos : 0 < 1 - hexSubFn L x ^ 6 := by
    rw [hpos_eq hx.1, one_div, inv_pow, hsqrt_pow6]
    linarith [inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp_gt (by decide : 3 ≠ 0))]
  dsimp [hexSubDeriv]
  exact div_mul_cancel₀ 1 (Real.sqrt_pos.mpr hsqrt_pos).ne'

private lemma omega1_eq_two_mul_hex_integral
    (L : PeriodPair) (hg₂ : L.g₂ = 0) (hg₃ : L.g₃ = 4)
    (ω : ℝ) (hω : 0 < ω) (hω₁ : L.ω₁ = (ω : ℂ)) (hω₂ : L.ω₂ = zeta3 * L.ω₁) :
    ω = 2 * ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 6) := by
  obtain ⟨hcont, hderiv, hnonneg, hmul_one, hf0, hf_half⟩ :=
    hex_sub_data L hg₂ hg₃ ω hω hω₁ hω₂
  let g : ℝ → ℝ := fun t => 1 / Real.sqrt (1 - t ^ 6)
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := 0) (b := ω / 2)
    (g := g) hcont hderiv hnonneg
  rw [hf0, hf_half] at hsub
  have hlhs : (∫ x in (0 : ℝ)..(ω / 2), (g ∘ hexSubFn L) x * hexSubDeriv L x) = ω / 2 := by
    have hae : ∀ᵐ (x : ℝ) ∂volume, x ∈ Ι (0 : ℝ) (ω / 2) →
        (g ∘ hexSubFn L) x * hexSubDeriv L x = (1 : ℝ) := by
      filter_upwards [show ∀ᵐ (x : ℝ) ∂volume, x ≠ ω / 2 from by rw [ae_iff]; simp] with x hne hx
      rw [uIoc_of_le (half_pos hω).le] at hx
      exact hmul_one x ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩
    rw [intervalIntegral.integral_congr_ae hae, integral_one, sub_zero]
  rw [show ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 6) = ω / 2 from hsub.symm.trans hlhs]
  ring

private lemma intervalIntegrable_hex :
    IntervalIntegrable (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 6)) volume 0 1 := by
  obtain ⟨L, ω, hω, hω₁, hω₂, hg₂, hg₃⟩ := exists_periodPair_g2_zero_g3_four_real
  obtain ⟨hcont, hderiv, hnonneg, hmul_one, hf0, hf_half⟩ :=
    hex_sub_data L hg₂ hg₃ ω hω hω₁ hω₂
  have hiff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg (a := 0) (b := ω / 2)
    (g := fun t : ℝ => 1 / Real.sqrt (1 - t ^ 6)) hcont hderiv hnonneg
  rw [hf0, hf_half] at hiff
  refine hiff.mp ((intervalIntegrable_const (c := (1 : ℝ))).congr_uIoo fun x hx => ?_)
  rw [uIoo_of_le (half_pos hω).le] at hx
  exact (hmul_one x hx).symm

private lemma integral_inv_sqrt_one_sub_pow_six_eq_gamma :
    ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 6) =
      (1 / 6 : ℝ) * (Real.Gamma (1 / 6) * Real.Gamma (1 / 2) / Real.Gamma (1 / 6 + 1 / 2)) := by
  have hbeta : ∫ u in (0 : ℝ)..1, u ^ ((1 : ℝ) / 6 - 1) * (1 - u) ^ ((1 : ℝ) / 2 - 1) =
      Real.Gamma (1 / 6) * Real.Gamma (1 / 2) / Real.Gamma (1 / 6 + 1 / 2) := by
    have h := Complex.betaIntegral_eq_Gamma_mul_div (1 / 6 : ℂ) (1 / 2 : ℂ) (by norm_num) (by norm_num)
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo] at h
    have h_congr :
        (∫ u in Ioo (0 : ℝ) 1,
          (u : ℂ) ^ ((1 / 6 : ℂ) - 1) * (1 - (u : ℂ)) ^ ((1 / 2 : ℂ) - 1)) =
          ∫ u in Ioo (0 : ℝ) 1, ((u ^ ((1 : ℝ) / 6 - 1) * (1 - u) ^ ((1 : ℝ) / 2 - 1) : ℝ) : ℂ) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu => by
        rw [show (1 / 6 : ℂ) - 1 = (((1 : ℝ) / 6 - 1 : ℝ) : ℂ) by norm_num,
          show (1 / 2 : ℂ) - 1 = (((1 : ℝ) / 2 - 1 : ℝ) : ℂ) by norm_num,
          show (1 : ℂ) - (u : ℂ) = ((1 - u : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow hu.1.le, ← Complex.ofReal_cpow (sub_nonneg.mpr hu.2.le),
          ← Complex.ofReal_mul]
    rw [h_congr, integral_complex_ofReal, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      show (1 / 6 : ℂ) + 1 / 2 = (((1 : ℝ) / 6 + 1 / 2 : ℝ) : ℂ) by norm_num,
      show (1 / 6 : ℂ) = (((1 : ℝ) / 6 : ℝ) : ℂ) by norm_num,
      show (1 / 2 : ℂ) = (((1 : ℝ) / 2 : ℝ) : ℂ) by norm_num,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_div] at h
    exact Complex.ofReal_inj.mp h
  have himg : (fun t : ℝ => t ^ 6) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u
    refine ⟨fun ⟨t, ht, h⟩ => h ▸ ⟨pow_pos ht.1 6, pow_lt_one₀ ht.1.le ht.2 (by decide)⟩,
      fun hu => ⟨u ^ ((1 : ℝ) / 6),
        ⟨Real.rpow_pos_of_pos hu.1 _, Real.rpow_lt_one hu.1.le hu.2 (by positivity)⟩, by
          dsimp only; rw [← Real.rpow_natCast, ← Real.rpow_mul hu.1.le]; norm_num⟩⟩
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))
    (fun t _ => by simpa using (hasDerivAt_pow 6 t).hasDerivWithinAt)
    (fun _ hx _ hy hxy => (pow_left_inj₀ hx.1.le hy.1.le (by decide)).mp hxy)
    (fun u : ℝ => u ^ ((1 : ℝ) / 6 - 1) * (1 - u) ^ ((1 : ℝ) / 2 - 1))
  rw [himg] at hsub
  have hcongr :
      (∫ t in Ioo (0 : ℝ) 1,
        |(6 : ℝ) * t ^ 5| • ((t ^ 6) ^ ((1 : ℝ) / 6 - 1) * (1 - t ^ 6) ^ ((1 : ℝ) / 2 - 1))) =
        ∫ t in Ioo (0 : ℝ) 1, (6 : ℝ) * (1 / Real.sqrt (1 - t ^ 6)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hpow : t ^ 5 * (t ^ 6) ^ ((1 : ℝ) / 6 - 1) = 1 := by
      rw [← Real.rpow_natCast t 5, ← Real.rpow_natCast t 6, ← Real.rpow_mul ht.1.le, ← Real.rpow_add ht.1]; norm_num
    have hsqrt : (1 - t ^ 6) ^ ((1 : ℝ) / 2 - 1) = 1 / Real.sqrt (1 - t ^ 6) := by
      rw [show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (sub_nonneg.mpr (pow_lt_one₀ ht.1.le ht.2 (by decide)).le), ← Real.sqrt_eq_rpow, ← one_div]
    rw [smul_eq_mul, abs_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht.1.le 5)), mul_assoc, ← mul_assoc (t ^ 5), hpow, one_mul, hsqrt]
  rw [hcongr, MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hsub
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), hbeta] at hsub
  rw [hsub]; ring

private lemma two_mul_hex_integral_eq_gamma :
    2 * ∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 6) =
      Real.Gamma (1 / 3) ^ 3 / (2 ^ ((4 : ℝ) / 3) * Real.pi) := by
  rw [integral_inv_sqrt_one_sub_pow_six_eq_gamma]; norm_num; rw [Real.Gamma_one_half_eq]
  have hg13_ne : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hg23_ne : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hg16 : Real.Gamma (1 / 6) = Real.Gamma (1 / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt Real.pi / Real.Gamma (2 / 3) := by
    have hdup := Real.Gamma_mul_Gamma_add_half (1 / 6 : ℝ); norm_num at hdup; exact (eq_div_iff hg23_ne).mpr hdup
  have hg23 : Real.Gamma (2 / 3) = 2 * Real.pi / (Real.sqrt 3 * Real.Gamma (1 / 3)) := by
    have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three] at hrefl
    rw [eq_div_iff (by positivity)]
    nlinarith [(by rw [hrefl, div_mul_cancel₀ Real.pi (by positivity)] : Real.Gamma (1 / 3) * Real.Gamma (2 / 3) * (Real.sqrt 3 / 2) = Real.pi)]
  have h2pow : (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) / 3) = 4 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpisq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hfrac : Real.Gamma (1 / 6) / Real.Gamma (2 / 3) =
      Real.Gamma (1 / 3) ^ 3 * 3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt Real.pi / (4 * Real.pi ^ 2) := by
    rw [hg16, hg23]; field_simp [hg13_ne, Real.pi_pos.ne']; rw [h3sq]; ring
  rw [show 2 * ((1 / 6 : ℝ) * (Real.Gamma (1 / 6) * Real.sqrt Real.pi / Real.Gamma (2 / 3))) =
      (1 / 3 : ℝ) * (Real.Gamma (1 / 6) / Real.Gamma (2 / 3)) * Real.sqrt Real.pi by ring, hfrac]
  field_simp [Real.pi_pos.ne', (by positivity : (2 : ℝ) ^ ((4 : ℝ) / 3) ≠ 0)]
  rw [hpisq]
  calc (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.pi * (2 : ℝ) ^ ((4 : ℝ) / 3)
      = ((2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) / 3)) * Real.pi := by ring
    _ = 4 * Real.pi := by rw [h2pow]

/-- For a hexagonal lattice with `g₂ = 0`, `g₃ = 4`, positive real first period `ω`, and
`ω₂ = exp (2 * pi * i / 3) * ω₁`, the real period equals `Γ(1 / 3) ^ 3 / (2 ^ (4 / 3) * π)`. -/
theorem omega1_eq_gamma_third_cube_div_pi :
    ∀ (L : PeriodPair), L.g₂ = 0 → L.g₃ = 4 →
      ∀ (ω : ℝ), 0 < ω → L.ω₁ = (ω : ℂ) →
      L.ω₂ = Complex.exp (2 * Real.pi * Complex.I / 3) * L.ω₁ →
      ω = Real.Gamma (1 / 3) ^ 3 / (2 ^ ((4 : ℝ) / 3) * Real.pi) := fun L hg₂ hg₃ ω hω hω₁ hω₂ =>
  (omega1_eq_two_mul_hex_integral L hg₂ hg₃ ω hω hω₁ hω₂).trans two_mul_hex_integral_eq_gamma

end HexagonalPeriodIntegral

section HexagonalCMQuasiPeriods

/-- CM transformation of `weierstrassZeta` on any hexagonal lattice
`L.ω₂ = Complex.exp (2 * Real.pi * Complex.I / 3) * L.ω₁`. -/
theorem weierstrassZeta_mul_zeta3_of_hexagonal :
    ∀ L : PeriodPair, L.ω₂ = Complex.exp (2 * Real.pi * Complex.I / 3) * L.ω₁ →
      ∀ z : ℂ, z ∉ L.lattice →
        weierstrassZeta L (Complex.exp (2 * Real.pi * Complex.I / 3) * z) =
          Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 * weierstrassZeta L z := by
  intro L hω₂ z hz
  change weierstrassZeta L (zeta3 * z) = zeta3 ^ 2 * weierstrassZeta L z
  have hω₂' : L.ω₂ = zeta3 * L.ω₁ := hω₂
  let H : ℂ → ℂ := fun w => weierstrassZeta L (zeta3 * w) - zeta3 ^ 2 * weierstrassZeta L w
  have hderiv : ∀ w ∈ (L.lattice : Set ℂ)ᶜ, HasDerivAt H 0 w := fun w hw => by
    have h1 := (hasDerivAt_weierstrassZeta L (zeta3 * w)
      ((mul_zeta3_mem_lattice_iff L hω₂' w).not.mpr hw)).comp w ((hasDerivAt_id' w).const_mul zeta3)
    have h2 := (hasDerivAt_weierstrassZeta L w hw).const_mul (zeta3 ^ 2)
    refine (h1.sub h2).congr_deriv ?_
    rw [weierstrassP_mul_zeta3_of_hexagonal L hω₂' w]; ring
  have heq : Set.EqOn H (fun _ => H z) (L.lattice : Set ℂ)ᶜ :=
    IsOpen.eqOn_of_deriv_eq L.isClosed_lattice.isOpen_compl (isPreconnected_compl_lattice L)
      (fun w hw => (hderiv w hw).differentiableAt.differentiableWithinAt)
      (differentiableOn_const (H z)) (fun w hw => by rw [(hderiv w hw).deriv, deriv_const]) hz rfl
  have hconst : H (-z) = H z := heq (fun hm => hz (by simpa using L.lattice.neg_mem hm))
  have hodd : H (-z) = -H z := by dsimp [H]; rw [mul_neg, weierstrassZeta_neg, weierstrassZeta_neg]; ring
  have hHz : H z = 0 := by linear_combination (hconst.symm.trans hodd) / 2
  dsimp [H] at hHz
  linear_combination hHz

/-- On any hexagonal lattice `L.ω₂ = Complex.exp (2 * Real.pi * Complex.I / 3) * L.ω₁`, the
second quasi-period satisfies `weierstrassEta2 L = Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 * weierstrassEta1 L`. -/
theorem weierstrassEta2_eq_zeta3_sq_mul_eta1_of_hexagonal :
    ∀ L : PeriodPair, L.ω₂ = Complex.exp (2 * Real.pi * Complex.I / 3) * L.ω₁ →
      weierstrassEta2 L = Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 * weierstrassEta1 L := by
  intro L hω₂
  unfold weierstrassEta2 weierstrassEta1
  rw [show L.ω₂ / 2 = Complex.exp (2 * Real.pi * Complex.I / 3) * (L.ω₁ / 2) by rw [hω₂]; ring,
    weierstrassZeta_mul_zeta3_of_hexagonal L hω₂ (L.ω₁ / 2) L.ω₁_div_two_notMem_lattice]
  ring

/-- On any hexagonal lattice `L.ω₂ = Complex.exp (2 * Real.pi * Complex.I / 3) * L.ω₁`,
`weierstrassEta1 L * L.ω₁ = 2 * Real.pi / Real.sqrt 3`. -/
theorem weierstrassEta1_mul_omega1_eq_of_hexagonal :
    ∀ L : PeriodPair, L.ω₂ = Complex.exp (2 * Real.pi * Complex.I / 3) * L.ω₁ →
      weierstrassEta1 L * L.ω₁ = ((2 * Real.pi / Real.sqrt 3 : ℝ) : ℂ) := by
  intro L hω₂
  have him : 0 < (L.ω₂ / L.ω₁).im := by
    have hdiv : L.ω₂ / L.ω₁ = zeta3 := by
      rw [hω₂]; change zeta3 * L.ω₁ / L.ω₁ = zeta3; field_simp [omega1_ne_zero L]
    rw [hdiv]
    exact zeta3_im_pos
  have hleg := legendre_relation L
  simp only [him, ↓reduceIte] at hleg
  rw [weierstrassEta2_eq_zeta3_sq_mul_eta1_of_hexagonal L hω₂, hω₂] at hleg
  change weierstrassEta1 L * (zeta3 * L.ω₁) - zeta3 ^ 2 * weierstrassEta1 L * L.ω₁ =
    2 * (Real.pi : ℂ) * Complex.I at hleg
  have hfac : (zeta3 - zeta3 ^ 2) * (weierstrassEta1 L * L.ω₁) = 2 * (Real.pi : ℂ) * Complex.I := by
    linear_combination hleg
  rw [zeta3_sub_sq] at hfac
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hne : (((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hsqrt3_pos.ne') Complex.I_ne_zero
  have hrhs :
      (((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) * ((2 * Real.pi / Real.sqrt 3 : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I := by
    push_cast; field_simp [hsqrt3_pos.ne']
  exact mul_left_cancel₀ hne (hfac.trans hrhs.symm)

end HexagonalCMQuasiPeriods

section UnconditionalTranscendence

private lemma transcendental_of_ofReal_hex {r : ℝ} (h : Transcendental ℚ (r : ℂ)) :
    Transcendental ℚ r :=
  Transcendental.of_ringHom_of_comp_eq (f := RingHom.id ℚ) (g := Complex.ofRealHom) h
    Function.injective_id (by ext; simp)

private lemma two_rpow_four_thirds_cube : ((2 : ℝ) ^ ((4 : ℝ) / 3)) ^ 3 = 16 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

private lemma hex_witness_data :
    ∃ (L : PeriodPair) (ω : ℝ),
      0 < ω ∧ L.ω₁ = (ω : ℂ) ∧ IsAlgebraic ℚ L.g₂ ∧ IsAlgebraic ℚ L.g₃ ∧
      Real.Gamma (1 / 3) ^ 3 = (2 : ℝ) ^ ((4 : ℝ) / 3) * Real.pi * ω := by
  obtain ⟨L, ω, hω, hω₁, hω₂, hg₂, hg₃⟩ := exists_periodPair_g2_zero_g3_four_real
  refine ⟨L, ω, hω, hω₁, by rw [hg₂]; exact isAlgebraic_zero,
    by rw [hg₃, show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num]; exact isAlgebraic_natCast 4, ?_⟩
  rw [omega1_eq_gamma_third_cube_div_pi L hg₂ hg₃ ω hω hω₁ hω₂]
  field_simp [(by positivity : (2 : ℝ) ^ ((4 : ℝ) / 3) * Real.pi ≠ 0)]

/-- Unconditional transcendence of `Real.Gamma (1 / 3) ^ 3 / Real.pi` over `ℚ`. -/
theorem transcendental_gamma_third_cube_div_pi :
    Transcendental ℚ (Real.Gamma (1 / 3) ^ 3 / Real.pi) := by
  obtain ⟨L, ω, _, hω₁, hg₂_alg, hg₃_alg, hg₃_eq⟩ := hex_witness_data
  have hcube : (Real.Gamma (1 / 3) ^ 3 / Real.pi) ^ 3 = 16 * ω ^ 3 := by
    have hmul : Real.Gamma (1 / 3) ^ 3 / Real.pi = (2 : ℝ) ^ ((4 : ℝ) / 3) * ω := by
      rw [hg₃_eq]; field_simp [Real.pi_pos.ne']
    rw [hmul, mul_pow, two_rpow_four_thirds_cube]
  have hω₁_tr := schneider_all_nonzero_lattice_periods_transcendental L hg₂_alg hg₃_alg L.ω₁
    L.ω₁_mem_lattice (omega1_ne_zero L)
  rw [hω₁] at hω₁_tr
  intro halg
  apply transcendental_of_ofReal_hex hω₁_tr
  have hω3_alg : IsAlgebraic ℚ (ω ^ 3) := by
    rw [show ω ^ 3 = ((1 / 16 : ℚ) : ℝ) * (Real.Gamma (1 / 3) ^ 3 / Real.pi) ^ 3 by
      rw [hcube]; push_cast; ring]
    exact (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (1 / 16 : ℚ)).mul (halg.pow 3)
  exact hω3_alg.of_pow (by decide : 0 < 3)

/-- Unconditional transcendence of `Real.Gamma (1 / 3) ^ 3 / Real.pi ^ 2` over `ℚ`. -/
theorem transcendental_gamma_third_cube_div_pi_sq :
    Transcendental ℚ (Real.Gamma (1 / 3) ^ 3 / Real.pi ^ 2) := by
  obtain ⟨L, ω, hω, hω₁, hg₂_alg, hg₃_alg, hg₃_eq⟩ := hex_witness_data
  have hprod : (Real.Gamma (1 / 3) ^ 3 / Real.pi ^ 2) * (Real.pi / ω) = (2 : ℝ) ^ ((4 : ℝ) / 3) := by
    rw [hg₃_eq]; field_simp [Real.pi_pos.ne', hω.ne']
  have hcube : (Real.Gamma (1 / 3) ^ 3 / Real.pi ^ 2) ^ 3 * (Real.pi / ω) ^ 3 = 16 := by
    calc (Real.Gamma (1 / 3) ^ 3 / Real.pi ^ 2) ^ 3 * (Real.pi / ω) ^ 3
        = ((Real.Gamma (1 / 3) ^ 3 / Real.pi ^ 2) * (Real.pi / ω)) ^ 3 := by ring
      _ = 16 := by rw [hprod, two_rpow_four_thirds_cube]
  have hpi_tr := transcendental_pi_div_lattice_point L hg₂_alg hg₃_alg L.ω₁ L.ω₁_mem_lattice
    (omega1_ne_zero L)
  rw [show (Real.pi : ℂ) / L.ω₁ = ((Real.pi / ω : ℝ) : ℂ) by rw [hω₁]; push_cast; rfl] at hpi_tr
  intro halg
  apply transcendental_of_ofReal_hex hpi_tr
  have hG_ne : (Real.Gamma (1 / 3) ^ 3 / Real.pi ^ 2) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (div_ne_zero (pow_ne_zero 3 (Real.Gamma_pos_of_pos (by norm_num)).ne')
      (pow_ne_zero 2 Real.pi_pos.ne'))
  have hpiω3_alg : IsAlgebraic ℚ ((Real.pi / ω) ^ 3) := by
    have heq : (Real.pi / ω) ^ 3 = ((16 : ℚ) : ℝ) * ((Real.Gamma (1 / 3) ^ 3 / Real.pi ^ 2) ^ 3)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hG_ne]; push_cast; linarith [hcube]
    rw [heq]
    exact (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (16 : ℚ)).mul ((halg.pow 3).inv)
  exact hpiω3_alg.of_pow (by decide : 0 < 3)

end UnconditionalTranscendence

section ChudnovskyReduction

private lemma algIndep_pair_iff_transcendental_hex (a b : ℝ) :
    AlgebraicIndependent ℚ (Matrix.vecCons a (Matrix.vecCons b Matrix.vecEmpty)) ↔
      Transcendental ℚ a ∧ Transcendental (Algebra.adjoin ℚ ({a} : Set ℝ)) b := by
  let x : Fin 2 → ℝ := Matrix.vecCons a (Matrix.vecCons b Matrix.vecEmpty)
  change AlgebraicIndependent ℚ x ↔ _
  rw [AlgebraicIndependent.iff_transcendental_adjoin_image (i := (1 : Fin 2))]
  have : Subsingleton {j : Fin 2 // j ≠ 1} := ⟨fun ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ => by
    fin_cases j₁ <;> fin_cases j₂ <;> simp at hj₁ hj₂ ⊢⟩
  have h1 : AlgebraicIndependent ℚ (fun j : {j : Fin 2 // j ≠ 1} => x j) ↔ Transcendental ℚ a := by
    rw [algebraicIndependent_singleton_iff (⟨0, by decide⟩ : {j : Fin 2 // j ≠ 1})]
    rfl
  have himg : x '' ({(1 : Fin 2)}ᶜ : Set (Fin 2)) = ({a} : Set ℝ) := by
    ext y
    constructor
    · rintro ⟨j, hj, rfl⟩
      fin_cases j
      · exact Set.mem_singleton a
      · exact False.elim (hj rfl)
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨0, by decide, rfl⟩
  rw [h1, himg]; rfl

private lemma algIndep_swap_pair (u v : ℝ)
    (h : AlgebraicIndependent ℚ (Matrix.vecCons u (Matrix.vecCons v Matrix.vecEmpty))) :
    AlgebraicIndependent ℚ (Matrix.vecCons v (Matrix.vecCons u Matrix.vecEmpty)) := by
  have hswap := h.comp (Equiv.swap (0 : Fin 2) 1) (Equiv.injective _)
  rwa [show Matrix.vecCons u (Matrix.vecCons v Matrix.vecEmpty) ∘ Equiv.swap (0 : Fin 2) 1 =
    Matrix.vecCons v (Matrix.vecCons u Matrix.vecEmpty) by ext j; fin_cases j <;> simp] at hswap

private lemma algIndep_ab_to_a_omega (a b ω : ℝ) (ha_ne : a ≠ 0)
    (hrel : ω ^ 2 * (3 * b ^ 2) = 4 * a ^ 2)
    (hind : AlgebraicIndependent ℚ (Matrix.vecCons a (Matrix.vecCons b Matrix.vecEmpty))) :
    AlgebraicIndependent ℚ (Matrix.vecCons a (Matrix.vecCons ω Matrix.vecEmpty)) := by
  obtain ⟨ha_tr, hb_tr⟩ := (algIndep_pair_iff_transcendental_hex a b).mp hind
  let R_a : Subalgebra ℚ ℝ := Algebra.adjoin ℚ ({a} : Set ℝ)
  let aR : R_a := ⟨a, Algebra.subset_adjoin (Set.mem_singleton a)⟩
  let c4a2 : R_a := ⟨4 * a ^ 2, R_a.mul_mem (R_a.natCast_mem 4) (R_a.pow_mem aR.2 2)⟩
  refine (algIndep_pair_iff_transcendental_hex a ω).mpr ⟨ha_tr, fun hω_alg => hb_tr ?_⟩
  obtain ⟨p, hp0, hpeval⟩ := hω_alg.pow 2
  let d : ℕ := p.natDegree
  let q : Polynomial R_a :=
    ∑ i ∈ Finset.range (d + 1), Polynomial.C (p.coeff i * c4a2 ^ i) * Polynomial.X ^ (d - i)
  have h3b2_alg : IsAlgebraic R_a (3 * b ^ 2) := ⟨q, fun hq0 => by
    have hcoeff0 : q.coeff 0 = 0 := by rw [hq0, Polynomial.coeff_zero]
    have hq_c0 : q.coeff 0 = p.coeff d * c4a2 ^ d := by
      dsimp [q]; rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single d]
      · rw [Nat.sub_self, pow_zero, mul_one, Polynomial.lcoeff_apply, Polynomial.coeff_C_zero]
      · intro i hi _; have hdsub : d - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
        simp [Polynomial.lcoeff_apply, hdsub.symm]
      · exact fun hd_not => False.elim (hd_not (Finset.mem_range.mpr (Nat.lt_succ_self d)))
    rw [hq_c0] at hcoeff0
    have hval0 : (p.coeff d : ℝ) * (4 * a ^ 2) ^ d = 0 := by
      simpa [Subalgebra.coe_mul, Subalgebra.coe_pow, c4a2] using congrArg Subtype.val hcoeff0
    rcases mul_eq_zero.mp hval0 with hpd | had
    · exact Polynomial.leadingCoeff_ne_zero.mpr hp0 (Subtype.ext hpd)
    · exact pow_ne_zero d (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha_ne)) had, by
    dsimp [q]; rw [map_sum]
    have hterm : ∀ i ∈ Finset.range (d + 1),
        (Polynomial.aeval (3 * b ^ 2)) (Polynomial.C (p.coeff i * c4a2 ^ i) * Polynomial.X ^ (d - i)) =
          (3 * b ^ 2) ^ d * ((p.coeff i : ℝ) * (ω ^ 2) ^ i) := fun i hi => by
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      change (p.coeff i : ℝ) * (4 * a ^ 2) ^ i * (3 * b ^ 2) ^ (d - i) = (3 * b ^ 2) ^ d * ((p.coeff i : ℝ) * (ω ^ 2) ^ i)
      rw [← hrel, mul_pow]
      calc (p.coeff i : ℝ) * ((ω ^ 2) ^ i * (3 * b ^ 2) ^ i) * (3 * b ^ 2) ^ (d - i)
          = ((3 * b ^ 2) ^ i * (3 * b ^ 2) ^ (d - i)) * ((p.coeff i : ℝ) * (ω ^ 2) ^ i) := by ring
        _ = (3 * b ^ 2) ^ d * ((p.coeff i : ℝ) * (ω ^ 2) ^ i) := by rw [← pow_add, Nat.add_sub_cancel' hi_le]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self d)] at *
    rw [show ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℝ) * (ω ^ 2) ^ i = 0 from hpeval, mul_zero] ⟩
  let c3 : R_a := ⟨3, R_a.natCast_mem 3⟩
  have hc3_nzd : c3 ∈ nonZeroDivisors R_a := mem_nonZeroDivisors_of_ne_zero fun hc0 => by
    have : (3 : ℝ) = 0 := congrArg Subtype.val hc0
    norm_num at this
  have h3b2_smul : IsAlgebraic R_a (c3 • (b ^ 2)) := h3b2_alg
  exact (h3b2_smul.of_smul hc3_nzd).of_pow (by decide : 0 < 2)

/-- Exact Chudnovsky reduction from `(Real.pi / L.ω₁, weierstrassEta1 L / L.ω₁)` on the
`g₂ = 0, g₃ = 4` hexagonal lattice to algebraic independence over `ℚ` of `(Real.pi, Real.Gamma (1 / 3))`. -/
theorem algIndep_pi_gamma_third_of_algIndep_pi_div_omega1_eta1_div_omega1 :
    ∀ L : PeriodPair, L.g₂ = 0 → L.g₃ = 4 →
      (∃ ω : ℝ, 0 < ω ∧ L.ω₁ = (ω : ℂ)) →
      L.ω₂ = Complex.exp (2 * Real.pi * Complex.I / 3) * L.ω₁ →
      AlgebraicIndependent ℚ
        (Matrix.vecCons ((Real.pi : ℂ) / L.ω₁)
          (Matrix.vecCons (weierstrassEta1 L / L.ω₁) Matrix.vecEmpty)) →
      AlgebraicIndependent ℚ
        (Matrix.vecCons Real.pi (Matrix.vecCons (Real.Gamma (1 / 3)) Matrix.vecEmpty)) := by
  rintro L hg₂ hg₃ ⟨ω, hω, hω₁⟩ hω₂ hind
  have hη₁_mul := weierstrassEta1_mul_omega1_eq_of_hexagonal L hω₂
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  have hη₁ : weierstrassEta1 L = ((2 * Real.pi / (Real.sqrt 3 * ω) : ℝ) : ℂ) := by
    rw [hω₁] at hη₁_mul
    rw [eq_div_of_mul_eq hωC hη₁_mul]; push_cast; ring
  let a : ℝ := Real.pi / ω
  let b : ℝ := 2 * Real.pi / (Real.sqrt 3 * ω ^ 2)
  have hrel : ω ^ 2 * (3 * b ^ 2) = 4 * a ^ 2 := by
    dsimp [a, b]; field_simp [hω.ne']; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  let y : Fin 2 → ℝ := Matrix.vecCons a (Matrix.vecCons b Matrix.vecEmpty)
  have hcomp_y : Complex.ofRealHom ∘ y =
      Matrix.vecCons ((Real.pi : ℂ) / L.ω₁)
        (Matrix.vecCons (weierstrassEta1 L / L.ω₁) Matrix.vecEmpty) := by
    ext j
    fin_cases j
    · simp [y, a, hω₁]
    · simp only [Function.comp_apply, y, b, hη₁, hω₁]
      change ((2 * Real.pi / (Real.sqrt 3 * ω ^ 2) : ℝ) : ℂ) =
        ((2 * Real.pi / (Real.sqrt 3 * ω) : ℝ) : ℂ) / (ω : ℂ)
      push_cast; field_simp [hωC]
  have hy_ind : AlgebraicIndependent ℚ y :=
    AlgebraicIndependent.of_ringHom_of_comp_eq (RingHom.id ℚ) Complex.ofRealHom
      (by rwa [hcomp_y]) Function.injective_id (by ext q; simp)
  have hωa := algIndep_swap_pair a ω
    (algIndep_ab_to_a_omega a b ω (div_ne_zero Real.pi_pos.ne' hω.ne') hrel hy_ind)
  obtain ⟨hω_tr, ha_tr_ω⟩ := (algIndep_pair_iff_transcendental_hex ω a).mp hωa
  let R_ω : Subalgebra ℚ ℝ := Algebra.adjoin ℚ ({ω} : Set ℝ)
  let wR : R_ω := ⟨ω, Algebra.subset_adjoin (Set.mem_singleton ω)⟩
  have hw_nzd : wR ∈ nonZeroDivisors R_ω :=
    mem_nonZeroDivisors_of_ne_zero fun hw0 => hω.ne' (congrArg Subtype.val hw0)
  have hpi_tr_ω : Transcendental R_ω Real.pi := fun hpi_alg => ha_tr_ω (by
    have hsmul : wR • a = Real.pi := mul_div_cancel₀ Real.pi hω.ne'
    exact (show IsAlgebraic R_ω (wR • a) by rwa [hsmul]).of_smul hw_nzd)
  have hpiω := algIndep_swap_pair ω Real.pi
    ((algIndep_pair_iff_transcendental_hex ω Real.pi).mpr ⟨hω_tr, hpi_tr_ω⟩)
  obtain ⟨hpi_tr, hω_tr_pi⟩ := (algIndep_pair_iff_transcendental_hex Real.pi ω).mp hpiω
  let R_pi : Subalgebra ℚ ℝ := Algebra.adjoin ℚ ({Real.pi} : Set ℝ)
  let c16 : R_pi := ⟨16 * Real.pi ^ 3, R_pi.mul_mem (R_pi.natCast_mem 16)
    (R_pi.pow_mem (Algebra.subset_adjoin (Set.mem_singleton Real.pi)) 3)⟩
  have hc16_nzd : c16 ∈ nonZeroDivisors R_pi := mem_nonZeroDivisors_of_ne_zero fun hc0 => by
    have hc_val : 16 * Real.pi ^ 3 = 0 := congrArg Subtype.val hc0
    linarith [mul_pos (by norm_num : (0 : ℝ) < 16) (pow_pos Real.pi_pos 3)]
  have hG9_eq : Real.Gamma (1 / 3) ^ 9 = 16 * Real.pi ^ 3 * ω ^ 3 := by
    have hG3 : Real.Gamma (1 / 3) ^ 3 = (2 : ℝ) ^ ((4 : ℝ) / 3) * Real.pi * ω := by
      rw [omega1_eq_gamma_third_cube_div_pi L hg₂ hg₃ ω hω hω₁ hω₂]
      field_simp [(by positivity : (2 : ℝ) ^ ((4 : ℝ) / 3) * Real.pi ≠ 0)]
    calc Real.Gamma (1 / 3) ^ 9 = ((2 : ℝ) ^ ((4 : ℝ) / 3)) ^ 3 * Real.pi ^ 3 * ω ^ 3 := by
          rw [show Real.Gamma (1 / 3) ^ 9 = (Real.Gamma (1 / 3) ^ 3) ^ 3 by ring, hG3]; ring
      _ = 16 * Real.pi ^ 3 * ω ^ 3 := by rw [two_rpow_four_thirds_cube]
  refine (algIndep_pair_iff_transcendental_hex Real.pi (Real.Gamma (1 / 3))).mpr
    ⟨hpi_tr, fun hG_alg => hω_tr_pi ?_⟩
  have hG9_alg : IsAlgebraic R_pi (c16 • (ω ^ 3)) := by
    have hsmul : c16 • (ω ^ 3) = Real.Gamma (1 / 3) ^ 9 := by
      change 16 * Real.pi ^ 3 * ω ^ 3 = Real.Gamma (1 / 3) ^ 9
      exact hG9_eq.symm
    rw [hsmul]
    exact hG_alg.pow 9
  exact (hG9_alg.of_smul hc16_nzd).of_pow (by decide : 0 < 3)

/-- Transcendence of `Real.Gamma (1 / 3)` follows directly from algebraic independence over `ℚ`
of `(Real.pi / L.ω₁, weierstrassEta1 L / L.ω₁)` on the `g₂ = 0, g₃ = 4` hexagonal lattice. -/
theorem transcendental_gamma_third_of_algIndep_pi_div_omega1_eta1_div_omega1 :
    ∀ L : PeriodPair, L.g₂ = 0 → L.g₃ = 4 →
      (∃ ω : ℝ, 0 < ω ∧ L.ω₁ = (ω : ℂ)) →
      L.ω₂ = Complex.exp (2 * Real.pi * Complex.I / 3) * L.ω₁ →
      AlgebraicIndependent ℚ
        (Matrix.vecCons ((Real.pi : ℂ) / L.ω₁)
          (Matrix.vecCons (weierstrassEta1 L / L.ω₁) Matrix.vecEmpty)) →
      Transcendental ℚ (Real.Gamma (1 / 3)) := fun L hg₂ hg₃ hω hω₂ hind =>
  (algIndep_pi_gamma_third_of_algIndep_pi_div_omega1_eta1_div_omega1
    L hg₂ hg₃ hω hω₂ hind).transcendental (1 : Fin 2)


/-- **Chudnovsky's theorem (1976) for `Γ(1/3)`.** `π` and `Γ(1/3)` are algebraically independent
over `ℚ`. -/
theorem chudnovsky_pi_gamma_third_algIndep :
    AlgebraicIndependent ℚ
      (Matrix.vecCons Real.pi (Matrix.vecCons (Real.Gamma (1 / 3)) Matrix.vecEmpty)) := by
  obtain ⟨L, ω, hω, hω₁, hω₂, hg₂, hg₃⟩ := exists_periodPair_g2_zero_g3_four_real
  have h2 : IsAlgebraic ℚ L.g₂ := by
    rw [hg₂]
    exact isAlgebraic_zero
  have h3 : IsAlgebraic ℚ L.g₃ := by
    rw [hg₃]
    have h4 : IsAlgebraic ℚ ((4 : ℕ) : ℂ) := isAlgebraic_natCast 4
    simpa using h4
  exact algIndep_pi_gamma_third_of_algIndep_pi_div_omega1_eta1_div_omega1 L hg₂ hg₃ ⟨ω, hω, hω₁⟩ hω₂
    (PiTower.Round8ChudnovskyPiGammaQuarter.chudnovsky_pi_div_omega1_eta1_div_omega1_algIndep L h2 h3)

/-- **Chudnovsky's theorem (1976).** `Γ(1/3)` is transcendental over `ℚ`. -/
theorem transcendental_gamma_third : Transcendental ℚ (Real.Gamma (1 / 3)) :=
  chudnovsky_pi_gamma_third_algIndep.transcendental (1 : Fin 2)

private lemma algIndep_pi_of_prod_eq_r {u v : ℝ}
    (hu_tr : Transcendental (Algebra.adjoin ℚ ({Real.pi} : Set ℝ)) u)
    (r : Algebra.adjoin ℚ ({Real.pi} : Set ℝ)) (hr_ne : (r : ℝ) ≠ 0)
    (huv : u * v = (r : ℝ)) :
    Transcendental (Algebra.adjoin ℚ ({Real.pi} : Set ℝ)) v := by
  rintro ⟨p, hp0, hpeval⟩
  apply hu_tr
  let R_pi : Subalgebra ℚ ℝ := Algebra.adjoin ℚ ({Real.pi} : Set ℝ)
  let d : ℕ := p.natDegree
  let q : Polynomial R_pi :=
    ∑ i ∈ Finset.range (d + 1), Polynomial.C (p.coeff i * r ^ i) * Polynomial.X ^ (d - i)
  refine ⟨q, ?_, ?_⟩
  · intro hq0
    have hcoeff0 : q.coeff 0 = 0 := by rw [hq0, Polynomial.coeff_zero]
    have hq_c0 : q.coeff 0 = p.coeff d * r ^ d := by
      dsimp [q]
      rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single d]
      · rw [Nat.sub_self, pow_zero, mul_one, Polynomial.lcoeff_apply, Polynomial.coeff_C_zero]
      · intro i hi hid
        have hi_lt : i < d := by have := Finset.mem_range.mp hi; omega
        have hdsub : d - i ≠ 0 := by omega
        simp [Polynomial.lcoeff_apply, hdsub.symm]
      · intro hd_not
        exact False.elim (hd_not (Finset.mem_range.mpr (Nat.lt_succ_self d)))
    rw [hq_c0] at hcoeff0
    have hval0 : (p.coeff d : ℝ) * (r : ℝ) ^ d = 0 := by
      simpa [Subalgebra.coe_mul] using congrArg Subtype.val hcoeff0
    rcases mul_eq_zero.mp hval0 with hpd | hrd
    · exact Polynomial.leadingCoeff_ne_zero.mpr hp0 (Subtype.ext hpd)
    · exact pow_ne_zero d hr_ne hrd
  · dsimp [q]
    rw [map_sum]
    have hterm : ∀ i ∈ Finset.range (d + 1),
        (Polynomial.aeval u) (Polynomial.C (p.coeff i * r ^ i) * Polynomial.X ^ (d - i)) =
          u ^ d * ((p.coeff i : ℝ) * v ^ i) := by
      intro i hi
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      let ci : ℝ := (p.coeff i : ℝ)
      change ci * (r : ℝ) ^ i * u ^ (d - i) = u ^ d * (ci * v ^ i)
      rw [← huv, mul_pow]
      calc
        ci * (u ^ i * v ^ i) * u ^ (d - i)
            = (u ^ i * u ^ (d - i)) * (ci * v ^ i) := by ring
        _ = u ^ d * (ci * v ^ i) := by rw [← pow_add, Nat.add_sub_cancel' hi_le]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum_eval : ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℝ) * v ^ i = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self d)] at hpeval
      simpa [d] using hpeval
    rw [hsum_eval, mul_zero]

/-- **Chudnovsky's theorem (1976), reflection corollary.** `π` and `Γ(2/3)` are algebraically
independent over `ℚ`. -/
theorem chudnovsky_pi_gamma_two_thirds_algIndep :
    AlgebraicIndependent ℚ
      (Matrix.vecCons Real.pi (Matrix.vecCons (Real.Gamma (2 / 3)) Matrix.vecEmpty)) := by
  obtain ⟨hpi_tr, h13_tr⟩ :=
    (algIndep_pair_iff_transcendental_hex Real.pi (Real.Gamma (1 / 3))).mp
      chudnovsky_pi_gamma_third_algIndep
  let R_pi : Subalgebra ℚ ℝ := Algebra.adjoin ℚ ({Real.pi} : Set ℝ)
  have hu_tr : Transcendental R_pi (3 * Real.Gamma (1 / 3) ^ 2) := by
    intro halg
    apply h13_tr
    let c3 : R_pi := ⟨3, R_pi.natCast_mem 3⟩
    have hc3 : c3 ∈ nonZeroDivisors R_pi := mem_nonZeroDivisors_of_ne_zero fun h0 => by
      have : (3 : ℝ) = 0 := congrArg Subtype.val h0
      norm_num at this
    exact (halg.of_smul hc3).of_pow (by decide : 0 < 2)
  let r : R_pi := ⟨4 * Real.pi ^ 2, R_pi.mul_mem (R_pi.natCast_mem 4)
    (R_pi.pow_mem (Algebra.subset_adjoin (Set.mem_singleton Real.pi)) 2)⟩
  have hr_ne : (r : ℝ) ≠ 0 := by
    change 4 * Real.pi ^ 2 ≠ 0
    positivity
  have huv : (3 * Real.Gamma (1 / 3) ^ 2) * Real.Gamma (2 / 3) ^ 2 = (r : ℝ) := by
    have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
    have h1 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
    have hsin : Real.sin (Real.pi * (1 / 3 : ℝ)) = Real.sqrt 3 / 2 := by
      rw [show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three]
    rw [h1, hsin] at hrefl
    have hprod : Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = 2 * Real.pi / Real.sqrt 3 := by
      rw [hrefl]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
    have hsq := congrArg (fun x : ℝ => x ^ 2) hprod
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hsq
    change 3 * Real.Gamma (1 / 3) ^ 2 * Real.Gamma (2 / 3) ^ 2 = 4 * Real.pi ^ 2
    linarith [hsq]
  have hv_tr : Transcendental R_pi (Real.Gamma (2 / 3) ^ 2) :=
    algIndep_pi_of_prod_eq_r hu_tr r hr_ne huv
  refine (algIndep_pair_iff_transcendental_hex Real.pi (Real.Gamma (2 / 3))).mpr
    ⟨hpi_tr, fun h23_alg => hv_tr (h23_alg.pow 2)⟩

/-- `Γ(2/3)` is transcendental over `ℚ`. -/
theorem transcendental_gamma_two_thirds : Transcendental ℚ (Real.Gamma (2 / 3)) :=
  chudnovsky_pi_gamma_two_thirds_algIndep.transcendental (1 : Fin 2)

/-- **Chudnovsky's theorem (1976) for `Γ(1/6)`.** `π` and `Γ(1/6)` are algebraically independent
over `ℚ`, deduced from the duplication identity `4 π³ Γ(1/6)⁶ = 27 Γ(1/3)¹²`. -/
theorem chudnovsky_pi_gamma_sixth_algIndep :
    AlgebraicIndependent ℚ
      (Matrix.vecCons Real.pi (Matrix.vecCons (Real.Gamma (1 / 6)) Matrix.vecEmpty)) := by
  obtain ⟨hpi_tr, h13_tr⟩ :=
    (algIndep_pair_iff_transcendental_hex Real.pi (Real.Gamma (1 / 3))).mp
      chudnovsky_pi_gamma_third_algIndep
  let R_pi : Subalgebra ℚ ℝ := Algebra.adjoin ℚ ({Real.pi} : Set ℝ)
  have hrel : 4 * Real.pi ^ 3 * Real.Gamma (1 / 6) ^ 6 = 27 * Real.Gamma (1 / 3) ^ 12 := by
    have hdup := Real.Gamma_mul_Gamma_add_half (1 / 6 : ℝ)
    have h16_half : (1 / 6 : ℝ) + 1 / 2 = 2 / 3 := by norm_num
    have h2_16 : (2 : ℝ) * (1 / 6 : ℝ) = 1 / 3 := by norm_num
    have h1_sub : (1 : ℝ) - 2 * (1 / 6 : ℝ) = 2 / 3 := by norm_num
    rw [h16_half, h1_sub, h2_16] at hdup
    have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
    have h1 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
    have hsin : Real.sin (Real.pi * (1 / 3 : ℝ)) = Real.sqrt 3 / 2 := by
      rw [show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three]
    rw [h1, hsin] at hrefl
    have hprod : Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = 2 * Real.pi / Real.sqrt 3 := by
      rw [hrefl]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
    have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hlin : 2 * Real.pi * Real.Gamma (1 / 6) =
        Real.sqrt 3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt Real.pi * Real.Gamma (1 / 3) ^ 2 := by
      have hmul := congrArg (fun x : ℝ => Real.sqrt 3 * Real.Gamma (1 / 3) * x) hdup
      have h23_eq : Real.sqrt 3 * Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = 2 * Real.pi := by
        calc
          Real.sqrt 3 * Real.Gamma (1 / 3) * Real.Gamma (2 / 3)
              = Real.sqrt 3 * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) := by ring
          _ = Real.sqrt 3 * (2 * Real.pi / Real.sqrt 3) := by rw [hprod]
          _ = 2 * Real.pi := mul_div_cancel₀ _ hsqrt3_ne
      calc
        2 * Real.pi * Real.Gamma (1 / 6)
            = Real.sqrt 3 * Real.Gamma (1 / 3) * (Real.Gamma (1 / 6) * Real.Gamma (2 / 3)) := by
              rw [← h23_eq]; ring
        _ = Real.sqrt 3 * Real.Gamma (1 / 3) *
              (Real.Gamma (1 / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt Real.pi) := hmul
        _ = Real.sqrt 3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt Real.pi * Real.Gamma (1 / 3) ^ 2 := by
              ring
    have hpow6 := congrArg (fun x : ℝ => x ^ 6) hlin
    have h2pow : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 6 = 16 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hsq3_6 : Real.sqrt 3 ^ 6 = 27 := by
      calc Real.sqrt 3 ^ 6 = (Real.sqrt 3 ^ 2) ^ 3 := by ring
        _ = 3 ^ 3 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        _ = 27 := by norm_num
    have hsqpi_6 : Real.sqrt Real.pi ^ 6 = Real.pi ^ 3 := by
      calc Real.sqrt Real.pi ^ 6 = (Real.sqrt Real.pi ^ 2) ^ 3 := by ring
        _ = Real.pi ^ 3 := by rw [Real.sq_sqrt Real.pi_pos.le]
    have hexpand : (2 * Real.pi * Real.Gamma (1 / 6)) ^ 6 =
        64 * Real.pi ^ 6 * Real.Gamma (1 / 6) ^ 6 := by ring
    have hexpandR : (Real.sqrt 3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt Real.pi * Real.Gamma (1 / 3) ^ 2) ^ 6 =
        Real.sqrt 3 ^ 6 * ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 6 * Real.sqrt Real.pi ^ 6 * Real.Gamma (1 / 3) ^ 12 := by
      ring
    rw [hexpand, hexpandR, hsq3_6, h2pow, hsqpi_6] at hpow6
    have hpi3_ne : 16 * Real.pi ^ 3 ≠ 0 := by positivity
    apply mul_left_cancel₀ hpi3_ne
    linarith
  refine (algIndep_pair_iff_transcendental_hex Real.pi (Real.Gamma (1 / 6))).mpr
    ⟨hpi_tr, fun h16_alg => h13_tr ?_⟩
  let c4 : R_pi := ⟨4 * Real.pi ^ 3, R_pi.mul_mem (R_pi.natCast_mem 4)
    (R_pi.pow_mem (Algebra.subset_adjoin (Set.mem_singleton Real.pi)) 3)⟩
  let c27 : R_pi := ⟨27, R_pi.natCast_mem 27⟩
  have hc27 : c27 ∈ nonZeroDivisors R_pi := mem_nonZeroDivisors_of_ne_zero fun h0 => by
    have : (27 : ℝ) = 0 := congrArg Subtype.val h0
    norm_num at this
  have h12_alg : IsAlgebraic R_pi (c27 • (Real.Gamma (1 / 3) ^ 12)) := by
    have hsmul : c27 • (Real.Gamma (1 / 3) ^ 12) = c4 • (Real.Gamma (1 / 6) ^ 6) := by
      change 27 * Real.Gamma (1 / 3) ^ 12 = 4 * Real.pi ^ 3 * Real.Gamma (1 / 6) ^ 6
      exact hrel.symm
    rw [hsmul]
    exact (h16_alg.pow 6).smul c4
  exact (h12_alg.of_smul hc27).of_pow (by decide : 0 < 12)

/-- `Γ(1/6)` is transcendental over `ℚ`. -/
theorem transcendental_gamma_one_sixth : Transcendental ℚ (Real.Gamma (1 / 6)) :=
  chudnovsky_pi_gamma_sixth_algIndep.transcendental (1 : Fin 2)

/-- **Chudnovsky's theorem (1976), reflection corollary.** `π` and `Γ(5/6)` are algebraically
independent over `ℚ`. -/
theorem chudnovsky_pi_gamma_five_sixths_algIndep :
    AlgebraicIndependent ℚ
      (Matrix.vecCons Real.pi (Matrix.vecCons (Real.Gamma (5 / 6)) Matrix.vecEmpty)) := by
  obtain ⟨hpi_tr, h16_tr⟩ :=
    (algIndep_pair_iff_transcendental_hex Real.pi (Real.Gamma (1 / 6))).mp
      chudnovsky_pi_gamma_sixth_algIndep
  let R_pi : Subalgebra ℚ ℝ := Algebra.adjoin ℚ ({Real.pi} : Set ℝ)
  let r : R_pi := ⟨2 * Real.pi, R_pi.mul_mem (R_pi.natCast_mem 2)
    (Algebra.subset_adjoin (Set.mem_singleton Real.pi))⟩
  have hr_ne : (r : ℝ) ≠ 0 := by
    change 2 * Real.pi ≠ 0
    positivity
  have huv : Real.Gamma (1 / 6) * Real.Gamma (5 / 6) = (r : ℝ) := by
    have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 6 : ℝ)
    have h1 : (1 : ℝ) - 1 / 6 = 5 / 6 := by norm_num
    have hsin : Real.sin (Real.pi * (1 / 6 : ℝ)) = 1 / 2 := by
      rw [show Real.pi * (1 / 6 : ℝ) = Real.pi / 6 by ring, Real.sin_pi_div_six]
    rw [h1, hsin] at hrefl
    change Real.Gamma (1 / 6) * Real.Gamma (5 / 6) = 2 * Real.pi
    rw [hrefl]; ring
  exact (algIndep_pair_iff_transcendental_hex Real.pi (Real.Gamma (5 / 6))).mpr
    ⟨hpi_tr, algIndep_pi_of_prod_eq_r h16_tr r hr_ne huv⟩

/-- `Γ(5/6)` is transcendental over `ℚ`. -/
theorem transcendental_gamma_five_sixths : Transcendental ℚ (Real.Gamma (5 / 6)) :=
  chudnovsky_pi_gamma_five_sixths_algIndep.transcendental (1 : Fin 2)

end ChudnovskyReduction

section O3Controls

/-- O3 numerical bracket: on the `g₂ = 0, g₃ = 4` hexagonal lattice, the real period `ω` lies
strictly between `2` and `3`. -/
theorem o3_hexagonal_omega1_bracket :
    ∀ (L : PeriodPair), L.g₂ = 0 → L.g₃ = 4 →
      ∀ (ω : ℝ), 0 < ω → L.ω₁ = (ω : ℂ) →
      L.ω₂ = Complex.exp (2 * Real.pi * Complex.I / 3) * L.ω₁ →
      2 < ω ∧ ω < 3 := by
  intro L hg₂ hg₃ ω hω hω₁ hω₂
  have hω_eq := omega1_eq_two_mul_hex_integral L hg₂ hg₃ ω hω hω₁ hω₂
  let g : ℝ → ℝ := fun t => 1 / Real.sqrt (1 - t ^ 6)
  let h : ℝ → ℝ := fun t => (4 / 7 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ))
  have hg_int := intervalIntegrable_hex
  have hg_int_L : IntervalIntegrable g volume 0 (3 / 4) :=
    hg_int.mono_set (uIcc_subset_uIcc_left (by norm_num))
  have hg_int_R : IntervalIntegrable g volume (3 / 4) 1 :=
    hg_int.mono_set (uIcc_subset_uIcc_right (by norm_num))
  have hh_int_R : IntervalIntegrable h volume (3 / 4) 1 := by
    have hrpow : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 (1 / 4) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hsub := ((hrpow.const_mul (4 / 7 : ℝ)).comp_sub_left 1).symm
    norm_num at hsub; exact hsub
  have hh_val_R : ∫ t in (3 / 4 : ℝ)..1, h t = 4 / 7 := by
    dsimp [h]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) 1]
    norm_num; rw [integral_rpow (Or.inl (by norm_num))]; norm_num
  have hg_cont_L : ContinuousOn g (Icc 0 (3 / 4)) :=
    continuousOn_const.div (ContinuousOn.sqrt (continuousOn_const.sub (continuousOn_id.pow 6)))
      fun t ht => (Real.sqrt_pos.mpr (by linarith [pow_le_pow_left₀ ht.1 ht.2 6])).ne'
  have hg_gt_one : ∀ t : ℝ, t ∈ Ioo 0 1 → 1 < g t := fun t ht => by
    have ht6_pos : 0 < t ^ 6 := pow_pos ht.1 6
    have ht6_lt : t ^ 6 < 1 := pow_lt_one₀ ht.1.le ht.2 (by decide)
    have hsq_pos : 0 < Real.sqrt (1 - t ^ 6) := Real.sqrt_pos.mpr (by linarith)
    exact one_lt_one_div hsq_pos (by simpa using Real.sqrt_lt_sqrt (by linarith) (by linarith : 1 - t ^ 6 < 1))
  have hL_lower : (3 / 4 : ℝ) < ∫ t in (0 : ℝ)..(3 / 4), g t := by
    conv_lhs => rw [← show (∫ _ in (0 : ℝ)..(3 / 4), (1 : ℝ)) = 3 / 4 by rw [integral_one, sub_zero] ]
    exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num) continuousOn_const hg_cont_L
      (fun t ht => (hg_gt_one t ⟨ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩).le) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hg_gt_one (1 / 2) ⟨by norm_num, by norm_num⟩⟩
  have hne1 : ∀ᵐ (t : ℝ) ∂volume, t ≠ 1 := by rw [ae_iff]; simp
  have hR_lower : (1 / 4 : ℝ) ≤ ∫ t in (3 / 4 : ℝ)..1, g t := by
    conv_lhs => rw [← show (∫ _ in (3 / 4 : ℝ)..1, (1 : ℝ)) = 1 / 4 by rw [integral_one]; norm_num ]
    refine intervalIntegral.integral_mono_ae_restrict (by norm_num) intervalIntegrable_const hg_int_R ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne1] with t ht hne
    exact (hg_gt_one t ⟨lt_of_lt_of_le (by norm_num) ht.1, lt_of_le_of_ne ht.2 hne⟩).le
  have hL_upper : ∫ t in (0 : ℝ)..(3 / 4), g t ≤ 6 / 7 := by
    conv_rhs => rw [← show (∫ _ in (0 : ℝ)..(3 / 4), (8 / 7 : ℝ)) = 6 / 7 by rw [intervalIntegral.integral_const]; norm_num ]
    refine intervalIntegral.integral_mono_ae_restrict (by norm_num) hg_int_L intervalIntegrable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hlow : (7 / 8 : ℝ) ^ 2 ≤ 1 - t ^ 6 := by nlinarith [pow_le_pow_left₀ ht.1 ht.2 6]
    have hsq_ge : (7 / 8 : ℝ) ≤ Real.sqrt (1 - t ^ 6) := by
      rw [show (7 / 8 : ℝ) = Real.sqrt ((7 / 8 : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]; exact Real.sqrt_le_sqrt hlow
    simpa [g] using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 7 / 8) hsq_ge).trans_eq (by norm_num)
  have hR_upper : ∫ t in (3 / 4 : ℝ)..1, g t ≤ 4 / 7 := by
    rw [← hh_val_R]
    refine intervalIntegral.integral_mono_ae_restrict (by norm_num) hg_int_R hh_int_R ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne1] with t ht hne
    have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 hne
    have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
    have hpoly : (49 / 16 : ℝ) ≤ 1 + t + t ^ 2 + t ^ 3 + t ^ 4 + t ^ 5 := by
      linarith [ht.1, pow_le_pow_left₀ (by norm_num) ht.1 2, pow_le_pow_left₀ (by norm_num) ht.1 3,
        pow_le_pow_left₀ (by norm_num) ht.1 4, pow_le_pow_left₀ (by norm_num) ht.1 5]
    have hlow : (7 / 4 : ℝ) ^ 2 * (1 - t) ≤ 1 - t ^ 6 := by
      rw [show 1 - t ^ 6 = (1 - t) * (1 + t + t ^ 2 + t ^ 3 + t ^ 4 + t ^ 5) by ring]
      nlinarith [show (7 / 4 : ℝ) ^ 2 = 49 / 16 by norm_num]
    have hsq_ge : (7 / 4 : ℝ) * Real.sqrt (1 - t) ≤ Real.sqrt (1 - t ^ 6) := by
      have hsq_mul : (7 / 4 : ℝ) * Real.sqrt (1 - t) = Real.sqrt ((7 / 4 : ℝ) ^ 2 * (1 - t)) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      rw [hsq_mul]; exact Real.sqrt_le_sqrt hlow
    have hdiv := one_div_le_one_div_of_le (mul_pos (by norm_num : (0 : ℝ) < 7 / 4) (Real.sqrt_pos.mpr h1mt_pos)) hsq_ge
    have hh_eq : h t = (4 / 7 : ℝ) * (1 / Real.sqrt (1 - t)) := by
      dsimp [h]; rw [Real.rpow_neg h1mt_pos.le, ← Real.sqrt_eq_rpow, one_div]
    rw [hh_eq]
    dsimp [g]; exact hdiv.trans_eq (by ring)
  have hsum := intervalIntegral.integral_add_adjacent_intervals hg_int_L hg_int_R
  exact ⟨by linarith, by linarith⟩

/-- O3 necessity control: the hexagonal Legendre identity
`weierstrassEta1 L * L.ω₁ = 2 * Real.pi / Real.sqrt 3` fails for non-hexagonal lattices such as
`squarePeriodPair`. -/
theorem o3_eta1_mul_omega1_hexagonal_needs_hexagonal :
    ∃ L : PeriodPair, weierstrassEta1 L * L.ω₁ ≠ ((2 * Real.pi / Real.sqrt 3 : ℝ) : ℂ) := by
  refine ⟨squarePeriodPair, ?_⟩
  rw [weierstrassEta1_mul_omega1_eq_pi_of_square squarePeriodPair (by simp [squarePeriodPair])]
  intro heq
  have hre : Real.pi = 2 * Real.pi / Real.sqrt 3 := by simpa using congrArg Complex.re heq
  have hsqrt3_eq : Real.sqrt 3 = 2 := by
    have hsqrt3_ne : (Real.sqrt 3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hsqrt3_ne, Real.pi_pos.ne'] at hre
    exact hre
  have hsq3 := congrArg (fun x : ℝ => x ^ 2) hsqrt3_eq
  rw [Real.sq_sqrt (by norm_num)] at hsq3
  norm_num at hsq3

end O3Controls

end

end PiTower.Round8ChudnovskyPiGammaThird
