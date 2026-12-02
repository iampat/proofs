import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8SchneiderEllipticFoundation
import PiTower.Verified.Round8WeierstrassDifferentialRing

/-
# Elliptic Lattice Change of Basis and Symmetric Lattices

Formalizes:
1. Unconditional `SL_2(Z)` change of basis for `PeriodPair`, showing every nonzero lattice
   point is a positive integer multiple of the first period `L'.ω₁` of a lattice-equivalent
   `PeriodPair` preserving `lattice`, `G`, `g₂`, and `g₃`.
2. Unconditional construction of the square lattice `(1, i)` with `g₃ = 0` and the hexagonal
   lattice `(1, exp(2 pi i / 3))` with `g₂ = 0`.
3. Conditional consequences of `SchneiderPeriodOmega1`: transcendence of every nonzero
   lattice period when `g₂, g₃` are algebraic, and transcendence of `g₂, g₃, G 4, G 6`
   on symmetric lattices normalized by `ω₁ = 1`.
4. Unconditional control `¬ (L.g₂ = 0 ∧ L.g₃ = 0)` for every `PeriodPair`.
-/

namespace PiTower.Staging.W19A3EllipticBasisAndSymmetricLattices

open Complex Real Filter Topology
open PiTower.Round8SchneiderEllipticFoundation
  (weierstrassP_half_omega1_cubic)
open PiTower.Round8WeierstrassDifferentialRing
  (weierstrassP_second_deriv_half_omega1_ne_zero)

noncomputable section

/-- Shared statement of Schneider's period transcendence theorem on `L.ω₁`. -/
def SchneiderPeriodOmega1 : Prop := ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → Transcendental ℚ L.ω₁

section LatticeBasisChange

/-- Two `PeriodPair` structures with the same underlying lattice have equal Eisenstein series
`G n` for every `n : ℕ`. -/
lemma periodPair_G_eq_of_lattice_eq (L₁ L₂ : PeriodPair) (h : L₁.lattice = L₂.lattice)
    (n : ℕ) : L₁.G n = L₂.G n := by
  let e : L₁.lattice ≃ L₂.lattice :=
    { toFun := fun x => ⟨x.1, h ▸ x.2⟩
      invFun := fun y => ⟨y.1, h.symm ▸ y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change ∑' l : L₁.lattice, ((l : ℂ) ^ n)⁻¹ = ∑' l : L₂.lattice, ((l : ℂ) ^ n)⁻¹
  rw [← e.tsum_eq]
  rfl

/-- Two `PeriodPair` structures with the same underlying lattice have equal `g₂`. -/
lemma periodPair_g2_eq_of_lattice_eq (L₁ L₂ : PeriodPair) (h : L₁.lattice = L₂.lattice) :
    L₁.g₂ = L₂.g₂ := by
  simp only [PeriodPair.g₂, periodPair_G_eq_of_lattice_eq L₁ L₂ h 4]

/-- Two `PeriodPair` structures with the same underlying lattice have equal `g₃`. -/
lemma periodPair_g3_eq_of_lattice_eq (L₁ L₂ : PeriodPair) (h : L₁.lattice = L₂.lattice) :
    L₁.g₃ = L₂.g₃ := by
  simp only [PeriodPair.g₃, periodPair_G_eq_of_lattice_eq L₁ L₂ h 6]

/-- Change of basis of a `PeriodPair` by an integer matrix with determinant `1`. -/
def periodPairSL2 (L : PeriodPair) (a b c d : ℤ) (hdet : a * d - b * c = 1) : PeriodPair where
  ω₁ := (a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂
  ω₂ := (c : ℂ) * L.ω₁ + (d : ℂ) * L.ω₂
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hcomb :
        (s * (a : ℝ) + t * (c : ℝ)) • L.ω₁ + (s * (b : ℝ) + t * (d : ℝ)) • L.ω₂ = 0 := by
      rw [← hst]
      simp only [Complex.real_smul]
      push_cast
      ring
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.mp L.indep _ _ hcomb
    have hdet_real : (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) = 1 := by
      exact_mod_cast hdet
    constructor
    · linear_combination (d : ℝ) * h1 - (c : ℝ) * h2 - s * hdet_real
    · linear_combination -(b : ℝ) * h1 + (a : ℝ) * h2 - t * hdet_real

/-- An `SL_2(Z)` change of basis preserves the underlying lattice `L.lattice`. -/
lemma periodPairSL2_lattice_eq (L : PeriodPair) (a b c d : ℤ) (hdet : a * d - b * c = 1) :
    (periodPairSL2 L a b c d hdet).lattice = L.lattice := by
  let L' := periodPairSL2 L a b c d hdet
  change L'.lattice = L.lattice
  have hdetC : (a : ℂ) * (d : ℂ) - (b : ℂ) * (c : ℂ) = 1 := by
    exact_mod_cast hdet
  refine le_antisymm ?_ ?_
  · rw [PeriodPair.lattice, Submodule.span_le]
    rintro x (rfl | rfl)
    · exact PeriodPair.mem_lattice.mpr ⟨a, b, rfl⟩
    · exact PeriodPair.mem_lattice.mpr ⟨c, d, rfl⟩
  · rw [PeriodPair.lattice, Submodule.span_le]
    rintro x (rfl | rfl)
    · refine PeriodPair.mem_lattice.mpr ⟨d, -b, ?_⟩
      dsimp [L', periodPairSL2]
      push_cast
      linear_combination L.ω₁ * hdetC
    · refine PeriodPair.mem_lattice.mpr ⟨-c, a, ?_⟩
      dsimp [L', periodPairSL2]
      push_cast
      linear_combination L.ω₂ * hdetC

/-- Any nonzero element `l` of `L.lattice` is a positive integer multiple `c * L'.ω₁`
for a `PeriodPair` `L'` with the same lattice and invariants `g₂, g₃`. -/
theorem exists_periodPair_of_mem_lattice (L : PeriodPair) (l : ℂ) (hl : l ∈ L.lattice)
    (hl0 : l ≠ 0) :
    ∃ (L' : PeriodPair) (c : ℕ), 1 ≤ c ∧ l = (c : ℂ) * L'.ω₁ ∧
      L'.lattice = L.lattice ∧ L'.g₂ = L.g₂ ∧ L'.g₃ = L.g₃ := by
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hl
  let c : ℕ := m.gcd n
  have hc_ne : c ≠ 0 := by
    intro hc0
    obtain ⟨hm0, hn0⟩ := Int.gcd_eq_zero_iff.mp hc0
    apply hl0
    rw [← hmn, hm0, hn0]
    simp
  have hc_pos : 1 ≤ c := Nat.pos_of_ne_zero hc_ne
  have hc_int_ne : (c : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hc_ne
  let a : ℤ := m / (c : ℤ)
  let b : ℤ := n / (c : ℤ)
  have hm : (c : ℤ) * a = m := Int.mul_ediv_cancel' (Int.gcd_dvd_left m n)
  have hn : (c : ℤ) * b = n := Int.mul_ediv_cancel' (Int.gcd_dvd_right m n)
  have hbez : (c : ℤ) = m * Int.gcdA m n + n * Int.gcdB m n := Int.gcd_eq_gcd_ab m n
  have hdet_mul : (c : ℤ) * (a * Int.gcdA m n - b * (-Int.gcdB m n)) = (c : ℤ) * 1 := by
    calc
      (c : ℤ) * (a * Int.gcdA m n - b * (-Int.gcdB m n))
          = ((c : ℤ) * a) * Int.gcdA m n + ((c : ℤ) * b) * Int.gcdB m n := by ring
      _ = m * Int.gcdA m n + n * Int.gcdB m n := by rw [hm, hn]
      _ = (c : ℤ) := hbez.symm
      _ = (c : ℤ) * 1 := (mul_one (c : ℤ)).symm
  have hdet : a * Int.gcdA m n - b * (-Int.gcdB m n) = 1 :=
    mul_left_cancel₀ hc_int_ne hdet_mul
  let L' : PeriodPair := periodPairSL2 L a b (-Int.gcdB m n) (Int.gcdA m n) hdet
  have hlat : L'.lattice = L.lattice :=
    periodPairSL2_lattice_eq L a b (-Int.gcdB m n) (Int.gcdA m n) hdet
  refine ⟨L', c, hc_pos, ?_, hlat, periodPair_g2_eq_of_lattice_eq L' L hlat,
    periodPair_g3_eq_of_lattice_eq L' L hlat⟩
  have hmC : (m : ℂ) = (c : ℂ) * (a : ℂ) := by
    have hm' : m = ((c : ℕ) : ℤ) * a := hm.symm
    exact_mod_cast hm'
  have hnC : (n : ℂ) = (c : ℂ) * (b : ℂ) := by
    have hn' : n = ((c : ℕ) : ℤ) * b := hn.symm
    exact_mod_cast hn'
  calc
    l = (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ := hmn.symm
    _ = ((c : ℂ) * (a : ℂ)) * L.ω₁ + ((c : ℂ) * (b : ℂ)) * L.ω₂ := by rw [hmC, hnC]
    _ = (c : ℂ) * ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) := by ring
    _ = (c : ℂ) * L'.ω₁ := rfl

end LatticeBasisChange

section SymmetricLattices

/-- Multiplication by `u` maps `L.lattice` into itself whenever `u * L.ω₁` and `u * L.ω₂` lie in
`L.lattice`. -/
private lemma mul_mem_lattice_of_generators (L : PeriodPair) (u : ℂ)
    (h1 : u * L.ω₁ ∈ L.lattice) (h2 : u * L.ω₂ ∈ L.lattice) :
    ∀ l ∈ L.lattice, u * l ∈ L.lattice := by
  intro l hl
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hl
  have hmul : u * ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) =
      (m : ℤ) • (u * L.ω₁) + (n : ℤ) • (u * L.ω₂) := by
    simp only [zsmul_eq_mul]
    ring
  rw [hmul]
  exact L.lattice.add_mem (L.lattice.smul_mem m h1) (L.lattice.smul_mem n h2)

/-- If multiplication by a unit `u` preserves `L.lattice` and `u ^ n ≠ 1`, then `L.G n = 0`. -/
private lemma periodPair_G_eq_zero_of_mul_lattice_mem (L : PeriodPair) (u : ℂ) (n : ℕ)
    (hu0 : u ≠ 0) (hu1 : u * L.ω₁ ∈ L.lattice) (hu2 : u * L.ω₂ ∈ L.lattice)
    (hu1_inv : u⁻¹ * L.ω₁ ∈ L.lattice) (hu2_inv : u⁻¹ * L.ω₂ ∈ L.lattice)
    (hun : u ^ n ≠ 1) : L.G n = 0 := by
  let e : L.lattice ≃ L.lattice :=
    { toFun := fun l => ⟨u * (l : ℂ), mul_mem_lattice_of_generators L u hu1 hu2 l.1 l.2⟩
      invFun := fun l => ⟨u⁻¹ * (l : ℂ), mul_mem_lattice_of_generators L u⁻¹ hu1_inv hu2_inv l.1 l.2⟩
      left_inv := fun l => Subtype.ext (inv_mul_cancel_left₀ hu0 (l : ℂ))
      right_inv := fun l => Subtype.ext (mul_inv_cancel_left₀ hu0 (l : ℂ)) }
  have hG : L.G n = (u ^ n)⁻¹ * L.G n := by
    change ∑' l : L.lattice, ((l : ℂ) ^ n)⁻¹ = (u ^ n)⁻¹ * ∑' l : L.lattice, ((l : ℂ) ^ n)⁻¹
    conv_lhs => rw [← e.tsum_eq]
    rw [← tsum_mul_left]
    refine tsum_congr fun l => ?_
    change ((u * (l : ℂ)) ^ n)⁻¹ = (u ^ n)⁻¹ * ((l : ℂ) ^ n)⁻¹
    rw [mul_pow, mul_inv, mul_comm]
  have hmul : (u ^ n - 1) * L.G n = 0 := by
    have hpow : u ^ n * L.G n = L.G n := by
      conv_lhs => rw [hG]
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hu0), one_mul]
    linear_combination hpow
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hun)

/-- `1` and any complex number `w` with nonzero imaginary part are `ℝ`-linearly independent. -/
private lemma linearIndependent_one_of_im_ne_zero {w : ℂ} (hw : w.im ≠ 0) :
    LinearIndependent ℝ ![(1 : ℂ), w] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have him : (s • (1 : ℂ) + t • w).im = 0 := by
    rw [hst]
    simp
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_im, mul_zero, zero_mul, add_zero, zero_add] at him
  have ht : t = 0 := (mul_eq_zero.mp him).resolve_right hw
  have hre : (s • (1 : ℂ) + t • w).re = 0 := by
    rw [hst]
    simp
  simp only [ht, zero_smul, add_zero, Complex.real_smul, Complex.ofReal_re, mul_one] at hre
  exact ⟨hre, ht⟩

/-- The square Gaussian lattice `ℤ + ℤ * i`. -/
def squarePeriodPair : PeriodPair where
  ω₁ := 1
  ω₂ := Complex.I
  indep := linearIndependent_one_of_im_ne_zero (by simp)

/-- The square lattice `ℤ[i]` has `g₃ = 0`. -/
lemma squarePeriodPair_g3_eq_zero : squarePeriodPair.g₃ = 0 := by
  have hu0 : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hu1 : Complex.I * squarePeriodPair.ω₁ ∈ squarePeriodPair.lattice := by
    simpa [squarePeriodPair] using squarePeriodPair.ω₂_mem_lattice
  have hu2 : Complex.I * squarePeriodPair.ω₂ ∈ squarePeriodPair.lattice := by
    refine PeriodPair.mem_lattice.mpr ⟨-1, 0, ?_⟩
    simp [squarePeriodPair]
  have hu1_inv : Complex.I⁻¹ * squarePeriodPair.ω₁ ∈ squarePeriodPair.lattice := by
    refine PeriodPair.mem_lattice.mpr ⟨0, -1, ?_⟩
    simp [squarePeriodPair]
  have hu2_inv : Complex.I⁻¹ * squarePeriodPair.ω₂ ∈ squarePeriodPair.lattice := by
    refine PeriodPair.mem_lattice.mpr ⟨1, 0, ?_⟩
    simp [squarePeriodPair]
  have hpow : (Complex.I : ℂ) ^ 6 ≠ 1 := by
    have h6 : (Complex.I : ℂ) ^ 6 = -1 := by
      calc
        (Complex.I : ℂ) ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
        _ = (-1 : ℂ) ^ 3 := by rw [Complex.I_sq]
        _ = -1 := by norm_num
    rw [h6]
    norm_num
  have hG6 : squarePeriodPair.G 6 = 0 :=
    periodPair_G_eq_zero_of_mul_lattice_mem squarePeriodPair Complex.I 6
      hu0 hu1 hu2 hu1_inv hu2_inv hpow
  simp [PeriodPair.g₃, hG6]

/-- Existence of a square `PeriodPair` with `ω₁ = 1`, `ω₂ = i`, and `g₃ = 0`. -/
theorem exists_square_periodPair_g3_eq_zero :
    ∃ L : PeriodPair, L.ω₁ = 1 ∧ L.ω₂ = Complex.I ∧ L.g₃ = 0 :=
  ⟨squarePeriodPair, rfl, rfl, squarePeriodPair_g3_eq_zero⟩

/-- The primitive cube root of unity `ζ = exp(2 * pi * i / 3)` has positive imaginary part. -/
private lemma exp_two_pi_I_div_three_im_pos :
    0 < (Complex.exp (2 * Real.pi * Complex.I / 3)).im := by
  have harg : (2 * (Real.pi : ℂ) * Complex.I / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

/-- The hexagonal Eisenstein lattice `ℤ + ℤ * exp(2 * pi * i / 3)`. -/
def hexagonalPeriodPair : PeriodPair where
  ω₁ := 1
  ω₂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  indep := linearIndependent_one_of_im_ne_zero exp_two_pi_I_div_three_im_pos.ne'

/-- The hexagonal lattice `ℤ[ζ₃]` has `g₂ = 0`. -/
lemma hexagonalPeriodPair_g2_eq_zero : hexagonalPeriodPair.g₂ = 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hζ_im : 0 < ζ.im := exp_two_pi_I_div_three_im_pos
  have hζ_ne_one : ζ ≠ 1 := by
    intro h1
    rw [h1, Complex.one_im] at hζ_im
    exact lt_irrefl 0 hζ_im
  have hζ_ne_zero : ζ ≠ 0 := Complex.exp_ne_zero _
  have hζ_cube : ζ ^ 3 = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have hmul : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [hmul, Complex.exp_two_pi_mul_I]
  have hζ_quad : ζ ^ 2 + ζ + 1 = 0 := by
    have hfac : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by
      calc
        (ζ - 1) * (ζ ^ 2 + ζ + 1) = ζ ^ 3 - 1 := by ring
        _ = 1 - 1 := by rw [hζ_cube]
        _ = 0 := sub_self 1
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζ_ne_one)
  have hζ_inv : ζ⁻¹ = ζ ^ 2 := by
    apply inv_eq_of_mul_eq_one_right
    calc
      ζ * ζ ^ 2 = ζ ^ 3 := by ring
      _ = 1 := hζ_cube
  have hu1 : ζ * hexagonalPeriodPair.ω₁ ∈ hexagonalPeriodPair.lattice := by
    simpa [hexagonalPeriodPair, ζ] using hexagonalPeriodPair.ω₂_mem_lattice
  have hu2 : ζ * hexagonalPeriodPair.ω₂ ∈ hexagonalPeriodPair.lattice := by
    refine PeriodPair.mem_lattice.mpr ⟨-1, -1, ?_⟩
    dsimp [hexagonalPeriodPair]
    simp only [Int.cast_neg, Int.cast_one]
    change (-1 : ℂ) * 1 + (-1 : ℂ) * ζ = ζ * ζ
    linear_combination -hζ_quad
  have hu1_inv : ζ⁻¹ * hexagonalPeriodPair.ω₁ ∈ hexagonalPeriodPair.lattice := by
    refine PeriodPair.mem_lattice.mpr ⟨-1, -1, ?_⟩
    dsimp [hexagonalPeriodPair]
    simp only [Int.cast_neg, Int.cast_one]
    change (-1 : ℂ) * 1 + (-1 : ℂ) * ζ = ζ⁻¹ * 1
    rw [hζ_inv]
    linear_combination -hζ_quad
  have hu2_inv : ζ⁻¹ * hexagonalPeriodPair.ω₂ ∈ hexagonalPeriodPair.lattice := by
    refine PeriodPair.mem_lattice.mpr ⟨1, 0, ?_⟩
    dsimp [hexagonalPeriodPair]
    simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero]
    change (1 : ℂ) = ζ⁻¹ * ζ
    exact (inv_mul_cancel₀ hζ_ne_zero).symm
  have hpow : ζ ^ 4 ≠ 1 := by
    have h4 : ζ ^ 4 = ζ := by
      calc
        ζ ^ 4 = ζ ^ 3 * ζ := by ring
        _ = 1 * ζ := by rw [hζ_cube]
        _ = ζ := one_mul ζ
    rw [h4]
    exact hζ_ne_one
  have hG4 : hexagonalPeriodPair.G 4 = 0 :=
    periodPair_G_eq_zero_of_mul_lattice_mem hexagonalPeriodPair ζ 4
      hζ_ne_zero hu1 hu2 hu1_inv hu2_inv hpow
  simp [PeriodPair.g₂, hG4]

/-- Existence of a hexagonal `PeriodPair` with `ω₁ = 1`, `ω₂ = exp(2 * pi * i / 3)`,
and `g₂ = 0`. -/
theorem exists_hexagonal_periodPair_g2_eq_zero :
    ∃ L : PeriodPair, L.ω₁ = 1 ∧ L.ω₂ = Complex.exp (2 * Real.pi * Complex.I / 3) ∧ L.g₂ = 0 :=
  ⟨hexagonalPeriodPair, rfl, rfl, hexagonalPeriodPair_g2_eq_zero⟩

end SymmetricLattices

section ConditionalCorollaries

/-- Conditional on `SchneiderPeriodOmega1`, every nonzero point in `L.lattice` is transcendental
over `ℚ` whenever `L.g₂` and `L.g₃` are algebraic over `ℚ`. -/
theorem schneider_all_nonzero_lattice_periods_transcendental :
    SchneiderPeriodOmega1 →
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ →
      ∀ l ∈ L.lattice, l ≠ 0 → Transcendental ℚ l := by
  intro hSch L hg₂ hg₃ l hl hl0
  obtain ⟨L', c, hc, hl_eq, _, hg₂', hg₃'⟩ := exists_periodPair_of_mem_lattice L l hl hl0
  have hω₁_tr : Transcendental ℚ L'.ω₁ :=
    hSch L' (hg₂' ▸ hg₂) (hg₃' ▸ hg₃)
  intro hl_alg
  apply hω₁_tr
  have hc_ne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_inv_alg : IsAlgebraic ℚ (((c : ℚ)⁻¹ : ℚ) : ℂ) := isAlgebraic_ratCast ℚ (c : ℚ)⁻¹
  have hmul : (((c : ℚ)⁻¹ : ℚ) : ℂ) * l = L'.ω₁ := by
    rw [hl_eq]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
  rw [← hmul]
  exact hc_inv_alg.mul hl_alg

/-- Conditional on `SchneiderPeriodOmega1`, for any `PeriodPair` normalized by `ω₁ = 1`,
vanishing of `g₃` forces `g₂` to be transcendental over `ℚ`, and vanishing of `g₂` forces
`g₃` to be transcendental over `ℚ`. -/
theorem schneider_symmetric_invariants_transcendental :
    SchneiderPeriodOmega1 →
    (∀ L : PeriodPair, L.ω₁ = 1 → L.g₃ = 0 → Transcendental ℚ L.g₂) ∧
    (∀ L : PeriodPair, L.ω₁ = 1 → L.g₂ = 0 → Transcendental ℚ L.g₃) := by
  intro hSch
  refine ⟨?_, ?_⟩
  · intro L hω₁ hg₃ hg₂_alg
    have hg₃_alg : IsAlgebraic ℚ L.g₃ := by
      rw [hg₃]
      exact isAlgebraic_zero
    have hω₁_tr : Transcendental ℚ L.ω₁ := hSch L hg₂_alg hg₃_alg
    rw [hω₁] at hω₁_tr
    exact hω₁_tr isAlgebraic_one
  · intro L hω₁ hg₂ hg₃_alg
    have hg₂_alg : IsAlgebraic ℚ L.g₂ := by
      rw [hg₂]
      exact isAlgebraic_zero
    have hω₁_tr : Transcendental ℚ L.ω₁ := hSch L hg₂_alg hg₃_alg
    rw [hω₁] at hω₁_tr
    exact hω₁_tr isAlgebraic_one

/-- Conditional on `SchneiderPeriodOmega1`, the normalized Eisenstein series values `L.G 4` (when
`L.ω₁ = 1, L.g₃ = 0`) and `L.G 6` (when `L.ω₁ = 1, L.g₂ = 0`) are transcendental over `ℚ`. -/
theorem schneider_symmetric_eisenstein_transcendental :
    SchneiderPeriodOmega1 →
    (∀ L : PeriodPair, L.ω₁ = 1 → L.g₃ = 0 → Transcendental ℚ (L.G 4)) ∧
    (∀ L : PeriodPair, L.ω₁ = 1 → L.g₂ = 0 → Transcendental ℚ (L.G 6)) := by
  intro hSch
  have hinv := schneider_symmetric_invariants_transcendental hSch
  refine ⟨?_, ?_⟩
  · intro L hω₁ hg₃ hG4_alg
    apply hinv.1 L hω₁ hg₃
    rw [PeriodPair.g₂, show (60 : ℂ) = ((60 : ℕ) : ℂ) by norm_num]
    exact (isAlgebraic_natCast 60).mul hG4_alg
  · intro L hω₁ hg₂ hG6_alg
    apply hinv.2 L hω₁ hg₂
    rw [PeriodPair.g₃, show (140 : ℂ) = ((140 : ℕ) : ℂ) by norm_num]
    exact (isAlgebraic_natCast 140).mul hG6_alg

/-- Conditional on `SchneiderPeriodOmega1`, the square lattice `squarePeriodPair` has
transcendental `g₂` and `G 4` over `ℚ`. -/
theorem schneider_exists_square_periodPair_transcendental_g2_and_G4 :
    SchneiderPeriodOmega1 →
    Transcendental ℚ squarePeriodPair.g₂ ∧ Transcendental ℚ (squarePeriodPair.G 4) := by
  intro hSch
  exact ⟨(schneider_symmetric_invariants_transcendental hSch).1
      squarePeriodPair rfl squarePeriodPair_g3_eq_zero,
    (schneider_symmetric_eisenstein_transcendental hSch).1
      squarePeriodPair rfl squarePeriodPair_g3_eq_zero⟩

/-- Conditional on `SchneiderPeriodOmega1`, the hexagonal lattice `hexagonalPeriodPair` has
transcendental `g₃` and `G 6` over `ℚ`. -/
theorem schneider_exists_hexagonal_periodPair_transcendental_g3_and_G6 :
    SchneiderPeriodOmega1 →
    Transcendental ℚ hexagonalPeriodPair.g₃ ∧ Transcendental ℚ (hexagonalPeriodPair.G 6) := by
  intro hSch
  exact ⟨(schneider_symmetric_invariants_transcendental hSch).2
      hexagonalPeriodPair rfl hexagonalPeriodPair_g2_eq_zero,
    (schneider_symmetric_eisenstein_transcendental hSch).2
      hexagonalPeriodPair rfl hexagonalPeriodPair_g2_eq_zero⟩

end ConditionalCorollaries

section Controls

/-- Unconditional O3 control: for any `PeriodPair`, `g₂` and `g₃` cannot simultaneously vanish. -/
theorem o3_not_g2_eq_zero_and_g3_eq_zero :
    ∀ L : PeriodPair, ¬ (L.g₂ = 0 ∧ L.g₃ = 0) := by
  intro L ⟨hg₂, hg₃⟩
  have hcub := weierstrassP_half_omega1_cubic L
  rw [hg₂, hg₃, zero_mul, sub_zero, sub_zero] at hcub
  have hpow : PeriodPair.weierstrassP L (L.ω₁ / 2) ^ 3 = 0 := by
    have h4 : (4 : ℂ) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp hcub).resolve_left h4
  have hp0 : PeriodPair.weierstrassP L (L.ω₁ / 2) = 0 := eq_zero_of_pow_eq_zero hpow
  apply weierstrassP_second_deriv_half_omega1_ne_zero L
  rw [hp0, hg₂]
  norm_num

/-- Unconditional O3 corollary: the square lattice satisfies `squarePeriodPair.g₂ ≠ 0`. -/
theorem squarePeriodPair_g2_ne_zero : squarePeriodPair.g₂ ≠ 0 := fun hg₂ =>
  o3_not_g2_eq_zero_and_g3_eq_zero squarePeriodPair ⟨hg₂, squarePeriodPair_g3_eq_zero⟩

/-- Unconditional O3 corollary: the hexagonal lattice satisfies `hexagonalPeriodPair.g₃ ≠ 0`. -/
theorem hexagonalPeriodPair_g3_ne_zero : hexagonalPeriodPair.g₃ ≠ 0 := fun hg₃ =>
  o3_not_g2_eq_zero_and_g3_eq_zero hexagonalPeriodPair ⟨hexagonalPeriodPair_g2_eq_zero, hg₃⟩

end Controls

end

end PiTower.Staging.W19A3EllipticBasisAndSymmetricLattices
