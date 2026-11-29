import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import PiTower.Verified.Defs
import PiTower.Verified.LaurentCellAndNoGrid
import PiTower.Verified.MinimalHypotheses
import PiTower.Verified.SchanuelImpliesTet4

/-!
# General `A × K` Anisotropic Philippon / Laurent Ceiling, 2D Real-Analytic vs. 1D `ℂ`-Holomorphic
Vanishing Order (`Θ(L^{3/2})` vs. `L(L-1)/2`) & `O2`-Uniform Arbitrary-Height No-Grid Theorem
(`PiTower.Verified.LaurentAnisotropicCeiling`)

100% unconditional clean-room Lean 4 formalization of the general `A × K` Lock-1 foundations from
`curriculum_memory/DOUBLE_LOCK_LAURENT_TRANSCENDENCE.md` (Propositions 5.1, 5.3, 6.2, 6.3 &
Theorem 3.1 / Corollary 3.2) and `curriculum_memory/HOURLY_TOP10_GUIDELINES.md` (Cycle #5 Gemini `#7`):

1. **2D Real-Analytic vs. 1D `ℂ`-Holomorphic Interpolation Determinant Vanishing Order (Section 1):**
   - For a decoupled real-vs-imaginary / anisotropic non-holomorphic map `E_b` (`b² ≠ 1`), where
     `ℂ`-linearity fails so 1D `ℂ`-holomorphic Taylor expansion collapses to 2D real-analytic
     bivariate `(x, y)` Taylor monomials `x^i y^j` with `i + j < d` (`L = d(d+1)/2` monomials):
     - `real2dMonomialCount_eq`: `∑ m ∈ range d, (m + 1) = d * (d + 1) / 2`.
     - `three_mul_real2dVanishingOrder` & `real2dVanishingOrder_eq`:
       `∑ m ∈ range d, (m + 1) * m = (d - 1) * d * (d + 1) / 3` (`Θ(L^{3/2})`).
     - `card_bivarTriangle` & `sum_deg_bivarTriangle`: explicit bivariate triangle
       `{(i, j) ∈ ℕ × ℕ | i + j < d}` has cardinality `d(d+1)/2` and total degree sum
       `(d - 1) * d * (d + 1) / 3`.
     - `eight_mul_holomorphic1dOrder_real2d` & `twenty_four_mul_holomorphic_sub_real2d`:
       on `L = d(d+1)/2` basis functions, the 1D `ℂ`-holomorphic Laurent order is
       `L(L-1)/2 = (d - 1) * d * (d + 1) * (d + 2) / 8`, exceeding the 2D real-analytic order by
       `(d - 1) * d * (d + 1) * (3d - 2) / 24 > 0` for all `d ≥ 2` (and `d ≥ 3`; e.g. at `d = 3`,
       `L = 6`: real 2D order `8` vs. holomorphic 1D order `15`), proving algebraically why
       1D `ℂ`-holomorphicity (`L(L-1)/2` vs. `Θ(L^{3/2})`) is strictly necessary for every
       Laurent interpolation determinant proof (`SixExponentials`, `PiTowerTrdegTwo`).

2. **General `A × K` Mixed-Cell Anisotropic Vanishing Order & Philippon Ceiling (Section 2):**
   - On the `A × K` basis `{z^a E_b(z)^k | 0 ≤ a < A, 0 ≤ k < K}` (`L = A * K`):
     - `anisotropicMixedOrder_eq`: `K * (A(A-1)/2) + A * (K(K-1)/2) = A * K * (A + K - 2) / 2`.
     - `anisotropic_pair_degree_sum_ge` & `aniso_poly_det_coeff_eq_zero`: any injective bivariate
       exponent assignment `p ↦ (p.1, n p)` on `Fin A × Fin K` has total degree at least
       `anisotropicMixedOrder A K`, and the formal polynomial determinant vanishes to order
       at least `anisotropicMixedOrder A K`.
     - `two_mul_anisotropic_add_gap_eq_holomorphic` & `anisotropicMixedOrder_lt_holomorphic1dOrder`:
       the holomorphic order `L(L-1)/2` exceeds `anisotropicMixedOrder A K` by
       `A * K * (A - 1) * (K - 1) / 2`, which is strictly positive for all `A ≥ 2, K ≥ 2`.
     - `anisotropicMixedOrder_le_mul_max` & `anisotropicPhilipponExponent_lt_one` (Prop. 6.3):
       `anisotropicMixedOrder A K ≤ A * K * max A K`, so the anisotropic Philippon exponent is
       strictly `< 1` for all `A, K ≥ 1` (never exceeding Liouville's threshold `1`).
     - `schneiderTowerExponent_lt_two`, `gelfondTowerExponent_lt_two` (Cor. 5.2),
       `laurent_single_det_exponent_no_deriv_le`, `laurent_single_det_exponent_with_deriv_le`,
       `laurent_single_det_universal_ceiling` (`2 / ν ≤ 4 / 3`, Prop. 5.3), and
       `holomorphic_excess_over_anisotropic_ceiling` (`4r/(3r+1) - 1 = (r-1)/(3r+1)`, Prop. 6.3).

3. **`O2`-Uniform Arbitrary-Height (`n : ℕ`) Free-Tower & Coupled `π`-Tower No-Grid Theorem (Section 3):**
   - Extends `LaurentCellAndNoGrid.free_tower_matrix_det_ne_zero` from fixed height `m = 3` (`n = 2`)
     to arbitrary tower height `n : ℕ` over `MvPolynomial (Fin (n + 2)) ℂ` with
     `freeTowerSubspaceH n = span_ℚ {I * p, l, p * l, w_2 * l, ..., w_{n+1} * l}`:
     - `free_tower_height_matrix_det_ne_zero`: every `2 × 2` matrix over `freeTowerSubspaceH n`
       with `ℚ`-independent rows and columns has `M.det ≠ 0`.
     - `no_AxK_product_grid_in_free_tower_height`: no `A × K` product grid (`A ≥ 2, K ≥ 2`) in
       `freeTowerSubspaceH n` can have both factors `ℚ`-linearly independent.
     - `product_grid_AxK_in_coupled_pi_tower_height_implies_algDep` &
       `product_grid_AxK_in_coupled_pi_tower_height_implies_trdeg_le`: any `A × K` (`A ≥ 2, K ≥ 2`)
       product grid inside `span_ℚ(coupledTowerLogsH Real.pi n)` forces `{π, log π, ^2 π, ..., ^(n+1) π}`
       to be algebraically dependent over `ℚ` (`trdeg ≤ n + 1 < n + 2`).

4. **O3 Hypothesis-Necessity & Sharpness Witnesses (Section 4):**
   - `o3_real2d_d1_coincides_with_holomorphic`, `o3_real2d_d2_vs_d3_sharpness` (`8 < 15` at `d = 3`),
     `o3_anisotropic_1xK_and_Ax1_no_order_drop`, and `o3_1xK_product_grid_exists_at_every_height`
     (`1 × (n + 3)` grid exists unconditionally in `freeTowerSubspaceH n` at every height `n : ℕ`).
-/

namespace PiTower.LaurentAnisotropicCeiling

open Complex Finset
open scoped Polynomial Cardinal Matrix

/-! ## Section 1: 2D Real-Analytic vs. 1D `ℂ`-Holomorphic Vanishing Order (`Θ(L^{3/2})` vs. `L(L-1)/2`) -/

/-- The 1D `ℂ`-holomorphic Laurent vanishing order `L * (L - 1) / 2` for `L` basis functions. -/
def holomorphic1dOrder (L : ℕ) : ℕ :=
  L * (L - 1) / 2

/-- Number of 2D real-analytic Taylor monomials `x^i y^j` of total degree `i + j < d`:
`∑_{m=0}^{d-1} (m + 1)`. -/
def real2dMonomialCount (d : ℕ) : ℕ :=
  ∑ m ∈ Finset.range d, (m + 1)

/-- Total vanishing order of an `L × L` 2D real-analytic interpolation determinant built from the
`L = d(d+1)/2` bivariate Taylor monomials `x^i y^j` of total degree `i + j < d`:
`∑_{m=0}^{d-1} (m + 1) * m`. -/
def real2dVanishingOrder (d : ℕ) : ℕ :=
  ∑ m ∈ Finset.range d, (m + 1) * m

/-- Exact double-sum identity `2 * ∑_{m=0}^{d-1} (m + 1) = d * (d + 1)`. -/
theorem two_mul_real2dMonomialCount (d : ℕ) :
    2 * real2dMonomialCount d = d * (d + 1) := by
  unfold real2dMonomialCount
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Closed form for the number of 2D Taylor monomials of degree `< d`:
`real2dMonomialCount d = d * (d + 1) / 2`. -/
theorem real2dMonomialCount_eq (d : ℕ) :
    real2dMonomialCount d = d * (d + 1) / 2 := by
  have h := two_mul_real2dMonomialCount d
  omega

/-- Exact triple-sum identity `3 * ∑_{m=0}^{d-1} (m + 1) * m = (d - 1) * d * (d + 1)`. -/
theorem three_mul_real2dVanishingOrder (d : ℕ) :
    3 * real2dVanishingOrder d = (d - 1) * d * (d + 1) := by
  unfold real2dVanishingOrder
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring

/-- Closed form for the 2D real-analytic interpolation determinant vanishing order:
`∑_{m=0}^{d-1} (m + 1) * m = (d - 1) * d * (d + 1) / 3`. -/
theorem real2dVanishingOrder_eq (d : ℕ) :
    real2dVanishingOrder d = (d - 1) * d * (d + 1) / 3 := by
  have h := three_mul_real2dVanishingOrder d
  omega

/-- The `m + 1` bivariate monomials `(i, m - i)` of homogeneous total degree `m`. -/
def bivarSlice (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (m + 1)).image (fun i => (i, m - i))

theorem mem_bivarSlice_iff {m : ℕ} {p : ℕ × ℕ} :
    p ∈ bivarSlice m ↔ p.1 + p.2 = m := by
  unfold bivarSlice
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨p.1, by omega, Prod.ext rfl (by omega)⟩

theorem card_bivarSlice (m : ℕ) : (bivarSlice m).card = m + 1 := by
  unfold bivarSlice
  rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range]

theorem sum_deg_bivarSlice (m : ℕ) :
    ∑ p ∈ bivarSlice m, (p.1 + p.2) = (m + 1) * m := by
  have hcongr : ∑ p ∈ bivarSlice m, (p.1 + p.2) = ∑ _p ∈ bivarSlice m, m :=
    Finset.sum_congr rfl fun p hp => mem_bivarSlice_iff.mp hp
  rw [hcongr, Finset.sum_const, card_bivarSlice, smul_eq_mul]

/-- The explicit finite triangle of 2D Taylor exponent pairs `{(i, j) ∈ ℕ × ℕ | i + j < d}`. -/
def bivarTriangle (d : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range d).biUnion bivarSlice

theorem pairwiseDisjoint_bivarSlice (d : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range d) : Set ℕ) bivarSlice := by
  intro m₁ _ m₂ _ hne
  change Disjoint (bivarSlice m₁) (bivarSlice m₂)
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  apply hne
  rw [← mem_bivarSlice_iff.mp hp₁, ← mem_bivarSlice_iff.mp hp₂]

theorem mem_bivarTriangle_iff {d : ℕ} {p : ℕ × ℕ} :
    p ∈ bivarTriangle d ↔ p.1 + p.2 < d := by
  unfold bivarTriangle
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_bivarSlice_iff]
  constructor
  · rintro ⟨m, hm, rfl⟩; exact hm
  · intro h; exact ⟨p.1 + p.2, h, rfl⟩

/-- The bivariate Taylor triangle `{(i, j) | i + j < d}` has cardinality
`real2dMonomialCount d = d * (d + 1) / 2`. -/
theorem card_bivarTriangle (d : ℕ) :
    (bivarTriangle d).card = real2dMonomialCount d := by
  unfold bivarTriangle real2dMonomialCount
  rw [Finset.card_biUnion (pairwiseDisjoint_bivarSlice d)]
  exact Finset.sum_congr rfl fun m _ => card_bivarSlice m

/-- The sum of total degrees `i + j` over `{(i, j) | i + j < d}` equals
`real2dVanishingOrder d = (d - 1) * d * (d + 1) / 3`. -/
theorem sum_deg_bivarTriangle (d : ℕ) :
    ∑ p ∈ bivarTriangle d, (p.1 + p.2) = real2dVanishingOrder d := by
  unfold bivarTriangle real2dVanishingOrder
  rw [Finset.sum_biUnion (pairwiseDisjoint_bivarSlice d)]
  exact Finset.sum_congr rfl fun m _ => sum_deg_bivarSlice m

/-- Any `L` distinct 2D monomials in `bivarTriangle d` with `L = real2dMonomialCount d` have
degree sum equal to `real2dVanishingOrder d`. -/
theorem sum_deg_injective_in_bivarTriangle {d : ℕ}
    (α : Fin (real2dMonomialCount d) → ℕ × ℕ)
    (hα_inj : Function.Injective α)
    (hα_deg : ∀ k, (α k).1 + (α k).2 < d) :
    ∑ k : Fin (real2dMonomialCount d), ((α k).1 + (α k).2) = real2dVanishingOrder d := by
  have hsub : Finset.univ.image α ⊆ bivarTriangle d := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨k, _, rfl⟩
    exact mem_bivarTriangle_iff.mpr (hα_deg k)
  have hcard : (Finset.univ.image α).card = (bivarTriangle d).card := by
    rw [Finset.card_image_of_injective _ hα_inj, Finset.card_univ, Fintype.card_fin,
      card_bivarTriangle]
  have heq : Finset.univ.image α = bivarTriangle d :=
    Finset.eq_of_subset_of_card_le hsub hcard.ge
  rw [← sum_deg_bivarTriangle d, ← heq,
    Finset.sum_image fun a _ b _ h => hα_inj h]

/-- Exact 4-factor product identity for the 1D `ℂ`-holomorphic vanishing order on
`L = real2dMonomialCount d = d * (d + 1) / 2` functions:
`8 * holomorphic1dOrder (real2dMonomialCount d) = (d - 1) * d * (d + 1) * (d + 2)`. -/
theorem eight_mul_holomorphic1dOrder_real2d (d : ℕ) :
    8 * holomorphic1dOrder (real2dMonomialCount d) =
      (d - 1) * d * (d + 1) * (d + 2) := by
  unfold holomorphic1dOrder
  have hL := two_mul_real2dMonomialCount d
  set L := real2dMonomialCount d
  have h2dvd : 2 ∣ L * (L - 1) := by
    rcases Nat.even_or_odd L with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk]
      exact ⟨k * (k + k - 1), by ring⟩
    · rw [hk, Nat.add_sub_cancel]
      exact ⟨(2 * k + 1) * k, by ring⟩
  have hdiv : 2 * (L * (L - 1) / 2) = L * (L - 1) := Nat.mul_div_cancel' h2dvd
  have h8 : 8 * (L * (L - 1) / 2) = (2 * L) * (2 * L - 2) := by
    have hmul4 : 8 * (L * (L - 1) / 2) = 4 * (2 * (L * (L - 1) / 2)) := by ring
    rw [hmul4, hdiv]
    cases L with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hsub : 2 * (m + 1) - 2 = 2 * m := by omega
      rw [hsub]
      ring
  rw [h8, hL]
  cases d with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hsub : (m + 1) * (m + 1 + 1) - 2 = m * (m + 3) := by
      have : (m + 1) * (m + 1 + 1) = m * (m + 3) + 2 := by ring
      omega
    rw [hsub]
    ring

/-- Closed form for the 1D `ℂ`-holomorphic vanishing order at `L = real2dMonomialCount d`:
`holomorphic1dOrder (real2dMonomialCount d) = (d - 1) * d * (d + 1) * (d + 2) / 8`. -/
theorem holomorphic1dOrder_real2d_eq (d : ℕ) :
    holomorphic1dOrder (real2dMonomialCount d) =
      (d - 1) * d * (d + 1) * (d + 2) / 8 := by
  have h := eight_mul_holomorphic1dOrder_real2d d
  omega

/-- Exact gap identity between 1D `ℂ`-holomorphic vanishing order `Θ(L^2)` and 2D real-analytic
vanishing order `Θ(L^{3/2})` on `L = d(d+1)/2` functions (`d ≥ 1`):
`24 * real2dVanishingOrder d + (d - 1) * d * (d + 1) * (3 * d - 2) = 24 * holomorphic1dOrder L`. -/
theorem twenty_four_mul_holomorphic_sub_real2d {d : ℕ} (hd : 1 ≤ d) :
    24 * real2dVanishingOrder d + (d - 1) * d * (d + 1) * (3 * d - 2) =
      24 * holomorphic1dOrder (real2dMonomialCount d) := by
  have h2d : 24 * real2dVanishingOrder d = 8 * (3 * real2dVanishingOrder d) := by ring
  have h1d : 24 * holomorphic1dOrder (real2dMonomialCount d) =
      3 * (8 * holomorphic1dOrder (real2dMonomialCount d)) := by ring
  rw [h2d, three_mul_real2dVanishingOrder, h1d, eight_mul_holomorphic1dOrder_real2d]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  have h1 : 1 + m - 1 = m := by omega
  have h2 : 3 * (1 + m) - 2 = 3 * m + 1 := by omega
  rw [h1, h2]
  ring

/-- **Strict 2D Real-Analytic vs. 1D `ℂ`-Holomorphic Vanishing-Order Deficit (`d ≥ 2`):**
For every `d ≥ 2`, the 2D real-analytic vanishing order `∑_{m=0}^{d-1} (m + 1) * m` on
`L = d(d+1)/2` monomials is strictly smaller than the 1D `ℂ`-holomorphic vanishing order
`L * (L - 1) / 2`. -/
theorem real2dVanishingOrder_lt_holomorphic1dOrder {d : ℕ} (hd : 2 ≤ d) :
    real2dVanishingOrder d < holomorphic1dOrder (real2dMonomialCount d) := by
  have hgap := twenty_four_mul_holomorphic_sub_real2d (by omega : 1 ≤ d)
  have hpos : 0 < (d - 1) * d * (d + 1) * (3 * d - 2) := by
    have h1 : 0 < d - 1 := by omega
    have h2 : 0 < d := by omega
    have h3 : 0 < d + 1 := by omega
    have h4 : 0 < 3 * d - 2 := by omega
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4
  omega

/-- Specialization of `real2dVanishingOrder_lt_holomorphic1dOrder` to `d ≥ 3` (where `L ≥ 6`
and the ratio `(d + 2) / 8` vs. `1 / 3` diverges as `Θ(d) = Θ(L^{1/2})`). -/
theorem real2dVanishingOrder_lt_holomorphic1dOrder_of_ge_three {d : ℕ} (hd : 3 ≤ d) :
    real2dVanishingOrder d < holomorphic1dOrder (real2dMonomialCount d) :=
  real2dVanishingOrder_lt_holomorphic1dOrder (by omega)

/-- Exact `Θ(L^{3/2})` scaling bound: `(3 * real2dVanishingOrder d)^2 ≤ 8 * (real2dMonomialCount d)^3`
for every `d : ℕ`, whereas `2 * holomorphic1dOrder L = L * (L - 1) = Θ(L^2)`. -/
theorem real2dVanishingOrder_sq_le_eight_mul_monomialCount_cube (d : ℕ) :
    (3 * real2dVanishingOrder d) ^ 2 ≤ 8 * (real2dMonomialCount d) ^ 3 := by
  have h3 := three_mul_real2dVanishingOrder d
  have h2 := two_mul_real2dMonomialCount d
  have h8 : 8 * (real2dMonomialCount d) ^ 3 = (2 * real2dMonomialCount d) ^ 3 := by ring
  rw [h3, h8, h2]
  cases d with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hle : (m * (m + 1) * (m + 1 + 1)) ^ 2 +
        (m + 1) ^ 2 * (m + 1 + 1) ^ 2 * (3 * m + 2) =
        ((m + 1) * (m + 1 + 1)) ^ 3 := by ring
    omega

/-- Concrete benchmark at `d = 3` (`L = 6` functions):
2D real-analytic vanishing order is `0 + 2*1 + 3*2 = 8`, strictly smaller than
1D `ℂ`-holomorphic vanishing order `6 * 5 / 2 = 15`. -/
theorem real2d_vs_holomorphic_at_d_eq_three :
    real2dMonomialCount 3 = 6 ∧
      real2dVanishingOrder 3 = 8 ∧
      holomorphic1dOrder (real2dMonomialCount 3) = 15 ∧
      real2dVanishingOrder 3 < holomorphic1dOrder (real2dMonomialCount 3) := by
  decide

/-! ## Section 2: General `A × K` Mixed-Cell Anisotropic Vanishing Order & Philippon Ceiling -/

/-- The general `A × K` mixed-cell anisotropic vanishing order (`DOUBLE_LOCK_LAURENT_TRANSCENDENCE.md`
Prop. 6.2(2) and Cycle #5 Gemini `#7`):
`K * (A * (A - 1) / 2) + A * (K * (K - 1) / 2)`. -/
def anisotropicMixedOrder (A K : ℕ) : ℕ :=
  K * (A * (A - 1) / 2) + A * (K * (K - 1) / 2)

/-- Exact double identity `2 * anisotropicMixedOrder A K = A * K * ((A - 1) + (K - 1))`. -/
theorem two_mul_anisotropicMixedOrder (A K : ℕ) :
    2 * anisotropicMixedOrder A K = A * K * ((A - 1) + (K - 1)) := by
  unfold anisotropicMixedOrder
  have hA2 : 2 * (A * (A - 1) / 2) = A * (A - 1) := by
    have hdiv : 2 ∣ A * (A - 1) := by
      rcases Nat.even_or_odd A with ⟨m, hm⟩ | ⟨m, hm⟩
      · rw [hm]; exact ⟨m * (m + m - 1), by ring⟩
      · rw [hm, Nat.add_sub_cancel]; exact ⟨(2 * m + 1) * m, by ring⟩
    exact Nat.mul_div_cancel' hdiv
  have hK2 : 2 * (K * (K - 1) / 2) = K * (K - 1) := by
    have hdiv : 2 ∣ K * (K - 1) := by
      rcases Nat.even_or_odd K with ⟨m, hm⟩ | ⟨m, hm⟩
      · rw [hm]; exact ⟨m * (m + m - 1), by ring⟩
      · rw [hm, Nat.add_sub_cancel]; exact ⟨(2 * m + 1) * m, by ring⟩
    exact Nat.mul_div_cancel' hdiv
  calc 2 * (K * (A * (A - 1) / 2) + A * (K * (K - 1) / 2))
      = K * (2 * (A * (A - 1) / 2)) + A * (2 * (K * (K - 1) / 2)) := by ring
    _ = K * (A * (A - 1)) + A * (K * (K - 1)) := by rw [hA2, hK2]
    _ = A * K * ((A - 1) + (K - 1)) := by ring

/-- Closed form for `A, K ≥ 1`:
`anisotropicMixedOrder A K = A * K * (A + K - 2) / 2`. -/
theorem anisotropicMixedOrder_eq {A K : ℕ} (hA : 1 ≤ A) (hK : 1 ≤ K) :
    anisotropicMixedOrder A K = A * K * (A + K - 2) / 2 := by
  have h := two_mul_anisotropicMixedOrder A K
  have hsub : (A - 1) + (K - 1) = A + K - 2 := by omega
  rw [hsub] at h
  omega

/-- **Combinatorial Vanishing-Order Lower Bound for General `A × K` Anisotropic Determinants
(`Prop. 6.2(2)`):**
If `n : Fin A × Fin K → ℕ` assigns exponents such that the bivariate pairs
`p ↦ (p.1, n p)` are pairwise distinct, then
`anisotropicMixedOrder A K ≤ ∑ p : Fin A × Fin K, ((p.1 : ℕ) + n p)`. -/
theorem anisotropic_pair_degree_sum_ge {A K : ℕ} {n : Fin A × Fin K → ℕ}
    (hinj : Function.Injective (fun p : Fin A × Fin K => (p.1, n p))) :
    anisotropicMixedOrder A K ≤ ∑ p : Fin A × Fin K, ((p.1 : ℕ) + n p) := by
  unfold anisotropicMixedOrder
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_add_distrib]
  have hfirst :
      (∑ a : Fin A, ∑ _k : Fin K, (a : ℕ)) = K * (A * (A - 1) / 2) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← Finset.mul_sum, PiTower.LaurentCellAndNoGrid.sum_fin_val_eq_triangular]
  rw [hfirst]
  refine Nat.add_le_add_left ?_ _
  have hsecond : ∀ a : Fin A, K * (K - 1) / 2 ≤ ∑ k : Fin K, n (a, k) := by
    intro a
    refine PiTower.LaurentCellAndNoGrid.sum_fin_ge_triangular (α := fun k : Fin K => n (a, k)) ?_
    intro k₁ k₂ hnk
    have hp : (a, k₁) = (a, k₂) := hinj (Prod.ext rfl hnk)
    exact (Prod.mk.inj hp).2
  calc A * (K * (K - 1) / 2)
      = ∑ _a : Fin A, (K * (K - 1) / 2) := by
        simp [Finset.sum_const, Fintype.card_fin]
    _ ≤ ∑ a : Fin A, ∑ k : Fin K, n (a, k) :=
        Finset.sum_le_sum fun a _ => hsecond a

/-- **General `A × K` Anisotropic Polynomial Determinant Vanishing Theorem (`Prop. 6.2(2)`):**
For any `A, K, N : ℕ`, Taylor coefficients `c : Fin K → ℕ → ℂ`, and point coordinates
`ζ ℓ : Fin A × Fin K → ℂ`, the `A*K × A*K` polynomial matrix with `(p, q)` entry
`Polynomial.C (ζ q ^ (p.1 : ℕ)) * Polynomial.X ^ (p.1 : ℕ) *
  ∑ n : Fin N, Polynomial.C (c p.2 n * ℓ q ^ (n : ℕ)) * Polynomial.X ^ (n : ℕ)`
has every determinant coefficient of degree `< anisotropicMixedOrder A K` equal to `0`. -/
theorem aniso_poly_det_coeff_eq_zero {A K N : ℕ}
    (c : Fin K → ℕ → ℂ) (ζ ℓ : Fin A × Fin K → ℂ) :
    ∀ m : ℕ, m < anisotropicMixedOrder A K →
      (Matrix.of fun p q : Fin A × Fin K =>
        ∑ n : Fin N,
          Polynomial.C (c p.2 n * ζ q ^ (p.1 : ℕ) * ℓ q ^ (n : ℕ)) *
            Polynomial.X ^ ((p.1 : ℕ) + (n : ℕ))).det.coeff m = 0 := by
  intro m hm
  let L := Fin A × Fin K
  let Q : Matrix L L ℂ[X] :=
    Matrix.of fun p q : L =>
      ∑ n : Fin N,
        Polynomial.C (c p.2 n * ζ q ^ (p.1 : ℕ) * ℓ q ^ (n : ℕ)) *
          Polynomial.X ^ ((p.1 : ℕ) + (n : ℕ))
  have hdet_eq :
      Q.det =
        ∑ α : L → Fin N,
          Polynomial.C ((∏ p : L, c p.2 (α p)) *
            (Matrix.of fun q p : L => ζ q ^ (p.1 : ℕ) * ℓ q ^ (α p : ℕ)).det) *
            Polynomial.X ^ (∑ p : L, ((p.1 : ℕ) + (α p : ℕ))) := by
    rw [← Matrix.det_transpose Q, Matrix.det_apply]
    have hterm : ∀ σ : Equiv.Perm L,
        (Equiv.Perm.sign σ : ℤ) • (∏ p : L, Qᵀ (σ p) p) =
          ∑ α : L → Fin N,
            Polynomial.C ((∏ p : L, c p.2 (α p)) *
              ((Equiv.Perm.sign σ : ℤ) •
                ∏ p : L, (ζ (σ p) ^ (p.1 : ℕ) * ℓ (σ p) ^ (α p : ℕ)))) *
              Polynomial.X ^ (∑ p : L, ((p.1 : ℕ) + (α p : ℕ))) := by
      intro σ
      have hprod :
          ∏ p : L, Qᵀ (σ p) p =
            ∑ α : L → Fin N,
              Polynomial.C ((∏ p : L, c p.2 (α p)) *
                ∏ p : L, (ζ (σ p) ^ (p.1 : ℕ) * ℓ (σ p) ^ (α p : ℕ))) *
                Polynomial.X ^ (∑ p : L, ((p.1 : ℕ) + (α p : ℕ))) := by
        have hqt : ∀ p : L,
            Qᵀ (σ p) p =
              ∑ n : Fin N,
                Polynomial.C (c p.2 n * (ζ (σ p) ^ (p.1 : ℕ) * ℓ (σ p) ^ (n : ℕ))) *
                  Polynomial.X ^ ((p.1 : ℕ) + (n : ℕ)) := by
          intro p
          change Q p (σ p) = _
          dsimp only [Q, Matrix.of_apply]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [mul_assoc]
        rw [Finset.prod_congr rfl fun p _ => hqt p, Fintype.prod_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum]
      rw [hprod, Finset.smul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, ← Polynomial.C_eq_intCast, ← map_mul]
      congr 2
      ring
    have hsum_term :
        ∑ σ : Equiv.Perm L, Equiv.Perm.sign σ • ∏ p : L, Qᵀ (σ p) p =
          ∑ σ : Equiv.Perm L,
            ∑ α : L → Fin N,
              Polynomial.C ((∏ p : L, c p.2 (α p)) *
                ((Equiv.Perm.sign σ : ℤ) •
                  ∏ p : L, (ζ (σ p) ^ (p.1 : ℕ) * ℓ (σ p) ^ (α p : ℕ)))) *
                Polynomial.X ^ (∑ p : L, ((p.1 : ℕ) + (α p : ℕ))) :=
      Finset.sum_congr rfl fun σ _ => by rw [Units.smul_def]; exact hterm σ
    rw [hsum_term, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_mul, ← map_sum, ← Finset.mul_sum, Matrix.det_apply]
    congr 2
  change Q.det.coeff m = 0
  rw [hdet_eq]
  have hsum_coeff :
      (∑ α : L → Fin N,
          Polynomial.C ((∏ p : L, c p.2 (α p)) *
            (Matrix.of fun q p : L => ζ q ^ (p.1 : ℕ) * ℓ q ^ (α p : ℕ)).det) *
            Polynomial.X ^ (∑ p : L, ((p.1 : ℕ) + (α p : ℕ)))).coeff m =
        ∑ α : L → Fin N,
          (Polynomial.C ((∏ p : L, c p.2 (α p)) *
            (Matrix.of fun q p : L => ζ q ^ (p.1 : ℕ) * ℓ q ^ (α p : ℕ)).det) *
            Polynomial.X ^ (∑ p : L, ((p.1 : ℕ) + (α p : ℕ)))).coeff m :=
    map_sum (Polynomial.lcoeff ℂ m) _ Finset.univ
  rw [hsum_coeff]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hmeq
  · by_cases hinj : Function.Injective (fun p : L => (p.1, (α p : ℕ)))
    · have hge := anisotropic_pair_degree_sum_ge hinj
      dsimp only [L] at hmeq
      omega
    · unfold Function.Injective at hinj
      push Not at hinj
      obtain ⟨p₁, p₂, hpair, hne⟩ := hinj
      have hp1 : p₁.1 = p₂.1 := (Prod.mk.inj hpair).1
      have hα12 : (α p₁ : ℕ) = (α p₂ : ℕ) := (Prod.mk.inj hpair).2
      have hcol : ∀ q : L,
          (Matrix.of fun q p : L => ζ q ^ (p.1 : ℕ) * ℓ q ^ (α p : ℕ)) q p₁ =
            (Matrix.of fun q p : L => ζ q ^ (p.1 : ℕ) * ℓ q ^ (α p : ℕ)) q p₂ := by
        intro q
        simp [hp1, hα12]
      rw [Matrix.det_zero_of_column_eq hne hcol, mul_zero]
  · rfl

/-- Exact order-deficit identity between 1D holomorphic order `L(L-1)/2` (`L = A * K`) and
`anisotropicMixedOrder A K` for `A, K ≥ 1`:
`2 * anisotropicMixedOrder A K + A * K * (A - 1) * (K - 1) = (A * K) * (A * K - 1)`. -/
theorem two_mul_anisotropic_add_gap_eq_holomorphic {A K : ℕ} (hA : 1 ≤ A) (hK : 1 ≤ K) :
    2 * anisotropicMixedOrder A K + A * K * (A - 1) * (K - 1) =
      (A * K) * (A * K - 1) := by
  rw [two_mul_anisotropicMixedOrder]
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hA
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hK
  have h1 : 1 + a - 1 = a := by omega
  have h2 : 1 + k - 1 = k := by omega
  have h3 : (1 + a) * (1 + k) - 1 = a + k + a * k := by
    have : (1 + a) * (1 + k) = 1 + (a + k + a * k) := by ring
    omega
  rw [h1, h2, h3]
  ring

/-- Exact mixed-cell deficit identity (`Cycle #6 Gemini #8`):
`holomorphic1dOrder (A * K) - anisotropicMixedOrder A K = A * K * (A - 1) * (K - 1) / 2`
for all `A, K ≥ 1`. -/
theorem holomorphic_sub_anisotropicMixedOrder_eq {A K : ℕ} (hA : 1 ≤ A) (hK : 1 ≤ K) :
    holomorphic1dOrder (A * K) - anisotropicMixedOrder A K =
      A * K * (A - 1) * (K - 1) / 2 := by
  unfold holomorphic1dOrder
  have hgap := two_mul_anisotropic_add_gap_eq_holomorphic hA hK
  omega

/-- **Strict Anisotropic Order Drop for Every 2D Grid (`A ≥ 2, K ≥ 2`):**
Whenever `A ≥ 2` and `K ≥ 2`, `anisotropicMixedOrder A K < holomorphic1dOrder (A * K)` and
the order deficit is at least `2`. -/
theorem anisotropicMixedOrder_lt_holomorphic1dOrder {A K : ℕ} (hA : 2 ≤ A) (hK : 2 ≤ K) :
    anisotropicMixedOrder A K < holomorphic1dOrder (A * K) := by
  unfold holomorphic1dOrder
  have hgap := two_mul_anisotropic_add_gap_eq_holomorphic (by omega : 1 ≤ A) (by omega : 1 ≤ K)
  have hpos : 4 ≤ A * K * (A - 1) * (K - 1) := by
    have h1 : 4 ≤ A * K := Nat.mul_le_mul hA hK
    have h2 : 1 ≤ A - 1 := by omega
    have h3 : 1 ≤ K - 1 := by omega
    have h4 : 4 * 1 * 1 ≤ A * K * (A - 1) * (K - 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    omega
  omega

/-- Concrete mixed-cell vanishing-order benchmarks (`DOUBLE_LOCK_LAURENT_TRANSCENDENCE.md` §8.4):
`(2, 2) ↦ 4 < 6`, `(3, 2) ↦ 9 < 15`, `(2, 3) ↦ 9 < 15`. -/
theorem anisotropic_mixed_cell_benchmarks :
    anisotropicMixedOrder 2 2 = 4 ∧ holomorphic1dOrder (2 * 2) = 6 ∧
    anisotropicMixedOrder 3 2 = 9 ∧ holomorphic1dOrder (3 * 2) = 15 ∧
    anisotropicMixedOrder 2 3 = 9 ∧ holomorphic1dOrder (2 * 3) = 15 := by
  decide

/-- **Proposition 6.3 (Anisotropic Schwarz Order Never Exceeds Degree Scale `A * K * max A K`):**
For all `A, K : ℕ`, `anisotropicMixedOrder A K ≤ A * K * max A K`, and for `A, K ≥ 1` the
inequality is strict (`anisotropicMixedOrder A K < A * K * max A K`). -/
theorem anisotropicMixedOrder_le_mul_max (A K : ℕ) :
    anisotropicMixedOrder A K ≤ A * K * max A K := by
  have h2 := two_mul_anisotropicMixedOrder A K
  have hle : (A - 1) + (K - 1) ≤ 2 * max A K := by
    have h1 : A - 1 ≤ max A K := (Nat.sub_le A 1).trans (le_max_left A K)
    have h2' : K - 1 ≤ max A K := (Nat.sub_le K 1).trans (le_max_right A K)
    omega
  have hmul : A * K * ((A - 1) + (K - 1)) ≤ 2 * (A * K * max A K) := by
    calc A * K * ((A - 1) + (K - 1))
        ≤ A * K * (2 * max A K) := Nat.mul_le_mul_left (A * K) hle
      _ = 2 * (A * K * max A K) := by ring
  omega

theorem anisotropicMixedOrder_lt_mul_max {A K : ℕ} (hA : 1 ≤ A) (hK : 1 ≤ K) :
    anisotropicMixedOrder A K < A * K * max A K := by
  have h2 := two_mul_anisotropicMixedOrder A K
  have hlt : (A - 1) + (K - 1) < 2 * max A K := by
    have h1 : A ≤ max A K := le_max_left A K
    have h2' : K ≤ max A K := le_max_right A K
    omega
  have hAK : 0 < A * K := Nat.mul_pos hA hK
  have hmul : A * K * ((A - 1) + (K - 1)) < 2 * (A * K * max A K) := by
    calc A * K * ((A - 1) + (K - 1))
        < A * K * (2 * max A K) := Nat.mul_lt_mul_of_pos_left hlt hAK
      _ = 2 * (A * K * max A K) := by ring
  omega

/-- The anisotropic Philippon ratio `anisotropicMixedOrder A K / (A * K * max A K)`. -/
noncomputable def anisotropicPhilipponExponent (A K : ℕ) : ℝ :=
  ((anisotropicMixedOrder A K : ℕ) : ℝ) / ((A * K * max A K : ℕ) : ℝ)

/-- **Proposition 6.3 (Anisotropic Philippon Ceiling `< 1`):**
For every `A ≥ 1` and `K ≥ 1`, `anisotropicPhilipponExponent A K < 1` (never exceeding Liouville's
threshold `1`). -/
theorem anisotropicPhilipponExponent_lt_one {A K : ℕ} (hA : 1 ≤ A) (hK : 1 ≤ K) :
    anisotropicPhilipponExponent A K < 1 := by
  unfold anisotropicPhilipponExponent
  have hpos_nat : 0 < A * K * max A K :=
    Nat.mul_pos (Nat.mul_pos hA hK) (lt_of_lt_of_le hA (le_max_left A K))
  have hpos : (0 : ℝ) < ((A * K * max A K : ℕ) : ℝ) := Nat.cast_pos.mpr hpos_nat
  rw [div_lt_one hpos]
  exact_mod_cast anisotropicMixedOrder_lt_mul_max hA hK

theorem anisotropicPhilipponExponent_le_one (A K : ℕ) :
    anisotropicPhilipponExponent A K ≤ 1 := by
  unfold anisotropicPhilipponExponent
  by_cases h0 : A * K * max A K = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < ((A * K * max A K : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    exact_mod_cast anisotropicMixedOrder_le_mul_max A K

/-- Schneider's exponent `x_S(1, 1, r) = 2r / (r + 1)` on the `1 × r` tower lattice (`Cor. 5.2`). -/
noncomputable def schneiderTowerExponent (r : ℝ) : ℝ :=
  2 * r / (r + 1)

/-- Gel'fond's exponent `x_G(1, 1, r) = (2r + 1) / (r + 1)` on the `1 × r` tower lattice (`Cor. 5.2`). -/
noncomputable def gelfondTowerExponent (r : ℝ) : ℝ :=
  (2 * r + 1) / (r + 1)

/-- **Corollary 5.2 (`< 2` Ceiling for All Ranks `r ≥ 0`):**
On any `1 × r` or `m × 1` tower configuration, both `schneiderTowerExponent r` and
`gelfondTowerExponent r` are strictly `< 2` for every `r ≥ 0`. -/
theorem schneiderTowerExponent_lt_two {r : ℝ} (hr : 0 ≤ r) :
    schneiderTowerExponent r < 2 ∧ schneiderTowerExponent r ≤ gelfondTowerExponent r ∧
      gelfondTowerExponent r < 2 := by
  unfold schneiderTowerExponent gelfondTowerExponent
  have hr1 : 0 < r + 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hr1]; linarith
  · exact div_le_div_of_nonneg_right (by linarith) hr1.le
  · rw [div_lt_iff₀ hr1]; linarith

/-- Denominator exponent `ν(α, σ, θ) = 1 + max(α, 1 - α + σ, θ)` of a single Laurent determinant
with `A = L^α`, `K = L^{1-α}`, point scale `S = L^σ`, and derivative order `T = L^θ` (`Prop. 5.3`). -/
noncomputable def laurentSingleDetDenom (α σ θ : ℝ) : ℝ :=
  1 + max α (max (1 - α + σ) θ)

/-- **Proposition 5.3 (Universal `4 / 3` Ceiling for a Single Laurent Determinant):**
For any `α : ℝ` and any `σ ≥ 0`, `θ : ℝ`, `laurentSingleDetDenom α σ θ ≥ 3 / 2` and the
Philippon exponent `2 / laurentSingleDetDenom α σ θ` is at most `4 / 3`. -/
theorem laurent_single_det_universal_ceiling {α σ θ : ℝ} (hσ : 0 ≤ σ) :
    (3 : ℝ) / 2 ≤ laurentSingleDetDenom α σ θ ∧
      2 / laurentSingleDetDenom α σ θ ≤ 4 / 3 := by
  unfold laurentSingleDetDenom
  have h1 : α ≤ max α (max (1 - α + σ) θ) := le_max_left _ _
  have h2 : 1 - α + σ ≤ max α (max (1 - α + σ) θ) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hge : (3 : ℝ) / 2 ≤ 1 + max α (max (1 - α + σ) θ) := by linarith
  refine ⟨hge, ?_⟩
  have hpos : 0 < 1 + max α (max (1 - α + σ) θ) := by linarith
  rw [div_le_iff₀ hpos]
  linarith

/-- **Proposition 5.3 (Rank-`r` Single Laurent Determinant Ceiling Without Derivatives, `θ = 0`):**
If `r ≥ 1` and `r * σ ≥ 1`, then `2 / laurentSingleDetDenom α σ 0 ≤ 4 * r / (3 * r + 1) < 4 / 3`,
with equality at `σ = 1 / r`, `α = (r + 1) / (2 * r)`. -/
theorem laurent_single_det_exponent_no_deriv_le {r α σ : ℝ}
    (hr : 1 ≤ r) (hrow : 1 ≤ r * σ) :
    2 / laurentSingleDetDenom α σ 0 ≤ 4 * r / (3 * r + 1) ∧
      4 * r / (3 * r + 1) < 4 / 3 := by
  unfold laurentSingleDetDenom
  have hr_pos : 0 < r := by linarith
  have h3r1_pos : 0 < 3 * r + 1 := by linarith
  have h1 : α ≤ max α (max (1 - α + σ) 0) := le_max_left _ _
  have h2 : 1 - α + σ ≤ max α (max (1 - α + σ) 0) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hσ_ge : 1 ≤ r * (2 * max α (max (1 - α + σ) 0) - 1) := by
    have : σ ≤ 2 * max α (max (1 - α + σ) 0) - 1 := by linarith
    nlinarith
  have hden_ge : 3 * r + 1 ≤ 2 * r * (1 + max α (max (1 - α + σ) 0)) := by linarith
  have hden_pos : 0 < 1 + max α (max (1 - α + σ) 0) := by
    have : 0 < 2 * r * (1 + max α (max (1 - α + σ) 0)) := by linarith
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ hden_pos h3r1_pos]
    linarith
  · rw [div_lt_iff₀ h3r1_pos]
    linarith

/-- **Proposition 5.3 (Rank-`r` Single Laurent Determinant Ceiling With Derivatives):**
If `r ≥ 1` and `θ + r * σ ≥ 1`, then
`2 / laurentSingleDetDenom α σ θ ≤ (4 * r + 2) / (3 * r + 2) < 4 / 3`,
with equality at `σ = 1 / (2r + 1)`, `α = θ = (r + 1) / (2r + 1)`. -/
theorem laurent_single_det_exponent_with_deriv_le {r α σ θ : ℝ}
    (hr : 1 ≤ r) (hrow : 1 ≤ θ + r * σ) :
    2 / laurentSingleDetDenom α σ θ ≤ (4 * r + 2) / (3 * r + 2) ∧
      (4 * r + 2) / (3 * r + 2) < 4 / 3 := by
  unfold laurentSingleDetDenom
  have hr_pos : 0 < r := by linarith
  have h3r2_pos : 0 < 3 * r + 2 := by linarith
  set M := max α (max (1 - α + σ) θ)
  have h1 : α ≤ M := le_max_left _ _
  have h2 : 1 - α + σ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : θ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hσ_le : σ ≤ 2 * M - 1 := by linarith
  have hM_ge : 1 + r ≤ (2 * r + 1) * M := by nlinarith
  have hden_ge : 3 * r + 2 ≤ (2 * r + 1) * (1 + M) := by linarith
  have hden_pos : 0 < 1 + M := by
    have : 0 < (2 * r + 1) * (1 + M) := by linarith
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ hden_pos h3r2_pos]
    linarith
  · rw [div_lt_iff₀ h3r2_pos]
    linarith

/-- **Proposition 6.3 (Holomorphic Excess Over the Anisotropic Ceiling `1`):**
At `T = 1` (`θ = 0`), the excess of the holomorphic Laurent exponent `4r / (3r + 1)` over the
anisotropic Liouville ceiling `1` is `(r - 1) / (3r + 1)`. -/
theorem holomorphic_excess_over_anisotropic_ceiling {r : ℝ} (hr : 0 < 3 * r + 1) :
    4 * r / (3 * r + 1) - 1 = (r - 1) / (3 * r + 1) := by
  rw [div_sub_one hr.ne']
  congr 1
  ring

/-! ## Section 3: `O2`-Uniform Arbitrary-Height (`n : ℕ`) Free-Tower & Coupled `π`-Tower No-Grid Theorem -/

/-- For tower height parameter `n : ℕ` (`n + 2` polynomial variables `X 0 = p`, `X 1 = l`,
`X (k + 2) = w_{k+2}` in `MvPolynomial (Fin (n + 2)) ℂ`), the `n + 2` real-part monomials in `W`:
`wBasis n 1 = 1` and `wBasis n idx = X idx` for `idx ≠ 1`. -/
noncomputable def wBasis (n : ℕ) (idx : Fin (n + 2)) : MvPolynomial (Fin (n + 2)) ℂ :=
  if idx = 1 then 1 else MvPolynomial.X idx

/-- The `n + 3` coupled free-tower log generators in `MvPolynomial (Fin (n + 2)) ℂ`:
`0 ↦ I * X 0` (`I * p`) and `idx.succ ↦ wBasis n idx * X 1` (`l, p * l, w_2 * l, ..., w_{n+1} * l`). -/
noncomputable def freeTowerGenH (n : ℕ) : Fin (n + 3) → MvPolynomial (Fin (n + 2)) ℂ :=
  Fin.cons (MvPolynomial.C Complex.I * MvPolynomial.X 0)
    (fun idx : Fin (n + 2) => wBasis n idx * MvPolynomial.X 1)

/-- The `(n + 3)`-dimensional `ℚ`-subspace `V_n = span_ℚ(freeTowerGenH n)` in
`MvPolynomial (Fin (n + 2)) ℂ`. -/
noncomputable def freeTowerSubspaceH (n : ℕ) : Submodule ℚ (MvPolynomial (Fin (n + 2)) ℂ) :=
  Submodule.span ℚ (Set.range (freeTowerGenH n))

/-- Explicit rational-coordinate parametrization of elements of `freeTowerSubspaceH n`:
`freeTowerVecH n q a = q • (I * X 0) + ∑ idx : Fin (n + 2), a idx • (wBasis n idx * X 1)`. -/
noncomputable def freeTowerVecH (n : ℕ) (q : ℚ) (a : Fin (n + 2) → ℚ) :
    MvPolynomial (Fin (n + 2)) ℂ :=
  q • (MvPolynomial.C Complex.I * MvPolynomial.X 0) +
    ∑ idx : Fin (n + 2), (a idx) • (wBasis n idx * MvPolynomial.X 1)

theorem freeTowerVecH_mem (n : ℕ) (q : ℚ) (a : Fin (n + 2) → ℚ) :
    freeTowerVecH n q a ∈ freeTowerSubspaceH n := by
  unfold freeTowerVecH
  refine Submodule.add_mem _ ?_ ?_
  · exact Submodule.smul_mem _ q (Submodule.subset_span ⟨0, rfl⟩)
  · refine Submodule.sum_mem _ fun idx _ => ?_
    exact Submodule.smul_mem _ (a idx) (Submodule.subset_span ⟨idx.succ, rfl⟩)

theorem exists_freeTowerVecH_of_mem {n : ℕ} {v : MvPolynomial (Fin (n + 2)) ℂ}
    (hv : v ∈ freeTowerSubspaceH n) :
    ∃ (q : ℚ) (a : Fin (n + 2) → ℚ), v = freeTowerVecH n q a := by
  rw [freeTowerSubspaceH, Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨c, rfl⟩ := hv
  refine ⟨c 0, fun idx => c idx.succ, ?_⟩
  rw [Fin.sum_univ_succ]
  rfl

/-- Real evaluation point `evalPtH n l y : Fin (n + 2) → ℂ` assigning `X 1 ↦ l` and
`X idx ↦ y idx` for `idx ≠ 1`. -/
private noncomputable def evalPtH (n : ℕ) (l : ℝ) (y : Fin (n + 2) → ℝ) : Fin (n + 2) → ℂ :=
  fun idx => if idx = 1 then (l : ℂ) else ((y idx : ℝ) : ℂ)

private theorem aeval_wBasis_evalPtH (n : ℕ) (l : ℝ) (y : Fin (n + 2) → ℝ) (hy1 : y 1 = 1)
    (idx : Fin (n + 2)) :
    MvPolynomial.aeval (evalPtH n l y) (wBasis n idx) = ((y idx : ℝ) : ℂ) := by
  unfold wBasis evalPtH
  by_cases h1 : idx = 1
  · subst h1
    simp [hy1]
  · simp [h1]

private theorem aeval_freeTowerVecH_evalPtH (n : ℕ) (q : ℚ) (a : Fin (n + 2) → ℚ)
    (l : ℝ) (y : Fin (n + 2) → ℝ) (hy1 : y 1 = 1) :
    MvPolynomial.aeval (evalPtH n l y) (freeTowerVecH n q a) =
      Complex.I * (((q : ℝ) * y 0 : ℝ) : ℂ) +
        ((l * ∑ idx : Fin (n + 2), (a idx : ℝ) * y idx : ℝ) : ℂ) := by
  unfold freeTowerVecH
  have hrat : ∀ (r : ℚ) (p : MvPolynomial (Fin (n + 2)) ℂ),
      MvPolynomial.aeval (evalPtH n l y) (r • p) =
        (r : ℂ) * MvPolynomial.aeval (evalPtH n l y) p := by
    intro r p
    rw [Algebra.smul_def, map_mul]
    congr 1
    change MvPolynomial.aeval (evalPtH n l y) (MvPolynomial.C (r : ℂ)) = (r : ℂ)
    simp
  have h0_ne_1 : (0 : Fin (n + 2)) ≠ (1 : Fin (n + 2)) := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  rw [map_add, hrat, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    map_sum]
  have hX0 : evalPtH n l y 0 = ((y 0 : ℝ) : ℂ) := by
    simp [evalPtH, h0_ne_1]
  have hX1 : evalPtH n l y 1 = (l : ℂ) := by
    simp [evalPtH]
  have hsum :
      ∑ x : Fin (n + 2), MvPolynomial.aeval (evalPtH n l y) (a x • (wBasis n x * MvPolynomial.X 1)) =
        ((l * ∑ idx : Fin (n + 2), (a idx : ℝ) * y idx : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [hrat, map_mul, aeval_wBasis_evalPtH n l y hy1 idx, MvPolynomial.aeval_X, hX1]
    ring
  rw [hX0, hsum]
  have hid : algebraMap ℂ ℂ Complex.I = Complex.I := rfl
  rw [hid]
  push_cast
  ring

/-- Arbitrary-height coordinate extraction lemma: if `M i j = freeTowerVecH n (q i j) (A i j)`
has `M.det = 0`, then:
1. `q.det = 0`,
2. `∀ k : Fin (n + 2), q 0 0 * A 1 1 k + q 1 1 * A 0 0 k - q 0 1 * A 1 0 k - q 1 0 * A 0 1 k = 0`,
3. `∀ k l : Fin (n + 2), A 0 0 k * A 1 1 l + A 0 0 l * A 1 1 k = A 0 1 k * A 1 0 l + A 0 1 l * A 1 0 k`. -/
private theorem freeTowerH_det_eq_zero_coords (n : ℕ)
    (q : Matrix (Fin 2) (Fin 2) ℚ) (A : Matrix (Fin 2) (Fin 2) (Fin (n + 2) → ℚ))
    (hdet : (Matrix.of fun i j : Fin 2 => freeTowerVecH n (q i j) (A i j)).det = 0) :
    q.det = 0 ∧
    (∀ k : Fin (n + 2),
      q 0 0 * A 1 1 k + q 1 1 * A 0 0 k - q 0 1 * A 1 0 k - q 1 0 * A 0 1 k = 0) ∧
    (∀ k l : Fin (n + 2),
      A 0 0 k * A 1 1 l + A 0 0 l * A 1 1 k = A 0 1 k * A 1 0 l + A 0 1 l * A 1 0 k) := by
  let aff : Fin 2 → Fin 2 → (Fin (n + 2) → ℝ) → ℝ := fun i j y =>
    ∑ idx : Fin (n + 2), (A i j idx : ℝ) * y idx
  have heval_form : ∀ (l : ℝ) (y : Fin (n + 2) → ℝ), y 1 = 1 →
      (-(q.det : ℝ) * (y 0) ^ 2 +
          l ^ 2 * (aff 0 0 y * aff 1 1 y - aff 0 1 y * aff 1 0 y)) = 0 ∧
      y 0 * l * ((q 0 0 : ℝ) * aff 1 1 y + (q 1 1 : ℝ) * aff 0 0 y -
          (q 0 1 : ℝ) * aff 1 0 y - (q 1 0 : ℝ) * aff 0 1 y) = 0 := by
    intro l y hy1
    have h0 : MvPolynomial.aeval (evalPtH n l y)
        (Matrix.of fun i j : Fin 2 => freeTowerVecH n (q i j) (A i j)).det = 0 := by
      rw [hdet, map_zero]
    rw [Matrix.det_fin_two, map_sub, map_mul, map_mul] at h0
    simp only [Matrix.of_apply, aeval_freeTowerVecH_evalPtH n _ _ l y hy1] at h0
    have hsplit :
        (Complex.I * (((q 0 0 : ℝ) * y 0 : ℝ) : ℂ) + ((l * aff 0 0 y : ℝ) : ℂ)) *
          (Complex.I * (((q 1 1 : ℝ) * y 0 : ℝ) : ℂ) + ((l * aff 1 1 y : ℝ) : ℂ)) -
        (Complex.I * (((q 0 1 : ℝ) * y 0 : ℝ) : ℂ) + ((l * aff 0 1 y : ℝ) : ℂ)) *
          (Complex.I * (((q 1 0 : ℝ) * y 0 : ℝ) : ℂ) + ((l * aff 1 0 y : ℝ) : ℂ)) =
        ((-(q.det : ℝ) * (y 0) ^ 2 +
            l ^ 2 * (aff 0 0 y * aff 1 1 y - aff 0 1 y * aff 1 0 y) : ℝ) : ℂ) +
          Complex.I *
            ((y 0 * l * ((q 0 0 : ℝ) * aff 1 1 y + (q 1 1 : ℝ) * aff 0 0 y -
              (q 0 1 : ℝ) * aff 1 0 y - (q 1 0 : ℝ) * aff 0 1 y) : ℝ) : ℂ) := by
      rw [Matrix.det_fin_two]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast
      ring_nf
      simp only [hI2]
      ring
    rw [hsplit] at h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im] at hre him
    exact ⟨by linarith, by linarith⟩
  -- (1) Plug in `l = 0` and `y = fun _ => 1` to obtain `q.det = 0`.
  have hqdet : q.det = 0 := by
    have h := (heval_form 0 (fun _ => 1) rfl).1
    have hR : (q.det : ℝ) = 0 := by linarith
    exact Rat.cast_eq_zero.mp hR
  -- (2) Plug in `l = 1` to extract `c k = 0` for all `k : Fin (n + 2)`.
  have heq1 : ∀ k : Fin (n + 2),
      q 0 0 * A 1 1 k + q 1 1 * A 0 0 k - q 0 1 * A 1 0 k - q 1 0 * A 0 1 k = 0 := by
    let c : Fin (n + 2) → ℝ := fun k =>
      (q 0 0 : ℝ) * (A 1 1 k : ℝ) + (q 1 1 : ℝ) * (A 0 0 k : ℝ) -
        (q 0 1 : ℝ) * (A 1 0 k : ℝ) - (q 1 0 : ℝ) * (A 0 1 k : ℝ)
    have hc_sum : ∀ y : Fin (n + 2) → ℝ, y 1 = 1 → y 0 ≠ 0 →
        ∑ idx : Fin (n + 2), c idx * y idx = 0 := by
      intro y hy1 hy0
      have him := (heval_form 1 y hy1).2
      rw [mul_one] at him
      have hlin := (mul_eq_zero.mp him).resolve_left hy0
      have hrew : ((q 0 0 : ℝ) * aff 1 1 y + (q 1 1 : ℝ) * aff 0 0 y -
          (q 0 1 : ℝ) * aff 1 0 y - (q 1 0 : ℝ) * aff 0 1 y) =
          ∑ idx : Fin (n + 2), c idx * y idx := by
        dsimp only [aff, c]
        simp_rw [ Finset.mul_sum, sub_mul, add_mul, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun idx _ => by ring
      rwa [← hrew]
    have h0_ne_1 : (0 : Fin (n + 2)) ≠ (1 : Fin (n + 2)) := by
      intro h; have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
    let yBase : ℝ → Fin (n + 2) → ℝ := fun p idx =>
      if idx = 0 then p else if idx = 1 then 1 else 0
    have hyBase_sum : ∀ p : ℝ, ∑ idx : Fin (n + 2), c idx * yBase p idx = c 0 * p + c 1 := by
      intro p
      have hsub : ({0, 1} : Finset (Fin (n + 2))) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair h0_ne_1]
        simp [yBase, h0_ne_1.symm]
      · intro idx _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [yBase, hnot.1, hnot.2]
    have hp1 := hc_sum (yBase 1) (by simp [yBase, h0_ne_1.symm]) (by simp [yBase])
    have hp2 := hc_sum (yBase 2) (by simp [yBase, h0_ne_1.symm]) (by simp [yBase])
    rw [hyBase_sum 1] at hp1
    rw [hyBase_sum 2] at hp2
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    intro k
    have hck : c k = 0 := by
      by_cases hk0 : k = 0
      · subst hk0; exact hc0
      · by_cases hk1 : k = 1
        · subst hk1; exact hc1
        · let yk : Fin (n + 2) → ℝ := fun idx =>
            if idx = 0 then 1 else if idx = 1 then 1 else if idx = k then 1 else 0
          have hyk := hc_sum yk (by simp [yk, h0_ne_1.symm]) (by simp [yk])
          have hyk_sum : ∑ idx : Fin (n + 2), c idx * yk idx = c k := by
            rw [Finset.sum_eq_single k]
            · simp [yk, hk0, hk1]
            · intro idx _ hidx
              by_cases hidx0 : idx = 0
              · subst hidx0; simp [hc0]
              · by_cases hidx1 : idx = 1
                · subst hidx1; simp [hc1]
                · simp [yk, hidx0, hidx1, hidx]
            · intro hnot; exact absurd (Finset.mem_univ k) hnot
          rwa [hyk_sum] at hyk
    have hcast :
        ((q 0 0 * A 1 1 k + q 1 1 * A 0 0 k - q 0 1 * A 1 0 k - q 1 0 * A 0 1 k : ℚ) : ℝ) = 0 := by
      push_cast; exact hck
    exact Rat.cast_eq_zero.mp hcast
  -- (3) With `q.det = 0` and `l = 1`, homogenize `aff 0 0 y * aff 1 1 y - aff 0 1 y * aff 1 0 y = 0`.
  have hquad1 : ∀ y : Fin (n + 2) → ℝ, y 1 = 1 →
      aff 0 0 y * aff 1 1 y - aff 0 1 y * aff 1 0 y = 0 := by
    intro y hy1
    have h := (heval_form 1 y hy1).1
    rw [hqdet, Rat.cast_zero] at h
    linarith
  have hhom : ∀ x : Fin (n + 2) → ℝ,
      aff 0 0 x * aff 1 1 x - aff 0 1 x * aff 1 0 x = 0 := by
    intro x
    let xShift : ℝ → Fin (n + 2) → ℝ := fun t idx => if idx = 1 then t else x idx
    have hx_ne : ∀ t : ℝ, t ≠ 0 →
        aff 0 0 (xShift t) * aff 1 1 (xShift t) -
          aff 0 1 (xShift t) * aff 1 0 (xShift t) = 0 := by
      intro t ht
      let y : Fin (n + 2) → ℝ := fun idx => xShift t idx / t
      have hy1 : y 1 = 1 := by simp [y, xShift, div_self ht]
      have hq := hquad1 y hy1
      have hscale : ∀ i j : Fin 2, t * aff i j y = aff i j (xShift t) := by
        intro i j
        dsimp only [aff, y]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ => ?_
        field_simp [ht]
      have hmul : t ^ 2 * (aff 0 0 y * aff 1 1 y - aff 0 1 y * aff 1 0 y) = 0 := by
        rw [hq, mul_zero]
      have hrew : t ^ 2 * (aff 0 0 y * aff 1 1 y - aff 0 1 y * aff 1 0 y) =
          (t * aff 0 0 y) * (t * aff 1 1 y) - (t * aff 0 1 y) * (t * aff 1 0 y) := by ring
      rw [hrew, hscale 0 0, hscale 1 1, hscale 0 1, hscale 1 0] at hmul
      exact hmul
    -- Split `aff i j (xShift t) = (A i j 1 : ℝ) * t + rest i j`.
    let rest : Fin 2 → Fin 2 → ℝ := fun i j =>
      ∑ idx : Fin (n + 2), if idx = 1 then 0 else (A i j idx : ℝ) * x idx
    have haff_split : ∀ (i j : Fin 2) (t : ℝ),
        aff i j (xShift t) = (A i j 1 : ℝ) * t + rest i j := by
      intro i j t
      have hterm1 : (A i j 1 : ℝ) * t =
          ∑ idx : Fin (n + 2), if idx = 1 then (A i j idx : ℝ) * t else 0 := by
        rw [Finset.sum_eq_single (1 : Fin (n + 2))]
        · simp
        · intro idx _ hidx; simp [hidx]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      dsimp only [aff, rest, xShift]
      rw [hterm1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ => ?_
      split_ifs <;> ring
    have h1 := hx_ne 1 one_ne_zero
    have hm1 := hx_ne (-1) (by norm_num)
    have h2 := hx_ne 2 (by norm_num)
    simp only [haff_split] at h1 hm1 h2
    have h0 :
        ((A 0 0 1 : ℝ) * 0 + rest 0 0) * ((A 1 1 1 : ℝ) * 0 + rest 1 1) -
          ((A 0 1 1 : ℝ) * 0 + rest 0 1) * ((A 1 0 1 : ℝ) * 0 + rest 1 0) = 0 := by
      linarith
    have hx_eq : x = xShift (x 1) := by
      funext idx
      dsimp only [xShift]
      split_ifs with h <;> simp [h]
    rw [hx_eq]
    by_cases hx1 : x 1 = 0
    · rw [hx1, haff_split, haff_split, haff_split, haff_split]
      exact h0
    · exact hx_ne (x 1) hx1
  have heq2 : ∀ k l : Fin (n + 2),
      A 0 0 k * A 1 1 l + A 0 0 l * A 1 1 k = A 0 1 k * A 1 0 l + A 0 1 l * A 1 0 k := by
    intro k l
    let e : Fin (n + 2) → Fin (n + 2) → ℝ := fun i j => if i = j then 1 else 0
    have hsum_e : ∀ (M0 : Fin (n + 2) → ℚ) (i : Fin (n + 2)),
        ∑ m : Fin (n + 2), (M0 m : ℝ) * e i m = (M0 i : ℝ) := by
      intro M0 i
      rw [Finset.sum_eq_single i]
      · simp [e]
      · intro m _ hm; simp [e, hm.symm]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    have hsum_add : ∀ (M0 : Fin (n + 2) → ℚ),
        ∑ m : Fin (n + 2), (M0 m : ℝ) * (e k m + e l m) = (M0 k : ℝ) + (M0 l : ℝ) := by
      intro M0
      simp_rw [mul_add, Finset.sum_add_distrib, hsum_e]
    have hk := hhom (e k)
    have hl := hhom (e l)
    have hkl := hhom (fun m => e k m + e l m)
    dsimp only [aff] at hk hl hkl
    simp_rw [hsum_e] at hk hl
    simp_rw [hsum_add] at hkl
    have hR : (A 0 0 k : ℝ) * (A 1 1 l : ℝ) + (A 0 0 l : ℝ) * (A 1 1 k : ℝ) =
        (A 0 1 k : ℝ) * (A 1 0 l : ℝ) + (A 0 1 l : ℝ) * (A 1 0 k : ℝ) := by
      linarith
    have hQ : ((A 0 0 k * A 1 1 l + A 0 0 l * A 1 1 k : ℚ) : ℝ) =
        ((A 0 1 k * A 1 0 l + A 0 1 l * A 1 0 k : ℚ) : ℝ) := by
      push_cast; exact hR
    exact Rat.cast_injective hQ
  exact ⟨hqdet, heq1, heq2⟩

/-- Helper: if a `2 × 2` rational matrix `q` has `q.det = 0` and `q ≠ 0`, then `q i j = u i * v j`
for nonzero `u, v : Fin 2 → ℚ`. -/
private theorem rank_one_factor_fin2 {q : Matrix (Fin 2) (Fin 2) ℚ}
    (hq_det : q.det = 0) (hq_ne : ∃ i j : Fin 2, q i j ≠ 0) :
    ∃ u v : Fin 2 → ℚ, u ≠ 0 ∧ v ≠ 0 ∧ ∀ i j : Fin 2, q i j = u i * v j := by
  obtain ⟨i₀, j₀, hne⟩ := hq_ne
  let u : Fin 2 → ℚ := fun i => q i j₀
  let v : Fin 2 → ℚ := fun j => q i₀ j / q i₀ j₀
  have hu : u ≠ 0 := fun h => hne (congrFun h i₀)
  have hv : v ≠ 0 := fun h => by
    have h0 := congrFun h j₀
    dsimp only [v] at h0
    rw [div_self hne] at h0
    exact one_ne_zero h0
  refine ⟨u, v, hu, hv, fun i j => ?_⟩
  rw [Matrix.det_fin_two] at hq_det
  dsimp only [u, v]
  fin_cases i₀ <;> fin_cases j₀ <;> fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at hq_det hne ⊢; field_simp [hne];
      first | done | linarith)

/-- **`O2`-Uniform Arbitrary-Height Free-Tower No-Grid Determinant Theorem (`∀ n : ℕ`):**
For every tower height parameter `n : ℕ` (`n + 3` coupled log generators
`{I * p, l, p * l, w_2 * l, ..., w_{n+1} * l}`), every `2 × 2` matrix `M` over
`freeTowerSubspaceH n` with `ℚ`-linearly independent rows and `ℚ`-linearly independent columns
has `M.det ≠ 0`. -/
theorem free_tower_height_matrix_det_ne_zero (n : ℕ)
    (M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin (n + 2)) ℂ))
    (hmem : ∀ i j : Fin 2, M i j ∈ freeTowerSubspaceH n)
    (hrows : LinearIndependent ℚ (fun i : Fin 2 => M i))
    (hcols : LinearIndependent ℚ (fun j : Fin 2 => Mᵀ j)) :
    M.det ≠ 0 := by
  intro hdet
  have hcoords : ∀ i j : Fin 2, ∃ (q : ℚ) (a : Fin (n + 2) → ℚ),
      M i j = freeTowerVecH n q a :=
    fun i j => exists_freeTowerVecH_of_mem (hmem i j)
  choose q A hM_eq using hcoords
  have hM_mat : M = Matrix.of fun i j : Fin 2 => freeTowerVecH n (q i j) (A i j) :=
    Matrix.ext fun i j => hM_eq i j
  rw [hM_mat] at hdet
  obtain ⟨hq_det, heq1, heq2⟩ := freeTowerH_det_eq_zero_coords n q A hdet
  have hlin_comb : ∀ (r0 r1 q0 q1 : ℚ) (a0 a1 : Fin (n + 2) → ℚ),
      r0 * q0 + r1 * q1 = 0 →
      (∀ k : Fin (n + 2), r0 * a0 k + r1 * a1 k = 0) →
      r0 • freeTowerVecH n q0 a0 + r1 • freeTowerVecH n q1 a1 = 0 := by
    intro r0 r1 q0 q1 a0 a1 hq01 ha01
    unfold freeTowerVecH
    rw [smul_add, smul_add, add_add_add_comm, smul_smul, smul_smul, ← add_smul, hq01, zero_smul,
      zero_add, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun idx _ => ?_
    rw [smul_smul, smul_smul, ← add_smul, ha01 idx, zero_smul]
  have hrow_contra : ∀ r : Fin 2 → ℚ, r ≠ 0 →
      (∀ j : Fin 2, r 0 * q 0 j + r 1 * q 1 j = 0) →
      (∀ (j : Fin 2) (k : Fin (n + 2)), r 0 * A 0 j k + r 1 * A 1 j k = 0) → False := by
    intro r hr_ne hrq hrA
    rw [Fintype.linearIndependent_iff] at hrows
    apply hr_ne
    funext i
    refine hrows r ?_ i
    funext j
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, hM_eq]
    exact hlin_comb (r 0) (r 1) (q 0 j) (q 1 j) (A 0 j) (A 1 j) (hrq j) (hrA j)
  have hcol_contra : ∀ c : Fin 2 → ℚ, c ≠ 0 →
      (∀ i : Fin 2, c 0 * q i 0 + c 1 * q i 1 = 0) →
      (∀ (i : Fin 2) (k : Fin (n + 2)), c 0 * A i 0 k + c 1 * A i 1 k = 0) → False := by
    intro c hc_ne hcq hcA
    rw [Fintype.linearIndependent_iff] at hcols
    apply hc_ne
    funext j
    refine hcols c ?_ j
    funext i
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      Matrix.transpose_apply, hM_eq]
    exact hlin_comb (c 0) (c 1) (q i 0) (q i 1) (A i 0) (A i 1) (hcq i) (hcA i)
  have hsym :=
    PiTower.LaurentCellAndNoGrid.symmetric_tensor_rank_one_lemma
      (A 0 0) (A 0 1) (A 1 0) (A 1 1) heq2
  by_cases hq_zero : ∀ i j : Fin 2, q i j = 0
  · rcases hsym with ⟨ρ, hρ_ne, hρ0, hρ1⟩ | ⟨γ, hγ_ne, hγ0, hγ1⟩
    · refine hrow_contra ρ hρ_ne (fun j => by simp [hq_zero]) (fun j k => ?_)
      fin_cases j
      · exact hρ0 k
      · exact hρ1 k
    · refine hcol_contra γ hγ_ne (fun i => by simp [hq_zero]) (fun i k => ?_)
      fin_cases i
      · exact hγ0 k
      · exact hγ1 k
  · push Not at hq_zero
    obtain ⟨u, v, hu_ne, hv_ne, hq_uv⟩ := rank_one_factor_fin2 hq_det hq_zero
    let r : Fin 2 → ℚ := ![-u 1, u 0]
    let c : Fin 2 → ℚ := ![-v 1, v 0]
    have hr_ne : r ≠ 0 := by
      intro h0
      apply hu_ne
      funext i
      fin_cases i
      · exact congrFun h0 1
      · have h1 := congrFun h0 0; simp [r] at h1; exact h1
    have hc_ne : c ≠ 0 := by
      intro h0
      apply hv_ne
      funext j
      fin_cases j
      · exact congrFun h0 1
      · have h1 := congrFun h0 0; simp [c] at h1; exact h1
    have hrq : ∀ j : Fin 2, r 0 * q 0 j + r 1 * q 1 j = 0 := fun j => by
      simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one, hq_uv]; ring
    have hcq : ∀ i : Fin 2, c 0 * q i 0 + c 1 * q i 1 = 0 := fun i => by
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, hq_uv]; ring
    have hrAc : ∀ k : Fin (n + 2),
        r 0 * (c 0 * A 0 0 k + c 1 * A 0 1 k) +
          r 1 * (c 0 * A 1 0 k + c 1 * A 1 1 k) = 0 := by
      intro k
      have hk := heq1 k
      simp only [r, c, Matrix.cons_val_zero, Matrix.cons_val_one, hq_uv] at hk ⊢
      linarith
    rcases hsym with ⟨ρ, hρ_ne, hρ0, hρ1⟩ | ⟨γ, hγ_ne, hγ0, hγ1⟩
    · by_cases hdet_ρr : ρ 0 * r 1 - ρ 1 * r 0 = 0
      · refine hrow_contra r hr_ne hrq (fun j k => ?_)
        have hρj : ρ 0 * A 0 j k + ρ 1 * A 1 j k = 0 := by
          fin_cases j; exact hρ0 k; exact hρ1 k
        by_cases hρ0_ne : ρ 0 ≠ 0
        · have h1 : ρ 0 * (r 0 * A 0 j k + r 1 * A 1 j k) = 0 := by
            linear_combination r 0 * hρj + A 1 j k * hdet_ρr
          exact (mul_eq_zero.mp h1).resolve_left hρ0_ne
        · push Not at hρ0_ne
          have hρ1_ne : ρ 1 ≠ 0 := fun h1 => hρ_ne (by funext i; fin_cases i <;> assumption)
          have h1 : ρ 1 * (r 0 * A 0 j k + r 1 * A 1 j k) = 0 := by
            linear_combination r 1 * hρj - A 0 j k * hdet_ρr
          exact (mul_eq_zero.mp h1).resolve_left hρ1_ne
      · refine hcol_contra c hc_ne hcq (fun i k => ?_)
        have hρAc : ρ 0 * (c 0 * A 0 0 k + c 1 * A 0 1 k) +
            ρ 1 * (c 0 * A 1 0 k + c 1 * A 1 1 k) = 0 := by
          linear_combination c 0 * hρ0 k + c 1 * hρ1 k
        have hrAc' := hrAc k
        fin_cases i
        · have hmul : (ρ 0 * r 1 - ρ 1 * r 0) * (c 0 * A 0 0 k + c 1 * A 0 1 k) = 0 := by
            linear_combination r 1 * hρAc - ρ 1 * hrAc'
          exact (mul_eq_zero.mp hmul).resolve_left hdet_ρr
        · have hmul : (ρ 0 * r 1 - ρ 1 * r 0) * (c 0 * A 1 0 k + c 1 * A 1 1 k) = 0 := by
            linear_combination ρ 0 * hrAc' - r 0 * hρAc
          exact (mul_eq_zero.mp hmul).resolve_left hdet_ρr
    · by_cases hdet_γc : γ 0 * c 1 - γ 1 * c 0 = 0
      · refine hcol_contra c hc_ne hcq (fun i k => ?_)
        have hγi : γ 0 * A i 0 k + γ 1 * A i 1 k = 0 := by
          fin_cases i; exact hγ0 k; exact hγ1 k
        by_cases hγ0_ne : γ 0 ≠ 0
        · have h1 : γ 0 * (c 0 * A i 0 k + c 1 * A i 1 k) = 0 := by
            linear_combination c 0 * hγi + A i 1 k * hdet_γc
          exact (mul_eq_zero.mp h1).resolve_left hγ0_ne
        · push Not at hγ0_ne
          have hγ1_ne : γ 1 ≠ 0 := fun h1 => hγ_ne (by funext j; fin_cases j <;> assumption)
          have h1 : γ 1 * (c 0 * A i 0 k + c 1 * A i 1 k) = 0 := by
            linear_combination c 1 * hγi - A i 0 k * hdet_γc
          exact (mul_eq_zero.mp h1).resolve_left hγ1_ne
      · refine hrow_contra r hr_ne hrq (fun j k => ?_)
        have hrAγ : γ 0 * (r 0 * A 0 0 k + r 1 * A 1 0 k) +
            γ 1 * (r 0 * A 0 1 k + r 1 * A 1 1 k) = 0 := by
          linear_combination r 0 * hγ0 k + r 1 * hγ1 k
        have hrAc' : c 0 * (r 0 * A 0 0 k + r 1 * A 1 0 k) +
            c 1 * (r 0 * A 0 1 k + r 1 * A 1 1 k) = 0 := by
          linear_combination hrAc k
        fin_cases j
        · have hmul : (γ 0 * c 1 - γ 1 * c 0) * (r 0 * A 0 0 k + r 1 * A 1 0 k) = 0 := by
            linear_combination c 1 * hrAγ - γ 1 * hrAc'
          exact (mul_eq_zero.mp hmul).resolve_left hdet_γc
        · have hmul : (γ 0 * c 1 - γ 1 * c 0) * (r 0 * A 0 1 k + r 1 * A 1 1 k) = 0 := by
            linear_combination γ 0 * hrAc' - c 0 * hrAγ
          exact (mul_eq_zero.mp hmul).resolve_left hdet_γc

/-- **`2 × 2` Product-Grid Obstruction at Arbitrary Height (`∀ n : ℕ`):**
In `MvPolynomial (Fin (n + 2)) ℂ`, if `x, y : Fin 2 → MvPolynomial (Fin (n + 2)) ℂ` satisfy
`∀ i j : Fin 2, x i * y j ∈ freeTowerSubspaceH n`, then either `x` or `y` is `ℚ`-linearly
dependent. -/
theorem no_2x2_product_grid_in_free_tower_height (n : ℕ)
    (x y : Fin 2 → MvPolynomial (Fin (n + 2)) ℂ)
    (hgrid : ∀ i j : Fin 2, x i * y j ∈ freeTowerSubspaceH n) :
    ¬ LinearIndependent ℚ x ∨ ¬ LinearIndependent ℚ y := by
  by_contra h
  push Not at h
  obtain ⟨hx, hy⟩ := h
  let M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin (n + 2)) ℂ) := Matrix.of fun i j => x i * y j
  have hM_det : M.det = 0 := by
    rw [Matrix.det_fin_two]; simp only [M, Matrix.of_apply]; ring
  have hrows : LinearIndependent ℚ (fun i : Fin 2 => M i) := by
    rw [Fintype.linearIndependent_iff] at hx ⊢
    intro g hg
    have hy0 : y 0 ≠ 0 := hy.ne_zero 0
    have h0 : (∑ i : Fin 2, g i • x i) * y 0 = 0 := by
      have hcol0 := congrFun hg 0
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, M,
        Matrix.of_apply] at hcol0 ⊢
      rw [add_mul, smul_mul_assoc, smul_mul_assoc]
      exact hcol0
    exact hx g ((mul_eq_zero.mp h0).resolve_right hy0)
  have hcols : LinearIndependent ℚ (fun j : Fin 2 => Mᵀ j) := by
    rw [Fintype.linearIndependent_iff] at hy ⊢
    intro g hg
    have hx0 : x 0 ≠ 0 := hx.ne_zero 0
    have h0 : x 0 * (∑ j : Fin 2, g j • y j) = 0 := by
      have hrow0 := congrFun hg 0
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        Matrix.transpose_apply, M, Matrix.of_apply] at hrow0 ⊢
      rw [mul_add, mul_smul_comm, mul_smul_comm]
      exact hrow0
    exact hy g ((mul_eq_zero.mp h0).resolve_left hx0)
  exact free_tower_height_matrix_det_ne_zero n M hgrid hrows hcols hM_det

/-- **General `A × K` Product-Grid Obstruction at Arbitrary Height (`∀ n A K, A ≥ 2, K ≥ 2`):**
For every tower height `n : ℕ` and every grid dimensions `A ≥ 2, K ≥ 2`, if
`x : Fin A → MvPolynomial (Fin (n + 2)) ℂ` and `y : Fin K → MvPolynomial (Fin (n + 2)) ℂ`
satisfy `∀ i j, x i * y j ∈ freeTowerSubspaceH n`, then either `x` or `y` is `ℚ`-linearly
dependent. -/
theorem no_AxK_product_grid_in_free_tower_height {n A K : ℕ} (hA : 2 ≤ A) (hK : 2 ≤ K)
    (x : Fin A → MvPolynomial (Fin (n + 2)) ℂ)
    (y : Fin K → MvPolynomial (Fin (n + 2)) ℂ)
    (hgrid : ∀ (i : Fin A) (j : Fin K), x i * y j ∈ freeTowerSubspaceH n) :
    ¬ LinearIndependent ℚ x ∨ ¬ LinearIndependent ℚ y := by
  let ιA : Fin 2 → Fin A := Fin.castLE hA
  let ιK : Fin 2 → Fin K := Fin.castLE hK
  have hιA_inj : Function.Injective ιA := fun a b h =>
    Fin.ext (by simpa [ιA] using congrArg Fin.val h)
  have hιK_inj : Function.Injective ιK := fun a b h =>
    Fin.ext (by simpa [ιK] using congrArg Fin.val h)
  rcases no_2x2_product_grid_in_free_tower_height n (x ∘ ιA) (y ∘ ιK)
      (fun i j => hgrid (ιA i) (ιK j)) with hnotA | hnotK
  · exact Or.inl fun hx => hnotA (hx.comp ιA hιA_inj)
  · exact Or.inr fun hy => hnotK (hy.comp ιK hιK_inj)

/-- The `n + 2` real tower generators `{t, log t, ^2 t, ..., ^(n+1) t}` at arbitrary height `n : ℕ`:
`0 ↦ t`, `1 ↦ Real.log t`, and `idx ↦ tetration t idx.1` for `idx ≥ 2`. -/
noncomputable def coupledTowerVars (t : ℝ) (n : ℕ) : Fin (n + 2) → ℝ :=
  fun idx =>
    if idx = 0 then t
    else if idx = 1 then Real.log t
    else tetration t idx.1

/-- Complex-coerced `n + 2` tower generators `((coupledTowerVars t n idx : ℝ) : ℂ)`. -/
noncomputable def coupledTowerVarsC (t : ℝ) (n : ℕ) : Fin (n + 2) → ℂ :=
  fun idx => ((coupledTowerVars t n idx : ℝ) : ℂ)

/-- The `n + 3` coupled complex tower logarithms at arbitrary height `n : ℕ`:
`0 ↦ I * t` and `idx.succ ↦ (if idx = 1 then 1 else coupledTowerVars t n idx) * log t`. -/
noncomputable def coupledTowerLogsH (t : ℝ) (n : ℕ) : Fin (n + 3) → ℂ :=
  Fin.cons (Complex.I * (t : ℂ))
    (fun idx : Fin (n + 2) =>
      (if idx = 1 then (1 : ℂ) else coupledTowerVarsC t n idx) * ((Real.log t : ℝ) : ℂ))

theorem aeval_freeTowerGenH_eq_coupledTowerLogsH (t : ℝ) (n : ℕ) (r : Fin (n + 3)) :
    MvPolynomial.aeval (coupledTowerVarsC t n) (freeTowerGenH n r) =
      coupledTowerLogsH t n r := by
  have h0_ne_1 : (0 : Fin (n + 2)) ≠ (1 : Fin (n + 2)) := by
    intro h; have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  refine Fin.cases ?_ (fun idx => ?_) r
  · simp [freeTowerGenH, coupledTowerLogsH, coupledTowerVarsC, coupledTowerVars]
  · simp only [freeTowerGenH, coupledTowerLogsH, Fin.cons_succ, map_mul, MvPolynomial.aeval_X]
    have hX1 : coupledTowerVarsC t n 1 = ((Real.log t : ℝ) : ℂ) := by
      simp [coupledTowerVarsC, coupledTowerVars, h0_ne_1.symm]
    rw [hX1]
    congr 1
    unfold wBasis
    split_ifs with h1
    · simp
    · simp

/-- **`O2`-Uniform Arbitrary-Height Coupled `π`-Tower No-Grid Theorem (`∀ n A K, A ≥ 2, K ≥ 2`):**
For any tower height `n : ℕ` and any grid sizes `A ≥ 2, K ≥ 2`, if `x : Fin A → ℂ` and
`y : Fin K → ℂ` are `ℚ`-linearly independent and all products `x i * y j` lie in
`Submodule.span ℚ (Set.range (coupledTowerLogsH Real.pi n))`, then the `n + 2` real numbers
`{π, log π, ^2 π, ..., ^(n+1) π}` (`coupledTowerVars Real.pi n`) are algebraically dependent
over `ℚ`. -/
theorem product_grid_AxK_in_coupled_pi_tower_height_implies_algDep
    {n A K : ℕ} (hA : 2 ≤ A) (hK : 2 ≤ K)
    (x : Fin A → ℂ) (y : Fin K → ℂ)
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hgrid : ∀ (i : Fin A) (j : Fin K),
      x i * y j ∈ Submodule.span ℚ (Set.range (coupledTowerLogsH Real.pi n))) :
    ¬ AlgebraicIndependent ℚ (coupledTowerVars Real.pi n) := by
  let ιA : Fin 2 → Fin A := Fin.castLE hA
  let ιK : Fin 2 → Fin K := Fin.castLE hK
  have hιA_inj : Function.Injective ιA := fun a b h =>
    Fin.ext (by simpa [ιA] using congrArg Fin.val h)
  have hιK_inj : Function.Injective ιK := fun a b h =>
    Fin.ext (by simpa [ιK] using congrArg Fin.val h)
  let x2 : Fin 2 → ℂ := x ∘ ιA
  let y2 : Fin 2 → ℂ := y ∘ ιK
  have hx2 : LinearIndependent ℚ x2 := hx.comp ιA hιA_inj
  have hy2 : LinearIndependent ℚ y2 := hy.comp ιK hιK_inj
  let valR := coupledTowerVars Real.pi n
  let valC := coupledTowerVarsC Real.pi n
  have haeval_rat_smul : ∀ (r : ℚ) (p : MvPolynomial (Fin (n + 2)) ℂ),
      MvPolynomial.aeval valC (r • p) = r • MvPolynomial.aeval valC p := by
    intro r p
    rw [Algebra.smul_def, map_mul, Rat.smul_def]
    congr 1
    change MvPolynomial.aeval valC (MvPolynomial.C (r : ℂ)) = (r : ℂ)
    simp
  have hlift : ∀ i j : Fin 2, ∃ (q : ℚ) (a : Fin (n + 2) → ℚ),
      MvPolynomial.aeval valC (freeTowerVecH n q a) = x2 i * y2 j := by
    intro i j
    have hij := hgrid (ιA i) (ιK j)
    rw [Submodule.mem_span_range_iff_exists_fun] at hij
    obtain ⟨c, hc⟩ := hij
    refine ⟨c 0, fun idx => c idx.succ, ?_⟩
    unfold freeTowerVecH
    rw [map_add, haeval_rat_smul, map_sum]
    have h0 := aeval_freeTowerGenH_eq_coupledTowerLogsH Real.pi n 0
    simp only [freeTowerGenH, Fin.cons_zero] at h0
    rw [h0]
    have hsucc : ∀ idx : Fin (n + 2),
        MvPolynomial.aeval valC (c idx.succ • (wBasis n idx * MvPolynomial.X 1)) =
          c idx.succ • coupledTowerLogsH Real.pi n idx.succ := by
      intro idx
      rw [haeval_rat_smul, ← aeval_freeTowerGenH_eq_coupledTowerLogsH Real.pi n idx.succ]
      rfl
    simp_rw [hsucc]
    rw [Fin.sum_univ_succ] at hc
    exact hc
  choose q A_coord hlift_eq using hlift
  let M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin (n + 2)) ℂ) :=
    Matrix.of fun i j => freeTowerVecH n (q i j) (A_coord i j)
  have hM_mem : ∀ i j : Fin 2, M i j ∈ freeTowerSubspaceH n :=
    fun i j => freeTowerVecH_mem n (q i j) (A_coord i j)
  have hM_rows : LinearIndependent ℚ (fun i : Fin 2 => M i) := by
    rw [Fintype.linearIndependent_iff] at hx2 ⊢
    intro g hg
    have hy0 : y2 0 ≠ 0 := hy2.ne_zero 0
    have hcol0 := congrFun hg 0
    have hev := congrArg (MvPolynomial.aeval valC) hcol0
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, map_add,
      haeval_rat_smul, map_zero, M, Matrix.of_apply, hlift_eq] at hev
    have hmul : (∑ i : Fin 2, g i • x2 i) * y2 0 = 0 := by
      simp only [Fin.sum_univ_two, add_mul, smul_mul_assoc]
      exact hev
    exact hx2 g ((mul_eq_zero.mp hmul).resolve_right hy0)
  have hM_cols : LinearIndependent ℚ (fun j : Fin 2 => Mᵀ j) := by
    rw [Fintype.linearIndependent_iff] at hy2 ⊢
    intro g hg
    have hx0 : x2 0 ≠ 0 := hx2.ne_zero 0
    have hrow0 := congrFun hg 0
    have hev := congrArg (MvPolynomial.aeval valC) hrow0
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      Matrix.transpose_apply, map_add, haeval_rat_smul, map_zero, M, Matrix.of_apply,
      hlift_eq] at hev
    have hmul : x2 0 * (∑ j : Fin 2, g j • y2 j) = 0 := by
      simp only [Fin.sum_univ_two, mul_add, mul_smul_comm]
      exact hev
    exact hy2 g ((mul_eq_zero.mp hmul).resolve_left hx0)
  have hdet_ne : M.det ≠ 0 := free_tower_height_matrix_det_ne_zero n M hM_mem hM_rows hM_cols
  let wBasisQ : Fin (n + 2) → MvPolynomial (Fin (n + 2)) ℚ :=
    fun idx => if idx = 1 then 1 else MvPolynomial.X idx
  let P_Q : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin (n + 2)) ℚ) := fun i j =>
    ∑ idx : Fin (n + 2), MvPolynomial.C (A_coord i j idx) * (wBasisQ idx * MvPolynomial.X 1)
  let Q_Q : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin (n + 2)) ℚ) := fun i j =>
    MvPolynomial.C (q i j) * MvPolynomial.X 0
  let RePoly : MvPolynomial (Fin (n + 2)) ℚ := P_Q.det - Q_Q.det
  let ImPoly : MvPolynomial (Fin (n + 2)) ℚ :=
    Q_Q 0 0 * P_Q 1 1 + P_Q 0 0 * Q_Q 1 1 - Q_Q 0 1 * P_Q 1 0 - P_Q 0 1 * Q_Q 1 0
  have hmap_wBasis : ∀ idx : Fin (n + 2),
      MvPolynomial.map (algebraMap ℚ ℂ) (wBasisQ idx) = wBasis n idx := by
    intro idx
    unfold wBasisQ wBasis
    split_ifs <;> simp
  have hM_split : M.det =
      MvPolynomial.map (algebraMap ℚ ℂ) RePoly +
        MvPolynomial.C Complex.I * MvPolynomial.map (algebraMap ℚ ℂ) ImPoly := by
    have hent : ∀ i j : Fin 2,
        M i j = MvPolynomial.map (algebraMap ℚ ℂ) (P_Q i j) +
          MvPolynomial.C Complex.I * MvPolynomial.map (algebraMap ℚ ℂ) (Q_Q i j) := by
      intro i j
      dsimp only [M, Matrix.of_apply, freeTowerVecH, P_Q, Q_Q]
      rw [map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, Algebra.smul_def]
      have hrat : ∀ r : ℚ,
          algebraMap ℚ (MvPolynomial (Fin (n + 2)) ℂ) r = MvPolynomial.C (r : ℂ) :=
        fun _ => rfl
      have hsum :
          (∑ idx : Fin (n + 2),
            MvPolynomial.map (algebraMap ℚ ℂ)
              (MvPolynomial.C (A_coord i j idx) * (wBasisQ idx * MvPolynomial.X 1))) =
          ∑ idx : Fin (n + 2), (A_coord i j idx) • (wBasis n idx * MvPolynomial.X 1) := by
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [map_mul, map_mul, MvPolynomial.map_C, hmap_wBasis, MvPolynomial.map_X,
          Algebra.smul_def, hrat, eq_ratCast]
      rw [hsum, hrat, eq_ratCast]
      ring
    rw [Matrix.det_fin_two]
    simp only [RePoly, ImPoly, Matrix.det_fin_two, map_sub, map_add, map_mul, hent]
    have hCI2 : (MvPolynomial.C Complex.I : MvPolynomial (Fin (n + 2)) ℂ) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    ring_nf
    simp only [hCI2]
    ring
  have hdet_eval : MvPolynomial.aeval valC M.det = 0 := by
    rw [Matrix.det_fin_two, map_sub, map_mul, map_mul]
    simp only [M, Matrix.of_apply, hlift_eq]
    ring
  have haeval_map : ∀ p : MvPolynomial (Fin (n + 2)) ℚ,
      MvPolynomial.aeval valC (MvPolynomial.map (algebraMap ℚ ℂ) p) =
        ((MvPolynomial.aeval valR p : ℝ) : ℂ) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.map_C, MvPolynomial.aeval_C]
      change (a : ℂ) = ((a : ℝ) : ℂ)
      push_cast; rfl
    | add f g ihf ihg =>
      rw [map_add, map_add, map_add, ihf, ihg, Complex.ofReal_add]
    | mul_X f i ih =>
      rw [map_mul, map_mul, map_mul, ih, MvPolynomial.map_X, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X, Complex.ofReal_mul]
      rfl
  rw [hM_split, map_add, map_mul, MvPolynomial.aeval_C, haeval_map, haeval_map] at hdet_eval
  have hRe0 : MvPolynomial.aeval valR RePoly = 0 := by
    have h := congrArg Complex.re hdet_eval
    simpa using h
  have hIm0 : MvPolynomial.aeval valR ImPoly = 0 := by
    have h := congrArg Complex.im hdet_eval
    simpa using h
  intro hind
  have hRe_zero : RePoly = 0 := (algebraicIndependent_iff.mp hind) RePoly hRe0
  have hIm_zero : ImPoly = 0 := (algebraicIndependent_iff.mp hind) ImPoly hIm0
  apply hdet_ne
  rw [hM_split, hRe_zero, hIm_zero, map_zero, mul_zero, add_zero]

/-- Transcendence-degree form of `product_grid_AxK_in_coupled_pi_tower_height_implies_algDep`:
any `A × K` (`A ≥ 2, K ≥ 2`) product grid inside `span_ℚ(coupledTowerLogsH Real.pi n)` forces
`trdeg_ℚ ℚ(π, log π, ^2 π, ..., ^(n+1) π) ≤ n + 1` (strictly `< n + 2`). -/
theorem product_grid_AxK_in_coupled_pi_tower_height_implies_trdeg_le
    {n A K : ℕ} (hA : 2 ≤ A) (hK : 2 ≤ K)
    (x : Fin A → ℂ) (y : Fin K → ℂ)
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (hgrid : ∀ (i : Fin A) (j : Fin K),
      x i * y j ∈ Submodule.span ℚ (Set.range (coupledTowerLogsH Real.pi n))) :
    Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ (Set.range (coupledTowerVarsC Real.pi n))) ≤
      ((n + 1 : ℕ) : Cardinal) := by
  have hnot_ind_R :=
    product_grid_AxK_in_coupled_pi_tower_height_implies_algDep hA hK x y hx hy hgrid
  have hnot_ind_C : ¬ AlgebraicIndependent ℚ (coupledTowerVarsC Real.pi n) := by
    intro hindC
    exact hnot_ind_R (PiTower.algIndep_real_of_ofReal hindC)
  have hlt :
      Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ (Set.range (coupledTowerVarsC Real.pi n))) <
        ((n + 2 : ℕ) : Cardinal) :=
    lt_of_not_ge fun hge =>
      hnot_ind_C (PiTower.algIndep_of_card_le_trdeg_adjoin (coupledTowerVarsC Real.pi n) hge)
  have hfin :
      Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ (Set.range (coupledTowerVarsC Real.pi n))) <
        Cardinal.aleph0 :=
    lt_trans hlt Cardinal.natCast_lt_aleph0
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hfin
  rw [hm] at hlt ⊢
  have hlt_nat : m < n + 2 := by exact_mod_cast hlt
  exact_mod_cast (by omega : m ≤ n + 1)

/-! ## Section 4: O3 Hypothesis-Necessity & Sharpness Witnesses -/

/-- **O3 Witness 1 (`d = 1` Trivial Coincidence vs. `d = 2, 3` Strict Deficit):**
At `d = 1` (`L = 1`), `real2dVanishingOrder 1 = holomorphic1dOrder (real2dMonomialCount 1) = 0`,
showing `2 ≤ d` is necessary for `real2dVanishingOrder d < holomorphic1dOrder (real2dMonomialCount d)`. -/
theorem o3_real2d_d1_coincides_with_holomorphic :
    real2dMonomialCount 1 = 1 ∧
      real2dVanishingOrder 1 = 0 ∧
      holomorphic1dOrder (real2dMonomialCount 1) = 0 ∧
      ¬ (real2dVanishingOrder 1 < holomorphic1dOrder (real2dMonomialCount 1)) := by
  decide

/-- **O3 Witness 2 (`d = 2` vs. `d = 3` Sharpness):**
At `d = 2` (`L = 3`), real 2D order is `2 < 3`, while at `d = 3` (`L = 6`), real 2D order is
`8 < 15` (and at `d = 4`, `L = 10`: `20 < 45`). -/
theorem o3_real2d_d2_vs_d3_sharpness :
    real2dVanishingOrder 2 = 2 ∧ holomorphic1dOrder (real2dMonomialCount 2) = 3 ∧
      real2dVanishingOrder 3 = 8 ∧ holomorphic1dOrder (real2dMonomialCount 3) = 15 ∧
      real2dVanishingOrder 4 = 20 ∧ holomorphic1dOrder (real2dMonomialCount 4) = 45 := by
  decide

/-- **O3 Witness 3 (`A = 1` or `K = 1` Collapses the Anisotropic Order Gap):**
When `A = 1` (`1 × K` grid) or `K = 1` (`A × 1` grid), `anisotropicMixedOrder` equals
`holomorphic1dOrder`, proving that `2 ≤ A` and `2 ≤ K` are both necessary in
`anisotropicMixedOrder_lt_holomorphic1dOrder`. -/
theorem o3_anisotropic_1xK_and_Ax1_no_order_drop (A K : ℕ) :
    anisotropicMixedOrder 1 K = holomorphic1dOrder (1 * K) ∧
      anisotropicMixedOrder A 1 = holomorphic1dOrder (A * 1) := by
  unfold anisotropicMixedOrder holomorphic1dOrder
  simp

/-- The `n + 3` free-tower generators `freeTowerGenH n` are `ℚ`-linearly independent in
`MvPolynomial (Fin (n + 2)) ℂ` for every height `n : ℕ`. -/
theorem linearIndependent_freeTowerGenH (n : ℕ) :
    LinearIndependent ℚ (freeTowerGenH n) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hvec : freeTowerVecH n (g 0) (fun idx => g idx.succ) = 0 := by
    rw [Fin.sum_univ_succ] at hg
    exact hg
  let M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin (n + 2)) ℂ) :=
    Matrix.of fun _ _ => freeTowerVecH n (g 0) (fun idx => g idx.succ)
  have hM_det : M.det = 0 := by
    rw [Matrix.det_fin_two]; simp [M]
  -- Evaluate at `l = 0, y = 1` to get `g 0 = 0`, then at `l = 1` to get `g idx.succ = 0`.
  have hev0 : MvPolynomial.aeval (evalPtH n 0 (fun _ => 1))
      (freeTowerVecH n (g 0) (fun idx => g idx.succ)) = 0 := by
    rw [hvec, map_zero]
  rw [aeval_freeTowerVecH_evalPtH n (g 0) (fun idx => g idx.succ) 0 (fun _ => 1) rfl] at hev0
  have him0 := congrArg Complex.im hev0
  simp only [zero_mul, Complex.ofReal_zero, add_zero, zero_add, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im, mul_one, one_mul] at him0
  have hg0 : g 0 = 0 := Rat.cast_eq_zero.mp him0
  have h0_ne_1 : (0 : Fin (n + 2)) ≠ (1 : Fin (n + 2)) := by
    intro h; have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  have hlin : ∀ y : Fin (n + 2) → ℝ, y 1 = 1 →
      ∑ idx : Fin (n + 2), (g idx.succ : ℝ) * y idx = 0 := by
    intro y hy1
    have hev := congrArg (MvPolynomial.aeval (evalPtH n 1 y)) hvec
    rw [map_zero, aeval_freeTowerVecH_evalPtH n (g 0) (fun idx => g idx.succ) 1 y hy1,
      hg0, Rat.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero, zero_add, one_mul] at hev
    exact Complex.ofReal_eq_zero.mp hev
  have hg1 : g ((1 : Fin (n + 2)).succ) = 0 := by
    let y1 : Fin (n + 2) → ℝ := fun idx => if idx = 1 then 1 else 0
    have hy1 := hlin y1 (by simp [y1])
    rw [Finset.sum_eq_single (1 : Fin (n + 2))] at hy1
    · simp only [y1, ↓reduceIte, mul_one] at hy1
      exact Rat.cast_eq_zero.mp hy1
    · intro idx _ hidx; simp [y1, hidx]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  intro r
  refine Fin.cases hg0 (fun idx => ?_) r
  by_cases hidx1 : idx = 1
  · subst hidx1; exact hg1
  · let yk : Fin (n + 2) → ℝ := fun j => if j = 1 then 1 else if j = idx then 1 else 0
    have hyk := hlin yk (by simp [yk])
    rw [Finset.sum_eq_single idx] at hyk
    · simp only [yk, hidx1, ↓reduceIte, mul_one] at hyk
      exact Rat.cast_eq_zero.mp hyk
    · intro j _ hj
      by_cases hj1 : j = 1
      · subst hj1; rw [hg1, Rat.cast_zero, zero_mul]
      · simp [yk, hj1, hj]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- **O3 Witness 4 (`1 × (n + 3)` Product Grid Exists Unconditionally at Every Height `n : ℕ`):**
When `A = 1` (`1 < 2`), the `1 × (n + 3)` grid `x = ![1]`, `y = freeTowerGenH n` has
`LinearIndependent ℚ x`, `LinearIndependent ℚ y`, and `∀ i j, x i * y j ∈ freeTowerSubspaceH n`,
proving that `2 ≤ A` is strictly necessary in `no_AxK_product_grid_in_free_tower_height`. -/
theorem o3_1xK_product_grid_exists_at_every_height (n : ℕ) :
    ∃ (x : Fin 1 → MvPolynomial (Fin (n + 2)) ℂ)
      (y : Fin (n + 3) → MvPolynomial (Fin (n + 2)) ℂ),
      LinearIndependent ℚ x ∧
      LinearIndependent ℚ y ∧
      ∀ (i : Fin 1) (j : Fin (n + 3)), x i * y j ∈ freeTowerSubspaceH n := by
  refine ⟨![1], freeTowerGenH n, ?_, linearIndependent_freeTowerGenH n, fun i j => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Algebra.smul_def, mul_one] at hg
    have hc := congrArg (MvPolynomial.aeval (fun _ : Fin (n + 2) => (0 : ℂ))) hg
    have hrat : algebraMap ℚ (MvPolynomial (Fin (n + 2)) ℂ) (g 0) = MvPolynomial.C (g 0 : ℂ) := rfl
    rw [hrat, MvPolynomial.aeval_C, map_zero] at hc
    exact Rat.cast_eq_zero.mp hc
  · have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    change (1 : MvPolynomial (Fin (n + 2)) ℂ) * freeTowerGenH n j ∈ freeTowerSubspaceH n
    rw [one_mul]
    exact Submodule.subset_span ⟨j, rfl⟩

end PiTower.LaurentAnisotropicCeiling
