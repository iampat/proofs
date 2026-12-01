import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import PiTower.Verified.BarrierModelsSatisfyAil
import PiTower.Verified.BarrierSchanuelDefectAndEulerGs
import PiTower.Verified.Defs
import PiTower.Verified.FrozenRound4
import PiTower.Verified.GelfondSchneider
import PiTower.Verified.HeightUniformBarrierAndNivenExp
import PiTower.Verified.MoonshotFourExpAndTowerReductions
import PiTower.Verified.MoonshotStructuralRankAndUniversalLock4c
import PiTower.Verified.RationalTowers

/-!
# Round 8 Wave 8 (`w8_a2_roy_missing_generator_obstruction`): The Missing-Generator Matrix Obstruction Theorem

Formalizes unconditionally in Lean 4 the **Missing-Generator Matrix Obstruction Theorem**
explaining why Roy's Strong Six Exponentials Theorem (1992), Waldschmidt's Five Exponentials
Theorem (1988), Strong Four Exponentials, and Waldschmidt's Matrix Rank Conjecture are blind to
all four Round 8 targets (`2^(2^√2)`, `π^π`, `t_2 = r`, `^4 π`):

1. **Part 1 — Pure Algebraic Missing-Generator Theorem Over Any Field `F`:**
   - Defines `sixMonomials lam tau : Fin 6 → A := ![1, lam, tau * lam, lam^2, tau * lam^2, tau^2 * lam^2]`
     and the 3-generator missing-generator subspace `missingGenSpan F lam tau := Submodule.span F {1, lam, tau * lam}`
     (missing `tau` itself).
   - Proves the characteristic-free `m × n` **Master Dichotomy (`missing_gen_rank_one_dichotomy`)**:
     every matrix over `missingGenSpan F lam tau` whose `2 × 2` minors all vanish factors over `F`
     with either proportional rows or proportional columns.
   - Derives `missing_gen_det_zero_imp_rows_or_cols_ld` (`2 × 2`),
     `missing_gen_rank_one_two_by_n_obstruction` / `missing_gen_rank_one_two_by_n_ld` (`2 × n`),
     `missing_gen_roy_six_exp_obstruction` (`2 × 3`, Roy's Strong Six Exponentials shape), and
     `missing_gen_rank_one_obstruction` (general `m × n`, `m, n ≥ 2`).

2. **Part 2 — Algebraic Independence Bridge, Four Round 8 Targets, and Unconditional Lock-1 Instantiations:**
   - Proves `algIndep_two_implies_six_monomials_li`, `sixMonomials_mvPolynomial_li`,
     `algIndep_pair_mul_iff`, and `algIndep_pair_mul_nonzero_units`.
   - Instantiates the `ℚ̄`-matrix-of-logarithms blindness across all four Round 8 targets on `ℂ`
     (`2^(2^√2) = q`, `π^π = q`, `t_2 = r` via `^4 r = 2`, and `^4 π = N`), together with
     non-vanishing determinants for the canonical `2 × 2` candidate matrices.
   - Proves the universal `(AIL)` missing-generator theorems (`ail_two_logs_missing_gen_obstruction`,
     `ail_scaled_log_missing_gen_obstruction`) and instantiates them unconditionally in the Lock-1
     exponential fields (`^4 π_K = N`, `π_K^{π_K} = N`, `^4_λ r = N`, and any `(AIL)` model for
     `2^(2^√2) = q`) where `AlgebraicIndependent (algebraicClosure ℚ K) ![lam, tau]` holds unconditionally.

3. **Part 3 — O3 Positive Controls & Hypothesis-Necessity Witness:**
   - Proves `o3_full_span_allows_rank_one_with_li_rows_and_cols` (`![![1, X₁], ![X₀, X₀ X₁]]` in `MvPolynomial (Fin 2) F`),
     `o3_roy_six_exp_span_allows_rank_one_with_li_rows_and_cols` (`![![1, X₀, X₁], ![X₀, X₀², X₀ X₁]]` in `MvPolynomial (Fin 2) F`),
     `o3_algIndep_full_span_allows_rank_one` (for any algebraically independent `(lam, tau)`),
     and `o3_six_monomials_li_necessary` (necessity of `LinearIndependent F (sixMonomials lam tau)` in `F[X]` at `lam = tau = X`).
-/

namespace PiTower.Round8RoyMissingGeneratorObstruction

open scoped Cardinal Matrix
open PiTower.FrozenRound4
open PiTower.BarrierModelsSatisfyAil
open PiTower.BarrierSchanuelDefectAndEulerGs
open PiTower.MoonshotFourExpAndTowerReductions
open PiTower.MoonshotStructuralRankAndUniversalLock4c

/-! ## Part 1: Pure Algebraic Missing-Generator Obstruction Over Any Field `F` -/

/-- The 6 monomials `{1, λ, τ·λ, λ², τ·λ², τ²·λ²}` arising in `2 × 2` minors over `span {1, λ, τ·λ}`. -/
def sixMonomials {A : Type*} [CommRing A] (lam tau : A) : Fin 6 → A :=
  ![1, lam, tau * lam, lam ^ 2, tau * lam ^ 2, tau ^ 2 * lam ^ 2]

/-- The 3-generator missing-generator `F`-subspace `span_F {1, λ, τ·λ}`, missing `τ` itself. -/
def missingGenSpan (F : Type*) {A : Type*} [Field F] [CommRing A] [Algebra F A] (lam tau : A) :
    Submodule F A :=
  Submodule.span F ({(1 : A), lam, tau * lam} : Set A)

/-- Membership in `missingGenSpan F lam tau` is equivalent to `x = a • 1 + b • lam + c • (tau * lam)`. -/
theorem mem_missingGenSpan_iff {F : Type*} {A : Type*} [Field F] [CommRing A] [Algebra F A]
    (lam tau x : A) :
    x ∈ missingGenSpan F lam tau ↔ ∃ a b c : F, x = a • (1 : A) + b • lam + c • (tau * lam) := by
  unfold missingGenSpan
  constructor
  · intro hx
    rw [Submodule.mem_span_insert] at hx
    rcases hx with ⟨a, y, hy, rfl⟩
    rw [Submodule.mem_span_insert] at hy
    rcases hy with ⟨b, z, hz, rfl⟩
    rw [Submodule.mem_span_singleton] at hz
    rcases hz with ⟨c, rfl⟩
    exact ⟨a, b, c, by rw [add_assoc]⟩
  · rintro ⟨a, b, c, rfl⟩
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

/-- A matrix over a field `F` whose `2 × 2` minors all vanish factors as an outer product `u i * v j`. -/
private lemma matrix_eq_outer_of_minors_zero {F : Type*} [Field F] {m n : ℕ}
    (Y : Matrix (Fin m) (Fin n) F)
    (hmin : ∀ i₁ i₂ : Fin m, ∀ j₁ j₂ : Fin n, Y i₁ j₁ * Y i₂ j₂ - Y i₁ j₂ * Y i₂ j₁ = 0) :
    ∃ (u : Fin m → F) (v : Fin n → F),
      (∀ i j, Y i j = u i * v j) ∧
      (Y = 0 → u = 0 ∧ v = 0) ∧
      (Y ≠ 0 → u ≠ 0 ∧ v ≠ 0) := by
  classical
  by_cases hY : Y = 0
  · refine ⟨0, 0, ?_, fun _ => ⟨rfl, rfl⟩, fun hne => absurd hY hne⟩
    intro i j
    simp [hY]
  · have hex : ∃ i₀ : Fin m, ∃ j₀ : Fin n, Y i₀ j₀ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hY
      ext i j
      exact hcon i j
    obtain ⟨i₀, j₀, h0⟩ := hex
    let u : Fin m → F := fun i => Y i j₀
    let v : Fin n → F := fun j => (Y i₀ j₀)⁻¹ * Y i₀ j
    have hfac : ∀ i j, Y i j = u i * v j := by
      intro i j
      have hm := hmin i i₀ j j₀
      have hmul : Y i j * Y i₀ j₀ = u i * Y i₀ j := by
        dsimp only [u]
        linear_combination hm
      calc Y i j = (Y i j * Y i₀ j₀) * (Y i₀ j₀)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ h0, mul_one]
        _ = (u i * Y i₀ j) * (Y i₀ j₀)⁻¹ := by rw [hmul]
        _ = u i * v j := by dsimp only [v]; ring
    have hu_ne : u ≠ 0 := by
      intro hu0
      apply h0
      exact congrFun hu0 i₀
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hvj0 : v j₀ = 0 := congrFun hv0 j₀
      have h1 : v j₀ = 1 := by simp [v, inv_mul_cancel₀ h0]
      rw [h1] at hvj0
      exact one_ne_zero hvj0
    exact ⟨u, v, hfac, fun h0' => absurd h0' hY, fun _ => ⟨hu_ne, hv_ne⟩⟩

/-- Expanding the `2 × 2` minors of `M = X₀ • 1 + X₁ • λ + X₂ • (τ·λ)` in the `F`-LI monomials
`sixMonomials lam tau` extracts all 6 pencil equations (`det(Xₚ) = 0` and `cross(Xₚ, X_q) = 0`). -/
private lemma minor_expansion_six_eqs {F : Type*} {A : Type*} [Field F] [CommRing A] [Algebra F A]
    {lam tau : A} {m n : ℕ}
    (X : Fin 3 → Matrix (Fin m) (Fin n) F)
    (M : Matrix (Fin m) (Fin n) A)
    (hM : ∀ i j, M i j = X 0 i j • (1 : A) + X 1 i j • lam + X 2 i j • (tau * lam))
    (hli : LinearIndependent F (sixMonomials lam tau))
    (hmin : ∀ i₁ i₂ : Fin m, ∀ j₁ j₂ : Fin n, M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁ = 0) :
    (∀ p : Fin 3, ∀ i₁ i₂ : Fin m, ∀ j₁ j₂ : Fin n,
      X p i₁ j₁ * X p i₂ j₂ - X p i₁ j₂ * X p i₂ j₁ = 0) ∧
    (∀ p q : Fin 3, ∀ i₁ i₂ : Fin m, ∀ j₁ j₂ : Fin n,
      X p i₁ j₁ * X q i₂ j₂ + X q i₁ j₁ * X p i₂ j₂ -
        X p i₁ j₂ * X q i₂ j₁ - X q i₁ j₂ * X p i₂ j₁ = 0) := by
  have hsix : ∀ i₁ i₂ : Fin m, ∀ j₁ j₂ : Fin n,
      let d0 := X 0 i₁ j₁ * X 0 i₂ j₂ - X 0 i₁ j₂ * X 0 i₂ j₁
      let d01 := X 0 i₁ j₁ * X 1 i₂ j₂ + X 1 i₁ j₁ * X 0 i₂ j₂ -
        X 0 i₁ j₂ * X 1 i₂ j₁ - X 1 i₁ j₂ * X 0 i₂ j₁
      let d02 := X 0 i₁ j₁ * X 2 i₂ j₂ + X 2 i₁ j₁ * X 0 i₂ j₂ -
        X 0 i₁ j₂ * X 2 i₂ j₁ - X 2 i₁ j₂ * X 0 i₂ j₁
      let d1 := X 1 i₁ j₁ * X 1 i₂ j₂ - X 1 i₁ j₂ * X 1 i₂ j₁
      let d12 := X 1 i₁ j₁ * X 2 i₂ j₂ + X 2 i₁ j₁ * X 1 i₂ j₂ -
        X 1 i₁ j₂ * X 2 i₂ j₁ - X 2 i₁ j₂ * X 1 i₂ j₁
      let d2 := X 2 i₁ j₁ * X 2 i₂ j₂ - X 2 i₁ j₂ * X 2 i₂ j₁
      d0 = 0 ∧ d01 = 0 ∧ d02 = 0 ∧ d1 = 0 ∧ d12 = 0 ∧ d2 = 0 := by
    intro i₁ i₂ j₁ j₂
    dsimp only
    let d0 := X 0 i₁ j₁ * X 0 i₂ j₂ - X 0 i₁ j₂ * X 0 i₂ j₁
    let d01 := X 0 i₁ j₁ * X 1 i₂ j₂ + X 1 i₁ j₁ * X 0 i₂ j₂ -
      X 0 i₁ j₂ * X 1 i₂ j₁ - X 1 i₁ j₂ * X 0 i₂ j₁
    let d02 := X 0 i₁ j₁ * X 2 i₂ j₂ + X 2 i₁ j₁ * X 0 i₂ j₂ -
      X 0 i₁ j₂ * X 2 i₂ j₁ - X 2 i₁ j₂ * X 0 i₂ j₁
    let d1 := X 1 i₁ j₁ * X 1 i₂ j₂ - X 1 i₁ j₂ * X 1 i₂ j₁
    let d12 := X 1 i₁ j₁ * X 2 i₂ j₂ + X 2 i₁ j₁ * X 1 i₂ j₂ -
      X 1 i₁ j₂ * X 2 i₂ j₁ - X 2 i₁ j₂ * X 1 i₂ j₁
    let d2 := X 2 i₁ j₁ * X 2 i₂ j₂ - X 2 i₁ j₂ * X 2 i₂ j₁
    let coeffs : Fin 6 → F := ![d0, d01, d02, d1, d12, d2]
    have hsum0 : ∑ k : Fin 6, coeffs k • sixMonomials lam tau k = 0 := by
      have hexp : ∑ k : Fin 6, coeffs k • sixMonomials lam tau k =
          M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁ := by
        rw [Fin.sum_univ_six, hM i₁ j₁, hM i₂ j₂, hM i₁ j₂, hM i₂ j₁]
        change d0 • (1 : A) + d01 • lam + d02 • (tau * lam) + d1 • (lam ^ 2) +
            d12 • (tau * lam ^ 2) + d2 • (tau ^ 2 * lam ^ 2) = _
        simp only [d0, d01, d02, d1, d12, d2, Algebra.smul_def, map_sub, map_add, map_mul]
        ring
      rw [hexp, hmin i₁ i₂ j₁ j₂]
    have hc0 := Fintype.linearIndependent_iff.mp hli coeffs hsum0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [coeffs] using hc0 0
    · simpa [coeffs] using hc0 1
    · simpa [coeffs] using hc0 2
    · simpa [coeffs] using hc0 3
    · simpa [coeffs] using hc0 4
    · simpa [coeffs] using hc0 5
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by
    intro x
    fin_cases x <;> simp
  refine ⟨?_, ?_⟩
  · intro p i₁ i₂ j₁ j₂
    obtain ⟨h0, _, _, h1, _, h2⟩ := hsix i₁ i₂ j₁ j₂
    rcases hfin3 p with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  · intro p q i₁ i₂ j₁ j₂
    obtain ⟨h0, h01, h02, h1, h12, h2⟩ := hsix i₁ i₂ j₁ j₂
    rcases hfin3 p with rfl | rfl | rfl <;> rcases hfin3 q with rfl | rfl | rfl
    · linear_combination 2 * h0
    · exact h01
    · exact h02
    · linear_combination h01
    · linear_combination 2 * h1
    · exact h12
    · linear_combination h02
    · linear_combination h12
    · linear_combination 2 * h2

/-- **Master Dichotomy (`missing_gen_rank_one_dichotomy`):**
Over any field `F` and commutative `F`-algebra `A` containing `lam, tau` such that the 6 monomials
`{1, lam, tau*lam, lam^2, tau*lam^2, tau^2*lam^2}` are `F`-linearly independent, EVERY `m × n`
matrix `M` over `missingGenSpan F lam tau` whose `2 × 2` minors all vanish factors over `F` with
EITHER proportional rows (`∀ i, M i = α i • r`) OR proportional columns
(`∀ j, (fun i => M i j) = β j • c`). -/
theorem missing_gen_rank_one_dichotomy {F : Type*} {A : Type*} [Field F] [CommRing A]
    [Algebra F A] {lam tau : A} {m n : ℕ}
    (hli : LinearIndependent F (sixMonomials lam tau))
    (M : Matrix (Fin m) (Fin n) A)
    (hM : ∀ i j, M i j ∈ missingGenSpan F lam tau)
    (hmin : ∀ i₁ i₂ : Fin m, ∀ j₁ j₂ : Fin n, M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁ = 0) :
    (∃ (r : Fin n → A) (α : Fin m → F), ∀ i, M i = α i • r) ∨
      (∃ (c : Fin m → A) (β : Fin n → F), ∀ j, (fun i => M i j) = β j • c) := by
  classical
  have hex_X : ∀ i : Fin m, ∀ j : Fin n, ∃ a b c : F,
      M i j = a • (1 : A) + b • lam + c • (tau * lam) := fun i j =>
    (mem_missingGenSpan_iff lam tau (M i j)).mp (hM i j)
  choose X0 hX0 using fun i j => hex_X i j
  choose X1 hX1 using fun i j => hX0 i j
  choose X2 hX2 using fun i j => hX1 i j
  let X : Fin 3 → Matrix (Fin m) (Fin n) F := ![Matrix.of X0, Matrix.of X1, Matrix.of X2]
  have hM_eq : ∀ i j, M i j = X 0 i j • (1 : A) + X 1 i j • lam + X 2 i j • (tau * lam) := by
    intro i j
    simpa [X] using hX2 i j
  obtain ⟨hdetX, hcrossX⟩ := minor_expansion_six_eqs X M hM_eq hli hmin
  have hfac_all : ∀ p : Fin 3, ∃ (u : Fin m → F) (v : Fin n → F),
      (∀ i j, X p i j = u i * v j) ∧
      (X p = 0 → u = 0 ∧ v = 0) ∧
      (X p ≠ 0 → u ≠ 0 ∧ v ≠ 0) :=
    fun p => matrix_eq_outer_of_minors_zero (X p) (hdetX p)
  choose u hu_rest using hfac_all
  choose v hv_fac hv_zero hv_nz using hu_rest
  have hkey : ∀ (p q : Fin 3) (i₁ i₂ : Fin m) (j₁ j₂ : Fin n),
      (u p i₁ * u q i₂ - u p i₂ * u q i₁) * (v p j₁ * v q j₂ - v p j₂ * v q j₁) = 0 := by
    intro p q i₁ i₂ j₁ j₂
    have hc := hcrossX p q i₁ i₂ j₁ j₂
    rw [hv_fac p i₁ j₁, hv_fac q i₂ j₂, hv_fac q i₁ j₁, hv_fac p i₂ j₂,
      hv_fac p i₁ j₂, hv_fac q i₂ j₁, hv_fac q i₁ j₂, hv_fac p i₂ j₁] at hc
    linear_combination hc
  by_cases hAll0 : ∀ p : Fin 3, X p = 0
  · refine Or.inl ⟨0, 0, fun i => ?_⟩
    ext j
    rw [hM_eq i j, hAll0 0, hAll0 1, hAll0 2]
    simp
  · push Not at hAll0
    obtain ⟨p₀, hp₀⟩ := hAll0
    obtain ⟨hu₀_ne, hv₀_ne⟩ := hv_nz p₀ hp₀
    have hex_i₀ : ∃ i₀ : Fin m, u p₀ i₀ ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hu₀_ne (funext hcon)
    have hex_j₀ : ∃ j₀ : Fin n, v p₀ j₀ ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hv₀_ne (funext hcon)
    obtain ⟨i₀, hi₀⟩ := hex_i₀
    obtain ⟨j₀, hj₀⟩ := hex_j₀
    by_cases hrow_prop : ∀ (p : Fin 3) (i₁ i₂ : Fin m),
        u p₀ i₁ * u p i₂ - u p₀ i₂ * u p i₁ = 0
    · let α : Fin m → F := fun i => u p₀ i * (u p₀ i₀)⁻¹
      refine Or.inl ⟨M i₀, α, fun i => ?_⟩
      ext j
      have hu_eq : ∀ p : Fin 3, u p i = α i * u p i₀ := by
        intro p
        have hm := hrow_prop p i i₀
        have hmul : u p₀ i₀ * u p i = u p₀ i * u p i₀ := by linear_combination -hm
        calc u p i = (u p₀ i₀)⁻¹ * (u p₀ i₀ * u p i) := by
                rw [← mul_assoc, inv_mul_cancel₀ hi₀, one_mul]
          _ = (u p₀ i₀)⁻¹ * (u p₀ i * u p i₀) := by rw [hmul]
          _ = α i * u p i₀ := by dsimp only [α]; ring
      have hX_eq : ∀ p : Fin 3, X p i j = α i * X p i₀ j := by
        intro p
        rw [hv_fac p i j, hv_fac p i₀ j, hu_eq p, mul_assoc]
      change M i j = α i • M i₀ j
      rw [hM_eq i j, hM_eq i₀ j, hX_eq 0, hX_eq 1, hX_eq 2, smul_add, smul_add,
        smul_smul, smul_smul, smul_smul]
    · push Not at hrow_prop
      obtain ⟨p₁, i₁, i₂, hΔ⟩ := hrow_prop
      have hu₁_ne : u p₁ ≠ 0 := by
        intro hu1
        apply hΔ
        simp [hu1]
      have hXp₁_ne : X p₁ ≠ 0 := fun h0 => hu₁_ne (hv_zero p₁ h0).1
      obtain ⟨_, hv₁_ne⟩ := hv_nz p₁ hXp₁_ne
      have hv01_zero : ∀ j₁ j₂ : Fin n, v p₀ j₁ * v p₁ j₂ - v p₀ j₂ * v p₁ j₁ = 0 := by
        intro j₁ j₂
        exact (mul_eq_zero.mp (hkey p₀ p₁ i₁ i₂ j₁ j₂)).resolve_left hΔ
      let s : F := v p₁ j₀ * (v p₀ j₀)⁻¹
      have hv1_eq : ∀ j : Fin n, v p₁ j = s * v p₀ j := by
        intro j
        have hm := hv01_zero j₀ j
        have hmul : v p₀ j₀ * v p₁ j = v p₁ j₀ * v p₀ j := by linear_combination hm
        calc v p₁ j = (v p₀ j₀)⁻¹ * (v p₀ j₀ * v p₁ j) := by
                rw [← mul_assoc, inv_mul_cancel₀ hj₀, one_mul]
          _ = (v p₀ j₀)⁻¹ * (v p₁ j₀ * v p₀ j) := by rw [hmul]
          _ = s * v p₀ j := by dsimp only [s]; ring
      have hs_ne : s ≠ 0 := by
        intro hs0
        apply hv₁_ne
        ext j
        rw [hv1_eq j, hs0, zero_mul]
        rfl
      have hv0p_zero : ∀ (p : Fin 3) (j₁ j₂ : Fin n),
          v p₀ j₁ * v p j₂ - v p₀ j₂ * v p j₁ = 0 := by
        intro p j₁ j₂
        by_contra hv0p_ne
        have hv1p_ne : v p₁ j₁ * v p j₂ - v p₁ j₂ * v p j₁ ≠ 0 := by
          have hmul : v p₁ j₁ * v p j₂ - v p₁ j₂ * v p j₁ =
              s * (v p₀ j₁ * v p j₂ - v p₀ j₂ * v p j₁) := by
            rw [hv1_eq j₁, hv1_eq j₂]
            ring
          rw [hmul]
          exact mul_ne_zero hs_ne hv0p_ne
        have hu0p : ∀ a b : Fin m, u p₀ a * u p b - u p₀ b * u p a = 0 := fun a b =>
          (mul_eq_zero.mp (hkey p₀ p a b j₁ j₂)).resolve_right hv0p_ne
        have hu1p : ∀ a b : Fin m, u p₁ a * u p b - u p₁ b * u p a = 0 := fun a b =>
          (mul_eq_zero.mp (hkey p₁ p a b j₁ j₂)).resolve_right hv1p_ne
        have h0 := hu0p i₁ i₂
        have h1 := hu1p i₁ i₂
        have hupi₁ : u p i₁ = 0 := by
          have hmul : (u p₀ i₁ * u p₁ i₂ - u p₀ i₂ * u p₁ i₁) * u p i₁ = 0 := by
            linear_combination -(u p₀ i₁) * h1 + (u p₁ i₁) * h0
          exact (mul_eq_zero.mp hmul).resolve_left hΔ
        have hupi₂ : u p i₂ = 0 := by
          have hmul : (u p₀ i₁ * u p₁ i₂ - u p₀ i₂ * u p₁ i₁) * u p i₂ = 0 := by
            linear_combination -(u p₀ i₂) * h1 + (u p₁ i₂) * h0
          exact (mul_eq_zero.mp hmul).resolve_left hΔ
        have hup_zero : ∀ a : Fin m, u p a = 0 := by
          intro a
          by_cases h1_ne : u p₀ i₁ ≠ 0
          · have hm := hu0p i₁ a
            rw [hupi₁, mul_zero, sub_zero] at hm
            exact (mul_eq_zero.mp hm).resolve_left h1_ne
          · have h2_ne : u p₀ i₂ ≠ 0 := by
              intro h2_z
              apply hΔ
              rw [not_not.mp h1_ne, h2_z]
              ring
            have hm := hu0p i₂ a
            rw [hupi₂, mul_zero, sub_zero] at hm
            exact (mul_eq_zero.mp hm).resolve_left h2_ne
        have hXp0 : X p = 0 := by
          ext a b
          rw [hv_fac p a b, hup_zero a, zero_mul]
          rfl
        have hvp0 : v p = 0 := (hv_zero p hXp0).2
        apply hv0p_ne
        simp [hvp0]
      let β : Fin n → F := fun j => v p₀ j * (v p₀ j₀)⁻¹
      refine Or.inr ⟨(fun i => M i j₀), β, fun j => ?_⟩
      ext i
      have hv_eq : ∀ p : Fin 3, v p j = β j * v p j₀ := by
        intro p
        have hm := hv0p_zero p j j₀
        have hmul : v p₀ j₀ * v p j = v p₀ j * v p j₀ := by linear_combination -hm
        calc v p j = (v p₀ j₀)⁻¹ * (v p₀ j₀ * v p j) := by
                rw [← mul_assoc, inv_mul_cancel₀ hj₀, one_mul]
          _ = (v p₀ j₀)⁻¹ * (v p₀ j * v p j₀) := by rw [hmul]
          _ = β j * v p j₀ := by dsimp only [β]; ring
      have hX_eq : ∀ p : Fin 3, X p i j = β j * X p i j₀ := by
        intro p
        rw [hv_fac p i j, hv_fac p i j₀, hv_eq p]
        ring
      change M i j = β j • M i j₀
      rw [hM_eq i j, hM_eq i j₀, hX_eq 0, hX_eq 1, hX_eq 2, smul_add, smul_add,
        smul_smul, smul_smul, smul_smul]

/-- Proportional vectors span a subspace of `finrank ≤ 1`. -/
private lemma finrank_span_range_le_one_of_proportional {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {k : ℕ} {v : Fin k → V} (hprop : ∃ (w : V) (α : Fin k → F), ∀ i, v i = α i • w) :
    Module.finrank F (Submodule.span F (Set.range v)) ≤ 1 := by
  obtain ⟨w, α, hw⟩ := hprop
  have hle : Submodule.span F (Set.range v) ≤ Submodule.span F ({w} : Set V) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [hw i]
    exact Submodule.smul_mem _ (α i) (Submodule.subset_span (Set.mem_singleton w))
  have : FiniteDimensional F (Submodule.span F ({w} : Set V)) :=
    FiniteDimensional.span_of_finite F (Set.finite_singleton w)
  refine (Submodule.finrank_mono hle).trans ?_
  by_cases hw0 : w = 0
  · subst hw0
    rw [Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
    exact zero_le_one
  · exact (finrank_span_singleton hw0).le

/-- Two or more proportional vectors (`2 ≤ k`) are `F`-linearly dependent. -/
private lemma not_linearIndependent_of_proportional {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {k : ℕ} (hk : 2 ≤ k) {v : Fin k → V}
    (hprop : ∃ (w : V) (α : Fin k → F), ∀ i, v i = α i • w) :
    ¬ LinearIndependent F v := by
  obtain ⟨w, α, hw⟩ := hprop
  intro hli
  let idx : Fin 2 → Fin k := ![⟨0, by omega⟩, ⟨1, by omega⟩]
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | simp [idx, Fin.ext_iff] at hab
  have hpair : LinearIndependent F (v ∘ idx) := hli.comp idx hidx_inj
  by_cases hα0 : α (idx 0) = 0
  · apply hpair.ne_zero 0
    change v (idx 0) = 0
    rw [hw (idx 0), hα0, zero_smul]
  · let c : Fin 2 → F := ![α (idx 1), -(α (idx 0))]
    have hsum : ∑ i : Fin 2, c i • (v ∘ idx) i = 0 := by
      rw [Fin.sum_univ_two]
      change α (idx 1) • v (idx 0) + (-(α (idx 0))) • v (idx 1) = 0
      rw [hw (idx 0), hw (idx 1), smul_smul, smul_smul, ← add_smul]
      have hc0 : α (idx 1) * α (idx 0) + -(α (idx 0)) * α (idx 1) = 0 := by ring
      rw [hc0, zero_smul]
    have hc := Fintype.linearIndependent_iff.mp hpair c hsum 1
    have hc1 : -(α (idx 0)) = 0 := by simpa [c] using hc
    exact hα0 (neg_eq_zero.mp hc1)

/-- **Core `2 × 2` Missing-Generator Obstruction Theorem:**
For ANY `M : Matrix (Fin 2) (Fin 2) A` whose entries all lie in `missingGenSpan F lam tau`, if
`M.det = 0`, then EITHER the 2 rows of `M` are `F`-linearly dependent OR the 2 columns of `M`
are `F`-linearly dependent. -/
theorem missing_gen_det_zero_imp_rows_or_cols_ld {F : Type*} {A : Type*} [Field F] [CommRing A]
    [Algebra F A] {lam tau : A}
    (hli : LinearIndependent F (sixMonomials lam tau))
    (M : Matrix (Fin 2) (Fin 2) A)
    (hM : ∀ i j : Fin 2, M i j ∈ missingGenSpan F lam tau)
    (hdet : M.det = 0) :
    ¬ LinearIndependent F (fun i : Fin 2 => M i) ∨
      ¬ LinearIndependent F (fun j : Fin 2 => fun i => M i j) := by
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by
    intro x
    fin_cases x <;> simp
  have hmin : ∀ i₁ i₂ j₁ j₂ : Fin 2, M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁ = 0 := by
    intro i₁ i₂ j₁ j₂
    rw [Matrix.det_fin_two] at hdet
    rcases hfin2 i₁ with rfl | rfl <;> rcases hfin2 i₂ with rfl | rfl <;>
      rcases hfin2 j₁ with rfl | rfl <;> rcases hfin2 j₂ with rfl | rfl <;>
      first | ring | linear_combination hdet | linear_combination -hdet
  rcases missing_gen_rank_one_dichotomy hli M hM hmin with hrows | hcols
  · exact Or.inl (not_linearIndependent_of_proportional le_rfl hrows)
  · exact Or.inr (not_linearIndependent_of_proportional le_rfl hcols)

/-- **`2 × n` Missing-Generator Rank-1 Obstruction:**
For ANY `n : ℕ` and `M : Matrix (Fin 2) (Fin n) A` over `missingGenSpan F lam tau` whose `2 × 2`
minors all vanish, EITHER the 2 rows of `M` are `F`-linearly dependent OR the `n` columns span a
`≤ 1`-dimensional `F`-subspace. -/
theorem missing_gen_rank_one_two_by_n_obstruction {F : Type*} {A : Type*} [Field F] [CommRing A]
    [Algebra F A] {lam tau : A} {n : ℕ}
    (hli : LinearIndependent F (sixMonomials lam tau))
    (M : Matrix (Fin 2) (Fin n) A)
    (hM : ∀ (i : Fin 2) (j : Fin n), M i j ∈ missingGenSpan F lam tau)
    (hmin : ∀ j₁ j₂ : Fin n, M 0 j₁ * M 1 j₂ - M 0 j₂ * M 1 j₁ = 0) :
    ¬ LinearIndependent F (fun i : Fin 2 => M i) ∨
      Module.finrank F (Submodule.span F (Set.range (fun j : Fin n => fun i => M i j))) ≤ 1 := by
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by
    intro x
    fin_cases x <;> simp
  have hmin_all : ∀ i₁ i₂ : Fin 2, ∀ j₁ j₂ : Fin n,
      M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁ = 0 := by
    intro i₁ i₂ j₁ j₂
    rcases hfin2 i₁ with rfl | rfl <;> rcases hfin2 i₂ with rfl | rfl
    · ring
    · exact hmin j₁ j₂
    · linear_combination -(hmin j₁ j₂)
    · ring
  rcases missing_gen_rank_one_dichotomy hli M hM hmin_all with hrows | hcols
  · exact Or.inl (not_linearIndependent_of_proportional le_rfl hrows)
  · exact Or.inr (finrank_span_range_le_one_of_proportional hcols)

/-- **`2 × n` Linear-Dependence Form (`2 ≤ n`):**
For `2 ≤ n`, every `2 × n` matrix over `missingGenSpan F lam tau` with vanishing `2 × 2` minors
has `F`-linearly dependent rows or `F`-linearly dependent columns. -/
theorem missing_gen_rank_one_two_by_n_ld {F : Type*} {A : Type*} [Field F] [CommRing A]
    [Algebra F A] {lam tau : A} {n : ℕ} (hn : 2 ≤ n)
    (hli : LinearIndependent F (sixMonomials lam tau))
    (M : Matrix (Fin 2) (Fin n) A)
    (hM : ∀ (i : Fin 2) (j : Fin n), M i j ∈ missingGenSpan F lam tau)
    (hmin : ∀ j₁ j₂ : Fin n, M 0 j₁ * M 1 j₂ - M 0 j₂ * M 1 j₁ = 0) :
    ¬ LinearIndependent F (fun i : Fin 2 => M i) ∨
      ¬ LinearIndependent F (fun j : Fin n => fun i => M i j) := by
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by
    intro x
    fin_cases x <;> simp
  have hmin_all : ∀ i₁ i₂ : Fin 2, ∀ j₁ j₂ : Fin n,
      M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁ = 0 := by
    intro i₁ i₂ j₁ j₂
    rcases hfin2 i₁ with rfl | rfl <;> rcases hfin2 i₂ with rfl | rfl
    · ring
    · exact hmin j₁ j₂
    · linear_combination -(hmin j₁ j₂)
    · ring
  rcases missing_gen_rank_one_dichotomy hli M hM hmin_all with hrows | hcols
  · exact Or.inl (not_linearIndependent_of_proportional le_rfl hrows)
  · exact Or.inr (not_linearIndependent_of_proportional hn hcols)

/-- **`2 × 3` Roy Strong Six Exponentials Missing-Generator Obstruction:**
Every `2 × 3` matrix over `missingGenSpan F lam tau` whose three `2 × 2` minors vanish has
EITHER `F`-linearly dependent rows OR (`F`-linearly dependent columns and column span of `finrank ≤ 1`). -/
theorem missing_gen_roy_six_exp_obstruction {F : Type*} {A : Type*} [Field F] [CommRing A]
    [Algebra F A] {lam tau : A}
    (hli : LinearIndependent F (sixMonomials lam tau))
    (M : Matrix (Fin 2) (Fin 3) A)
    (hM : ∀ (i : Fin 2) (j : Fin 3), M i j ∈ missingGenSpan F lam tau)
    (hmin : ∀ j₁ j₂ : Fin 3, M 0 j₁ * M 1 j₂ - M 0 j₂ * M 1 j₁ = 0) :
    ¬ LinearIndependent F (fun i : Fin 2 => M i) ∨
      (¬ LinearIndependent F (fun j : Fin 3 => fun i => M i j) ∧
        Module.finrank F (Submodule.span F (Set.range (fun j : Fin 3 => fun i => M i j))) ≤ 1) := by
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by
    intro x
    fin_cases x <;> simp
  have hmin_all : ∀ i₁ i₂ : Fin 2, ∀ j₁ j₂ : Fin 3,
      M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁ = 0 := by
    intro i₁ i₂ j₁ j₂
    rcases hfin2 i₁ with rfl | rfl <;> rcases hfin2 i₂ with rfl | rfl
    · ring
    · exact hmin j₁ j₂
    · linear_combination -(hmin j₁ j₂)
    · ring
  rcases missing_gen_rank_one_dichotomy hli M hM hmin_all with hrows | hcols
  · exact Or.inl (not_linearIndependent_of_proportional le_rfl hrows)
  · exact Or.inr ⟨not_linearIndependent_of_proportional (by decide) hcols,
      finrank_span_range_le_one_of_proportional hcols⟩

/-- **General `m × n` Missing-Generator Rank-1 Obstruction (`m, n ≥ 2`):**
Every `m × n` (`m ≥ 2, n ≥ 2`) matrix over `missingGenSpan F lam tau` whose `2 × 2` minors all vanish
has EITHER `F`-LD rows (and row span `finrank ≤ 1`) OR `F`-LD columns (and column span `finrank ≤ 1`). -/
theorem missing_gen_rank_one_obstruction {F : Type*} {A : Type*} [Field F] [CommRing A]
    [Algebra F A] {lam tau : A} {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hli : LinearIndependent F (sixMonomials lam tau))
    (M : Matrix (Fin m) (Fin n) A)
    (hM : ∀ (i : Fin m) (j : Fin n), M i j ∈ missingGenSpan F lam tau)
    (hmin : ∀ i₁ i₂ : Fin m, ∀ j₁ j₂ : Fin n, M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁ = 0) :
    (¬ LinearIndependent F (fun i : Fin m => M i) ∧
        Module.finrank F (Submodule.span F (Set.range (fun i : Fin m => M i))) ≤ 1) ∨
      (¬ LinearIndependent F (fun j : Fin n => fun i => M i j) ∧
        Module.finrank F (Submodule.span F (Set.range (fun j : Fin n => fun i => M i j))) ≤ 1) := by
  rcases missing_gen_rank_one_dichotomy hli M hM hmin with hrows | hcols
  · exact Or.inl ⟨not_linearIndependent_of_proportional hm hrows,
      finrank_span_range_le_one_of_proportional hrows⟩
  · exact Or.inr ⟨not_linearIndependent_of_proportional hn hcols,
      finrank_span_range_le_one_of_proportional hcols⟩

/-! ## Part 2A: Algebraic Independence Helpers & `MvPolynomial` Bridge -/

private noncomputable def mon2 (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private lemma mon2_apply_zero (a b : ℕ) : mon2 a b 0 = a := by
  simp [mon2]

private lemma mon2_apply_one (a b : ℕ) : mon2 a b 1 = b := by
  simp [mon2]

private lemma mon2_inj {a₁ b₁ a₂ b₂ : ℕ} :
    mon2 a₁ b₁ = mon2 a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    simp only [mon2_apply_zero, mon2_apply_one] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma fin2_eq_mon2 (m : Fin 2 →₀ ℕ) : m = mon2 (m 0) (m 1) := by
  ext i
  fin_cases i
  · exact (mon2_apply_zero (m 0) (m 1)).symm
  · exact (mon2_apply_one (m 0) (m 1)).symm

private lemma aeval_monomial_fin2 {F A : Type*} [CommRing F] [CommRing A] [Algebra F A]
    (f : Fin 2 → A) (m : Fin 2 →₀ ℕ) (r : F) :
    MvPolynomial.aeval f (MvPolynomial.monomial m r) =
      algebraMap F A r * (f 0 ^ m 0 * f 1 ^ m 1) := by
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]

private lemma aeval_mon2 {F A : Type*} [CommRing F] [CommRing A] [Algebra F A]
    (f : Fin 2 → A) (a b : ℕ) (r : F) :
    MvPolynomial.aeval f (MvPolynomial.monomial (mon2 a b) r) =
      algebraMap F A r * (f 0 ^ a * f 1 ^ b) := by
  rw [aeval_monomial_fin2, mon2_apply_zero, mon2_apply_one]

/-- Whenever `![lam, tau]` is algebraically independent over `F`, the 6 monomials
`{1, lam, tau*lam, lam^2, tau*lam^2, tau^2*lam^2}` are `F`-linearly independent. -/
theorem algIndep_two_implies_six_monomials_li {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    {lam tau : A} (hind : AlgebraicIndependent F ![lam, tau]) :
    LinearIndependent F (sixMonomials lam tau) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let P : MvPolynomial (Fin 2) F :=
    MvPolynomial.monomial (mon2 0 0) (c 0) +
    MvPolynomial.monomial (mon2 1 0) (c 1) +
    MvPolynomial.monomial (mon2 1 1) (c 2) +
    MvPolynomial.monomial (mon2 2 0) (c 3) +
    MvPolynomial.monomial (mon2 2 1) (c 4) +
    MvPolynomial.monomial (mon2 2 2) (c 5)
  have hP_eval : MvPolynomial.aeval ![lam, tau] P = 0 := by
    simp only [P, map_add, aeval_mon2, Matrix.cons_val_zero, Matrix.cons_val_one,
      pow_zero, pow_one, mul_one]
    have hsum : (∑ k : Fin 6, c k • sixMonomials lam tau k) = 0 := hc
    rw [Fin.sum_univ_six] at hsum
    change c 0 • (1 : A) + c 1 • lam + c 2 • (tau * lam) + c 3 • (lam ^ 2) +
        c 4 • (tau * lam ^ 2) + c 5 • (tau ^ 2 * lam ^ 2) = 0 at hsum
    simp only [Algebra.smul_def] at hsum
    linear_combination hsum
  have hP0 : P = 0 := (algebraicIndependent_iff.mp hind) P hP_eval
  have hcoeff : ∀ a b : ℕ, P.coeff (mon2 a b) = 0 := fun a b => by
    rw [hP0]
    simp
  have hc0 : c 0 = 0 := by
    simpa [P, MvPolynomial.coeff_monomial, mon2_inj] using hcoeff 0 0
  have hc1 : c 1 = 0 := by
    simpa [P, MvPolynomial.coeff_monomial, mon2_inj] using hcoeff 1 0
  have hc2 : c 2 = 0 := by
    simpa [P, MvPolynomial.coeff_monomial, mon2_inj] using hcoeff 1 1
  have hc3 : c 3 = 0 := by
    simpa [P, MvPolynomial.coeff_monomial, mon2_inj] using hcoeff 2 0
  have hc4 : c 4 = 0 := by
    simpa [P, MvPolynomial.coeff_monomial, mon2_inj] using hcoeff 2 1
  have hc5 : c 5 = 0 := by
    simpa [P, MvPolynomial.coeff_monomial, mon2_inj] using hcoeff 2 2
  intro k
  fin_cases k <;> assumption

/-- In `MvPolynomial (Fin 2) F`, the 6 monomials at `(X 0, X 1)` are `F`-linearly independent. -/
theorem sixMonomials_mvPolynomial_li (F : Type*) [Field F] :
    LinearIndependent F
      (sixMonomials (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) (MvPolynomial.X 1)) := by
  apply algIndep_two_implies_six_monomials_li
  have hX : ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) F), MvPolynomial.X 1] =
      fun i : Fin 2 => MvPolynomial.X i := by
    ext i
    fin_cases i <;> rfl
  rw [hX]
  exact MvPolynomial.algebraicIndependent_X (Fin 2) F

/-- Algebraic independence of `(lam, tau)` is equivalent to algebraic independence of `(lam, tau * lam)`. -/
theorem algIndep_pair_mul_iff {F A : Type*} [CommRing F] [CommRing A] [Algebra F A]
    {lam tau : A} :
    AlgebraicIndependent F ![lam, tau] ↔ AlgebraicIndependent F ![lam, tau * lam] := by
  classical
  constructor
  · intro hind
    rw [algebraicIndependent_iff] at hind ⊢
    intro P hP
    let shift : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) := fun m => mon2 (m 0 + m 1) (m 1)
    have hshift_inj : Function.Injective shift := by
      intro m₁ m₂ h
      obtain ⟨h0, h1⟩ := mon2_inj.mp h
      rw [fin2_eq_mon2 m₁, fin2_eq_mon2 m₂, mon2_inj]
      omega
    let Q : MvPolynomial (Fin 2) F :=
      ∑ m ∈ P.support, MvPolynomial.monomial (shift m) (P.coeff m)
    have hQ_eval : MvPolynomial.aeval ![lam, tau] Q = MvPolynomial.aeval ![lam, tau * lam] P := by
      conv_rhs => rw [P.as_sum]
      simp only [Q, map_sum, aeval_monomial_fin2, shift, mon2_apply_zero, mon2_apply_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [pow_add, mul_pow]
      ring
    have hQ0 : Q = 0 := hind Q (hQ_eval.trans hP)
    apply MvPolynomial.ext
    intro m₀
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hm₀ : m₀ ∈ P.support
    · have hcQ : Q.coeff (shift m₀) = P.coeff m₀ := by
        simp only [Q, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single m₀]
        · simp [MvPolynomial.coeff_monomial]
        · intro m _ hne
          simp [MvPolynomial.coeff_monomial, hshift_inj.ne hne]
        · intro hnot
          exact absurd hm₀ hnot
      rw [← hcQ, hQ0]
      simp
    · exact MvPolynomial.notMem_support_iff.mp hm₀
  · intro hind
    rw [algebraicIndependent_iff] at hind ⊢
    intro P hP
    let D : ℕ := P.support.sup (fun m => m 1)
    let shift : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) := fun m => mon2 (m 0 + (D - m 1)) (m 1)
    let Q : MvPolynomial (Fin 2) F :=
      ∑ m ∈ P.support, MvPolynomial.monomial (shift m) (P.coeff m)
    have hQ_eval : MvPolynomial.aeval ![lam, tau * lam] Q =
        lam ^ D * MvPolynomial.aeval ![lam, tau] P := by
      conv_rhs => rw [P.as_sum]
      rw [map_sum, map_sum, Finset.mul_sum]
      simp only [aeval_monomial_fin2, shift, mon2_apply_zero, mon2_apply_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmD : m 1 ≤ D := Finset.le_sup (f := fun x : Fin 2 →₀ ℕ => x 1) hm
      have hexp : m 0 + (D - m 1) + m 1 = D + m 0 := by omega
      rw [mul_pow, ← mul_assoc (lam ^ (m 0 + (D - m 1))), mul_comm (lam ^ (m 0 + (D - m 1))) (tau ^ m 1),
        mul_assoc (tau ^ m 1), ← pow_add, hexp, pow_add]
      ring
    have hQ0 : Q = 0 := hind Q (by rw [hQ_eval, hP, mul_zero])
    apply MvPolynomial.ext
    intro m₀
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hm₀ : m₀ ∈ P.support
    · have hm₀D : m₀ 1 ≤ D := Finset.le_sup (f := fun x : Fin 2 →₀ ℕ => x 1) hm₀
      have hcQ : Q.coeff (shift m₀) = P.coeff m₀ := by
        simp only [Q, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single m₀]
        · simp [MvPolynomial.coeff_monomial]
        · intro m hm hne
          have hmD : m 1 ≤ D := Finset.le_sup (f := fun x : Fin 2 →₀ ℕ => x 1) hm
          have hsh : shift m ≠ shift m₀ := by
            intro heq
            apply hne
            obtain ⟨h0, h1⟩ := mon2_inj.mp heq
            rw [fin2_eq_mon2 m, fin2_eq_mon2 m₀, mon2_inj]
            omega
          simp [MvPolynomial.coeff_monomial, hsh]
        · intro hnot
          exact absurd hm₀ hnot
      rw [← hcQ, hQ0]
      simp
    · exact MvPolynomial.notMem_support_iff.mp hm₀

/-- Scaling the two components of an algebraically independent pair by nonzero field scalars preserves
algebraic independence. -/
theorem algIndep_pair_mul_nonzero_units {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) {x y : A}
    (hind : AlgebraicIndependent F ![x, y]) :
    AlgebraicIndependent F ![u • x, v • y] := by
  let φ : MvPolynomial (Fin 2) F →ₐ[F] MvPolynomial (Fin 2) F :=
    MvPolynomial.aeval ![MvPolynomial.C u * MvPolynomial.X 0, MvPolynomial.C v * MvPolynomial.X 1]
  let ψ : MvPolynomial (Fin 2) F →ₐ[F] MvPolynomial (Fin 2) F :=
    MvPolynomial.aeval
      ![MvPolynomial.C u⁻¹ * MvPolynomial.X 0, MvPolynomial.C v⁻¹ * MvPolynomial.X 1]
  have hψφ : ∀ P : MvPolynomial (Fin 2) F, ψ (φ P) = P := by
    intro P
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by
      intro x
      fin_cases x <;> simp
    have hcomp : ψ.comp φ = AlgHom.id F (MvPolynomial (Fin 2) F) := by
      apply MvPolynomial.algHom_ext
      intro i
      rcases hfin2 i with rfl | rfl
      · simp [φ, ψ, ← mul_assoc, ← MvPolynomial.C_mul, hu]
      · simp [φ, ψ, ← mul_assoc, ← MvPolynomial.C_mul, hv]
    exact AlgHom.congr_fun hcomp P
  have heval : ∀ P : MvPolynomial (Fin 2) F,
      MvPolynomial.aeval ![x, y] (φ P) = MvPolynomial.aeval ![u • x, v • y] P := by
    intro P
    have hcomp : (MvPolynomial.aeval ![x, y]).comp φ = MvPolynomial.aeval ![u • x, v • y] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [φ, Algebra.smul_def]
    exact AlgHom.congr_fun hcomp P
  rw [algebraicIndependent_iff] at hind ⊢
  intro P hP
  have hφ0 : φ P = 0 := hind (φ P) (by rw [heval P, hP])
  rw [← hψφ P, hφ0, map_zero]

/-- Bridge: whenever `lam` and `tau * lam` lie in `logSet K E`, `missingGenSpan` sits inside
`qbarSpanLogs K E`. -/
theorem missingGenSpan_le_qbarSpanLogs {K : Type} [Field K] [CharZero K] (E : K → Kˣ)
    {lam tau : K} (hlam : lam ∈ logSet K E) (htaulam : tau * lam ∈ logSet K E) :
    missingGenSpan ↥(algebraicClosure ℚ K) lam tau ≤ qbarSpanLogs K E := by
  unfold missingGenSpan qbarSpanLogs
  rw [Submodule.span_le]
  rintro x (rfl | rfl | rfl)
  · exact Submodule.subset_span (Set.mem_insert _ _)
  · exact Submodule.subset_span (Set.mem_insert_of_mem _ hlam)
  · exact Submodule.subset_span (Set.mem_insert_of_mem _ htaulam)

/-! ## Part 2B: Instantiation Across All Four Round 8 Targets (`ℂ`) -/

/-- **Target 1 (`2^(2^√2) = q`, Span Identity):**
Under `2^(2^√2) = q > 0`, `tau * lam = log q` for `lam = log 2`, `tau = 2^√2`, and
`missingGenSpan QBarC lam tau = span_QBarC {1, log 2, log q}`. -/
theorem target1_two_pow_two_sqrt2_missing_gen_span_eq {q : ℚ} (_hq : 0 < q)
    (heq : (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) = (q : ℝ)) :
    let lam : ℂ := (Real.log 2 : ℂ)
    let tau : ℂ := (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)
    tau * lam = (Real.log (q : ℝ) : ℂ) ∧
      missingGenSpan ↥(algebraicClosure ℚ ℂ) lam tau =
        Submodule.span ↥(algebraicClosure ℚ ℂ)
          ({(1 : ℂ), (Real.log 2 : ℂ), (Real.log (q : ℝ) : ℂ)} : Set ℂ) := by
  intro lam tau
  have hlog : Real.log (q : ℝ) = (2 : ℝ) ^ Real.sqrt 2 * Real.log 2 := by
    rw [← heq, Real.log_rpow zero_lt_two]
  have hprod : tau * lam = (Real.log (q : ℝ) : ℂ) := by
    dsimp only [lam, tau]
    rw [← Complex.ofReal_mul, ← hlog]
  refine ⟨hprod, ?_⟩
  unfold missingGenSpan
  rw [hprod]

/-- **Target 1 (`2^(2^√2) = q`, Obstruction):**
Under `2^(2^√2) = q` and `AlgebraicIndependent ℚ ![log 2, 2^√2]`, NO `2 × 2`, `2 × 3`, or `m × n`
(`m, n ≥ 2`) rank-1 matrix over `W = span_{ℚ̄} {1, log 2, log q}` has `ℚ̄`-LI rows and `ℚ̄`-LI columns. -/
theorem target1_two_pow_two_sqrt2_missing_gen_obstruction {q : ℚ} (hq : 0 < q)
    (heq : (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) = (q : ℝ))
    (hind : AlgebraicIndependent ℚ ![(Real.log 2 : ℂ), (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)]) :
    let W : Submodule ↥(algebraicClosure ℚ ℂ) ℂ :=
      Submodule.span ↥(algebraicClosure ℚ ℂ)
        ({(1 : ℂ), (Real.log 2 : ℂ), (Real.log (q : ℝ) : ℂ)} : Set ℂ)
    LinearIndependent ↥(algebraicClosure ℚ ℂ)
        (sixMonomials (Real.log 2 : ℂ) (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)) ∧
      (∀ M : Matrix (Fin 2) (Fin 2) ℂ, (∀ i j, M i j ∈ W) → M.det = 0 →
        ¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun i : Fin 2 => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun j : Fin 2 => fun i => M i j)) ∧
      (∀ M : Matrix (Fin 2) (Fin 3) ℂ, (∀ i j, M i j ∈ W) →
        (∀ j₁ j₂ : Fin 3, M 0 j₁ * M 1 j₂ - M 0 j₂ * M 1 j₁ = 0) →
        ¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun i : Fin 2 => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun j : Fin 3 => fun i => M i j)) ∧
      (∀ (m n : ℕ), 2 ≤ m → 2 ≤ n → ∀ M : Matrix (Fin m) (Fin n) ℂ, (∀ i j, M i j ∈ W) →
        (∀ i₁ i₂ j₁ j₂, M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁ = 0) →
        ¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun i : Fin m => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun j : Fin n => fun i => M i j)) := by
  intro W
  obtain ⟨_, hW_eq⟩ := target1_two_pow_two_sqrt2_missing_gen_span_eq hq heq
  have hindQ : AlgebraicIndependent ↥(algebraicClosure ℚ ℂ)
      ![(Real.log 2 : ℂ), (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)] :=
    hind.extendScalars _
  have hli : LinearIndependent ↥(algebraicClosure ℚ ℂ)
      (sixMonomials (Real.log 2 : ℂ) (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ)) :=
    algIndep_two_implies_six_monomials_li hindQ
  have hW_sub : W = missingGenSpan ↥(algebraicClosure ℚ ℂ)
      (Real.log 2 : ℂ) (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) := hW_eq.symm
  refine ⟨hli, ?_, ?_, ?_⟩
  · intro M hM hdet
    exact missing_gen_det_zero_imp_rows_or_cols_ld hli M (fun i j => hW_sub ▸ hM i j) hdet
  · intro M hM hmin
    exact missing_gen_rank_one_two_by_n_ld (by decide) hli M (fun i j => hW_sub ▸ hM i j) hmin
  · intro m n hm hn M hM hmin
    rcases missing_gen_rank_one_obstruction hm hn hli M (fun i j => hW_sub ▸ hM i j) hmin with
      ⟨hr, _⟩ | ⟨hc, _⟩
    · exact Or.inl hr
    · exact Or.inr hc

/-- **Target 1 Canonical `2 × 2` Matrix (`[[1, √2], [log 2, log q]]`):**
Unconditionally non-singular whenever `2^(2^√2) = q`. -/
theorem target1_canonical_matrix_det_ne_zero {q : ℚ} (_hq : 0 < q)
    (heq : (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) = (q : ℝ)) :
    (Matrix.of ![![(1 : ℂ), (Real.sqrt 2 : ℂ)], ![(Real.log 2 : ℂ), (Real.log (q : ℝ) : ℂ)]]).det ≠ 0 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hlog : Real.log (q : ℝ) = (2 : ℝ) ^ Real.sqrt 2 * Real.log 2 := by
    rw [← heq, Real.log_rpow zero_lt_two]
  have hdet : (1 : ℂ) * (Real.log (q : ℝ) : ℂ) - (Real.sqrt 2 : ℂ) * (Real.log 2 : ℂ) =
      ((((2 : ℝ) ^ Real.sqrt 2 - Real.sqrt 2) * Real.log 2 : ℝ) : ℂ) := by
    rw [hlog]
    push_cast
    ring
  rw [hdet, ne_eq, Complex.ofReal_eq_zero, mul_eq_zero]
  push Not
  refine ⟨?_, (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'⟩
  intro hdiff
  have heq_alg : (2 : ℝ) ^ Real.sqrt 2 = Real.sqrt 2 := sub_eq_zero.mp hdiff
  apply PiTower.transcendental_two_rpow_sqrt_two
  rw [heq_alg]
  exact IsAlgebraic.of_pow two_pos (by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ)))

/-- **Target 2 (`π^π = q`, Span Identity):**
Unconditionally `(-i log π) * (i π) = π log π`; under `π^π = q > 0`, `tau * lam = log q` and
`missingGenSpan QBarC (i π) (-i log π) = span_QBarC {1, i π, log q}`. -/
theorem target2_pi_pow_pi_missing_gen_span_eq {q : ℚ} (_hq : 0 < q)
    (heq : Real.pi ^ Real.pi = (q : ℝ)) :
    let lam : ℂ := Complex.I * (Real.pi : ℂ)
    let tau : ℂ := -Complex.I * (Real.log Real.pi : ℂ)
    tau * lam = (Real.log (q : ℝ) : ℂ) ∧
      missingGenSpan ↥(algebraicClosure ℚ ℂ) lam tau =
        Submodule.span ↥(algebraicClosure ℚ ℂ)
          ({(1 : ℂ), Complex.I * (Real.pi : ℂ), (Real.log (q : ℝ) : ℂ)} : Set ℂ) := by
  intro lam tau
  have hlog : Real.log (q : ℝ) = Real.pi * Real.log Real.pi := by
    rw [← heq, Real.log_rpow Real.pi_pos]
  have hprod : tau * lam = (Real.log (q : ℝ) : ℂ) := by
    dsimp only [lam, tau]
    calc (-Complex.I * (Real.log Real.pi : ℂ)) * (Complex.I * (Real.pi : ℂ))
        = -(Complex.I ^ 2) * ((Real.pi : ℂ) * (Real.log Real.pi : ℂ)) := by ring
      _ = (Real.pi : ℂ) * (Real.log Real.pi : ℂ) := by rw [Complex.I_sq]; ring
      _ = (Real.log (q : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, ← hlog]
  refine ⟨hprod, ?_⟩
  unfold missingGenSpan
  rw [hprod]

/-- **Target 2 (`π^π = q`, Obstruction):**
Under `π^π = q` and `AlgebraicIndependent ℚ ![π, log π]`, NO `2 × 2`, `2 × 3`, or `m × n` (`m, n ≥ 2`)
rank-1 matrix over `W = span_{ℚ̄} {1, i π, log q}` has `ℚ̄`-LI rows and `ℚ̄`-LI columns. -/
theorem target2_pi_pow_pi_missing_gen_obstruction {q : ℚ} (hq : 0 < q)
    (heq : Real.pi ^ Real.pi = (q : ℝ))
    (hind : AlgebraicIndependent ℚ ![(Real.pi : ℂ), (Real.log Real.pi : ℂ)]) :
    let lam : ℂ := Complex.I * (Real.pi : ℂ)
    let tau : ℂ := -Complex.I * (Real.log Real.pi : ℂ)
    let W : Submodule ↥(algebraicClosure ℚ ℂ) ℂ :=
      Submodule.span ↥(algebraicClosure ℚ ℂ)
        ({(1 : ℂ), Complex.I * (Real.pi : ℂ), (Real.log (q : ℝ) : ℂ)} : Set ℂ)
    LinearIndependent ↥(algebraicClosure ℚ ℂ) (sixMonomials lam tau) ∧
      (∀ M : Matrix (Fin 2) (Fin 2) ℂ, (∀ i j, M i j ∈ W) → M.det = 0 →
        ¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun i : Fin 2 => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun j : Fin 2 => fun i => M i j)) ∧
      (∀ M : Matrix (Fin 2) (Fin 3) ℂ, (∀ i j, M i j ∈ W) →
        (∀ j₁ j₂ : Fin 3, M 0 j₁ * M 1 j₂ - M 0 j₂ * M 1 j₁ = 0) →
        ¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun i : Fin 2 => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun j : Fin 3 => fun i => M i j)) ∧
      (∀ (m n : ℕ), 2 ≤ m → 2 ≤ n → ∀ M : Matrix (Fin m) (Fin n) ℂ, (∀ i j, M i j ∈ W) →
        (∀ i₁ i₂ j₁ j₂, M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁ = 0) →
        ¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun i : Fin m => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun j : Fin n => fun i => M i j)) := by
  intro lam tau W
  obtain ⟨_, hW_eq⟩ := target2_pi_pow_pi_missing_gen_span_eq hq heq
  let iQ : ↥(algebraicClosure ℚ ℂ) := ⟨Complex.I, mem_algebraicClosure_iff.mpr isAlgebraic_I⟩
  have hiQ_ne : iQ ≠ 0 := by
    intro h0
    exact Complex.I_ne_zero (congrArg Subtype.val h0)
  have hnegIQ_ne : -iQ ≠ 0 := neg_ne_zero.mpr hiQ_ne
  have hindQ : AlgebraicIndependent ↥(algebraicClosure ℚ ℂ) ![lam, tau] := by
    have h1 := algIndep_pair_mul_nonzero_units hiQ_ne hnegIQ_ne (hind.extendScalars _)
    convert h1 using 1
  have hli : LinearIndependent ↥(algebraicClosure ℚ ℂ) (sixMonomials lam tau) :=
    algIndep_two_implies_six_monomials_li hindQ
  have hW_sub : W = missingGenSpan ↥(algebraicClosure ℚ ℂ) lam tau := hW_eq.symm
  refine ⟨hli, ?_, ?_, ?_⟩
  · intro M hM hdet
    exact missing_gen_det_zero_imp_rows_or_cols_ld hli M (fun i j => hW_sub ▸ hM i j) hdet
  · intro M hM hmin
    exact missing_gen_rank_one_two_by_n_ld (by decide) hli M (fun i j => hW_sub ▸ hM i j) hmin
  · intro m n hm hn M hM hmin
    rcases missing_gen_rank_one_obstruction hm hn hli M (fun i j => hW_sub ▸ hM i j) hmin with
      ⟨hr, _⟩ | ⟨hc, _⟩
    · exact Or.inl hr
    · exact Or.inr hc

/-- **Target 2 Canonical `2 × 2` Matrix (`[[1, iπ], [iπ, log q]]`):**
Unconditionally non-singular whenever `π^π = q`. -/
theorem target2_canonical_matrix_det_ne_zero {q : ℚ} (_hq : 0 < q)
    (heq : Real.pi ^ Real.pi = (q : ℝ)) :
    (Matrix.of ![![(1 : ℂ), Complex.I * (Real.pi : ℂ)],
      ![Complex.I * (Real.pi : ℂ), (Real.log (q : ℝ) : ℂ)]]).det ≠ 0 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hlog : Real.log (q : ℝ) = Real.pi * Real.log Real.pi := by
    rw [← heq, Real.log_rpow Real.pi_pos]
  have hdet : (1 : ℂ) * (Real.log (q : ℝ) : ℂ) -
      (Complex.I * (Real.pi : ℂ)) * (Complex.I * (Real.pi : ℂ)) =
      ((Real.pi * Real.log Real.pi + Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [hlog]
    calc (1 : ℂ) * ((Real.pi * Real.log Real.pi : ℝ) : ℂ) -
          (Complex.I * (Real.pi : ℂ)) * (Complex.I * (Real.pi : ℂ))
        = ((Real.pi * Real.log Real.pi : ℝ) : ℂ) - Complex.I ^ 2 * (Real.pi : ℂ) ^ 2 := by ring
      _ = ((Real.pi * Real.log Real.pi + Real.pi ^ 2 : ℝ) : ℂ) := by
          rw [Complex.I_sq]; push_cast; ring
  rw [hdet, ne_eq, Complex.ofReal_eq_zero]
  have hpi1 : (1 : ℝ) < Real.pi := PiTower.one_lt_pi
  have hpos : 0 < Real.pi * Real.log Real.pi + Real.pi ^ 2 :=
    add_pos (mul_pos Real.pi_pos (Real.log_pos hpi1)) (sq_pos_of_pos Real.pi_pos)
  exact hpos.ne'

/-- **Target 3 (`t_2 = r` / `^4 r = 2`, Span Identity):**
For rational `r > 1` with `^4 r = 2`, setting `lam = log r` and `tau = ^3 r`, we have
`tau * lam = log 2` and `missingGenSpan QBarC lam tau = span_QBarC {1, log r, log 2}`. -/
theorem target3_t2_eq_rat_missing_gen_span_eq {r : ℚ} (hr : 1 < r)
    (heq : PiTower.tetration (r : ℝ) 4 = 2) :
    let lam : ℂ := (Real.log (r : ℝ) : ℂ)
    let tau : ℂ := ((PiTower.tetration (r : ℝ) 3 : ℝ) : ℂ)
    tau * lam = (Real.log 2 : ℂ) ∧
      missingGenSpan ↥(algebraicClosure ℚ ℂ) lam tau =
        Submodule.span ↥(algebraicClosure ℚ ℂ)
          ({(1 : ℂ), (Real.log (r : ℝ) : ℂ), (Real.log 2 : ℂ)} : Set ℂ) := by
  intro lam tau
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hrR
  have hlog : PiTower.tetration (r : ℝ) 3 * Real.log (r : ℝ) = Real.log 2 := by
    have h4 := congrArg Real.log heq
    rw [PiTower.tetration_exp_log hr0 3, Real.log_exp] at h4
    exact h4
  have hprod : tau * lam = (Real.log 2 : ℂ) := by
    dsimp only [lam, tau]
    rw [← Complex.ofReal_mul, hlog]
  refine ⟨hprod, ?_⟩
  unfold missingGenSpan
  rw [hprod]

/-- **Target 3 (`t_2 = r` / `^4 r = 2`, Obstruction):**
For rational `r > 1` with `^4 r = 2` and `AlgebraicIndependent ℚ ![log r, ^3 r]`
(equivalently `AlgebraicIndependent ℚ ![log r, log 2]`), NO `2 × 2`, `2 × 3`, or `m × n` (`m, n ≥ 2`)
rank-1 matrix over `W = span_{ℚ̄} {1, log r, log 2}` has `ℚ̄`-LI rows and `ℚ̄`-LI columns. -/
theorem target3_t2_eq_rat_missing_gen_obstruction {r : ℚ} (hr : 1 < r)
    (heq : PiTower.tetration (r : ℝ) 4 = 2)
    (hind : AlgebraicIndependent ℚ ![(Real.log (r : ℝ) : ℂ), (Real.log 2 : ℂ)]) :
    let lam : ℂ := (Real.log (r : ℝ) : ℂ)
    let tau : ℂ := ((PiTower.tetration (r : ℝ) 3 : ℝ) : ℂ)
    let W : Submodule ↥(algebraicClosure ℚ ℂ) ℂ :=
      Submodule.span ↥(algebraicClosure ℚ ℂ)
        ({(1 : ℂ), (Real.log (r : ℝ) : ℂ), (Real.log 2 : ℂ)} : Set ℂ)
    LinearIndependent ↥(algebraicClosure ℚ ℂ) (sixMonomials lam tau) ∧
      (∀ M : Matrix (Fin 2) (Fin 2) ℂ, (∀ i j, M i j ∈ W) → M.det = 0 →
        ¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun i : Fin 2 => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun j : Fin 2 => fun i => M i j)) ∧
      (∀ M : Matrix (Fin 2) (Fin 3) ℂ, (∀ i j, M i j ∈ W) →
        (∀ j₁ j₂ : Fin 3, M 0 j₁ * M 1 j₂ - M 0 j₂ * M 1 j₁ = 0) →
        ¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun i : Fin 2 => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun j : Fin 3 => fun i => M i j)) ∧
      (∀ (m n : ℕ), 2 ≤ m → 2 ≤ n → ∀ M : Matrix (Fin m) (Fin n) ℂ, (∀ i j, M i j ∈ W) →
        (∀ i₁ i₂ j₁ j₂, M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁ = 0) →
        ¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun i : Fin m => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun j : Fin n => fun i => M i j)) := by
  intro lam tau W
  obtain ⟨hprod, hW_eq⟩ := target3_t2_eq_rat_missing_gen_span_eq hr heq
  have hindQ : AlgebraicIndependent ↥(algebraicClosure ℚ ℂ) ![lam, tau] := by
    rw [algIndep_pair_mul_iff, hprod]
    exact hind.extendScalars _
  have hli : LinearIndependent ↥(algebraicClosure ℚ ℂ) (sixMonomials lam tau) :=
    algIndep_two_implies_six_monomials_li hindQ
  have hW_sub : W = missingGenSpan ↥(algebraicClosure ℚ ℂ) lam tau := hW_eq.symm
  refine ⟨hli, ?_, ?_, ?_⟩
  · intro M hM hdet
    exact missing_gen_det_zero_imp_rows_or_cols_ld hli M (fun i j => hW_sub ▸ hM i j) hdet
  · intro M hM hmin
    exact missing_gen_rank_one_two_by_n_ld (by decide) hli M (fun i j => hW_sub ▸ hM i j) hmin
  · intro m n hm hn M hM hmin
    rcases missing_gen_rank_one_obstruction hm hn hli M (fun i j => hW_sub ▸ hM i j) hmin with
      ⟨hr, _⟩ | ⟨hc, _⟩
    · exact Or.inl hr
    · exact Or.inr hc

/-- **Target 3 Canonical `2 × 2` Matrix (`[[1, r^r], [log r, log 2]]`):**
Unconditionally non-singular whenever `r > 1` and `^4 r = 2`. -/
theorem target3_canonical_matrix_det_ne_zero {r : ℚ} (hr : 1 < r)
    (heq : PiTower.tetration (r : ℝ) 4 = 2) :
    (Matrix.of ![![(1 : ℂ), (((r : ℝ) ^ (r : ℝ) : ℝ) : ℂ)],
      ![(Real.log (r : ℝ) : ℂ), (Real.log 2 : ℂ)]]).det ≠ 0 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hrR
  have hlog : PiTower.tetration (r : ℝ) 3 * Real.log (r : ℝ) = Real.log 2 := by
    have h4 := congrArg Real.log heq
    rw [PiTower.tetration_exp_log hr0 3, Real.log_exp] at h4
    exact h4
  have hdet : (1 : ℂ) * (Real.log 2 : ℂ) -
      (((r : ℝ) ^ (r : ℝ) : ℝ) : ℂ) * (Real.log (r : ℝ) : ℂ) =
      (((PiTower.tetration (r : ℝ) 3 - PiTower.tetration (r : ℝ) 2) * Real.log (r : ℝ) : ℝ) : ℂ) := by
    rw [PiTower.tetration_two, ← hlog]
    push_cast
    ring
  rw [hdet, ne_eq, Complex.ofReal_eq_zero, mul_eq_zero]
  push Not
  have hlt : PiTower.tetration (r : ℝ) 2 < PiTower.tetration (r : ℝ) 3 :=
    PiTower.tetration_lt_succ hrR 2
  exact ⟨sub_ne_zero.mpr hlt.ne', (Real.log_pos hrR).ne'⟩

/-- **Target 4 (`^4 π = N`, Span Identity):**
Setting `lam = i π` and `tau = -i (^3 π log π / π)`, unconditionally `tau * lam = ^3 π log π`,
and under `^4 π = N`, `tau * lam = log N` and
`missingGenSpan QBarC lam tau = span_QBarC {1, i π, log N}`. -/
theorem target4_tet4_pi_missing_gen_span_eq {N : ℤ} (_hN : 2 ≤ N)
    (heq : PiTower.tetration Real.pi 4 = (N : ℝ)) :
    let lam : ℂ := Complex.I * (Real.pi : ℂ)
    let tau : ℂ := -Complex.I * (((PiTower.tetration Real.pi 3 * Real.log Real.pi / Real.pi : ℝ) : ℂ))
    tau * lam = (Real.log (N : ℝ) : ℂ) ∧
      missingGenSpan ↥(algebraicClosure ℚ ℂ) lam tau =
        Submodule.span ↥(algebraicClosure ℚ ℂ)
          ({(1 : ℂ), Complex.I * (Real.pi : ℂ), (Real.log (N : ℝ) : ℂ)} : Set ℂ) := by
  intro lam tau
  have hlog : Real.log (N : ℝ) = PiTower.tetration Real.pi 3 * Real.log Real.pi := by
    rw [← heq, PiTower.tetration_exp_log Real.pi_pos 3, Real.log_exp]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hprod : tau * lam = (Real.log (N : ℝ) : ℂ) := by
    dsimp only [lam, tau]
    have hmul : (-Complex.I * (((PiTower.tetration Real.pi 3 * Real.log Real.pi / Real.pi : ℝ) : ℂ))) *
        (Complex.I * (Real.pi : ℂ)) =
        -(Complex.I ^ 2) * (((PiTower.tetration Real.pi 3 * Real.log Real.pi : ℝ) : ℂ) *
          ((Real.pi : ℂ) / (Real.pi : ℂ))) := by
      push_cast
      ring
    rw [hmul, Complex.I_sq, div_self hpi_ne]
    simp [hlog]
  refine ⟨hprod, ?_⟩
  unfold missingGenSpan
  rw [hprod]

/-- **Target 4 (`^4 π = N`, Obstruction):**
Under `^4 π = N` (`2 ≤ N`) and `AlgebraicIndependent ℚ ![lam, tau]` (equivalently
`AlgebraicIndependent ℚ ![i π, log N]` by `algIndep_pair_mul_iff`), NO `2 × 2`, `2 × 3`, or `m × n`
(`m, n ≥ 2`) rank-1 matrix over `W = span_{ℚ̄} {1, i π, log N}` has `ℚ̄`-LI rows and `ℚ̄`-LI columns. -/
theorem target4_tet4_pi_missing_gen_obstruction {N : ℤ} (hN : 2 ≤ N)
    (heq : PiTower.tetration Real.pi 4 = (N : ℝ))
    (hind : AlgebraicIndependent ℚ ![Complex.I * (Real.pi : ℂ), (Real.log (N : ℝ) : ℂ)]) :
    let lam : ℂ := Complex.I * (Real.pi : ℂ)
    let tau : ℂ := -Complex.I * (((PiTower.tetration Real.pi 3 * Real.log Real.pi / Real.pi : ℝ) : ℂ))
    let W : Submodule ↥(algebraicClosure ℚ ℂ) ℂ :=
      Submodule.span ↥(algebraicClosure ℚ ℂ)
        ({(1 : ℂ), Complex.I * (Real.pi : ℂ), (Real.log (N : ℝ) : ℂ)} : Set ℂ)
    LinearIndependent ↥(algebraicClosure ℚ ℂ) (sixMonomials lam tau) ∧
      (∀ M : Matrix (Fin 2) (Fin 2) ℂ, (∀ i j, M i j ∈ W) → M.det = 0 →
        ¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun i : Fin 2 => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun j : Fin 2 => fun i => M i j)) ∧
      (∀ M : Matrix (Fin 2) (Fin 3) ℂ, (∀ i j, M i j ∈ W) →
        (∀ j₁ j₂ : Fin 3, M 0 j₁ * M 1 j₂ - M 0 j₂ * M 1 j₁ = 0) →
        ¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun i : Fin 2 => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun j : Fin 3 => fun i => M i j)) ∧
      (∀ (m n : ℕ), 2 ≤ m → 2 ≤ n → ∀ M : Matrix (Fin m) (Fin n) ℂ, (∀ i j, M i j ∈ W) →
        (∀ i₁ i₂ j₁ j₂, M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁ = 0) →
        ¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun i : Fin m => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun j : Fin n => fun i => M i j)) := by
  intro lam tau W
  obtain ⟨hprod, hW_eq⟩ := target4_tet4_pi_missing_gen_span_eq hN heq
  have hindQ : AlgebraicIndependent ↥(algebraicClosure ℚ ℂ) ![lam, tau] := by
    rw [algIndep_pair_mul_iff, hprod]
    exact hind.extendScalars _
  have hli : LinearIndependent ↥(algebraicClosure ℚ ℂ) (sixMonomials lam tau) :=
    algIndep_two_implies_six_monomials_li hindQ
  have hW_sub : W = missingGenSpan ↥(algebraicClosure ℚ ℂ) lam tau := hW_eq.symm
  refine ⟨hli, ?_, ?_, ?_⟩
  · intro M hM hdet
    exact missing_gen_det_zero_imp_rows_or_cols_ld hli M (fun i j => hW_sub ▸ hM i j) hdet
  · intro M hM hmin
    exact missing_gen_rank_one_two_by_n_ld (by decide) hli M (fun i j => hW_sub ▸ hM i j) hmin
  · intro m n hm hn M hM hmin
    rcases missing_gen_rank_one_obstruction hm hn hli M (fun i j => hW_sub ▸ hM i j) hmin with
      ⟨hr, _⟩ | ⟨hc, _⟩
    · exact Or.inl hr
    · exact Or.inr hc

/-- **Target 4 Canonical `2 × 2` Matrix (`[[1, iπ], [iπ, log N]]`):**
Unconditionally non-singular for every `N ≥ 2`. -/
theorem target4_canonical_matrix_det_ne_zero {N : ℤ} (hN : 2 ≤ N) :
    (Matrix.of ![![(1 : ℂ), Complex.I * (Real.pi : ℂ)],
      ![Complex.I * (Real.pi : ℂ), (Real.log (N : ℝ) : ℂ)]]).det ≠ 0 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hdet : (1 : ℂ) * (Real.log (N : ℝ) : ℂ) -
      (Complex.I * (Real.pi : ℂ)) * (Complex.I * (Real.pi : ℂ)) =
      ((Real.log (N : ℝ) + Real.pi ^ 2 : ℝ) : ℂ) := by
    calc (1 : ℂ) * (Real.log (N : ℝ) : ℂ) -
          (Complex.I * (Real.pi : ℂ)) * (Complex.I * (Real.pi : ℂ))
        = (Real.log (N : ℝ) : ℂ) - Complex.I ^ 2 * (Real.pi : ℂ) ^ 2 := by ring
      _ = ((Real.log (N : ℝ) + Real.pi ^ 2 : ℝ) : ℂ) := by
          rw [Complex.I_sq]; push_cast; ring
  rw [hdet, ne_eq, Complex.ofReal_eq_zero]
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show (1 : ℤ) < N by omega)
  have hpos : 0 < Real.log (N : ℝ) + Real.pi ^ 2 :=
    add_pos (Real.log_pos hN1) (sq_pos_of_pos Real.pi_pos)
  exact hpos.ne'

/-! ## Part 2C: Universal `(AIL)` Obstruction & Unconditional Lock-1 Instantiations -/

/-- In any char-0 exponential field `(K, E)`, if `u ≠ 0`, `E u = -1`, and `E v = N ≥ 2`, then
`u` and `v` are `ℚ`-linearly independent. -/
private lemma linIndep_neg_one_and_int_log {K : Type} [Field K] [CharZero K] {E : K → Kˣ}
    (h0 : E 0 = 1) (hadd : ∀ a b : K, E (a + b) = E a * E b)
    {u v : K} (hu0 : u ≠ 0) (hEu : ((E u : Kˣ) : K) = -1)
    {N : ℤ} (hN : 2 ≤ N) (hEv : ((E v : Kˣ) : K) = (N : K)) :
    LinearIndependent ℚ ![u, v] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : (c 0 : K) * u + (c 1 : K) * v = 0 := by
    simpa [Fin.sum_univ_two, Rat.smul_def] using hc
  let m : ℕ := (c 0).den * (c 1).den
  have hm_pos : 0 < m := Nat.mul_pos (c 0).pos (c 1).pos
  let p : ℤ := (c 0).num * ((c 1).den : ℤ)
  let q : ℤ := (c 1).num * ((c 0).den : ℤ)
  have hp_eq : (p : K) = (m : K) * (c 0 : K) := by
    have hq0 := Rat.mul_den_eq_num (c 0)
    have hq0K : (c 0 : K) * ((c 0).den : K) = ((c 0).num : K) := by exact_mod_cast hq0
    dsimp only [p, m]
    push_cast
    linear_combination ((c 1).den : K) * hq0K.symm
  have hq_eq : (q : K) = (m : K) * (c 1 : K) := by
    have hq1 := Rat.mul_den_eq_num (c 1)
    have hq1K : (c 1 : K) * ((c 1).den : K) = ((c 1).num : K) := by exact_mod_cast hq1
    dsimp only [q, m]
    push_cast
    linear_combination ((c 0).den : K) * hq1K.symm
  have hzsum : p • u + q • v = 0 := by
    rw [zsmul_eq_mul, zsmul_eq_mul, hp_eq, hq_eq]
    linear_combination (m : K) * hsum
  have hE1 : E (p • u + q • v) = 1 := by rw [hzsum, h0]
  rw [hadd, E_zsmul h0 hadd, E_zsmul h0 hadd] at hE1
  have hK1 : (-1 : K) ^ p * (N : K) ^ q = 1 := by
    have h1 := congrArg (fun x : Kˣ => (x : K)) hE1
    simpa [hEu, hEv] using h1
  have hKsq : (N : K) ^ (2 * q) = 1 := by
    have hsq := congrArg (fun x : K => x ^ (2 : ℕ)) hK1
    rw [one_pow, mul_pow, ← zpow_natCast ((-1 : K) ^ p) 2, ← zpow_natCast ((N : K) ^ q) 2,
      ← zpow_mul, ← zpow_mul] at hsq
    have hneg1 : (-1 : K) ^ (p * ((2 : ℕ) : ℤ)) = 1 := by
      have hp2 : p * ((2 : ℕ) : ℤ) = (2 : ℤ) * p := by ring
      rw [hp2, zpow_mul]
      simp
    rw [hneg1, one_mul, show q * ((2 : ℕ) : ℤ) = 2 * q by ring] at hsq
    exact hsq
  have hq0 : q = 0 := by
    by_contra hq_ne
    have hN_gt1 : (1 : ℤ) < N := by omega
    have hN_ne0 : (N : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    rcases lt_or_gt_of_ne hq_ne with hneg | hpos
    · have hk : 0 < (- (2 * q)).toNat := by omega
      have hexp : 2 * q = -(((-(2 * q)).toNat : ℕ) : ℤ) := by omega
      rw [hexp, zpow_neg, zpow_natCast, inv_eq_one] at hKsq
      have hZ : N ^ (-(2 * q)).toNat = 1 := by exact_mod_cast hKsq
      have hgt : 1 < N ^ (-(2 * q)).toNat := one_lt_pow₀ hN_gt1 hk.ne'
      omega
    · have hk : 0 < (2 * q).toNat := by omega
      have hexp : 2 * q = ((2 * q).toNat : ℤ) := by omega
      rw [hexp, zpow_natCast] at hKsq
      have hZ : N ^ (2 * q).toNat = 1 := by exact_mod_cast hKsq
      have hgt : 1 < N ^ (2 * q).toNat := one_lt_pow₀ hN_gt1 hk.ne'
      omega
  have hc1 : c 1 = 0 := by
    have hqK : (q : K) = 0 := by rw [hq0, Int.cast_zero]
    rw [hq_eq] at hqK
    have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hqK).resolve_left hm_ne)
  have hc0 : c 0 = 0 := by
    rw [hc1, Rat.cast_zero, zero_mul, add_zero] at hsum
    exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_right hu0)
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

/-- If `lam ≠ 0` and `Transcendental ℚ τ`, then `![lam, τ * lam]` is `ℚ`-linearly independent. -/
private lemma linIndep_lam_and_transcendental_mul {K : Type} [Field K] [CharZero K]
    {lam tau : K} (hlam : lam ≠ 0) (htau : Transcendental ℚ tau) :
    LinearIndependent ℚ ![lam, tau * lam] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : ((c 0 : K) + (c 1 : K) * tau) * lam = 0 := by
    have h1 : (c 0 : K) * lam + (c 1 : K) * (tau * lam) = 0 := by
      simpa [Fin.sum_univ_two, Rat.smul_def] using hc
    linear_combination h1
  have hlin : (c 0 : K) + (c 1 : K) * tau = 0 := (mul_eq_zero.mp hsum).resolve_right hlam
  have hc1 : c 1 = 0 := by
    by_contra h1
    apply htau
    have h1K : (c 1 : K) ≠ 0 := Rat.cast_ne_zero.mpr h1
    have htau_eq : tau = ((-c 0 / c 1 : ℚ) : K) := by
      push_cast
      field_simp [h1K]
      linear_combination hlin
    rw [htau_eq]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := K) (-c 0 / c 1))
  have hc0 : c 0 = 0 := by
    rw [hc1, Rat.cast_zero, zero_mul, add_zero] at hlin
    exact Rat.cast_eq_zero.mp hlin
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

/-- **Universal `(AIL)` Missing-Generator Obstruction (Two Logarithms `lam, ell`):**
In ANY char-0 exponential field `(K, E)` satisfying `(AIL)`, for ANY `ℚ`-LI pair `lam, ell` with
algebraic `E lam` and `E ell` (`tau := ell * lam⁻¹`), `![lam, tau]` is algebraically independent
over `ℚ̄`, `sixMonomials lam tau` is `ℚ̄`-LI, and NO `2 × 2`, `2 × 3`, or `m × n` (`m, n ≥ 2`)
rank-1 matrix over `missingGenSpan ℚ̄ lam tau = span_ℚ̄ {1, lam, ell}` has `ℚ̄`-LI rows and `ℚ̄`-LI columns. -/
theorem ail_two_logs_missing_gen_obstruction {K : Type} [Field K] [CharZero K] {E : K → Kˣ}
    (hAIL : SatisfiesAIL K E) {lam ell : K} (hlam : lam ≠ 0)
    (hli : LinearIndependent ℚ ![lam, ell])
    (hElam : IsAlgebraic ℚ ((E lam : Kˣ) : K))
    (hEell : IsAlgebraic ℚ ((E ell : Kˣ) : K)) :
    let tau : K := ell * lam⁻¹
    let W : Submodule ↥(algebraicClosure ℚ K) K := missingGenSpan ↥(algebraicClosure ℚ K) lam tau
    tau * lam = ell ∧
      W = Submodule.span ↥(algebraicClosure ℚ K) ({(1 : K), lam, ell} : Set K) ∧
      AlgebraicIndependent ↥(algebraicClosure ℚ K) ![lam, tau] ∧
      LinearIndependent ↥(algebraicClosure ℚ K) (sixMonomials lam tau) ∧
      (∀ M : Matrix (Fin 2) (Fin 2) K, (∀ i j, M i j ∈ W) → M.det = 0 →
        ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun i : Fin 2 => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun j : Fin 2 => fun i => M i j)) ∧
      (∀ M : Matrix (Fin 2) (Fin 3) K, (∀ i j, M i j ∈ W) →
        (∀ j₁ j₂ : Fin 3, M 0 j₁ * M 1 j₂ - M 0 j₂ * M 1 j₁ = 0) →
        ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun i : Fin 2 => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun j : Fin 3 => fun i => M i j)) ∧
      (∀ (m n : ℕ), 2 ≤ m → 2 ≤ n → ∀ M : Matrix (Fin m) (Fin n) K, (∀ i j, M i j ∈ W) →
        (∀ i₁ i₂ j₁ j₂, M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁ = 0) →
        ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun i : Fin m => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun j : Fin n => fun i => M i j)) := by
  intro tau W
  have hprod : tau * lam = ell := inv_mul_cancel_right₀ hlam ell
  have hW_eq : W = Submodule.span ↥(algebraicClosure ℚ K) ({(1 : K), lam, ell} : Set K) := by
    unfold W missingGenSpan
    rw [hprod]
  have halg : ∀ i : Fin 2, IsAlgebraic ℚ ((E (![lam, ell] i) : Kˣ) : K) := by
    intro i
    fin_cases i
    · exact hElam
    · exact hEell
  have hindQ_ell : AlgebraicIndependent ↥(algebraicClosure ℚ K) ![lam, ell] :=
    (hAIL ![lam, ell] hli halg).extendScalars _
  have hindQ : AlgebraicIndependent ↥(algebraicClosure ℚ K) ![lam, tau] := by
    rw [algIndep_pair_mul_iff, hprod]
    exact hindQ_ell
  have hsix : LinearIndependent ↥(algebraicClosure ℚ K) (sixMonomials lam tau) :=
    algIndep_two_implies_six_monomials_li hindQ
  refine ⟨hprod, hW_eq, hindQ, hsix, ?_, ?_, ?_⟩
  · intro M hM hdet
    exact missing_gen_det_zero_imp_rows_or_cols_ld hsix M hM hdet
  · intro M hM hmin
    exact missing_gen_rank_one_two_by_n_ld (by decide) hsix M hM hmin
  · intro m n hm hn M hM hmin
    rcases missing_gen_rank_one_obstruction hm hn hsix M hM hmin with ⟨hr, _⟩ | ⟨hc, _⟩
    · exact Or.inl hr
    · exact Or.inr hc

/-- **Universal `(AIL)` Missing-Generator Obstruction (Scaled Form `lam, tau * lam`):**
Convenience form taking `lam, tau` with `LinearIndependent ℚ ![lam, tau * lam]` and algebraic
`E lam`, `E (tau * lam)`. -/
theorem ail_scaled_log_missing_gen_obstruction {K : Type} [Field K] [CharZero K] {E : K → Kˣ}
    (hAIL : SatisfiesAIL K E) {lam tau : K}
    (hli : LinearIndependent ℚ ![lam, tau * lam])
    (hElam : IsAlgebraic ℚ ((E lam : Kˣ) : K))
    (hEtaulam : IsAlgebraic ℚ ((E (tau * lam) : Kˣ) : K)) :
    let W : Submodule ↥(algebraicClosure ℚ K) K := missingGenSpan ↥(algebraicClosure ℚ K) lam tau
    AlgebraicIndependent ↥(algebraicClosure ℚ K) ![lam, tau] ∧
      LinearIndependent ↥(algebraicClosure ℚ K) (sixMonomials lam tau) ∧
      (∀ M : Matrix (Fin 2) (Fin 2) K, (∀ i j, M i j ∈ W) → M.det = 0 →
        ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun i : Fin 2 => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun j : Fin 2 => fun i => M i j)) ∧
      (∀ M : Matrix (Fin 2) (Fin 3) K, (∀ i j, M i j ∈ W) →
        (∀ j₁ j₂ : Fin 3, M 0 j₁ * M 1 j₂ - M 0 j₂ * M 1 j₁ = 0) →
        ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun i : Fin 2 => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun j : Fin 3 => fun i => M i j)) ∧
      (∀ (m n : ℕ), 2 ≤ m → 2 ≤ n → ∀ M : Matrix (Fin m) (Fin n) K, (∀ i j, M i j ∈ W) →
        (∀ i₁ i₂ j₁ j₂, M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁ = 0) →
        ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun i : Fin m => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun j : Fin n => fun i => M i j)) := by
  intro W
  have hlam : lam ≠ 0 := hli.ne_zero 0
  have halg : ∀ i : Fin 2, IsAlgebraic ℚ ((E (![lam, tau * lam] i) : Kˣ) : K) := by
    intro i
    fin_cases i
    · exact hElam
    · exact hEtaulam
  have hindQ : AlgebraicIndependent ↥(algebraicClosure ℚ K) ![lam, tau] := by
    rw [algIndep_pair_mul_iff]
    exact (hAIL ![lam, tau * lam] hli halg).extendScalars _
  have hsix : LinearIndependent ↥(algebraicClosure ℚ K) (sixMonomials lam tau) :=
    algIndep_two_implies_six_monomials_li hindQ
  refine ⟨hindQ, hsix, ?_, ?_, ?_⟩
  · intro M hM hdet
    exact missing_gen_det_zero_imp_rows_or_cols_ld hsix M hM hdet
  · intro M hM hmin
    exact missing_gen_rank_one_two_by_n_ld (by decide) hsix M hM hmin
  · intro m n hm hn M hM hmin
    rcases missing_gen_rank_one_obstruction hm hn hsix M hM hmin with ⟨hr, _⟩ | ⟨hc, _⟩
    · exact Or.inl hr
    · exact Or.inr hc

/-- **Unconditional Lock-1 Instantiation (`^4 π_K = N`, `T4.2` cyclic-kernel model):**
For every `N ≥ 2`, there exists a countable algebraically closed char-0 exponential field `(K, E)`
with cyclic kernel `2 i_K π_K ℤ` and `^4 π_K = N` satisfying `AIL`, `StructuralRank`,
`Strong4EFull`, `SharpSixExp` (Roy Strong 6E), `StrongSixExp`, `5E`, `6E`, `Schanuel_{≤ 4}`,
in which `![lam, tau]` (`lam := i_K * π_K`, `tau := (w₃ * ℓ) * (i_K * π_K)⁻¹`) IS unconditionally
algebraically independent over `ℚ̄` and NO rank-1 `2 × 2` or `2 × 3` matrix over
`missingGenSpan ℚ̄ lam tau` (`= span_ℚ̄ {1, i_K * π_K, w₃ * ℓ}`) has `ℚ̄`-LI rows and `ℚ̄`-LI columns. -/
theorem lock1_tet4_pi_missing_gen_obstruction (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ w₂ w₃ lam tau : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = w₂ ∧
      ((E (w₂ * ℓ) : Kˣ) : K) = w₃ ∧ ((E (w₃ * ℓ) : Kˣ) : K) = (N : K) ∧
      (∀ x : K, E x = 1 ↔ ∃ k : ℤ, x = (k : K) * (2 * i_K * π_K)) ∧
      lam = i_K * π_K ∧ tau * lam = w₃ * ℓ ∧
      SatisfiesAIL K E ∧ SatisfiesStructuralRank K E ∧
      SatisfiesStrongFourExpFull K E ∧ SatisfiesSharpSixExp K E ∧ SatisfiesStrongSixExp K E ∧
      AlgebraicIndependent ↥(algebraicClosure ℚ K) ![lam, tau] ∧
      (∀ M : Matrix (Fin 2) (Fin 2) K,
        (∀ i j, M i j ∈ missingGenSpan ↥(algebraicClosure ℚ K) lam tau) → M.det = 0 →
        ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun i : Fin 2 => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun j : Fin 2 => fun i => M i j)) ∧
      (∀ M : Matrix (Fin 2) (Fin 3) K,
        (∀ i j, M i j ∈ missingGenSpan ↥(algebraicClosure ℚ K) lam tau) →
        (∀ j₁ j₂ : Fin 3, M 0 j₁ * M 1 j₂ - M 0 j₂ * M 1 j₁ = 0) →
        ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun i : Fin 2 => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun j : Fin 3 => fun i => M i j)) := by
  obtain ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, w₂, w₃, h0, hadd, hsurj, hi, hπ, hE0, hE1, hE2,
    hE3, hE4, hker, _, _, _, _, _, _, _, hAIL, _, _, _⟩ :=
    lock1_strongFourExp_insufficient_for_tet4_pi_cyclic_kernel N hN
  obtain ⟨hSR, h4F, hSh, hSt⟩ := lock1c_suite_of_ail h0 hadd hAIL
  have hlam0 : i_K * π_K ≠ 0 := by
    intro hz
    rw [hz, h0, Units.val_one] at hE0
    norm_num at hE0
  have hli : LinearIndependent ℚ ![i_K * π_K, w₃ * ℓ] :=
    linIndep_neg_one_and_int_log h0 hadd hlam0 hE0 hN hE4
  have hE0_alg : IsAlgebraic ℚ ((E (i_K * π_K) : Kˣ) : K) := by
    rw [hE0]; exact isAlgebraic_one.neg
  have hE4_alg : IsAlgebraic ℚ ((E (w₃ * ℓ) : Kˣ) : K) := by
    rw [hE4]; exact isAlgebraic_intCast N
  obtain ⟨hprod, _, hindQ, _, h22, h23, _⟩ :=
    ail_two_logs_missing_gen_obstruction hAIL hlam0 hli hE0_alg hE4_alg
  exact ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, w₂, w₃, i_K * π_K, (w₃ * ℓ) * (i_K * π_K)⁻¹,
    h0, hadd, hsurj, hi, hπ, hE0, hE1, hE2, hE3, hE4, hker, rfl, hprod,
    hAIL, hSR, h4F, hSh, hSt, hindQ, h22, h23⟩

/-- **Unconditional Lock-1 Instantiation (`π_K^{π_K} = N`, `W4-B3` model):**
For every `N ≥ 2`, there exists a countable algebraically closed char-0 exponential field `(K, E)`
with `π_K^{π_K} = N` satisfying `AIL + StructuralRank + Strong4EFull + SharpSixExp + StrongSixExp`,
in which `![i_K * π_K, -i_K * ℓ]` IS unconditionally algebraically independent over `ℚ̄` and NO
rank-1 `2 × 2` or `2 × 3` matrix over `missingGenSpan ℚ̄ (i_K * π_K) (-i_K * ℓ)` has `ℚ̄`-LI rows and `ℚ̄`-LI columns. -/
theorem lock1_pi_pow_pi_missing_gen_obstruction (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (i_K π_K ℓ lam tau : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      i_K ^ (2 : ℕ) = -1 ∧ Transcendental ℚ π_K ∧
      ((E (i_K * π_K) : Kˣ) : K) = -1 ∧
      ((E ℓ : Kˣ) : K) = π_K ∧ ((E (π_K * ℓ) : Kˣ) : K) = (N : K) ∧
      lam = i_K * π_K ∧ tau = -i_K * ℓ ∧ tau * lam = π_K * ℓ ∧
      SatisfiesAIL K E ∧ SatisfiesStructuralRank K E ∧
      SatisfiesStrongFourExpFull K E ∧ SatisfiesSharpSixExp K E ∧ SatisfiesStrongSixExp K E ∧
      AlgebraicIndependent ↥(algebraicClosure ℚ K) ![lam, tau] ∧
      (∀ M : Matrix (Fin 2) (Fin 2) K,
        (∀ i j, M i j ∈ missingGenSpan ↥(algebraicClosure ℚ K) lam tau) → M.det = 0 →
        ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun i : Fin 2 => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun j : Fin 2 => fun i => M i j)) ∧
      (∀ M : Matrix (Fin 2) (Fin 3) K,
        (∀ i j, M i j ∈ missingGenSpan ↥(algebraicClosure ℚ K) lam tau) →
        (∀ j₁ j₂ : Fin 3, M 0 j₁ * M 1 j₂ - M 0 j₂ * M 1 j₁ = 0) →
        ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun i : Fin 2 => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun j : Fin 3 => fun i => M i j)) := by
  obtain ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, h0, hadd, hsurj, hi, hE0, hπ, hE1, hE2,
    _, _, _, _, _, _, hAIL, _, _, _⟩ :=
    lock1_strongFourExp_insufficient_for_tet2_pi N hN
  obtain ⟨hSR, h4F, hSh, hSt⟩ := lock1c_suite_of_ail h0 hadd hAIL
  have hlam0 : i_K * π_K ≠ 0 := by
    intro hz
    rw [hz, h0, Units.val_one] at hE0
    norm_num at hE0
  have hprod : (-i_K * ℓ) * (i_K * π_K) = π_K * ℓ := by
    calc (-i_K * ℓ) * (i_K * π_K) = -(i_K ^ 2) * (π_K * ℓ) := by ring
      _ = π_K * ℓ := by rw [hi]; ring
  have hli : LinearIndependent ℚ ![i_K * π_K, (-i_K * ℓ) * (i_K * π_K)] := by
    rw [hprod]
    exact linIndep_neg_one_and_int_log h0 hadd hlam0 hE0 hN hE2
  have hE0_alg : IsAlgebraic ℚ ((E (i_K * π_K) : Kˣ) : K) := by
    rw [hE0]; exact isAlgebraic_one.neg
  have hE2_alg : IsAlgebraic ℚ ((E ((-i_K * ℓ) * (i_K * π_K)) : Kˣ) : K) := by
    rw [hprod, hE2]; exact isAlgebraic_intCast N
  obtain ⟨hindQ, _, h22, h23, _⟩ :=
    ail_scaled_log_missing_gen_obstruction hAIL hli hE0_alg hE2_alg
  exact ⟨K, i1, i2, i3, i4, E, i_K, π_K, ℓ, i_K * π_K, -i_K * ℓ,
    h0, hadd, hsurj, hi, hπ, hE0, hE1, hE2, rfl, rfl, hprod,
    hAIL, hSR, h4F, hSh, hSt, hindQ, h22, h23⟩

/-- **Unconditional Lock-1 Instantiation (`^4_λ r = N`, `R4.1b` / `W4-B2` rational-tower model):**
For every non-integer rational `r > 1` and `N ≥ 2`, there exists a countable algebraically closed
char-0 exponential field `(K, E)` with cyclic kernel `τ ℤ` and `^4_λ r = N` satisfying
`AIL + StructuralRank + Strong4EFull + SharpSixExp + StrongSixExp`, in which `![lam, γ]` IS
unconditionally algebraically independent over `ℚ̄` and NO rank-1 `2 × 2` or `2 × 3` matrix over
`missingGenSpan ℚ̄ lam γ` has `ℚ̄`-LI rows and `ℚ̄`-LI columns. -/
theorem lock1_t2_rat_tower_missing_gen_obstruction
    (r : ℚ) (hr : 1 < r) (hnint : ¬ ∃ m : ℤ, r = (m : ℚ)) (N : ℤ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (τ lam β γ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      Transcendental ℚ τ ∧ IsAlgebraic ℚ β ∧ ¬ (∃ q : ℚ, (q : K) = β) ∧ Transcendental ℚ γ ∧
      ((E lam : Kˣ) : K) = (r : K) ∧ ((E ((r : K) * lam) : Kˣ) : K) = β ∧
      ((E (β * lam) : Kˣ) : K) = γ ∧ ((E (γ * lam) : Kˣ) : K) = (N : K) ∧
      (∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ) ∧
      SatisfiesAIL K E ∧ SatisfiesStructuralRank K E ∧
      SatisfiesStrongFourExpFull K E ∧ SatisfiesSharpSixExp K E ∧ SatisfiesStrongSixExp K E ∧
      AlgebraicIndependent ↥(algebraicClosure ℚ K) ![lam, γ] ∧
      (∀ M : Matrix (Fin 2) (Fin 2) K,
        (∀ i j, M i j ∈ missingGenSpan ↥(algebraicClosure ℚ K) lam γ) → M.det = 0 →
        ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun i : Fin 2 => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun j : Fin 2 => fun i => M i j)) ∧
      (∀ M : Matrix (Fin 2) (Fin 3) K,
        (∀ i j, M i j ∈ missingGenSpan ↥(algebraicClosure ℚ K) lam γ) →
        (∀ j₁ j₂ : Fin 3, M 0 j₁ * M 1 j₂ - M 0 j₂ * M 1 j₁ = 0) →
        ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun i : Fin 2 => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun j : Fin 3 => fun i => M i j)) := by
  obtain ⟨K, i1, i2, i3, i4, E, τ, lam, β, γ, h0, hadd, hsurj, hτ, hβ, hβirr, hγ,
    hE1, hE2, hE3, hE4, hker, _, _, _, _, _, _, _, hAIL, _, _, _⟩ :=
    lock1_strongFourExp_insufficient_for_tet4_rat r hr hnint N hN
  obtain ⟨hSR, h4F, hSh, hSt⟩ := lock1c_suite_of_ail h0 hadd hAIL
  have hlam0 : lam ≠ 0 := by
    intro hz
    rw [hz, h0, Units.val_one] at hE1
    have hr1 : (r : K) = ((1 : ℚ) : K) := by simpa using hE1.symm
    have hrQ : r = 1 := Rat.cast_injective hr1
    linarith
  have hli : LinearIndependent ℚ ![lam, γ * lam] :=
    linIndep_lam_and_transcendental_mul hlam0 hγ
  have hE1_alg : IsAlgebraic ℚ ((E lam : Kˣ) : K) := by
    rw [hE1]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := K) r)
  have hE4_alg : IsAlgebraic ℚ ((E (γ * lam) : Kˣ) : K) := by
    rw [hE4]; exact isAlgebraic_intCast N
  obtain ⟨hindQ, _, h22, h23, _⟩ :=
    ail_scaled_log_missing_gen_obstruction hAIL hli hE1_alg hE4_alg
  exact ⟨K, i1, i2, i3, i4, E, τ, lam, β, γ, h0, hadd, hsurj, hτ, hβ, hβirr, hγ,
    hE1, hE2, hE3, hE4, hker, hAIL, hSR, h4F, hSh, hSt, hindQ, h22, h23⟩

/-- Concrete `N = 2` (`t_2 = r`, `^4_λ r = 2`) specialization of `lock1_t2_rat_tower_missing_gen_obstruction`. -/
theorem lock1_t2_eq_rat_missing_gen_obstruction
    (r : ℚ) (hr : 1 < r) (hnint : ¬ ∃ m : ℤ, r = (m : ℚ)) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E : K → Kˣ) (τ lam β γ : K),
      E 0 = 1 ∧ (∀ a b : K, E (a + b) = E a * E b) ∧ Function.Surjective E ∧
      Transcendental ℚ τ ∧ IsAlgebraic ℚ β ∧ ¬ (∃ q : ℚ, (q : K) = β) ∧ Transcendental ℚ γ ∧
      ((E lam : Kˣ) : K) = (r : K) ∧ ((E ((r : K) * lam) : Kˣ) : K) = β ∧
      ((E (β * lam) : Kˣ) : K) = γ ∧ ((E (γ * lam) : Kˣ) : K) = (2 : K) ∧
      SatisfiesAIL K E ∧ SatisfiesStructuralRank K E ∧
      SatisfiesStrongFourExpFull K E ∧ SatisfiesSharpSixExp K E ∧ SatisfiesStrongSixExp K E ∧
      AlgebraicIndependent ↥(algebraicClosure ℚ K) ![lam, γ] ∧
      (∀ M : Matrix (Fin 2) (Fin 2) K,
        (∀ i j, M i j ∈ missingGenSpan ↥(algebraicClosure ℚ K) lam γ) → M.det = 0 →
        ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun i : Fin 2 => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun j : Fin 2 => fun i => M i j)) ∧
      (∀ M : Matrix (Fin 2) (Fin 3) K,
        (∀ i j, M i j ∈ missingGenSpan ↥(algebraicClosure ℚ K) lam γ) →
        (∀ j₁ j₂ : Fin 3, M 0 j₁ * M 1 j₂ - M 0 j₂ * M 1 j₁ = 0) →
        ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun i : Fin 2 => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun j : Fin 3 => fun i => M i j)) := by
  obtain ⟨K, i1, i2, i3, i4, E, τ, lam, β, γ, h0, hadd, hsurj, hτ, hβ, hβirr, hγ,
    hE1, hE2, hE3, hE4, _, hAIL, hSR, h4F, hSh, hSt, hindQ, h22, h23⟩ :=
    lock1_t2_rat_tower_missing_gen_obstruction r hr hnint 2 le_rfl
  exact ⟨K, i1, i2, i3, i4, E, τ, lam, β, γ, h0, hadd, hsurj, hτ, hβ, hβirr, hγ,
    hE1, hE2, hE3, by simpa using hE4, hAIL, hSR, h4F, hSh, hSt, hindQ, h22, h23⟩

/-- **Unconditional `(AIL)` Instantiation for `2^(2^√2) = q`:**
In ANY algebraically closed char-0 exponential field `(K, E)` satisfying `SatisfiesAIL K E`
(in particular in `W5-B2`'s Lock-1 model and in `(ℂ, exp)` under `AIL`), if `E ℓ = 2`, `α^2 = 2`
(`α ∉ ℚ`), `E (α * ℓ) = γ`, and `E (γ * ℓ) = q ∈ ℚ`, then `γ` is transcendental, `![ℓ, γ]` IS
algebraically independent over `ℚ̄`, and NO rank-1 `2 × 2`, `2 × 3`, or `m × n` (`m, n ≥ 2`)
matrix over `missingGenSpan ℚ̄ ℓ γ` (`= span_ℚ̄ {1, ℓ, γ * ℓ}`) has `ℚ̄`-LI rows and `ℚ̄`-LI columns. -/
theorem lock1_two_pow_two_sqrt2_missing_gen_obstruction_of_ail
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {E : K → Kˣ}
    (h0 : E 0 = 1) (hadd : ∀ a b : K, E (a + b) = E a * E b) (hAIL : SatisfiesAIL K E)
    {ℓ α γ : K} (hEℓ : ((E ℓ : Kˣ) : K) = (2 : K))
    (hα_sq : α ^ (2 : ℕ) = (2 : K)) (hα_irr : ¬ ∃ q : ℚ, (q : K) = α)
    (hEα : ((E (α * ℓ) : Kˣ) : K) = γ)
    {q : ℚ} (hEq : ((E (γ * ℓ) : Kˣ) : K) = (q : K)) :
    Transcendental ℚ γ ∧
      AlgebraicIndependent ↥(algebraicClosure ℚ K) ![ℓ, γ] ∧
      LinearIndependent ↥(algebraicClosure ℚ K) (sixMonomials ℓ γ) ∧
      (∀ M : Matrix (Fin 2) (Fin 2) K,
        (∀ i j, M i j ∈ missingGenSpan ↥(algebraicClosure ℚ K) ℓ γ) → M.det = 0 →
        ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun i : Fin 2 => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun j : Fin 2 => fun i => M i j)) ∧
      (∀ M : Matrix (Fin 2) (Fin 3) K,
        (∀ i j, M i j ∈ missingGenSpan ↥(algebraicClosure ℚ K) ℓ γ) →
        (∀ j₁ j₂ : Fin 3, M 0 j₁ * M 1 j₂ - M 0 j₂ * M 1 j₁ = 0) →
        ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun i : Fin 2 => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun j : Fin 3 => fun i => M i j)) ∧
      (∀ (m n : ℕ), 2 ≤ m → 2 ≤ n → ∀ M : Matrix (Fin m) (Fin n) K,
        (∀ i j, M i j ∈ missingGenSpan ↥(algebraicClosure ℚ K) ℓ γ) →
        (∀ i₁ i₂ j₁ j₂, M i₁ j₁ * M i₂ j₂ - M i₁ j₂ * M i₂ j₁ = 0) →
        ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun i : Fin m => M i) ∨
          ¬ LinearIndependent ↥(algebraicClosure ℚ K) (fun j : Fin n => fun i => M i j)) := by
  have hℓ0 : ℓ ≠ 0 := by
    intro hz
    rw [hz, h0, Units.val_one] at hEℓ
    norm_num at hEℓ
  obtain ⟨_, _, hGS, _, _, _, _⟩ := fullSuite_of_satisfiesAIL hadd hAIL
  have hEℓ_alg : IsAlgebraic ℚ ((E ℓ : Kˣ) : K) := by
    rw [hEℓ]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := K) (2 : ℚ))
  have hα_alg : IsAlgebraic ℚ α :=
    IsAlgebraic.of_pow two_pos (by
      rw [hα_sq]
      simpa using (isAlgebraic_algebraMap (R := ℚ) (A := K) (2 : ℚ)))
  have hγ : Transcendental ℚ γ := by
    rw [← hEα]
    exact hGS ℓ α hℓ0 hEℓ_alg hα_alg hα_irr
  have hli : LinearIndependent ℚ ![ℓ, γ * ℓ] :=
    linIndep_lam_and_transcendental_mul hℓ0 hγ
  have hEq_alg : IsAlgebraic ℚ ((E (γ * ℓ) : Kˣ) : K) := by
    rw [hEq]
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := K) q)
  obtain ⟨hindQ, hsix, h22, h23, hmn⟩ :=
    ail_scaled_log_missing_gen_obstruction hAIL hli hEℓ_alg hEq_alg
  exact ⟨hγ, hindQ, hsix, h22, h23, hmn⟩

/-! ## Part 3: O3 Positive Controls & Hypothesis-Necessity Witness -/

/-- **O3 Positive Control 1 (`2 × 2`, Adding `τ` Unlocks Rank-1 Matrices):**
In `MvPolynomial (Fin 2) F`, the `2 × 2` matrix `M = ![![1, X₁], ![X₀, X₀ * X₁]]` over
`span_F {1, X₀, X₁, X₀ * X₁}` has `M.det = 0`, YET its rows are `F`-linearly independent AND its
columns are `F`-linearly independent! -/
theorem o3_full_span_allows_rank_one_with_li_rows_and_cols (F : Type*) [Field F] :
    let X0 : MvPolynomial (Fin 2) F := MvPolynomial.X 0
    let X1 : MvPolynomial (Fin 2) F := MvPolynomial.X 1
    let M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) F) := ![![1, X1], ![X0, X0 * X1]]
    (∀ i j : Fin 2, M i j ∈ Submodule.span F ({(1 : MvPolynomial (Fin 2) F), X0, X1, X0 * X1} : Set _)) ∧
      M.det = 0 ∧
      LinearIndependent F (fun i : Fin 2 => M i) ∧
      LinearIndependent F (fun j : Fin 2 => fun i => M i j) := by
  intro X0 X1 M
  have h10_ne : Finsupp.single (0 : Fin 2) 1 ≠ (0 : Fin 2 →₀ ℕ) := by
    intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
  have h01_ne : Finsupp.single (1 : Fin 2) 1 ≠ (0 : Fin 2 →₀ ℕ) := by
    intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> apply Submodule.subset_span
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · rw [Matrix.det_fin_two]
    simp [M]
    ring
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : MvPolynomial.C (c 0) + MvPolynomial.C (c 1) * X0 = 0 := by
      have hsum := congrFun hc 0
      simpa [M, Fin.sum_univ_two, Algebra.smul_def] using hsum
    have hc0 : c 0 = 0 := by
      have h := congrArg (fun p : MvPolynomial (Fin 2) F => p.coeff 0) h0
      simpa [X0, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        h10_ne] using h
    have hc1 : c 1 = 0 := by
      have h := congrArg (fun p : MvPolynomial (Fin 2) F => p.coeff (Finsupp.single 0 1)) h0
      simpa [X0, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        h10_ne.symm] using h
    intro i; fin_cases i
    · exact hc0
    · exact hc1
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : MvPolynomial.C (c 0) + MvPolynomial.C (c 1) * X1 = 0 := by
      have hsum := congrFun hc 0
      simpa [M, Fin.sum_univ_two, Algebra.smul_def] using hsum
    have hc0 : c 0 = 0 := by
      have h := congrArg (fun p : MvPolynomial (Fin 2) F => p.coeff 0) h0
      simpa [X1, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        h01_ne] using h
    have hc1 : c 1 = 0 := by
      have h := congrArg (fun p : MvPolynomial (Fin 2) F => p.coeff (Finsupp.single 1 1)) h0
      simpa [X1, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        h01_ne.symm] using h
    intro j; fin_cases j
    · exact hc0
    · exact hc1

/-- **O3 Positive Control 2 (`2 × 3` Roy Strong Six Exponentials Shape):**
In `MvPolynomial (Fin 2) F`, the `2 × 3` matrix `M = ![![1, X₀, X₁], ![X₀, X₀^2, X₀ * X₁]]`
(modeling `{e^(π^2), 2^(iπ)}`) has all `2 × 2` minors zero, YET its 2 rows AND its 3 columns are
both `F`-linearly independent once `X₀^2` and `X₁` are present! -/
theorem o3_roy_six_exp_span_allows_rank_one_with_li_rows_and_cols (F : Type*) [Field F] :
    let X0 : MvPolynomial (Fin 2) F := MvPolynomial.X 0
    let X1 : MvPolynomial (Fin 2) F := MvPolynomial.X 1
    let M : Matrix (Fin 2) (Fin 3) (MvPolynomial (Fin 2) F) :=
      ![![1, X0, X1], ![X0, X0 ^ 2, X0 * X1]]
    (∀ (i : Fin 2) (j : Fin 3),
        M i j ∈ Submodule.span F ({(1 : MvPolynomial (Fin 2) F), X0, X1, X0 ^ 2, X0 * X1} : Set _)) ∧
      (∀ j₁ j₂ : Fin 3, M 0 j₁ * M 1 j₂ - M 0 j₂ * M 1 j₁ = 0) ∧
      LinearIndependent F (fun i : Fin 2 => M i) ∧
      LinearIndependent F (fun j : Fin 3 => fun i => M i j) := by
  intro X0 X1 M
  have h10_ne : Finsupp.single (0 : Fin 2) 1 ≠ (0 : Fin 2 →₀ ℕ) := by
    intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
  have h01_ne : Finsupp.single (1 : Fin 2) 1 ≠ (0 : Fin 2 →₀ ℕ) := by
    intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
  have h10_01_ne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := by
    intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> apply Submodule.subset_span
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  · intro j₁ j₂
    fin_cases j₁ <;> fin_cases j₂ <;> simp [M] <;> ring
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : MvPolynomial.C (c 0) + MvPolynomial.C (c 1) * X0 = 0 := by
      have hsum := congrFun hc 0
      simpa [M, Fin.sum_univ_two, Algebra.smul_def] using hsum
    have hc0 : c 0 = 0 := by
      have h := congrArg (fun p : MvPolynomial (Fin 2) F => p.coeff 0) h0
      simpa [X0, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        h10_ne] using h
    have hc1 : c 1 = 0 := by
      have h := congrArg (fun p : MvPolynomial (Fin 2) F => p.coeff (Finsupp.single 0 1)) h0
      simpa [X0, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        h10_ne.symm] using h
    intro i; fin_cases i
    · exact hc0
    · exact hc1
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : MvPolynomial.C (c 0) + MvPolynomial.C (c 1) * X0 + MvPolynomial.C (c 2) * X1 = 0 := by
      have hsum := congrFun hc 0
      simpa [M, Fin.sum_univ_three, Algebra.smul_def, add_assoc] using hsum
    have hc0 : c 0 = 0 := by
      have h := congrArg (fun p : MvPolynomial (Fin 2) F => p.coeff 0) h0
      simpa [X0, X1, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        h10_ne, h01_ne] using h
    have hc1 : c 1 = 0 := by
      have h := congrArg (fun p : MvPolynomial (Fin 2) F => p.coeff (Finsupp.single 0 1)) h0
      simpa [X0, X1, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        h10_ne.symm, h10_01_ne.symm] using h
    have hc2 : c 2 = 0 := by
      have h := congrArg (fun p : MvPolynomial (Fin 2) F => p.coeff (Finsupp.single 1 1)) h0
      simpa [X0, X1, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        h01_ne.symm, h10_01_ne] using h
    intro j; fin_cases j
    · exact hc0
    · exact hc1
    · exact hc2

/-- **O3 Positive Control 3 (Arbitrary Algebraically Independent `(lam, tau)`):**
Whenever `AlgebraicIndependent F ![lam, tau]` in a commutative `F`-algebra `A`, BOTH the `2 × 2`
matrix `![![1, tau], ![lam, tau * lam]]` and the `2 × 3` matrix `![![1, lam, tau], ![lam, lam^2, tau * lam]]`
have vanishing `2 × 2` minors AND `F`-linearly independent rows AND `F`-linearly independent columns. -/
theorem o3_algIndep_full_span_allows_rank_one {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    {lam tau : A} (hind : AlgebraicIndependent F ![lam, tau]) :
    let M22 : Matrix (Fin 2) (Fin 2) A := ![![1, tau], ![lam, tau * lam]]
    let M23 : Matrix (Fin 2) (Fin 3) A := ![![1, lam, tau], ![lam, lam ^ 2, tau * lam]]
    (M22.det = 0 ∧
      LinearIndependent F (fun i : Fin 2 => M22 i) ∧
      LinearIndependent F (fun j : Fin 2 => fun i => M22 i j)) ∧
    ((∀ j₁ j₂ : Fin 3, M23 0 j₁ * M23 1 j₂ - M23 0 j₂ * M23 1 j₁ = 0) ∧
      LinearIndependent F (fun i : Fin 2 => M23 i) ∧
      LinearIndependent F (fun j : Fin 3 => fun i => M23 i j)) := by
  intro M22 M23
  let φ : MvPolynomial (Fin 2) F →ₗ[F] A := (MvPolynomial.aeval ![lam, tau]).toLinearMap
  have hφ_inj : Function.Injective φ := algebraicIndependent_iff_injective_aeval.mp hind
  obtain ⟨_, h22_det, h22_rows, h22_cols⟩ := o3_full_span_allows_rank_one_with_li_rows_and_cols F
  obtain ⟨_, h23_min, h23_rows, h23_cols⟩ := o3_roy_six_exp_span_allows_rank_one_with_li_rows_and_cols F
  have hmap22_rows : (fun i : Fin 2 => fun j : Fin 2 => φ (![![1, MvPolynomial.X 1], ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1]] i j)) =
      fun i => M22 i := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [φ, M22, mul_comm]
  have hmap22_cols : (fun j : Fin 2 => fun i : Fin 2 => φ (![![1, MvPolynomial.X 1], ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1]] i j)) =
      fun j i => M22 i j := by
    ext j i; fin_cases i <;> fin_cases j <;> simp [φ, M22, mul_comm]
  have hmap23_rows : (fun i : Fin 2 => fun j : Fin 3 => φ (![![1, MvPolynomial.X 0, MvPolynomial.X 1], ![MvPolynomial.X 0, MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1]] i j)) =
      fun i => M23 i := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [φ, M23, mul_comm]
  have hmap23_cols : (fun j : Fin 3 => fun i : Fin 2 => φ (![![1, MvPolynomial.X 0, MvPolynomial.X 1], ![MvPolynomial.X 0, MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1]] i j)) =
      fun j i => M23 i j := by
    ext j i; fin_cases i <;> fin_cases j <;> simp [φ, M23, mul_comm]
  let Φ2 : (Fin 2 → MvPolynomial (Fin 2) F) →ₗ[F] (Fin 2 → A) :=
    LinearMap.compLeft φ (Fin 2)
  have hΦ2_inj : Function.Injective Φ2 := fun u v huv => by
    funext j
    exact hφ_inj (congrFun huv j)
  let Φ3 : (Fin 3 → MvPolynomial (Fin 2) F) →ₗ[F] (Fin 3 → A) :=
    LinearMap.compLeft φ (Fin 3)
  have hΦ3_inj : Function.Injective Φ3 := fun u v huv => by
    funext j
    exact hφ_inj (congrFun huv j)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [Matrix.det_fin_two]; simp [M22]
  · rw [← hmap22_rows]
    exact h22_rows.map' Φ2 (LinearMap.ker_eq_bot.mpr hΦ2_inj)
  · rw [← hmap22_cols]
    exact h22_cols.map' Φ2 (LinearMap.ker_eq_bot.mpr hΦ2_inj)
  · intro j₁ j₂
    fin_cases j₁ <;> fin_cases j₂ <;> simp [M23] <;> ring
  · rw [← hmap23_rows]
    exact h23_rows.map' Φ3 (LinearMap.ker_eq_bot.mpr hΦ3_inj)
  · rw [← hmap23_cols]
    exact h23_cols.map' Φ2 (LinearMap.ker_eq_bot.mpr hΦ2_inj)

/-- **O3 Hypothesis-Necessity Witness (`sixMonomials` LI Necessary):**
In `Polynomial F` at `lam = tau = Polynomial.X`, `sixMonomials X X` is `F`-linearly dependent
(index 2 and index 3 are both `X^2`), and `M = ![![1, X], ![X, X^2]]` lies in
`missingGenSpan F X X`, has `M.det = 0`, and has BOTH `F`-LI rows and `F`-LI columns! -/
theorem o3_six_monomials_li_necessary (F : Type*) [Field F] :
    let X : Polynomial F := Polynomial.X
    let M : Matrix (Fin 2) (Fin 2) (Polynomial F) := ![![1, X], ![X, X ^ 2]]
    (∀ i j : Fin 2, M i j ∈ missingGenSpan F X X) ∧
      M.det = 0 ∧
      LinearIndependent F (fun i : Fin 2 => M i) ∧
      LinearIndependent F (fun j : Fin 2 => fun i => M i j) ∧
      ¬ LinearIndependent F (sixMonomials X X) := by
  intro X M
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · change X ^ 2 ∈ missingGenSpan F X X
      rw [sq]
      exact Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · rw [Matrix.det_fin_two]; simp [M]; ring
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : c 0 • (1 : Polynomial F) + c 1 • X = 0 := by
      have hsum := congrFun hc 0
      simpa [M, Fin.sum_univ_two] using hsum
    have hc0 : c 0 = 0 := by
      have h := congrArg (fun p : Polynomial F => p.coeff 0) h0
      simpa [X, Polynomial.coeff_one] using h
    have hc1 : c 1 = 0 := by
      have h := congrArg (fun p : Polynomial F => p.coeff 1) h0
      simpa [X, Polynomial.coeff_one] using h
    intro i; fin_cases i
    · exact hc0
    · exact hc1
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : c 0 • (1 : Polynomial F) + c 1 • X = 0 := by
      have hsum := congrFun hc 0
      simpa [M, Fin.sum_univ_two] using hsum
    have hc0 : c 0 = 0 := by
      have h := congrArg (fun p : Polynomial F => p.coeff 0) h0
      simpa [X, Polynomial.coeff_one] using h
    have hc1 : c 1 = 0 := by
      have h := congrArg (fun p : Polynomial F => p.coeff 1) h0
      simpa [X, Polynomial.coeff_one] using h
    intro j; fin_cases j
    · exact hc0
    · exact hc1
  · intro hli
    let c : Fin 6 → F := ![0, 0, 1, -1, 0, 0]
    have hsum : ∑ k : Fin 6, c k • sixMonomials X X k = 0 := by
      rw [Fin.sum_univ_six]
      simp [c, sixMonomials, sq]
    have hc2 := Fintype.linearIndependent_iff.mp hli c hsum 2
    simp [c] at hc2

end PiTower.Round8RoyMissingGeneratorObstruction
