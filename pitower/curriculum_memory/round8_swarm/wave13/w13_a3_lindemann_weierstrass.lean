import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.FloorPow
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Prod.Lex.Basic
import PiTower.Verified.HermiteLindemann
import PiTower.Verified.AsymmetricGelfondAndBarrierLw
import PiTower.Verified.BarrierSchanuelDefectAndEulerGs

/-!
# Round 8 Wave 13 (`w13_a3_lindemann_weierstrass`): Full Multi-Argument Lindemann–Weierstrass Theorem

Clean-room unconditional Lean 4 formalization of the full Lindemann–Weierstrass theorem
(standard foundations `{propext, Classical.choice, Quot.sound}` only):

## Headline Statements
- `lindemann_weierstrass_linIndep_qbar`: injective algebraic exponents give `ℚ̄`-linearly independent exponentials.
- `satisfiesLWOverQBar_complex`: `SatisfiesLWOverQBar ℂ complexExpUnit`.
- `satisfiesLW_complex`: `SatisfiesLW ℂ complexExpUnit` and `algebraicIndependent_exp_of_linearIndependent_isAlgebraic`.
- Corollaries & O3 controls: `trdeg_adjoin_exp_ge`, `algebraicIndependent_exp_one_sqrt2_sqrt3`,
  `o3_lw_fails_for_q_dependent_exponents`, and `o3_lw_fails_for_non_algebraic_exponents`.

## Architecture
1. **Section 1:** lexicographic sum lemma, denominator clearing, primitive-element representation,
   symmetric-polynomial lifting, and zero-root factorization.
2. **Section 2 (Stage Gate 1):** algebraic coefficient elimination (`ℚ̄` → `ℤ`).
3. **Section 3 (Stage Gate 2):** exponent symmetrization & `LindemannWeierstrass.exp_polynomial_approx`.
4. **Sections 4–5:** full Lindemann–Weierstrass theorems, transcendence degree, and O3 controls.
-/

namespace PiTower.Staging.W13A3LindemannWeierstrass

open scoped Polynomial Nat
open Polynomial Complex
open PiTower.AsymmetricGelfondAndBarrierLw
open PiTower.BarrierSchanuelDefectAndEulerGs

/-! ## Section 1: Lexicographic Ordering, Denominator Clearing & Primitive Elements -/

/-- If `u j ≤ v j` lexicographically on `(re, im)` for every `j : ι` and strictly `<` holds at
some `j₀ : ι`, then `∑ j, u j ≠ ∑ j, v j`. -/
private theorem sum_ne_of_lex_le_and_lt {ι : Type*} [Fintype ι] (u v : ι → ℂ)
    (hle : ∀ j : ι, toLex ((u j).re, (u j).im) ≤ toLex ((v j).re, (v j).im))
    {j₀ : ι} (hlt : toLex ((u j₀).re, (u j₀).im) < toLex ((v j₀).re, (v j₀).im)) :
    ∑ j : ι, u j ≠ ∑ j : ι, v j := by
  intro heq
  have hre_le : ∀ j : ι, (u j).re ≤ (v j).re := fun j => (Prod.Lex.le_iff'.mp (hle j)).1
  by_cases hre_lt : ∃ j₁ : ι, (u j₁).re < (v j₁).re
  · obtain ⟨j₁, hj₁⟩ := hre_lt
    have hsum : ∑ j : ι, (u j).re < ∑ j : ι, (v j).re :=
      Finset.sum_lt_sum (fun j _ => hre_le j) ⟨j₁, Finset.mem_univ j₁, hj₁⟩
    have hre_eq : (∑ j : ι, u j).re = (∑ j : ι, v j).re := congrArg Complex.re heq
    simp only [Complex.re_sum] at hre_eq
    linarith
  · push Not at hre_lt
    have hre_eq : ∀ j : ι, (u j).re = (v j).re := fun j => le_antisymm (hre_le j) (hre_lt j)
    have him_le : ∀ j : ι, (u j).im ≤ (v j).im := fun j =>
      (Prod.Lex.le_iff'.mp (hle j)).2 (hre_eq j)
    have him_lt : (u j₀).im < (v j₀).im := (Prod.Lex.lt_iff'.mp hlt).2 (hre_eq j₀)
    have hsum : ∑ j : ι, (u j).im < ∑ j : ι, (v j).im :=
      Finset.sum_lt_sum (fun j _ => him_le j) ⟨j₀, Finset.mem_univ j₀, him_lt⟩
    have him_eq : (∑ j : ι, u j).im = (∑ j : ι, v j).im := congrArg Complex.im heq
    simp only [Complex.im_sum] at him_eq
    linarith

/-- Dropping zero-coefficient terms from a vanishing complex sum preserves `= 0`. -/
private theorem sum_filter_mul_eq_zero {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    (h : ∑ i ∈ s, f i * g i = 0) :
    ∑ i ∈ s.filter (fun i => f i ≠ 0), f i * g i = 0 := by
  classical
  have h1 := Finset.sum_filter_add_sum_filter_not s (fun i => f i ≠ 0) (fun i => f i * g i)
  have h0 : ∑ i ∈ s.filter (fun i => ¬ f i ≠ 0), f i * g i = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [not_not.mp (Finset.mem_filter.mp hi).2]
  rw [h0, add_zero] at h1
  exact h1.trans h

/-- Enumerating `P.aroots ℂ` by `Fin (P.aroots ℂ).card` recovers `P.aroots ℂ`. -/
private theorem aroots_eq_map_fin (P : ℤ[X]) :
    (Finset.univ : Finset (Fin (P.aroots ℂ).card)).val.map
      (fun j : Fin (P.aroots ℂ).card => (P.aroots ℂ).toList.get ⟨j.1, by simp [j.2]⟩) =
    P.aroots ℂ := by
  have hcoe : (Finset.univ : Finset (Fin (P.aroots ℂ).card)).val =
      (List.finRange (P.aroots ℂ).card : Multiset (Fin (P.aroots ℂ).card)) := rfl
  rw [hcoe, Multiset.map_coe]
  conv_rhs => rw [← Multiset.coe_toList (P.aroots ℂ)]
  congr 1
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp

/-- Clear denominators of a rational polynomial `p : ℚ[X]` to `P : ℤ[X]` with `P = D * p` and
`D > 0`. -/
private theorem exists_int_poly_mul_rat_poly (p : ℚ[X]) :
    ∃ D : ℤ, 0 < D ∧ ∃ P : ℤ[X], P.map (algebraMap ℤ ℚ) = Polynomial.C (D : ℚ) * p := by
  let D : ℤ := ∏ n ∈ p.support, ((p.coeff n).den : ℤ)
  have hD_pos : (0 : ℤ) < D := Finset.prod_pos fun n _ => Nat.cast_pos.mpr (p.coeff n).pos
  let P : ℤ[X] := ∑ n ∈ p.support, Polynomial.monomial n
    ((p.coeff n).num * ∏ k ∈ p.support.erase n, ((p.coeff k).den : ℤ))
  refine ⟨D, hD_pos, P, ?_⟩
  rw [Polynomial.map_sum]
  conv_rhs => rw [Polynomial.as_sum_support p, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Polynomial.map_monomial, Polynomial.C_mul_monomial]
  congr 1
  simp only [eq_intCast, Int.cast_mul, Int.cast_prod, Int.cast_natCast]
  have hD_split : (D : ℚ) = ((p.coeff n).den : ℚ) *
      ∏ k ∈ p.support.erase n, ((p.coeff k).den : ℚ) := by
    simp only [D, Int.cast_prod, Int.cast_natCast]
    rw [← Finset.mul_prod_erase p.support (fun k => ((p.coeff k).den : ℚ)) hn]
  rw [hD_split, ← Rat.den_mul_eq_num (p.coeff n)]
  ring

/-- Clear denominators simultaneously across a finite family `f : ι → ℚ[X]` with a common positive
integer `D`. -/
private theorem exists_common_int_poly_mul_rat_poly {ι : Type*} [Fintype ι] (f : ι → ℚ[X]) :
    ∃ D : ℤ, 0 < D ∧ ∃ A : ι → ℤ[X],
      ∀ i : ι, (A i).map (algebraMap ℤ ℚ) = Polynomial.C (D : ℚ) * f i := by
  classical
  have h_each : ∀ i : ι, ∃ Dᵢ : ℤ, 0 < Dᵢ ∧
      ∃ Pᵢ : ℤ[X], Pᵢ.map (algebraMap ℤ ℚ) = Polynomial.C (Dᵢ : ℚ) * f i :=
    fun i => exists_int_poly_mul_rat_poly (f i)
  let Dᵢ : ι → ℤ := fun i => Classical.choose (h_each i)
  let Pᵢ : ι → ℤ[X] := fun i => Classical.choose (Classical.choose_spec (h_each i)).2
  have hPᵢ_eq : ∀ i : ι, (Pᵢ i).map (algebraMap ℤ ℚ) = Polynomial.C (Dᵢ i : ℚ) * f i :=
    fun i => Classical.choose_spec (Classical.choose_spec (h_each i)).2
  let D : ℤ := ∏ i : ι, Dᵢ i
  refine ⟨D, Finset.prod_pos fun i _ => (Classical.choose_spec (h_each i)).1,
    fun i => Polynomial.C (∏ j ∈ Finset.univ.erase i, Dᵢ j) * Pᵢ i, fun i => ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_C, hPᵢ_eq i]
  have hD_split : (D : ℚ) = (Dᵢ i : ℚ) * ∏ j ∈ Finset.univ.erase i, (Dᵢ j : ℚ) := by
    simp only [D, Int.cast_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => (Dᵢ j : ℚ)) (Finset.mem_univ i)]
  simp only [eq_intCast, Int.cast_prod]
  rw [hD_split, ← mul_assoc, ← map_mul]
  ring_nf

/-- If `θ` and `z` share the same minimal polynomial over `ℚ`, nonvanishing of an integer
polynomial at `θ` transfers to `z`. -/
private theorem aeval_ne_zero_of_minpoly_eq {θ z : ℂ} (hmin : minpoly ℚ θ = minpoly ℚ z)
    {q : ℤ[X]} (hq : Polynomial.aeval θ q ≠ 0) : Polynomial.aeval z q ≠ 0 := by
  intro hqz
  apply hq
  have hqz_rat : Polynomial.aeval z (q.map (algebraMap ℤ ℚ)) = 0 := by
    rwa [Polynomial.aeval_map_algebraMap]
  have hdvd : minpoly ℚ z ∣ q.map (algebraMap ℤ ℚ) := minpoly.dvd ℚ z hqz_rat
  rw [← hmin] at hdvd
  rcases hdvd with ⟨g, hg⟩
  have hq_rat : Polynomial.aeval θ (q.map (algebraMap ℤ ℚ)) = 0 := by
    rw [hg, map_mul, minpoly.aeval, zero_mul]
  rwa [Polynomial.aeval_map_algebraMap] at hq_rat

/-- Any finite tuple `v : ι → ℂ` of algebraic numbers lies in `ℚ(θ)` for a single algebraic
element `θ : ℂ` with clearing polynomial `P : ℤ[X]` whose complex roots all share `minpoly ℚ θ`. -/
private theorem exists_primitive_poly_repr {ι : Type*} [Fintype ι] (v : ι → ℂ)
    (halg : ∀ i : ι, IsAlgebraic ℚ (v i)) :
    ∃ (θ : ℂ) (P : ℤ[X]) (D : ℤ) (A : ι → ℤ[X]),
      IsIntegral ℚ θ ∧ P ≠ 0 ∧ Polynomial.aeval θ P = 0 ∧
      (∀ z ∈ P.aroots ℂ, minpoly ℚ θ = minpoly ℚ z) ∧
      0 < D ∧ (∀ i : ι, Polynomial.aeval θ (A i) = (D : ℂ) * v i) := by
  classical
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range v)
  have : Finite (Set.range v) := Set.finite_range v
  have : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact (halg i).isIntegral)
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  have : Algebra.IsSeparable ℚ K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨θ_K, hprim⟩ := Field.exists_primitive_element ℚ K
  let θ : ℂ := θ_K.1
  have hθ_int : IsIntegral ℚ θ :=
    ((Algebra.IsAlgebraic.isAlgebraic θ_K).algHom K.val).isIntegral
  have hv_mem : ∀ i : ι, ∃ fᵢ : ℚ[X], Polynomial.aeval θ fᵢ = v i := by
    intro i
    let vi_K : K := ⟨v i, IntermediateField.subset_adjoin ℚ (Set.range v) ⟨i, rfl⟩⟩
    have hvi_top : vi_K ∈ (⊤ : IntermediateField ℚ K) := trivial
    rw [← hprim] at hvi_top
    have hsub : (IntermediateField.adjoin ℚ {θ_K} : IntermediateField ℚ K).toSubalgebra =
        (Polynomial.aeval (R := ℚ) θ_K).range := by
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic θ_K), Algebra.adjoin_singleton_eq_range_aeval]
    have hvi_range : vi_K ∈ (Polynomial.aeval (R := ℚ) θ_K).range := by
      rw [← hsub]; exact hvi_top
    rcases hvi_range with ⟨fᵢ, hfᵢ⟩
    refine ⟨fᵢ, ?_⟩
    simpa [θ, vi_K, Polynomial.aeval_algHom_apply] using congrArg K.val hfᵢ
  let f : ι → ℚ[X] := fun i => Classical.choose (hv_mem i)
  have hf_spec : ∀ i : ι, Polynomial.aeval θ (f i) = v i :=
    fun i => Classical.choose_spec (hv_mem i)
  obtain ⟨D_P, hD_P_pos, P, hP_map⟩ := exists_int_poly_mul_rat_poly (minpoly ℚ θ)
  have hD_P_ne : (D_P : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_P_pos.ne'
  have hP_ne : P ≠ 0 := by
    intro h0
    have hmul0 : Polynomial.C (D_P : ℚ) * minpoly ℚ θ = 0 := by
      rw [← hP_map, h0, Polynomial.map_zero]
    rcases mul_eq_zero.mp hmul0 with hC | hmin0
    · exact hD_P_ne (Polynomial.C_eq_zero.mp hC)
    · exact minpoly.ne_zero hθ_int hmin0
  have hP_aeval : Polynomial.aeval θ P = 0 := by
    rw [← Polynomial.aeval_map_algebraMap ℚ, hP_map, map_mul, minpoly.aeval, mul_zero]
  have hP_roots_min : ∀ z ∈ P.aroots ℂ, minpoly ℚ θ = minpoly ℚ z := by
    intro z hz
    have hPz : Polynomial.aeval z P = 0 := (Polynomial.mem_aroots.mp hz).2
    rw [← Polynomial.aeval_map_algebraMap ℚ, hP_map, map_mul, Polynomial.aeval_C] at hPz
    have hD_P_C : (algebraMap ℚ ℂ) (D_P : ℚ) ≠ 0 := (algebraMap ℚ ℂ).injective.ne hD_P_ne
    exact (minpoly.eq_iff_aeval_minpoly_eq_zero hθ_int).mpr
      ((mul_eq_zero.mp hPz).resolve_left hD_P_C)
  obtain ⟨D, hD_pos, A, hA_eq⟩ := exists_common_int_poly_mul_rat_poly f
  refine ⟨θ, P, D, A, hθ_int, hP_ne, hP_aeval, hP_roots_min, hD_pos, fun i => ?_⟩
  rw [← Polynomial.aeval_map_algebraMap ℚ, hA_eq i, map_mul, Polynomial.aeval_C, hf_spec i]
  simp

/-- Any symmetric polynomial evaluated at `P.leadingCoeff * root_j` lies in `ℤ`. -/
private theorem exists_int_eq_aeval_smul_aroots (P : ℤ[X])
    (h : MvPolynomial (Fin (P.aroots ℂ).card) ℤ) (hh : h.IsSymmetric) :
    ∃ k : ℤ, (k : ℂ) = MvPolynomial.aeval
      (fun j : Fin (P.aroots ℂ).card =>
        (P.leadingCoeff : ℂ) * (P.aroots ℂ).toList.get ⟨j.1, by simp [j.2]⟩) h := by
  have hsplit : (P.map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
  have hmem := MvPolynomial.symmetricSubalgebra.aevalMultiset_map_aroots_mem_range_algebraMap
    (R := ℤ) (S := ℤ) (A := ℂ) (q := P) (p := ⟨h, hh⟩) hsplit
  have hmap_a : (P.aroots ℂ).map (P.leadingCoeff • ·) =
      (Finset.univ : Finset (Fin (P.aroots ℂ).card)).val.map
        (fun j : Fin (P.aroots ℂ).card =>
          (P.leadingCoeff : ℂ) * (P.aroots ℂ).toList.get ⟨j.1, by simp [j.2]⟩) := by
    conv_lhs => rw [← aroots_eq_map_fin P]
    rw [Multiset.map_map]
    simp [zsmul_eq_mul]
  rw [hmap_a, MvPolynomial.symmetricSubalgebra.aevalMultiset_map] at hmem
  rcases hmem with ⟨k, hk⟩
  exact ⟨k, hk⟩

/-- Uniformly scaled family `a ^ (N - deg A_k) * A_k.scaleRoots a`. -/
private noncomputable def scaledFamily {r : ℕ} (a : ℤ) (A : Fin r → ℤ[X]) : Fin r → ℤ[X] :=
  let N := (Finset.univ : Finset (Fin r)).sup fun k => (A k).natDegree
  fun k => Polynomial.C (a ^ (N - (A k).natDegree)) * (A k).scaleRoots a

/-- Evaluating `scaledFamily a A k` at `a * x` equals `a ^ N * A_k(x)`. -/
private theorem scaledFamily_aeval_mul {r : ℕ} (a : ℤ) (A : Fin r → ℤ[X]) (k : Fin r) (x : ℂ) :
    Polynomial.aeval ((a : ℂ) * x) (scaledFamily a A k) =
      (a : ℂ) ^ ((Finset.univ : Finset (Fin r)).sup fun i => (A i).natDegree) *
        Polynomial.aeval x (A k) := by
  let N := (Finset.univ : Finset (Fin r)).sup fun i => (A i).natDegree
  have hdeg : (A k).natDegree ≤ N :=
    Finset.le_sup (f := fun i => (A i).natDegree) (Finset.mem_univ k)
  change Polynomial.aeval ((a : ℂ) * x)
      (Polynomial.C (a ^ (N - (A k).natDegree)) * (A k).scaleRoots a) =
    (a : ℂ) ^ N * Polynomial.aeval x (A k)
  rw [map_mul, Polynomial.aeval_C, show (a : ℂ) * x = a • x from (zsmul_eq_mul x a).symm,
    Polynomial.scaleRoots_aeval_smul]
  simp only [eq_intCast, Int.cast_pow, zsmul_eq_mul, ← mul_assoc, ← pow_add]
  rw [Nat.sub_add_cancel hdeg]

/-- Symbolic linear combination `∑ j, (scaledFamily a A (f j))(X_j)` in `MvPolynomial (Fin d) ℤ`. -/
private noncomputable def betaPoly {d r : ℕ} (a : ℤ) (A : Fin r → ℤ[X])
    (f : Fin d → Fin r) : MvPolynomial (Fin d) ℤ :=
  ∑ j : Fin d, Polynomial.aeval (MvPolynomial.X j) (scaledFamily a A (f j))

private theorem rename_betaPoly {d r : ℕ} (a : ℤ) (A : Fin r → ℤ[X])
    (e : Equiv.Perm (Fin d)) (f : Fin d → Fin r) :
    (MvPolynomial.rename (R := ℤ) (e : Fin d → Fin d)) (betaPoly a A f) =
      betaPoly a A (fun j => f (e.symm j)) := by
  simp only [betaPoly, map_sum]
  have hfac : ∀ j : Fin d,
      (MvPolynomial.rename (R := ℤ) (e : Fin d → Fin d))
        (Polynomial.aeval (MvPolynomial.X j) (scaledFamily a A (f j))) =
      Polynomial.aeval (MvPolynomial.X (e j)) (scaledFamily a A (f j)) := by
    intro j
    rw [← Polynomial.aeval_algHom_apply (MvPolynomial.rename (R := ℤ) (e : Fin d → Fin d)),
      MvPolynomial.rename_X]
  simp_rw [hfac]
  rw [← Equiv.sum_comp e.symm
    (fun j : Fin d => Polynomial.aeval (MvPolynomial.X (e j)) (scaledFamily a A (f j)))]
  exact Finset.sum_congr rfl fun j _ => by simp

private theorem aeval_betaPoly {d r : ℕ} (a D : ℤ) (hD : (D : ℂ) ≠ 0) (A : Fin r → ℤ[X])
    (θv : Fin d → ℂ) (f : Fin d → Fin r) :
    MvPolynomial.aeval (fun j : Fin d => (a : ℂ) * θv j) (betaPoly a A f) =
      ((D * a ^ ((Finset.univ : Finset (Fin r)).sup fun i => (A i).natDegree) : ℤ) : ℂ) *
        ∑ j : Fin d, Polynomial.aeval (θv j) (A (f j)) / (D : ℂ) := by
  simp only [betaPoly, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Polynomial.aeval_algHom_apply (MvPolynomial.aeval fun k : Fin d => (a : ℂ) * θv k),
    MvPolynomial.aeval_X, scaledFamily_aeval_mul]
  simp only [Int.cast_mul, Int.cast_pow]
  field_simp [hD]

/-- Factor out all powers of `X` from a nonzero `Q : ℤ[X]` to obtain `f ≠ 0` with `f.eval 0 ≠ 0`
retaining all nonzero complex roots of `Q`. -/
private theorem factor_out_zero_roots (Q : ℤ[X]) (hQ : Q ≠ 0) :
    ∃ f : ℤ[X], f ≠ 0 ∧ f.eval 0 ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 → z ∈ Q.aroots ℂ → z ∈ f.aroots ℂ := by
  let r₀ : ℕ := Q.rootMultiplicity 0
  obtain ⟨f, hf_eq⟩ : (Polynomial.X : ℤ[X]) ^ r₀ ∣ Q := by
    have hd := Polynomial.pow_rootMultiplicity_dvd Q 0
    rwa [Polynomial.C_0, sub_zero] at hd
  have hf_ne : f ≠ 0 := fun h0 => hQ (by simp [hf_eq, h0])
  have hf_eval0 : f.eval 0 ≠ 0 := by
    intro h0
    have hXdvd : (Polynomial.X : ℤ[X]) ∣ f := by
      have h1 := Polynomial.dvd_iff_isRoot.mpr h0
      rwa [Polynomial.C_0, sub_zero] at h1
    rcases hXdvd with ⟨g, rfl⟩
    have hdvd : (Polynomial.X - Polynomial.C (0 : ℤ)) ^ (r₀ + 1) ∣ Q := by
      rw [Polynomial.C_0, sub_zero]
      exact ⟨g, by rw [hf_eq, pow_succ, mul_assoc]⟩
    have hle := (Polynomial.le_rootMultiplicity_iff hQ).mpr hdvd
    omega
  have hQ_roots_split : Q.aroots ℂ = Multiset.replicate r₀ (0 : ℂ) + f.aroots ℂ := by
    rw [Polynomial.aroots_def, hf_eq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
    have hmul_ne : (Polynomial.X : ℂ[X]) ^ r₀ * f.map (algebraMap ℤ ℂ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
        ((Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℂ) Int.cast_injective).mpr hf_ne)
    rw [Polynomial.roots_mul hmul_ne, Polynomial.roots_X_pow]
    simp [Multiset.nsmul_singleton, Polynomial.aroots_def]
  refine ⟨f, hf_ne, hf_eval0, fun z hzne hzQ => ?_⟩
  rw [hQ_roots_split, Multiset.mem_add] at hzQ
  exact hzQ.resolve_left (fun hrep => hzne (Multiset.eq_of_mem_replicate hrep))

/-! ## Section 2: Stage Gate 1 — Algebraic Coefficient Elimination (`ℚ̄` → `ℤ`) -/

/-- **Stage Gate 1 (Algebraic Coefficient Elimination):**
Given a nontrivial `ℚ̄`-linear relation `∑ i, c_i * exp (α_i) = 0` with distinct algebraic
exponents `α_i` and nonzero algebraic coefficients `c_i`, multiplying over all conjugates of a
primitive generator of `ℚ(c₁, ..., c_m)` produces a nontrivial `ℤ`-linear relation
`∑ k, b_k * exp (γ_k) = 0` with distinct algebraic exponents `γ_k` and nonzero integers `b_k`. -/
theorem exists_int_exp_relation_of_qbar_exp_relation {m : ℕ} (hm : 0 < m)
    (α c : Fin m → ℂ) (hα_inj : Function.Injective α)
    (hα_alg : ∀ i : Fin m, IsAlgebraic ℚ (α i))
    (hc_alg : ∀ i : Fin m, IsAlgebraic ℚ (c i))
    (hc_ne : ∀ i : Fin m, c i ≠ 0)
    (hrel : ∑ i : Fin m, c i * Complex.exp (α i) = 0) :
    ∃ (r : ℕ) (_ : 0 < r) (b : Fin r → ℤ) (γ : Fin r → ℂ),
      Function.Injective γ ∧ (∀ k : Fin r, IsAlgebraic ℚ (γ k)) ∧
      (∀ k : Fin r, b k ≠ 0) ∧ ∑ k : Fin r, (b k : ℂ) * Complex.exp (γ k) = 0 := by
  classical
  obtain ⟨θ, P, D, C, _, hP_ne, hP_aeval, hP_roots_min, hD_pos, hC_eval⟩ :=
    exists_primitive_poly_repr c hc_alg
  have hD_ne_C : (D : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hD_pos.ne'
  let d := (P.aroots ℂ).card
  let σ := Fin d
  let θv : σ → ℂ := fun j => (P.aroots ℂ).toList.get ⟨j.1, by simp [d, j.2]⟩
  have hθ_in_map : θ ∈ (Finset.univ : Finset σ).val.map θv := by
    rw [aroots_eq_map_fin P]
    exact (Polynomial.mem_aroots).mpr ⟨hP_ne, hP_aeval⟩
  obtain ⟨j₀, _, hj₀⟩ := Multiset.mem_map.mp hθ_in_map
  have hC_θ_ne : ∀ i : Fin m, Polynomial.aeval θ (C i) ≠ 0 := fun i => by
    rw [hC_eval i]; exact mul_ne_zero hD_ne_C (hc_ne i)
  have hC_θv_ne : ∀ (j : σ) (i : Fin m), Polynomial.aeval (θv j) (C i) ≠ 0 := by
    intro j i
    have hj_mem : θv j ∈ P.aroots ℂ := by
      rw [← aroots_eq_map_fin P]
      exact Multiset.mem_map.mpr ⟨j, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    exact aeval_ne_zero_of_minpoly_eq (hP_roots_min (θv j) hj_mem) (hC_θ_ne i)
  have hprod_zero :
      ∏ j : σ, (∑ i : Fin m, Polynomial.aeval (θv j) (C i) * Complex.exp (α i)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    simp_rw [hj₀, hC_eval, mul_assoc, ← Finset.mul_sum, hrel, mul_zero]
  let F := σ → Fin m
  let β : F → ℂ := fun f => ∑ j : σ, α (f j)
  let W : F → ℂ := fun f => ∏ j : σ, Polynomial.aeval (θv j) (C (f j))
  have hexpand : ∑ f : F, W f * Complex.exp (β f) = 0 := by
    rw [Fintype.prod_sum] at hprod_zero
    rw [← hprod_zero]
    exact Finset.sum_congr rfl fun f _ => by
      simp only [W, β, Complex.exp_sum, ← Finset.prod_mul_distrib]
  let S : Finset ℂ := (Finset.univ : Finset F).image β
  let B_C : ℂ → ℂ := fun γ => ∑ f ∈ (Finset.univ : Finset F).filter (fun f => β f = γ), W f
  have hgroup : ∑ γ ∈ S, B_C γ * Complex.exp γ = 0 := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (fun f (_ : f ∈ (Finset.univ : Finset F)) => Finset.mem_image_of_mem β (Finset.mem_univ f))
      (fun f => W f * Complex.exp (β f))
    rw [hexpand] at hfib
    rw [← hfib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [B_C, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.mp hf).2]
  let a : ℤ := P.leadingCoeff
  have ha_ne_C : (a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP_ne)
  let N : ℕ := (Finset.univ : Finset (Fin m)).sup (fun i => (C i).natDegree)
  let H : ℂ → MvPolynomial σ ℤ := fun γ =>
    ∑ f ∈ (Finset.univ : Finset F).filter (fun f => β f = γ),
      ∏ j : σ, Polynomial.aeval (MvPolynomial.X j) (scaledFamily a C (f j))
  have hH_symm : ∀ γ : ℂ, (H γ).IsSymmetric := by
    intro γ e
    let permF : F ≃ F :=
      { toFun := fun f j => f (e.symm j)
        invFun := fun f j => f (e j)
        left_inv := fun f => by funext j; simp
        right_inv := fun f => by funext j; simp }
    have hβ_perm : ∀ f : F, β (permF f) = β f := fun f =>
      Equiv.sum_comp e.symm (fun j : σ => α (f j))
    have hterm : ∀ f : F,
        (MvPolynomial.rename (R := ℤ) (e : σ → σ))
          (∏ j : σ, Polynomial.aeval (MvPolynomial.X j) (scaledFamily a C (f j))) =
        ∏ j : σ, Polynomial.aeval (MvPolynomial.X j) (scaledFamily a C (permF f j)) := by
      intro f
      rw [map_prod]
      have hfac : ∀ j : σ,
          (MvPolynomial.rename (R := ℤ) (e : σ → σ))
            (Polynomial.aeval (MvPolynomial.X j) (scaledFamily a C (f j))) =
          Polynomial.aeval (MvPolynomial.X (e j)) (scaledFamily a C (f j)) := by
        intro j
        rw [← Polynomial.aeval_algHom_apply (MvPolynomial.rename (R := ℤ) (e : σ → σ)),
          MvPolynomial.rename_X]
      simp_rw [hfac]
      rw [← Equiv.prod_comp e.symm
        (fun j : σ => Polynomial.aeval (MvPolynomial.X (e j)) (scaledFamily a C (f j)))]
      exact Finset.prod_congr rfl fun j _ => by simp [permF]
    calc (MvPolynomial.rename (R := ℤ) (e : σ → σ)) (H γ)
        = ∑ f ∈ (Finset.univ : Finset F).filter (fun f => β f = γ),
            ∏ j : σ, Polynomial.aeval (MvPolynomial.X j) (scaledFamily a C (permF f j)) := by
          simp only [H, map_sum]; exact Finset.sum_congr rfl fun f _ => hterm f
      _ = H γ := by
          dsimp only [H]
          refine Finset.sum_equiv permF (fun f => by simp [hβ_perm f]) ?_
          intro f _
          rfl
  have hH_eval : ∀ γ : ℂ,
      MvPolynomial.aeval (fun j : σ => (a : ℂ) * θv j) (H γ) = (a : ℂ) ^ (d * N) * B_C γ := by
    intro γ
    simp only [H, B_C, map_sum, map_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hprod_eval :
        (∏ j : σ, MvPolynomial.aeval (R := ℤ) (fun k : σ => (a : ℂ) * θv k)
          (Polynomial.aeval (MvPolynomial.X j : MvPolynomial σ ℤ) (scaledFamily a C (f j)))) =
        ∏ j : σ, ((a : ℂ) ^ N * Polynomial.aeval (θv j) (C (f j))) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Polynomial.aeval_algHom_apply (MvPolynomial.aeval (R := ℤ) fun k : σ => (a : ℂ) * θv k),
        MvPolynomial.aeval_X, scaledFamily_aeval_mul]
    rw [hprod_eval, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul, mul_comm N d]
  have hb_int_ex : ∀ γ : ℂ, ∃ b : ℤ, (b : ℂ) = (a : ℂ) ^ (d * N) * B_C γ := fun γ =>
    let ⟨b, hb⟩ := exists_int_eq_aeval_smul_aroots P (H γ) (hH_symm γ)
    ⟨b, hb.trans (hH_eval γ)⟩
  let b_int : ℂ → ℤ := fun γ => Classical.choose (hb_int_ex γ)
  have hb_int_eq : ∀ γ : ℂ, (b_int γ : ℂ) = (a : ℂ) ^ (d * N) * B_C γ :=
    fun γ => Classical.choose_spec (hb_int_ex γ)
  have hsum_int : ∑ γ ∈ S, (b_int γ : ℂ) * Complex.exp γ = 0 := by
    have hmul : (a : ℂ) ^ (d * N) * ∑ γ ∈ S, B_C γ * Complex.exp γ = 0 := by rw [hgroup, mul_zero]
    rw [Finset.mul_sum] at hmul; rw [← hmul]
    exact Finset.sum_congr rfl fun γ _ => by rw [hb_int_eq γ]; ring
  obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
    (fun i => toLex ((α i).re, (α i).im)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let f_max : F := fun _ => i_max
  let γ_max : ℂ := β f_max
  have hf_max_unique : ∀ f : F, β f = γ_max → f = f_max := by
    intro f hβ
    by_contra hne_f
    obtain ⟨j₁, hj₁⟩ : ∃ j₁ : σ, f j₁ ≠ f_max j₁ := by
      by_contra hall; push Not at hall; exact hne_f (funext hall)
    have hle : ∀ j : σ,
        toLex ((α (f j)).re, (α (f j)).im) ≤ toLex ((α (f_max j)).re, (α (f_max j)).im) :=
      fun j => hi_max (f j) (Finset.mem_univ _)
    have hne_lex :
        toLex ((α (f j₁)).re, (α (f j₁)).im) ≠ toLex ((α (f_max j₁)).re, (α (f_max j₁)).im) :=
      fun heq => hj₁ (hα_inj (Complex.ext (congrArg (fun x => (ofLex x).1) heq)
        (congrArg (fun x => (ofLex x).2) heq)))
    exact sum_ne_of_lex_le_and_lt (fun j => α (f j)) (fun j => α (f_max j)) hle
      (lt_of_le_of_ne (hle j₁) hne_lex) hβ
  have hB_γmax_ne : B_C γ_max ≠ 0 := by
    have hfilt : (Finset.univ : Finset F).filter (fun f => β f = γ_max) = {f_max} := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨hf_max_unique f, fun h => by rw [h]⟩
    rw [show B_C γ_max = W f_max by simp [B_C, hfilt]]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hC_θv_ne j (f_max j)
  have hb_γmax_ne : b_int γ_max ≠ 0 := by
    intro h0
    have hC0 : (b_int γ_max : ℂ) = 0 := by simp [h0]
    rw [hb_int_eq γ_max] at hC0
    exact (mul_eq_zero.mp hC0).elim (pow_ne_zero (d * N) ha_ne_C) hB_γmax_ne
  let S' : Finset ℂ := S.filter (fun γ => b_int γ ≠ 0)
  have hγmax_S' : γ_max ∈ S' :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem β (Finset.mem_univ f_max), hb_γmax_ne⟩
  let e : Fin S'.card ≃ ↥S' := (Fintype.equivFinOfCardEq (Fintype.card_coe S')).symm
  refine ⟨S'.card, Finset.card_pos.mpr ⟨γ_max, hγmax_S'⟩, fun k => b_int (e k).1,
    fun k => (e k).1, fun _ _ h => e.injective (Subtype.ext h), ?_,
    fun k => (Finset.mem_filter.mp (e k).2).2, ?_⟩
  · intro k
    obtain ⟨f, _, hf⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (e k).2).1
    dsimp only
    rw [← hf, ← mem_algebraicClosure_iff]
    exact sum_mem fun j _ => mem_algebraicClosure_iff.mpr (hα_alg (f j))
  · have hfilt_sum : ∑ γ ∈ S', (b_int γ : ℂ) * Complex.exp γ = 0 := by
      rw [show S' = S.filter (fun γ => (b_int γ : ℂ) ≠ 0) from by ext γ; simp [S']]
      exact sum_filter_mul_eq_zero S (fun γ => (b_int γ : ℂ)) Complex.exp hsum_int
    rw [← hfilt_sum, ← Finset.sum_coe_sort S']
    exact Equiv.sum_comp e (fun x : ↥S' => (b_int x.1 : ℂ) * Complex.exp x.1)

/-! ## Section 3: Stage Gate 2 — Exponent Symmetrization & Analytical Contradiction -/

/-- Construct a nonzero integer polynomial `Q : ℤ[X]` whose complex root multiset is all
differences `β p.1 - β p.2` of conjugate exponent sums. -/
private theorem exists_general_diff_poly (P : ℤ[X]) (hP : P ≠ 0) (D : ℤ) (hD : 0 < D)
    (r : ℕ) (A : Fin r → ℤ[X]) :
    let d := (P.aroots ℂ).card
    let σ := Fin d
    let θv : σ → ℂ := fun j => (P.aroots ℂ).toList.get ⟨j.1, by simp [d, j.2]⟩
    let γv : σ → Fin r → ℂ := fun j k => Polynomial.aeval (θv j) (A k) / (D : ℂ)
    let F := σ → Fin r
    let β : F → ℂ := fun f => ∑ j : σ, γv j (f j)
    ∃ Q : ℤ[X], Q ≠ 0 ∧
      Q.aroots ℂ = (Finset.univ : Finset (F × F)).val.map (fun p => β p.1 - β p.2) := by
  classical
  let d := (P.aroots ℂ).card
  let σ := Fin d
  let θv : σ → ℂ := fun j => (P.aroots ℂ).toList.get ⟨j.1, by simp [d, j.2]⟩
  let γv : σ → Fin r → ℂ := fun j k => Polynomial.aeval (θv j) (A k) / (D : ℂ)
  let F := σ → Fin r
  let β : F → ℂ := fun f => ∑ j : σ, γv j (f j)
  let a : ℤ := P.leadingCoeff
  let N : ℕ := (Finset.univ : Finset (Fin r)).sup (fun k => (A k).natDegree)
  let B : ℤ := D * a ^ N
  have hB_ne : B ≠ 0 := mul_ne_zero hD.ne' (pow_ne_zero N (Polynomial.leadingCoeff_ne_zero.mpr hP))
  have hB_ne_C : (B : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hB_ne
  have hD_ne_C : (D : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hD.ne'
  let Ψ : (MvPolynomial σ ℤ)[X] :=
    ∏ p : F × F, (Polynomial.X - Polynomial.C (betaPoly a A p.1 - betaPoly a A p.2))
  have hΨ_symm : ∀ j : ℕ, (Ψ.coeff j).IsSymmetric := by
    intro j e
    let permF : F ≃ F :=
      { toFun := fun f i => f (e.symm i), invFun := fun f i => f (e i)
        left_inv := fun f => by funext i; simp, right_inv := fun f => by funext i; simp }
    let permFF : (F × F) ≃ (F × F) := Equiv.prodCongr permF permF
    have hmap : Ψ.map (MvPolynomial.rename (R := ℤ) (e : σ → σ)).toRingHom = Ψ := by
      simp only [Ψ, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      have hterm : ∀ p : F × F, ((Polynomial.X : (MvPolynomial σ ℤ)[X]) -
            Polynomial.C ((MvPolynomial.rename (R := ℤ) (e : σ → σ)).toRingHom
              (betaPoly a A p.1 - betaPoly a A p.2))) =
          ((Polynomial.X : (MvPolynomial σ ℤ)[X]) -
            Polynomial.C (betaPoly a A (permFF p).1 - betaPoly a A (permFF p).2)) := by
        intro p
        have hsub : (MvPolynomial.rename (R := ℤ) (e : σ → σ))
            (betaPoly a A p.1 - betaPoly a A p.2) =
            betaPoly a A (permFF p).1 - betaPoly a A (permFF p).2 := by
          rw [map_sub, rename_betaPoly, rename_betaPoly]; rfl
        exact congrArg (fun x => Polynomial.X - Polynomial.C x) hsub
      simp_rw [hterm]
      exact Equiv.prod_comp permFF
        (fun p : F × F => Polynomial.X - Polynomial.C (betaPoly a A p.1 - betaPoly a A p.2))
    simpa [Polynomial.coeff_map] using congrArg (fun p => p.coeff j) hmap
  let evalHom : MvPolynomial σ ℤ →+* ℂ :=
    (MvPolynomial.aeval (fun i : σ => (a : ℂ) * θv i)).toRingHom
  let R_C : ℂ[X] := Ψ.map evalHom
  have hR_C_eq :
      R_C = ∏ p : F × F, (Polynomial.X - Polynomial.C ((B : ℂ) * (β p.1 - β p.2))) := by
    simp only [R_C, Ψ, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine Finset.prod_congr rfl fun p _ => congrArg (fun x => Polynomial.X - Polynomial.C x) ?_
    change evalHom (betaPoly a A p.1 - betaPoly a A p.2) = (B : ℂ) * (β p.1 - β p.2)
    rw [map_sub]; dsimp only [evalHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [aeval_betaPoly a D hD_ne_C A θv p.1, aeval_betaPoly a D hD_ne_C A θv p.2, ← mul_sub]
  have hR_coeff_int : ∀ j : ℕ, ∃ c : ℤ, (c : ℂ) = R_C.coeff j := by
    intro j
    obtain ⟨c, hc⟩ := exists_int_eq_aeval_smul_aroots P (Ψ.coeff j) (hΨ_symm j)
    refine ⟨c, hc.trans ?_⟩
    simp only [R_C, Polynomial.coeff_map, evalHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rfl
  let R : ℤ[X] := ∑ j ∈ Finset.range (R_C.natDegree + 1),
    Polynomial.monomial j (Classical.choose (hR_coeff_int j))
  have hR_map : R.map (algebraMap ℤ ℂ) = R_C := by
    rw [Polynomial.map_sum]; conv_rhs => rw [Polynomial.as_sum_range R_C]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Polynomial.map_monomial]
      exact congrArg (Polynomial.monomial j) (Classical.choose_spec (hR_coeff_int j))
  let Q : ℤ[X] := R.comp (Polynomial.C B * Polynomial.X)
  have hQ_map : Q.map (algebraMap ℤ ℂ) =
      Polynomial.C ((B : ℂ) ^ Fintype.card (F × F)) *
        ∏ p : F × F, (Polynomial.X - Polynomial.C (β p.1 - β p.2)) := by
    rw [show Q.map (algebraMap ℤ ℂ) =
        (R.map (algebraMap ℤ ℂ)).comp (Polynomial.C (B : ℂ) * Polynomial.X) by
      simp [Q, Polynomial.map_comp], hR_map, hR_C_eq, Polynomial.prod_comp]
    have hfac : ∀ p : F × F, (Polynomial.X - Polynomial.C ((B : ℂ) * (β p.1 - β p.2))).comp
          (Polynomial.C (B : ℂ) * Polynomial.X) =
        Polynomial.C (B : ℂ) * (Polynomial.X - Polynomial.C (β p.1 - β p.2)) := fun p => by
      simp [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub]
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← map_pow]
  have hQ_map_ne : Q.map (algebraMap ℤ ℂ) ≠ 0 := by
    rw [hQ_map]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero _ hB_ne_C))
      (Finset.prod_ne_zero_iff.mpr fun p _ => Polynomial.X_sub_C_ne_zero _)
  refine ⟨Q, fun h0 => hQ_map_ne (by simp [h0]), ?_⟩
  rw [Polynomial.aroots_def, hQ_map, Polynomial.roots_C_mul _ (pow_ne_zero _ hB_ne_C),
    Polynomial.roots_prod _ Finset.univ
      (Finset.prod_ne_zero_iff.mpr fun p _ => Polynomial.X_sub_C_ne_zero _)]
  simp_rw [Polynomial.roots_X_sub_C]; simp only [Multiset.bind_singleton]; rfl

/-- Symmetry helper for Stage 2: summing `C (w q.1 * w q.2) * g(betaPoly q.1 - betaPoly q.2)`
over `F × F` yields a symmetric polynomial in `MvPolynomial (Fin d) ℤ`. -/
private theorem isSymmetric_sum_mul_aeval_sub {d r : ℕ} (a : ℤ) (A : Fin r → ℤ[X])
    (b : Fin r → ℤ) (g : ℤ[X]) :
    (∑ q : (Fin d → Fin r) × (Fin d → Fin r),
      MvPolynomial.C ((∏ j : Fin d, b (q.1 j)) * (∏ j : Fin d, b (q.2 j))) *
        Polynomial.aeval (betaPoly a A q.1 - betaPoly a A q.2) g).IsSymmetric := by
  intro e
  let F := Fin d → Fin r
  let w : F → ℤ := fun f => ∏ j : Fin d, b (f j)
  let permF : F ≃ F :=
    { toFun := fun f i => f (e.symm i), invFun := fun f i => f (e i)
      left_inv := fun f => by funext i; simp, right_inv := fun f => by funext i; simp }
  let permFF : (F × F) ≃ (F × F) := Equiv.prodCongr permF permF
  have hw_perm : ∀ f : F, w (permF f) = w f := fun f =>
    Equiv.prod_comp e.symm (fun i : Fin d => b (f i))
  have hterm : ∀ q : F × F, (MvPolynomial.rename (R := ℤ) (e : Fin d → Fin d))
        (MvPolynomial.C (w q.1 * w q.2) *
          Polynomial.aeval (betaPoly a A q.1 - betaPoly a A q.2) g) =
      MvPolynomial.C (w (permFF q).1 * w (permFF q).2) *
        Polynomial.aeval (betaPoly a A (permFF q).1 - betaPoly a A (permFF q).2) g := by
    rintro ⟨q1, q2⟩
    rw [map_mul, MvPolynomial.rename_C,
      ← Polynomial.aeval_algHom_apply (MvPolynomial.rename (R := ℤ) (e : Fin d → Fin d)),
      map_sub, rename_betaPoly, rename_betaPoly]
    rw [show w q1 * w q2 = w (permF q1) * w (permF q2) by rw [hw_perm q1, hw_perm q2]]
    rfl
  rw [map_sum]
  calc _ = ∑ q : F × F, MvPolynomial.C (w (permFF q).1 * w (permFF q).2) *
          Polynomial.aeval (betaPoly a A (permFF q).1 - betaPoly a A (permFF q).2) g :=
        Finset.sum_congr rfl fun q _ => hterm q
    _ = _ := Equiv.sum_comp permFF (fun q : F × F => MvPolynomial.C (w q.1 * w q.2) *
          Polynomial.aeval (betaPoly a A q.1 - betaPoly a A q.2) g)

/-- **Stage Gate 2 (No Nonzero Integer Exponential Relation):**
There is no nonempty finite relation `∑ k, b_k * exp (γ_k) = 0` with `b_k ∈ ℤ \ {0}` and
distinct algebraic exponents `γ_k : ℂ`. -/
theorem no_int_exp_relation {r : ℕ} (hr : 0 < r) (b : Fin r → ℤ) (γ : Fin r → ℂ)
    (hγ_inj : Function.Injective γ) (hγ_alg : ∀ k : Fin r, IsAlgebraic ℚ (γ k))
    (hb_ne : ∀ k : Fin r, b k ≠ 0)
    (hrel : ∑ k : Fin r, (b k : ℂ) * Complex.exp (γ k) = 0) : False := by
  classical
  obtain ⟨θ, P, D, A, _, hP_ne, hP_aeval, hP_roots_min, hD_pos, hA_eval⟩ :=
    exists_primitive_poly_repr γ hγ_alg
  have hD_ne_C : (D : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hD_pos.ne'
  let d := (P.aroots ℂ).card
  let σ := Fin d
  let θv : σ → ℂ := fun j => (P.aroots ℂ).toList.get ⟨j.1, by simp [d, j.2]⟩
  let γv : σ → Fin r → ℂ := fun j k => Polynomial.aeval (θv j) (A k) / (D : ℂ)
  have hθ_in_map : θ ∈ (Finset.univ : Finset σ).val.map θv := by
    rw [aroots_eq_map_fin P]
    exact (Polynomial.mem_aroots).mpr ⟨hP_ne, hP_aeval⟩
  obtain ⟨j₀, _, hj₀⟩ := Multiset.mem_map.mp hθ_in_map
  have hγv_j0 : ∀ k : Fin r, γv j₀ k = γ k := fun k => by
    simp only [γv, hj₀, hA_eval k]; field_simp [hD_ne_C]
  have hγv_inj : ∀ j : σ, Function.Injective (γv j) := by
    intro j k₁ k₂ heq
    by_contra hne_k
    have hdiff_θ : Polynomial.aeval θ (A k₁ - A k₂) ≠ 0 := by
      rw [map_sub, hA_eval k₁, hA_eval k₂, ← mul_sub]
      exact mul_ne_zero hD_ne_C (sub_ne_zero.mpr fun h => hne_k (hγ_inj h))
    have hj_mem : θv j ∈ P.aroots ℂ := by
      rw [← aroots_eq_map_fin P]
      exact Multiset.mem_map.mpr ⟨j, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    apply aeval_ne_zero_of_minpoly_eq (hP_roots_min (θv j) hj_mem) hdiff_θ
    rw [map_sub, sub_eq_zero]
    have heq' := congrArg (fun z : ℂ => z * (D : ℂ)) heq
    simpa [γv, div_mul_cancel₀ _ hD_ne_C] using heq'
  let F := σ → Fin r
  let β : F → ℂ := fun f => ∑ j : σ, γv j (f j)
  let w : F → ℤ := fun f => ∏ j : σ, b (f j)
  have hw_ne : ∀ f : F, w f ≠ 0 := fun f =>
    Finset.prod_ne_zero_iff.mpr fun j _ => hb_ne (f j)
  have hprod_zero :
      ∏ j : σ, (∑ k : Fin r, (b k : ℂ) * Complex.exp (γv j k)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    simp_rw [hγv_j0]
    exact hrel
  have hexpand_single : ∑ f : F, (w f : ℂ) * Complex.exp (β f) = 0 := by
    rw [Fintype.prod_sum] at hprod_zero
    rw [← hprod_zero]
    exact Finset.sum_congr rfl fun f _ => by
      simp only [w, β, Int.cast_prod, Complex.exp_sum, ← Finset.prod_mul_distrib]
  have hexpand_double :
      ∑ p : F × F, ((w p.1 * w p.2 : ℤ) : ℂ) * Complex.exp (β p.1 - β p.2) = 0 := by
    have hmul :
        (∑ f : F, (w f : ℂ) * Complex.exp (β f)) *
          (∑ g : F, (w g : ℂ) * Complex.exp (-β g)) = 0 := by
      rw [hexpand_single, zero_mul]
    rw [← hmul, Finset.sum_mul_sum, ← Finset.sum_product']
    change ∑ p : F × F, ((w p.1 * w p.2 : ℤ) : ℂ) * Complex.exp (β p.1 - β p.2) =
      ∑ p : F × F, ((w p.1 : ℂ) * Complex.exp (β p.1)) * ((w p.2 : ℂ) * Complex.exp (-β p.2))
    exact Finset.sum_congr rfl fun p _ => by
      rw [Int.cast_mul, sub_eq_add_neg, Complex.exp_add]; ring
  let Z0 : Finset (F × F) := Finset.univ.filter (fun p => β p.1 - β p.2 = 0)
  let Z1 : Finset (F × F) := Finset.univ.filter (fun p => β p.1 - β p.2 ≠ 0)
  let M : ℤ := ∑ p ∈ Z0, w p.1 * w p.2
  have hM_ne : M ≠ 0 := by
    have hex_kmax : ∀ j : σ, ∃ k₀ : Fin r, ∀ k : Fin r,
        toLex ((γv j k).re, (γv j k).im) ≤ toLex ((γv j k₀).re, (γv j k₀).im) := by
      intro j
      obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin r))
        (fun k => toLex ((γv j k).re, (γv j k).im)) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
      exact ⟨k₀, fun k => hk₀ k (Finset.mem_univ k)⟩
    let f_max : F := fun j => Classical.choose (hex_kmax j)
    have hf_max_unique : ∀ f : F, β f = β f_max → f = f_max := by
      intro f hβ
      by_contra hne_f
      have hex : ∃ j₁ : σ, f j₁ ≠ f_max j₁ := by
        by_contra hall; push Not at hall; exact hne_f (funext hall)
      obtain ⟨j₁, hj₁⟩ := hex
      have hle : ∀ j : σ,
          toLex ((γv j (f j)).re, (γv j (f j)).im) ≤
            toLex ((γv j (f_max j)).re, (γv j (f_max j)).im) :=
        fun j => Classical.choose_spec (hex_kmax j) (f j)
      have hne_lex :
          toLex ((γv j₁ (f j₁)).re, (γv j₁ (f j₁)).im) ≠
            toLex ((γv j₁ (f_max j₁)).re, (γv j₁ (f_max j₁)).im) := by
        intro heq
        exact hj₁ (hγv_inj j₁ (Complex.ext (congrArg (fun x => (ofLex x).1) heq)
          (congrArg (fun x => (ofLex x).2) heq)))
      exact sum_ne_of_lex_le_and_lt (fun j => γv j (f j)) (fun j => γv j (f_max j)) hle
        (lt_of_le_of_ne (hle j₁) hne_lex) hβ
    let S : Finset ℂ := (Finset.univ : Finset F).image β
    let C_sum : ℂ → ℤ := fun x => ∑ f ∈ (Finset.univ : Finset F).filter (fun f => β f = x), w f
    have hM_sq : M = ∑ x ∈ S, C_sum x * C_sum x := by
      have hpart : Z0 = S.biUnion (fun x =>
          ((Finset.univ : Finset F).filter (fun f => β f = x)) ×ˢ
          ((Finset.univ : Finset F).filter (fun g => β g = x))) := by
        ext ⟨f, g⟩
        simp only [Z0, S, Finset.mem_filter, Finset.mem_univ, true_and, sub_eq_zero,
          Finset.mem_biUnion, Finset.mem_image, Finset.mem_product]
        exact ⟨fun hfg => ⟨β f, ⟨f, rfl⟩, rfl, hfg.symm⟩, fun ⟨_, _, rfl, hgf⟩ => hgf.symm⟩
      have hdisj : Set.PairwiseDisjoint (S : Set ℂ) (fun x =>
          ((Finset.univ : Finset F).filter (fun f => β f = x)) ×ˢ
          ((Finset.univ : Finset F).filter (fun g => β g = x))) := by
        intro x₁ _ x₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        rintro ⟨f, g⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.1.symm.trans h2.1)
      calc M = ∑ x ∈ S, ∑ p ∈ ((Finset.univ : Finset F).filter (fun f => β f = x)) ×ˢ
              ((Finset.univ : Finset F).filter (fun g => β g = x)), w p.1 * w p.2 := by
            simp only [M]; rw [hpart, Finset.sum_biUnion hdisj]
        _ = ∑ x ∈ S, C_sum x * C_sum x :=
            Finset.sum_congr rfl fun x _ => by rw [Finset.sum_product, ← Finset.sum_mul_sum]
    have hC_fmax : C_sum (β f_max) = w f_max := by
      have hfilt : (Finset.univ : Finset F).filter (fun f => β f = β f_max) = {f_max} := by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨hf_max_unique f, fun h => by rw [h]⟩
      simp [C_sum, hfilt]
    have hM_pos : 0 < M := by
      rw [hM_sq, ← Finset.add_sum_erase S (fun x => C_sum x * C_sum x)
        (Finset.mem_image.mpr ⟨f_max, Finset.mem_univ _, rfl⟩)]
      have h1 : 0 < C_sum (β f_max) * C_sum (β f_max) := by
        rw [hC_fmax]; exact mul_self_pos.mpr (hw_ne f_max)
      have h2 : 0 ≤ ∑ x ∈ S.erase (β f_max), C_sum x * C_sum x :=
        Finset.sum_nonneg fun x _ => mul_self_nonneg (C_sum x)
      linarith
    exact hM_pos.ne'
  have hZ1_exp_sum :
      ∑ p ∈ Z1, ((w p.1 * w p.2 : ℤ) : ℂ) * Complex.exp (β p.1 - β p.2) = -(M : ℂ) := by
    have hpart := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (F × F)) (fun p => β p.1 - β p.2 = 0)
      (fun p => ((w p.1 * w p.2 : ℤ) : ℂ) * Complex.exp (β p.1 - β p.2))).symm
    rw [hexpand_double] at hpart
    have hZ0_sum :
        ∑ p ∈ Z0, ((w p.1 * w p.2 : ℤ) : ℂ) * Complex.exp (β p.1 - β p.2) = (M : ℂ) := by
      simp only [M, Int.cast_sum]
      exact Finset.sum_congr rfl fun p hp => by simp [(Finset.mem_filter.mp hp).2]
    change (0 : ℂ) =
      ∑ p ∈ Z0, ((w p.1 * w p.2 : ℤ) : ℂ) * Complex.exp (β p.1 - β p.2) +
      ∑ p ∈ Z1, ((w p.1 * w p.2 : ℤ) : ℂ) * Complex.exp (β p.1 - β p.2) at hpart
    rw [hZ0_sum] at hpart
    linear_combination -hpart
  obtain ⟨Q, hQ_ne, hQ_roots⟩ := exists_general_diff_poly P hP_ne D hD_pos r A
  obtain ⟨f_poly, hf_ne, hf_eval0, hf_roots⟩ := factor_out_zero_roots Q hQ_ne
  have hZ1_mem_f : ∀ p ∈ Z1, β p.1 - β p.2 ∈ f_poly.aroots ℂ := fun p hp =>
    hf_roots _ (Finset.mem_filter.mp hp).2
      (by rw [hQ_roots, Multiset.mem_map]; exact ⟨p, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩)
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f_poly hf_eval0
  let a : ℤ := P.leadingCoeff
  let N : ℕ := (Finset.univ : Finset (Fin r)).sup (fun k => (A k).natDegree)
  let B : ℤ := D * a ^ N
  have hB_ne : B ≠ 0 := mul_ne_zero hD_pos.ne' (pow_ne_zero N (Polynomial.leadingCoeff_ne_zero.mpr hP_ne))
  let D_f : ℕ := f_poly.natDegree
  let W : ℝ := ∑ p ∈ Z1, ‖((w p.1 * w p.2 : ℤ) : ℂ)‖
  let K : ℝ := (max |c| 1) * (max ‖(B : ℂ)‖ 1) ^ D_f
  have htend : Filter.Tendsto (fun n : ℕ => W * K * (K ^ n / (n ! : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop K).const_mul (W * K)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  let bound : ℕ := max (max (max (f_poly.eval 0).natAbs M.natAbs) B.natAbs) (N₀ + 2) + 1
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes bound
  have hp_gt_eval0 : p > (f_poly.eval 0).natAbs := by omega
  have hp_gt_M : p > M.natAbs := by omega
  have hp_gt_B : p > B.natAbs := by omega
  have hp_ge_N0 : p - 1 ≥ N₀ := by omega
  obtain ⟨nₚ, hnₚ_ndvd, gₚ, hgₚ_deg, hgₚ_bound⟩ := hc p hp_gt_eval0 hp_prime
  have hZ1_symm_int : ∃ kₚ : ℤ,
      (kₚ : ℂ) = (B : ℂ) ^ (p * D_f) *
        ∑ q ∈ Z1, ((w q.1 * w q.2 : ℤ) : ℂ) * Polynomial.aeval (β q.1 - β q.2) gₚ := by
    let H : MvPolynomial σ ℤ :=
      ∑ q : F × F, MvPolynomial.C (w q.1 * w q.2) *
        Polynomial.aeval (betaPoly a A q.1 - betaPoly a A q.2) (gₚ.scaleRoots B)
    obtain ⟨t, ht⟩ := exists_int_eq_aeval_smul_aroots P H
      (isSymmetric_sum_mul_aeval_sub a A b (gₚ.scaleRoots B))
    have hval :
        MvPolynomial.aeval (fun j : σ => (a : ℂ) * θv j) H =
        (B : ℂ) ^ gₚ.natDegree *
          ∑ q : F × F, ((w q.1 * w q.2 : ℤ) : ℂ) * Polynomial.aeval (β q.1 - β q.2) gₚ := by
      simp only [H, map_sum, map_mul, map_intCast, eq_intCast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Polynomial.aeval_algHom_apply (MvPolynomial.aeval fun j : σ => (a : ℂ) * θv j)]
      have hdiff_eq :
          (MvPolynomial.aeval fun j : σ => (a : ℂ) * θv j)
            (betaPoly a A q.1 - betaPoly a A q.2) = B • (β q.1 - β q.2) := by
        rw [map_sub, aeval_betaPoly a D hD_ne_C A θv q.1, aeval_betaPoly a D hD_ne_C A θv q.2,
          ← mul_sub, zsmul_eq_mul]
      rw [hdiff_eq, Polynomial.scaleRoots_aeval_smul]
      simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_mul]; ring
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (hgₚ_deg.trans (Nat.sub_le _ _))
    refine ⟨B ^ e * t - B ^ (p * D_f) * M * gₚ.eval 0, ?_⟩
    have hpart_g :
        ∑ q : F × F, ((w q.1 * w q.2 : ℤ) : ℂ) * Polynomial.aeval (β q.1 - β q.2) gₚ =
        (M : ℂ) * ((gₚ.eval 0 : ℤ) : ℂ) +
          ∑ q ∈ Z1, ((w q.1 * w q.2 : ℤ) : ℂ) * Polynomial.aeval (β q.1 - β q.2) gₚ := by
      have h1 := (Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (F × F)) (fun q => β q.1 - β q.2 = 0)
        (fun q => ((w q.1 * w q.2 : ℤ) : ℂ) * Polynomial.aeval (β q.1 - β q.2) gₚ)).symm
      change ∑ q : F × F, _ = ∑ q ∈ Z0, _ + ∑ q ∈ Z1, _ at h1
      rw [h1]; congr 1; simp only [M, Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [(Finset.mem_filter.mp hq).2]
      change _ * Polynomial.eval₂ (algebraMap ℤ ℂ) 0 gₚ =
        _ * algebraMap ℤ ℂ (Polynomial.eval₂ (RingHom.id ℤ) 0 gₚ)
      rw [Polynomial.eval₂_at_zero, Polynomial.eval₂_at_zero]; rfl
    have hpow : (B : ℂ) ^ e * (B : ℂ) ^ gₚ.natDegree = (B : ℂ) ^ (p * D_f) := by
      rw [he, pow_add, mul_comm]
    set S1 : ℂ := ∑ q ∈ Z1, ((w q.1 * w q.2 : ℤ) : ℂ) * Polynomial.aeval (β q.1 - β q.2) gₚ
    set g0 : ℂ := ((gₚ.eval 0 : ℤ) : ℂ)
    push_cast; rw [ht.trans hval, hpart_g]
    calc (B : ℂ) ^ e * ((B : ℂ) ^ gₚ.natDegree * ((M : ℂ) * g0 + S1)) -
          (B : ℂ) ^ (p * D_f) * (M : ℂ) * g0
        = ((B : ℂ) ^ e * (B : ℂ) ^ gₚ.natDegree) * ((M : ℂ) * g0 + S1) -
            (B : ℂ) ^ (p * D_f) * (M : ℂ) * g0 := by ring
      _ = (B : ℂ) ^ (p * D_f) * S1 := by rw [hpow]; ring
  rcases hZ1_symm_int with ⟨kₚ, hkₚ⟩
  let Zₚ : ℤ := -(B ^ (p * D_f) * nₚ * M) - (p : ℤ) * kₚ
  have hZₚ_ne : Zₚ ≠ 0 := by
    intro h0
    have hp_dvd_term : (p : ℤ) ∣ B ^ (p * D_f) * nₚ * M := by
      have hrew : -(B ^ (p * D_f) * nₚ * M) = Zₚ + (p : ℤ) * kₚ := by ring
      exact dvd_neg.mp (hrew ▸ dvd_add (by simp [h0]) (dvd_mul_right _ _))
    have hp_prime_Z : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
    rcases hp_prime_Z.dvd_or_dvd hp_dvd_term with h12 | hM_dvd
    · rcases hp_prime_Z.dvd_or_dvd h12 with hB_pow | hnp_dvd
      · have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hB_ne)
          (Int.natCast_dvd.mp (hp_prime_Z.dvd_of_dvd_pow hB_pow))
        omega
      · exact hnₚ_ndvd hnp_dvd
    · have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hM_ne) (Int.natCast_dvd.mp hM_dvd)
      omega
  have hZₚ_eq : (Zₚ : ℂ) =
      (B : ℂ) ^ (p * D_f) *
        ∑ q ∈ Z1, ((w q.1 * w q.2 : ℤ) : ℂ) *
          (nₚ • Complex.exp (β q.1 - β q.2) - p • Polynomial.aeval (β q.1 - β q.2) gₚ) := by
    have hsplit_sum :
        ∑ q ∈ Z1, ((w q.1 * w q.2 : ℤ) : ℂ) *
          (nₚ • Complex.exp (β q.1 - β q.2) - p • Polynomial.aeval (β q.1 - β q.2) gₚ) =
        (nₚ : ℂ) * (∑ q ∈ Z1, ((w q.1 * w q.2 : ℤ) : ℂ) * Complex.exp (β q.1 - β q.2)) -
        (p : ℂ) * (∑ q ∈ Z1, ((w q.1 * w q.2 : ℤ) : ℂ) * Polynomial.aeval (β q.1 - β q.2) gₚ) := by
      simp only [zsmul_eq_mul, nsmul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit_sum, hZ1_exp_sum, mul_sub]
    have h2 : (B : ℂ) ^ (p * D_f) *
        ((p : ℂ) * ∑ q ∈ Z1, ((w q.1 * w q.2 : ℤ) : ℂ) * Polynomial.aeval (β q.1 - β q.2) gₚ) =
        (p : ℂ) * (kₚ : ℂ) := by rw [hkₚ]; ring
    rw [h2]
    simp only [Zₚ, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    ring
  have hlow : (1 : ℝ) ≤ ‖(Zₚ : ℂ)‖ := by
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hZₚ_ne
  have hup_sum :
      ‖∑ q ∈ Z1, ((w q.1 * w q.2 : ℤ) : ℂ) *
        (nₚ • Complex.exp (β q.1 - β q.2) - p • Polynomial.aeval (β q.1 - β q.2) gₚ)‖ ≤
      W * (c ^ p / ((p - 1)! : ℝ)) := by
    calc _ ≤ ∑ q ∈ Z1, ‖((w q.1 * w q.2 : ℤ) : ℂ) *
            (nₚ • Complex.exp (β q.1 - β q.2) - p • Polynomial.aeval (β q.1 - β q.2) gₚ)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ q ∈ Z1, ‖((w q.1 * w q.2 : ℤ) : ℂ)‖ * (c ^ p / ((p - 1)! : ℝ)) :=
            Finset.sum_le_sum fun q hq => by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (hgₚ_bound (hZ1_mem_f q hq)) (norm_nonneg _)
      _ = W * (c ^ p / ((p - 1)! : ℝ)) := by rw [← Finset.sum_mul]
  have hup_Z : ‖(Zₚ : ℂ)‖ ≤ W * K * (K ^ (p - 1) / ((p - 1)! : ℝ)) := by
    rw [hZₚ_eq, norm_mul, norm_pow]
    refine (mul_le_mul_of_nonneg_left hup_sum (by positivity)).trans ?_
    have hc_le : c ^ p ≤ (max |c| 1) ^ p :=
      (le_abs_self _).trans ((abs_pow c p).le.trans (pow_le_pow_left₀ (abs_nonneg c) (le_max_left _ _) p))
    have hB_le : ‖(B : ℂ)‖ ^ (p * D_f) ≤ ((max ‖(B : ℂ)‖ 1) ^ D_f) ^ p := by
      rw [← pow_mul, mul_comm D_f p]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) (p * D_f)
    have hK_pow : K ^ p = K * K ^ (p - 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 from (Nat.sub_add_cancel hp_prime.one_le).symm, pow_succ']
    have hfact_pos : (0 : ℝ) < ((p - 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hmul_le : ‖(B : ℂ)‖ ^ (p * D_f) * (c ^ p / ((p - 1)! : ℝ)) ≤ K ^ p / ((p - 1)! : ℝ) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hfact_pos]
      have hprod_le : ‖(B : ℂ)‖ ^ (p * D_f) * c ^ p ≤
          ((max ‖(B : ℂ)‖ 1) ^ D_f) ^ p * (max |c| 1) ^ p :=
        (mul_le_mul_of_nonneg_left hc_le (by positivity)).trans
          (mul_le_mul_of_nonneg_right hB_le (by positivity))
      simpa [K, mul_pow, mul_comm] using hprod_le
    calc ‖(B : ℂ)‖ ^ (p * D_f) * (W * (c ^ p / ((p - 1)! : ℝ)))
        = W * (‖(B : ℂ)‖ ^ (p * D_f) * (c ^ p / ((p - 1)! : ℝ))) := by ring
      _ ≤ W * (K ^ p / ((p - 1)! : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul_le (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      _ = W * K * (K ^ (p - 1) / ((p - 1)! : ℝ)) := by rw [hK_pow]; ring
  have hlt1 : W * K * (K ^ (p - 1) / ((p - 1)! : ℝ)) < 1 := hN₀ (p - 1) hp_ge_N0
  linarith

/-! ## Section 4: Headline Theorems — Full Lindemann–Weierstrass -/

/-- **Lindemann–Weierstrass Theorem (Linear-Independence Form over `ℚ̄`):**
If `α : Fin n → ℂ` is injective and every `α i` is algebraic over `ℚ`, then
`fun i => Complex.exp (α i)` is linearly independent over `algebraicClosure ℚ ℂ`. -/
theorem lindemann_weierstrass_linIndep_qbar {n : ℕ} (α : Fin n → ℂ)
    (hinj : Function.Injective α) (halg : ∀ i : Fin n, IsAlgebraic ℚ (α i)) :
    LinearIndependent ↥(algebraicClosure ℚ ℂ) (fun i => Complex.exp (α i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hsum
  by_contra hnot
  push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  let s : Finset (Fin n) := Finset.univ.filter (fun i => (g i : ℂ) ≠ 0)
  have hi₀_s : i₀ ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_univ i₀, fun h => hi₀ (Subtype.ext h)⟩
  have hs_pos : 0 < s.card := Finset.card_pos.mpr ⟨i₀, hi₀_s⟩
  let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let α' : Fin s.card → ℂ := fun k => α (e k).1
  let c' : Fin s.card → ℂ := fun k => (g (e k).1 : ℂ)
  have hrel : ∑ k : Fin s.card, c' k * Complex.exp (α' k) = 0 := by
    have hsum' : ∑ i : Fin n, (g i : ℂ) * Complex.exp (α i) = 0 := by
      simpa [Algebra.smul_def] using hsum
    have hfilt := sum_filter_mul_eq_zero Finset.univ (fun i => (g i : ℂ))
      (fun i => Complex.exp (α i)) hsum'
    change ∑ i ∈ s, (g i : ℂ) * Complex.exp (α i) = 0 at hfilt
    rw [← hfilt, ← Finset.sum_coe_sort s]
    exact Equiv.sum_comp e (fun x : ↥s => (g x.1 : ℂ) * Complex.exp (α x.1))
  obtain ⟨r, hr, b, γ, hγ_inj, hγ_alg, hb_ne, hrel_int⟩ :=
    exists_int_exp_relation_of_qbar_exp_relation hs_pos α' c'
      (fun _ _ h => e.injective (Subtype.ext (hinj h)))
      (fun k => halg (e k).1)
      (fun k => mem_algebraicClosure_iff.mp (g (e k).1).2)
      (fun k => (Finset.mem_filter.mp (e k).2).2)
      hrel
  exact no_int_exp_relation hr b γ hγ_inj hγ_alg hb_ne hrel_int

/-- **Full Multi-Argument Lindemann–Weierstrass Theorem over `ℚ̄`:**
If `a : Fin n → ℂ` is `ℚ`-linearly independent and each `a i` is algebraic over `ℚ`, then
`fun i => Complex.exp (a i)` is algebraically independent over `algebraicClosure ℚ ℂ`. -/
theorem satisfiesLWOverQBar_complex : SatisfiesLWOverQBar ℂ complexExpUnit := by
  classical
  intro n a hli halg
  have hcoe : (fun i : Fin n => ((complexExpUnit (a i) : ℂˣ) : ℂ)) =
      (fun i : Fin n => Complex.exp (a i)) := rfl
  rw [hcoe, algebraicIndependent_iff]
  intro P hP
  have hP_exp :
      ∑ d ∈ P.support, P.coeff d • Complex.exp (∑ i : Fin n, (d i : ℂ) * a i) = 0 := by
    have hP' := hP
    rw [MvPolynomial.as_sum P, map_sum] at hP'
    rw [← hP']
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.aeval_monomial, Algebra.smul_def]
    congr 1
    rw [Finsupp.prod_fintype d (fun i k => Complex.exp (a i) ^ k) (fun _ => pow_zero _),
      Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => by rw [← Complex.exp_nat_mul]
  let e : Fin P.support.card ≃ ↥P.support :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe P.support)).symm
  let α : Fin P.support.card → ℂ := fun k => ∑ i : Fin n, ((e k).1 i : ℂ) * a i
  have hα_inj : Function.Injective α := by
    intro k₁ k₂ heq
    have hdiff : ∑ i : Fin n, ((((e k₁).1 i : ℚ) - ((e k₂).1 i : ℚ)) • a i) = 0 := by
      have hsub : α k₁ - α k₂ = 0 := sub_eq_zero.mpr heq
      rw [← hsub]
      simp only [α, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Rat.smul_def]; push_cast; ring
    have hcoeff0 := Fintype.linearIndependent_iff.mp hli
      (fun i => ((e k₁).1 i : ℚ) - ((e k₂).1 i : ℚ)) hdiff
    have hd_eq : (e k₁).1 = (e k₂).1 := by
      ext i; exact Nat.cast_injective (sub_eq_zero.mp (hcoeff0 i))
    exact e.injective (Subtype.ext hd_eq)
  have hα_alg : ∀ k : Fin P.support.card, IsAlgebraic ℚ (α k) := by
    intro k
    rw [← mem_algebraicClosure_iff]
    refine sum_mem fun i _ => mul_mem ?_ (mem_algebraicClosure_iff.mpr (halg i))
    simp
  have hsum_reindex : ∑ k : Fin P.support.card, P.coeff (e k).1 • Complex.exp (α k) = 0 := by
    rw [← hP_exp, ← Finset.sum_coe_sort P.support]
    exact Equiv.sum_comp e (fun x : ↥P.support =>
      P.coeff x.1 • Complex.exp (∑ i : Fin n, (x.1 i : ℂ) * a i))
  have hzero := Fintype.linearIndependent_iff.mp
    (lindemann_weierstrass_linIndep_qbar α hα_inj hα_alg)
    (fun k => P.coeff (e k).1) hsum_reindex
  have hsupp_empty : P.support = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro d hd
    have hk : P.coeff d = 0 := by simpa using hzero (e.symm ⟨d, hd⟩)
    exact (MvPolynomial.mem_support_iff.mp hd) hk
  exact MvPolynomial.support_eq_empty.mp hsupp_empty

/-- **Full Multi-Argument Lindemann–Weierstrass Theorem over `ℚ`:**
`(ℂ, complexExpUnit)` satisfies `SatisfiesLW`. -/
theorem satisfiesLW_complex : SatisfiesLW ℂ complexExpUnit :=
  satisfiesLW_of_satisfiesLWOverQBar satisfiesLWOverQBar_complex

/-- Direct `Complex.exp` formulation of the Lindemann–Weierstrass theorem over `ℚ`. -/
theorem algebraicIndependent_exp_of_linearIndependent_isAlgebraic {n : ℕ} (a : Fin n → ℂ)
    (hli : LinearIndependent ℚ a) (halg : ∀ i : Fin n, IsAlgebraic ℚ (a i)) :
    AlgebraicIndependent ℚ (fun i => Complex.exp (a i)) :=
  satisfiesLW_complex a hli halg

/-! ## Section 5: Corollaries & O3 Controls -/

/-- Unconditional transcendence-degree lower bound: if `a : Fin n → ℂ` is `ℚ`-linearly
independent and algebraic over `ℚ`, then `ℚ(exp (a₁), ..., exp (aₙ))` has transcendence degree
at least `n` over `ℚ`. -/
theorem trdeg_adjoin_exp_ge {n : ℕ} (a : Fin n → ℂ) (hli : LinearIndependent ℚ a)
    (halg : ∀ i : Fin n, IsAlgebraic ℚ (a i)) :
    (n : Cardinal) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range (fun i : Fin n => Complex.exp (a i)))) := by
  let M := IntermediateField.adjoin ℚ (Set.range (fun i : Fin n => Complex.exp (a i)))
  let xM : Fin n → M := fun i =>
    ⟨Complex.exp (a i), IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hai_C : AlgebraicIndependent ℚ (fun i : Fin n => M.val (xM i)) :=
    algebraicIndependent_exp_of_linearIndependent_isAlgebraic a hli halg
  have hai_M : AlgebraicIndependent ℚ xM :=
    (AlgHom.algebraicIndependent_iff M.val Subtype.val_injective).mp hai_C
  simpa [Cardinal.mk_fin] using hai_M.cardinalMk_le_trdeg

private theorem irrational_sqrt_three : Irrational (Real.sqrt 3) := by
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, irrational_sqrt_natCast_iff]
  rintro ⟨k, hk⟩
  have hk_lt : k < 3 := by nlinarith
  interval_cases k <;> omega

private theorem irrational_sqrt_six : Irrational (Real.sqrt 6) := by
  rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, irrational_sqrt_natCast_iff]
  rintro ⟨k, hk⟩
  have hk_lt : k < 4 := by nlinarith
  interval_cases k <;> omega

/-- Named corollary: `exp 1`, `exp √2`, and `exp √3` are algebraically independent over `ℚ`. -/
theorem algebraicIndependent_exp_one_sqrt2_sqrt3 :
    AlgebraicIndependent ℚ
      ![Complex.exp 1, Complex.exp (Real.sqrt 2 : ℂ), Complex.exp (Real.sqrt 3 : ℂ)] := by
  let a : Fin 3 → ℂ := ![(1 : ℂ), (Real.sqrt 2 : ℂ), (Real.sqrt 3 : ℂ)]
  have hli : LinearIndependent ℚ a := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum
    have hR_C : (((c 0 : ℝ) + (c 1 : ℝ) * Real.sqrt 2 + (c 2 : ℝ) * Real.sqrt 3 : ℝ) : ℂ) =
        ((0 : ℝ) : ℂ) := by
      have hsum' := hsum
      rw [Fin.sum_univ_three] at hsum'
      simpa [a, Rat.smul_def, add_assoc] using hsum'
    have hR : (c 0 : ℝ) + (c 1 : ℝ) * Real.sqrt 2 + (c 2 : ℝ) * Real.sqrt 3 = 0 :=
      Complex.ofReal_injective hR_C
    have hc2 : c 2 = 0 := by
      by_contra hc2_ne
      have hc2_R : (c 2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc2_ne
      have hsq3 : Real.sqrt 3 = -(((c 0 : ℝ) + (c 1 : ℝ) * Real.sqrt 2) / (c 2 : ℝ)) := by
        field_simp [hc2_R]; linarith
      have hsq3_sq : (3 : ℝ) =
          (((c 0 : ℝ) ^ 2 + 2 * (c 1 : ℝ) ^ 2) + 2 * (c 0 : ℝ) * (c 1 : ℝ) * Real.sqrt 2) /
            (c 2 : ℝ) ^ 2 := by
        have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        rw [hsq3] at h3
        field_simp [hc2_R] at h3 ⊢
        nlinarith [h2, h3]
      by_cases hc1 : c 1 = 0
      · have h3_rat : Real.sqrt 3 = ((|c 0 / c 2| : ℚ) : ℝ) := by
          refine (sq_eq_sq₀ (Real.sqrt_nonneg 3) (by exact_mod_cast abs_nonneg (c 0 / c 2))).mp ?_
          rw [Real.sq_sqrt (by norm_num), Rat.cast_abs, sq_abs]
          push_cast [hc1] at hsq3_sq ⊢; field_simp [hc2_R] at hsq3_sq ⊢; linarith
        exact irrational_sqrt_three.ne_rat |c 0 / c 2| h3_rat
      · by_cases hc0 : c 0 = 0
        · have h6_rat : Real.sqrt 6 = ((|2 * c 1 / c 2| : ℚ) : ℝ) := by
            refine (sq_eq_sq₀ (Real.sqrt_nonneg 6)
              (by exact_mod_cast abs_nonneg (2 * c 1 / c 2))).mp ?_
            rw [Real.sq_sqrt (by norm_num), Rat.cast_abs, sq_abs]
            push_cast [hc0] at hsq3_sq ⊢; field_simp [hc2_R] at hsq3_sq ⊢; linarith
          exact irrational_sqrt_six.ne_rat |2 * c 1 / c 2| h6_rat
        · have h01_ne : (2 * c 0 * c 1 : ℚ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hc0) hc1
          let q : ℚ := (3 * c 2 ^ 2 - c 0 ^ 2 - 2 * c 1 ^ 2) / (2 * c 0 * c 1)
          have h2_rat : Real.sqrt 2 = (q : ℝ) := by
            have hden_R : (2 * (c 0 : ℝ) * (c 1 : ℝ)) ≠ 0 := by exact_mod_cast h01_ne
            simp only [q, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
            field_simp [hc2_R, hden_R] at hsq3_sq ⊢; linarith
          exact irrational_sqrt_two.ne_rat q h2_rat
    have hc1 : c 1 = 0 := by
      by_contra hc1_ne
      have hc1_R : (c 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc1_ne
      have h2_rat : Real.sqrt 2 = ((-c 0 / c 1 : ℚ) : ℝ) := by
        simp only [Rat.cast_div, Rat.cast_neg]
        have hR' : (c 0 : ℝ) + (c 1 : ℝ) * Real.sqrt 2 = 0 := by simpa [hc2] using hR
        field_simp [hc1_R]; linarith
      exact irrational_sqrt_two.ne_rat (-c 0 / c 1) h2_rat
    have hc0 : c 0 = 0 := Rat.cast_injective (by simpa [hc1, hc2] using hR : ((c 0 : ℚ) : ℝ) = 0)
    intro i; fin_cases i <;> assumption
  have halg : ∀ i : Fin 3, IsAlgebraic ℚ (a i) := by
    intro i; fin_cases i
    · simpa [a] using isAlgebraic_one
    · refine IsAlgebraic.of_pow (n := 2) two_pos ?_
      have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = ((2 : ℚ) : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      simpa [a, hsq] using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (2 : ℚ)
    · refine IsAlgebraic.of_pow (n := 2) two_pos ?_
      have hsq : ((Real.sqrt 3 : ℂ) ^ 2) = ((3 : ℚ) : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      simpa [a, hsq] using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (3 : ℚ)
  rw [← show (fun i : Fin 3 => Complex.exp (a i)) =
      ![Complex.exp 1, Complex.exp (Real.sqrt 2 : ℂ), Complex.exp (Real.sqrt 3 : ℂ)] from by
    funext i; fin_cases i <;> rfl]
  exact algebraicIndependent_exp_of_linearIndependent_isAlgebraic a hli halg

/-- **O3 Control 1 (`ℚ`-dependence of exponents):**
For `a = ![1, 2]`, every exponent is algebraic over `ℚ`, `LinearIndependent ℚ a` fails, and
`AlgebraicIndependent ℚ (fun i => Complex.exp (a i))` fails (witnessed by `X₀² - X₁`). -/
theorem o3_lw_fails_for_q_dependent_exponents :
    let a : Fin 2 → ℂ := ![1, 2]
    ¬ LinearIndependent ℚ a ∧ (∀ i : Fin 2, IsAlgebraic ℚ (a i)) ∧
      ¬ AlgebraicIndependent ℚ (fun i => Complex.exp (a i)) := by
  intro a
  refine ⟨?_, ?_, ?_⟩
  · intro hli
    have hsum : ∑ i : Fin 2, (![(2 : ℚ), -1] i) • a i = 0 := by
      rw [Fin.sum_univ_two]; simp [a, Rat.smul_def]
    have h0 := Fintype.linearIndependent_iff.mp hli ![(2 : ℚ), -1] hsum 0
    norm_num at h0
  · intro i; fin_cases i
    · simpa [a] using isAlgebraic_one
    · simpa [a] using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (2 : ℚ)
  · intro hai
    let P : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1
    have hPeval : MvPolynomial.aeval (fun i => Complex.exp (a i)) P = 0 := by
      simp [P, a, ← Complex.exp_nat_mul]
    have hP0 := (algebraicIndependent_iff.mp hai) P hPeval
    have hval := congrArg (MvPolynomial.aeval ![(2 : ℚ), (0 : ℚ)]) hP0
    simp [P] at hval

/-- **O3 Control 2 (non-algebraic exponent):**
For `a = ![1, Real.log 2]`, `LinearIndependent ℚ a` holds (`log 2` is transcendental by
Hermite–Lindemann), algebraicity of all exponents fails, and `AlgebraicIndependent ℚ (exp ∘ a)`
fails (witnessed by `X₁ - 2`). -/
theorem o3_lw_fails_for_non_algebraic_exponents :
    let a : Fin 2 → ℂ := ![1, (Real.log 2 : ℂ)]
    LinearIndependent ℚ a ∧ ¬ (∀ i : Fin 2, IsAlgebraic ℚ (a i)) ∧
      ¬ AlgebraicIndependent ℚ (fun i => Complex.exp (a i)) := by
  intro a
  have hlog2_tr : Transcendental ℚ (Real.log 2) :=
    PiTower.transcendental_log_of_isAlgebraic_pos_ne_one (by norm_num) (by norm_num)
      (by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ))
  have hlog2_tr_C : Transcendental ℚ (Real.log 2 : ℂ) := by
    rintro ⟨p, hp, hpeval⟩
    refine hlog2_tr ⟨p, hp, Complex.ofReal_injective ?_⟩
    have hcomp : Polynomial.aeval (Real.log 2 : ℂ) p =
        ((Polynomial.aeval (Real.log 2) p : ℝ) : ℂ) := by
      simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) (Real.log 2) p)
    simpa [← hcomp] using hpeval
  refine ⟨?_, fun hall => hlog2_tr_C (hall 1), ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hsum
    have hsum' : (c 0 : ℂ) + (c 1 : ℂ) * (Real.log 2 : ℂ) = 0 := by
      have h1 := hsum; rw [Fin.sum_univ_two] at h1; simpa [a, Rat.smul_def] using h1
    have hc1 : c 1 = 0 := by
      by_contra hc1_ne
      have hc1_C : (c 1 : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hc1_ne
      have hlog_eq : (Real.log 2 : ℂ) = (((-c 0 / c 1 : ℚ) : ℚ) : ℂ) := by
        simp only [Rat.cast_div, Rat.cast_neg]; field_simp [hc1_C]; linear_combination hsum'
      exact hlog2_tr_C (hlog_eq ▸ isAlgebraic_algebraMap _)
    have hc0 : c 0 = 0 := Rat.cast_injective (by simpa [hc1] using hsum' : ((c 0 : ℚ) : ℂ) = 0)
    intro i; fin_cases i <;> assumption
  · intro hai
    let P : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1 - MvPolynomial.C 2
    have hPeval : MvPolynomial.aeval (fun i => Complex.exp (a i)) P = 0 := by
      simp only [P, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, a, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]; norm_num
    have hval := congrArg (MvPolynomial.aeval ![(0 : ℚ), (0 : ℚ)])
      ((algebraicIndependent_iff.mp hai) P hPeval)
    simp [P] at hval

end PiTower.Staging.W13A3LindemannWeierstrass
