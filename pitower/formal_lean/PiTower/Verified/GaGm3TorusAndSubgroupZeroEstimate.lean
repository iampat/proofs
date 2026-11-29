import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Complex.Polynomial.Basic
import PiTower.Verified.ZeroEstimateGaGm3TwoVar
import PiTower.Verified.TijdemanZeroEstimate

/-!
# Five Exponentials, Stage 2A: the pure-torus and large-`T` regimes of the multiplicity estimate
on `𝔾_a × 𝔾_m³`, and the exact `D_W`-Darboux classification
(`PiTower.Verified.GaGm3TorusAndSubgroupZeroEstimate`)

## Scope (read first)

**The Stage-2 target `GaGm3ZeroEstimateOnScaleStatement` of `ZeroEstimateGaGm3TwoVar` is NOT
proved here, and neither is `FrozenRound5.T_R5_five_exponentials`.** No declaration of this
module has either of them as its conclusion. The target lives on the scale
`(D₀, D₁, T, S) = (N¹⁸, N⁷, N¹⁸, N¹¹)`, where `T < (D₀ + 1)(D₁ + 1)`; this is outside the two
regimes proved below (see "What is still missing").

Notation as in `ZeroEstimateGaGm3TwoVar`: `D_W = ∂/∂X₀ - γ X₃ ∂/∂X₃` (`dW γ`), lattice points
`φ(k₁, k₂τ) = (k₁, e^{a(k₁+k₂τ)}, e^{b(k₁+k₂τ)}, e^{γ k₂ τ})` (`gridPoint`), and
`GaGm3ZeroEstimateAt a b γ τ D₀ D₁ T S`: a polynomial of degree `≤ D₀` in `X₀` and `≤ D₁` in
`X₁, X₂, X₃` with `(D_W^t P)(φ(k₁, k₂τ)) = 0` for `t < T`, `0 ≤ k₁, k₂ < S` is zero.

No result of this module assumes an unproved statement: the hypotheses are conditions on the
data `a, b, γ, τ`, on the parameters, or on the polynomial or ideal in question. The
monotonicity lemma `gaGm3ZeroEstimateAt_mono` (an implication between two instances) is the
only one with an instance of the estimate among its hypotheses.

## Results

* **Part 1 (pure torus, `D₀ = 0`).** For `a, b` linearly independent over `ℚ`, `γ ≠ 0`,
  `τ ∉ ℚ`: `GaGm3ZeroEstimateAt a b γ τ 0 D₁ T S` holds as soon as `D₁ + 1 ≤ T` and
  `S² > (5/2)(D₁+1)² + 9 S (1+‖τ‖) D₁ (‖a‖+‖b‖)` (`pureTorus_eq_zero_of_vanishing`,
  `gaGm3ZeroEstimateAt_zero_of_bounds`), in particular on the engine's scale
  `(0, N⁷, N¹⁸, N¹¹)` for all large `N` (`pureTorus_eq_zero_onScale`,
  `gaGm3ZeroEstimateOnScale_zero`, `gaGm3ZeroEstimateOnScaleStatement_zero_slice`).
  Independence of the triple `(a, b, γ)` is not used, and `e^{γτ}` may be a root of unity
  (`e^{iπ} = -1` for the `π`-instance, `o3_torsion_threshold_on_pi_data`).
* **Part 2 (large `T`).** Same data. A polynomial of degree `≤ (D₀, D₁, D₁, D₃)` vanishing to
  order `T ≥ (D₀+1)(D₃+1)` on the grid is zero under the same condition on `S`
  (`eq_zero_of_vanishing_of_bounds`); for `D₃ = D₁` this is
  `gaGm3ZeroEstimateAt_of_large_T`. With the engine's `(D₁, T, S) = (N⁷, N¹⁸, N¹¹)` this
  reaches `X₀`-degree `N¹⁰` (`lowX0Degree_eq_zero_onScale`), not `N¹⁸`.
* **Exact `D_W`-Darboux classification and coprimality.** For `γ ≠ 0`: `P ∣ D_W P` iff `P` does
  not involve `X₀` and is a polynomial in `X₁, X₂` times a power of `X₃` (`dW_dvd_iff`, with
  eigenvalue `-γ j`, `dW_eq_of_eq_coeffX3_mul_X_pow`). An irreducible `P` involving `X₀` is
  relatively prime to `D_W P` for every `γ` (`isRelPrime_dW_of_irreducible`); exact form
  `isRelPrime_dW_iff_of_irreducible`, and `isRelPrime_dW_of_irreducible_of_not_X_dvd`.
  In all codimensions: every `D_W`-stable ideal `≠ 0` contains a non-zero
  `Q₀(X₁, X₂) · X₃ʲ` with degrees bounded by those of any given element
  (`exists_torus_poly_mem_of_dW_stable`, `dW_stable_prime_ideal`), so the lattice grid lies in
  no `W`-invariant subvariety of small degree (`exists_gridPoint_ne_zero_of_dW_stable`), and an
  irreducible polynomial vanishing on the grid is relatively prime to its `D_W`-derivative
  (`isRelPrime_dW_of_irreducible_of_vanishing`).
* **O3 witnesses (sharpness and necessity).** Torsion: if `e^{γτ}` is an `n`-th root of unity,
  `(X₃ⁿ - 1)^T` satisfies all conditions, so the estimate fails when `n T ≤ D₁`, for every `S`
  (`exists_torsion_witness`, `not_gaGm3ZeroEstimateAt_of_torsion`); instances
  `o3_torsion_kills_T_eq_one_at_zero_deg0` (`γ = i`, `τ = π`, `T = 1`) and
  `o3_T_threshold_sharp` (the hypothesis `D₁ + 1 ≤ T` of Part 1 cannot be weakened).
  Necessity of the three hypotheses of Part 1: `o3_gamma_ne_zero_necessary_at_zero_deg0`
  (`γ = 0`), `o3_ab_independence_necessary_at_zero_deg0` (`a = b = 0`),
  `not_gaGm3ZeroEstimateOnScale_zero_tau_zero` (`τ = 0`).
  Necessity of a condition `T S ≳ (D₀+1)(D₁+1)`: `not_gaGm3ZeroEstimateAt_of_exp_eq_one`.

## Method

1. `coeff_dW`: `(D_W P)_m = (m₀ + 1) P_{m + e₀} - γ m₃ P_m`. On `X₀`-free polynomials `D_W` is
   diagonal, `D_W^t P = ∑ⱼ (-γ j)^t · coeffX3 j P · X₃ʲ` (`iterate_dW_eq_sum`).
2. Vandermonde decoupling at one point (`eval_coeffX3_eq_zero_of_iterate_dW`): the eigenvalues
   `-γ j`, `0 ≤ j ≤ D₁`, are pairwise distinct whatever the value of `X₃` at the point is, so
   `T ≥ D₁ + 1` conditions at a point with `X₃ ≠ 0` force every `coeffX3 j P` to vanish there.
3. In general, along the `W`-line through `φ(z₁, z₂)` the polynomial is an exponential
   polynomial `∑_{j ≤ D₃} Rⱼ(s) e^{-γ j s}` with `deg Rⱼ ≤ D₀` (`eval_curve_eq_expPoly`); it
   satisfies a constant-coefficient differential equation of order `(D₀+1)(D₃+1)`, so a zero of
   that order at `s = 0` makes it vanish identically
   (`TijdemanZeroEstimate.eq_zero_of_diffOp_eq_zero_and_iteratedDeriv_zero`), and distinct
   frequencies give `Rⱼ = 0` (`boxCoeff_eq_zero_of_jet`). No metric condition enters here.
4. The remaining coefficients are exponential sums `∑ c_{l,m} e^{(la+mb)ζ}` in the single
   variable `ζ = k₁ + k₂τ`, with `(D₁+1)²` distinct frequencies and `S²` distinct zeros in the
   disc of radius `S(1+‖τ‖)`; Tijdeman's zero estimate
   (`TijdemanZeroEstimate.tijdeman_fintype_simple_zero_count_bound`) kills them
   (`expSum_grid_eq_zero`).
5. Darboux: a cofactor of `D_W` has all partial degrees `0`, so `P ∣ D_W P` means
   `D_W P = c P`; comparing the monomials of maximal `X₀`-degree gives the classification
   (`eigen_dW_structure`). In a `D_W`-stable ideal, the polynomials of bounded degrees form a
   finite-dimensional stable space, which contains an eigenvector
   (`exists_eigenvector_of_dW_stable`).

## What is still missing for the Stage-2 target

Each `W`-line contains exactly one lattice point, so steps 2 and 3 use each point separately
and need `T ≥ (D₀+1)(D₃+1)`; the lattice is used only through `ζ` (step 4). On the engine's
scale `T = N¹⁸` while `(D₀+1)(D₁+1) > N²⁵`. `not_gaGm3ZeroEstimateAt_of_exp_eq_one` shows that
a condition of the shape `T S ≳ (D₀+1)(D₁+1)` is necessary; the factor `S` between it and the
sufficient condition of Part 2 is the several-variable content of the multiplicity estimate
(Philippon's theorem), which is not formalized. The Darboux and stable-ideal results of this
module are the codimension-one input of such an argument.

## Rule C4 of the Gate 5 audit

The predicate `GaGm3ZeroEstimateAt` is on the list of constants banned from the statement types
of unconditional audit roots. Eighteen theorems of this module mention it in their statements:
the fourteen whose names contain `gaGm3ZeroEstimate`, and
`o3_torsion_kills_T_eq_one_at_zero_deg0`, `o3_T_threshold_sharp`,
`o3_gamma_ne_zero_necessary_at_zero_deg0`, `o3_ab_independence_necessary_at_zero_deg0`.
Their explicit twins do not: `eq_zero_of_vanishing_of_bounds`,
`pureTorus_eq_zero_of_vanishing`, `pureTorus_eq_zero_onScale`, `lowX0Degree_eq_zero_onScale`,
`exists_torsion_witness`, `exists_gamma_zero_witness`, `exists_ab_zero_witness`,
`exists_tau_zero_witness`, `exists_exp_eq_one_witness`, `o3_torsion_threshold_on_pi_data`.
`not_gaGm3ZeroEstimateAt_iff_exists` converts between the two forms.

## O5

`restatement (conditional)`: `gaGm3ZeroEstimateAt_mono` (explicit hypothesis: one instance of
`GaGm3ZeroEstimateAt`). `first formalization` (within this repository and the pinned Mathlib;
no wider search was made): the two regimes of the multiplicity estimate, the Darboux
classification and the stable-ideal theorems. `routine`: the coefficient calculus, the box
expansions, the parameter arithmetic and the O3 witnesses. All statements are special cases or
elementary companions of known results (Tijdeman's one-variable estimate, Philippon's
multiplicity estimate); nothing here is new mathematics. Evidence class: Lean kernel.
-/

namespace PiTower.GaGm3TorusAndSubgroupZeroEstimate

open Complex Finset
open PiTower.ZeroEstimateGaGm3TwoVar PiTower.TijdemanZeroEstimate

/-! ## Section 1: coefficient calculus for `D_W` -/

open MvPolynomial in
/-- A coefficient beyond the partial degree vanishes. -/
theorem coeff_eq_zero_of_degreeOf_lt {P : MvPolynomial (Fin 4) ℂ} {m : Fin 4 →₀ ℕ} {i : Fin 4}
    (h : P.degreeOf i < m i) : P.coeff m = 0 := by
  by_contra hne
  have hm : m ∈ P.support := mem_support_iff.mpr hne
  have := monomial_le_degreeOf i hm
  omega

open MvPolynomial in
/-- **Coefficient formula for `D_W = ∂/∂X₀ - γ X₃ ∂/∂X₃`.** -/
theorem coeff_dW (γ : ℂ) (P : MvPolynomial (Fin 4) ℂ) (m : Fin 4 →₀ ℕ) :
    (dW γ P).coeff m =
      ((m 0 : ℂ) + 1) * P.coeff (m + Finsupp.single 0 1) - γ * (m 3 : ℂ) * P.coeff m := by
  have h1 : dW γ P = pderiv 0 P - C γ * (X 3 * pderiv 3 P) := by
    simp [dW, mul_assoc]
  rw [h1, coeff_sub, coeff_C_mul, coeff_X_mul', coeff_pderiv]
  by_cases h3 : (3 : Fin 4) ∈ m.support
  · have h3' : m 3 ≠ 0 := Finsupp.mem_support_iff.mp h3
    have hm : m - Finsupp.single 3 1 + Finsupp.single 3 1 = m := by
      ext i
      by_cases hi : i = 3
      · subst hi
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same]
        omega
      · simp [Ne.symm hi]
    have hval : (((m - Finsupp.single 3 1 : Fin 4 →₀ ℕ) 3 : ℕ) : ℂ) + 1 = (m 3 : ℂ) := by
      have : (m - Finsupp.single 3 1 : Fin 4 →₀ ℕ) 3 + 1 = m 3 := by
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
        omega
      exact_mod_cast this
    simp only [h3, ↓reduceIte]
    rw [coeff_pderiv, hm, hval]
    ring
  · have h3' : m 3 = 0 := by simpa using h3
    simp only [h3, ↓reduceIte, h3']
    push_cast
    ring

open MvPolynomial in
/-- `D_W` does not raise any partial degree. -/
theorem degreeOf_dW_le (γ : ℂ) (P : MvPolynomial (Fin 4) ℂ) (i : Fin 4) :
    (dW γ P).degreeOf i ≤ P.degreeOf i := by
  rw [degreeOf_le_iff]
  intro m hm
  rw [mem_support_iff, coeff_dW] at hm
  by_cases h1 : P.coeff m = 0
  · have h2 : P.coeff (m + Finsupp.single 0 1) ≠ 0 := by
      intro h2
      apply hm
      rw [h1, h2]
      ring
    have := monomial_le_degreeOf i (mem_support_iff.mpr h2)
    have h3 : m i ≤ (m + Finsupp.single 0 1 : Fin 4 →₀ ℕ) i := by simp
    omega
  · exact monomial_le_degreeOf i (mem_support_iff.mpr h1)

open MvPolynomial in
/-- On `X₀`-free polynomials `D_W` is diagonal in the monomial basis: the monomial with
`X₃`-exponent `j` has eigenvalue `-γ j`. -/
theorem coeff_dW_of_degreeOf_zero (γ : ℂ) {P : MvPolynomial (Fin 4) ℂ} (h0 : P.degreeOf 0 = 0)
    (m : Fin 4 →₀ ℕ) : (dW γ P).coeff m = -(γ * (m 3 : ℂ)) * P.coeff m := by
  rw [coeff_dW, coeff_eq_zero_of_degreeOf_lt (i := 0) (by simp [h0])]
  ring

open MvPolynomial in
theorem coeff_iterate_dW_of_degreeOf_zero (γ : ℂ) : ∀ (t : ℕ) {P : MvPolynomial (Fin 4) ℂ},
    P.degreeOf 0 = 0 → ∀ m : Fin 4 →₀ ℕ,
      ((⇑(dW γ))^[t] P).coeff m = (-(γ * (m 3 : ℂ))) ^ t * P.coeff m
  | 0, P, _, m => by simp
  | t + 1, P, h0, m => by
    have h0' : (dW γ P).degreeOf 0 = 0 :=
      Nat.le_zero.mp (h0 ▸ degreeOf_dW_le γ P 0)
    rw [Function.iterate_succ_apply, coeff_iterate_dW_of_degreeOf_zero γ t h0' m,
      coeff_dW_of_degreeOf_zero γ h0, pow_succ]
    ring

/-! ## Section 2: the `X₃`-coefficients `coeffX3 j P` -/

open MvPolynomial in
/-- The coefficient of `X₃ʲ` in `P`, as a polynomial not involving `X₃`:
`P = ∑ⱼ coeffX3 j P * X₃ʲ` (`eq_sum_coeffX3_mul_X_pow`). -/
noncomputable def coeffX3 (j : ℕ) (P : MvPolynomial (Fin 4) ℂ) : MvPolynomial (Fin 4) ℂ :=
  ∑ m ∈ P.support, if m 3 = j then monomial (m.erase 3) (P.coeff m) else 0

theorem erase_add_single_three {n : Fin 4 →₀ ℕ} (hn : n 3 = 0) (j : ℕ) :
    (n + Finsupp.single 3 j).erase 3 = n := by
  ext i
  by_cases hi : i = 3
  · subst hi
    simp [hn]
  · simp [Finsupp.erase_ne hi]

theorem erase_three_add_single (m : Fin 4 →₀ ℕ) : m.erase 3 + Finsupp.single 3 (m 3) = m := by
  ext i
  by_cases hi : i = 3
  · subst hi
    simp
  · simp [Finsupp.erase_ne hi, Ne.symm hi]

open MvPolynomial in
/-- **Coefficients of `coeffX3 j P`.** -/
theorem coeff_coeffX3 (j : ℕ) (P : MvPolynomial (Fin 4) ℂ) (n : Fin 4 →₀ ℕ) :
    (coeffX3 j P).coeff n = if n 3 = 0 then P.coeff (n + Finsupp.single 3 j) else 0 := by
  classical
  unfold coeffX3
  rw [coeff_sum]
  have key : ∀ m : Fin 4 →₀ ℕ, (m 3 = j → ¬ m.erase 3 = n) →
      (if m 3 = j then monomial (m.erase 3) (P.coeff m) else 0).coeff n = 0 := by
    intro m hne
    by_cases hmj : m 3 = j
    · simp only [hmj, ↓reduceIte, coeff_monomial, hne hmj]
    · simp [hmj]
  have key' : ∀ m : Fin 4 →₀ ℕ, m ≠ n + Finsupp.single 3 j →
      (if m 3 = j then monomial (m.erase 3) (P.coeff m) else 0).coeff n = 0 := by
    intro m hne
    refine key m fun hmj herase => hne ?_
    rw [← erase_three_add_single m, herase, hmj]
  by_cases hn : n 3 = 0
  · simp only [hn, ↓reduceIte]
    by_cases hmem : n + Finsupp.single 3 j ∈ P.support
    · rw [Finset.sum_eq_single (n + Finsupp.single 3 j) (fun m _ hne => key' m hne)
        (fun hnot => absurd hmem hnot)]
      have h1 : (n + Finsupp.single 3 j : Fin 4 →₀ ℕ) 3 = j := by simp [hn]
      simp only [h1, ↓reduceIte, coeff_monomial, erase_add_single_three hn]
    · rw [notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun m hm => key' m ?_
      intro h
      exact hmem (h ▸ hm)
  · simp only [hn, ↓reduceIte]
    refine Finset.sum_eq_zero fun m _ => key m fun _ herase => hn ?_
    rw [← herase]
    simp

open MvPolynomial in
@[simp] theorem coeffX3_zero (j : ℕ) : coeffX3 j (0 : MvPolynomial (Fin 4) ℂ) = 0 := by
  simp [coeffX3]

open MvPolynomial in
theorem coeffX3_add (j : ℕ) (P Q : MvPolynomial (Fin 4) ℂ) :
    coeffX3 j (P + Q) = coeffX3 j P + coeffX3 j Q := by
  ext n
  have h : (P + Q).coeff (n + Finsupp.single 3 j) =
      P.coeff (n + Finsupp.single 3 j) + Q.coeff (n + Finsupp.single 3 j) := by simp
  have h' : (coeffX3 j P + coeffX3 j Q).coeff n = (coeffX3 j P).coeff n + (coeffX3 j Q).coeff n := by
    simp
  rw [h', coeff_coeffX3, coeff_coeffX3, coeff_coeffX3, h]
  split_ifs <;> simp

open MvPolynomial in
theorem coeffX3_smul (j : ℕ) (c : ℂ) (P : MvPolynomial (Fin 4) ℂ) :
    coeffX3 j (c • P) = c • coeffX3 j P := by
  ext n
  rw [coeff_smul, coeff_coeffX3, coeff_coeffX3, coeff_smul]
  split_ifs <;> simp

open MvPolynomial in
/-- `coeffX3 j P` does not involve `X₃`. -/
theorem degreeOf_three_coeffX3 (j : ℕ) (P : MvPolynomial (Fin 4) ℂ) :
    (coeffX3 j P).degreeOf 3 = 0 := by
  apply Nat.le_zero.mp
  rw [degreeOf_le_iff]
  intro n hn
  rw [mem_support_iff, coeff_coeffX3] at hn
  by_contra h
  apply hn
  have h3 : ¬ n 3 = 0 := by omega
  simp only [h3, ↓reduceIte]

open MvPolynomial in
/-- `coeffX3 j P` has no larger partial degrees than `P`. -/
theorem degreeOf_coeffX3_le (j : ℕ) (P : MvPolynomial (Fin 4) ℂ) (i : Fin 4) :
    (coeffX3 j P).degreeOf i ≤ P.degreeOf i := by
  rw [degreeOf_le_iff]
  intro n hn
  rw [mem_support_iff, coeff_coeffX3] at hn
  by_cases h3 : n 3 = 0
  · simp only [h3, ↓reduceIte] at hn
    have := monomial_le_degreeOf i (mem_support_iff.mpr hn)
    have h4 : n i ≤ (n + Finsupp.single 3 j : Fin 4 →₀ ℕ) i := by simp
    omega
  · simp only [h3, ↓reduceIte] at hn
    exact absurd rfl hn

open MvPolynomial in
/-- `coeffX3 j P = 0` beyond the `X₃`-degree of `P`. -/
theorem coeffX3_eq_zero_of_degreeOf_lt {j : ℕ} {P : MvPolynomial (Fin 4) ℂ}
    (h : P.degreeOf 3 < j) : coeffX3 j P = 0 := by
  ext n
  rw [coeff_coeffX3]
  have h0 : (0 : MvPolynomial (Fin 4) ℂ).coeff n = 0 := by simp
  rw [h0]
  split_ifs with hn
  · exact coeff_eq_zero_of_degreeOf_lt (i := 3) (by simp [hn]; omega)
  · rfl

open MvPolynomial in
/-- The `X₃ʲ`-component `coeffX3 j P * X₃ʲ` of `P` consists of the monomials of `P` whose
`X₃`-exponent is `j`. -/
theorem coeff_coeffX3_mul_X_pow (j : ℕ) (P : MvPolynomial (Fin 4) ℂ) (n : Fin 4 →₀ ℕ) :
    (coeffX3 j P * X 3 ^ j).coeff n = if n 3 = j then P.coeff n else 0 := by
  rw [X_pow_eq_monomial, coeff_mul_monomial', coeff_coeffX3, mul_one]
  by_cases hle : Finsupp.single 3 j ≤ n
  · have hj : j ≤ n 3 := Finsupp.single_le_iff.mp hle
    have h1 : (n - Finsupp.single 3 j : Fin 4 →₀ ℕ) 3 = n 3 - j := by simp
    have h2 : n - Finsupp.single 3 j + Finsupp.single 3 j = n := tsub_add_cancel_of_le hle
    simp only [hle, ↓reduceIte, h1, h2]
    by_cases hnj : n 3 = j
    · simp [hnj]
    · have : ¬ n 3 - j = 0 := by omega
      simp [hnj, this]
  · have hj : ¬ j ≤ n 3 := fun h => hle (Finsupp.single_le_iff.mpr h)
    have hnj : ¬ n 3 = j := by omega
    simp only [hle, ↓reduceIte, hnj]

open MvPolynomial in
/-- **`X₃`-expansion.** `P = ∑_{j ≤ D} coeffX3 j P * X₃ʲ` as soon as `deg_{X₃} P ≤ D`. -/
theorem eq_sum_coeffX3_mul_X_pow {P : MvPolynomial (Fin 4) ℂ} {D : ℕ} (h : P.degreeOf 3 ≤ D) :
    P = ∑ j ∈ range (D + 1), coeffX3 j P * X 3 ^ j := by
  classical
  ext n
  rw [coeff_sum]
  simp only [coeff_coeffX3_mul_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases hn : n 3 ∈ range (D + 1)
  · simp only [hn, ↓reduceIte]
  · simp only [hn, ↓reduceIte]
    apply coeff_eq_zero_of_degreeOf_lt (i := 3)
    rw [Finset.mem_range] at hn
    omega

open MvPolynomial in
/-- **Exact eigen-decomposition of `D_W` on `X₀`-free polynomials.** If `P` does not involve
`X₀` and `deg_{X₃} P ≤ D₁`, then
`D_W^t P = ∑_{j ≤ D₁} (-γ j)^t • (coeffX3 j P * X₃ʲ)`. -/
theorem iterate_dW_eq_sum (γ : ℂ) {P : MvPolynomial (Fin 4) ℂ} {D₁ : ℕ} (h0 : P.degreeOf 0 = 0)
    (h3 : P.degreeOf 3 ≤ D₁) (t : ℕ) :
    (⇑(dW γ))^[t] P =
      ∑ j ∈ range (D₁ + 1), (-(γ * (j : ℂ))) ^ t • (coeffX3 j P * X 3 ^ j) := by
  classical
  ext n
  rw [coeff_iterate_dW_of_degreeOf_zero γ t h0, coeff_sum]
  simp only [coeff_smul, coeff_coeffX3_mul_X_pow, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  by_cases hn : n 3 ∈ range (D₁ + 1)
  · simp only [hn, ↓reduceIte]
  · simp only [hn, ↓reduceIte]
    rw [coeff_eq_zero_of_degreeOf_lt (i := 3), mul_zero]
    rw [Finset.mem_range] at hn
    omega

open MvPolynomial in
/-- Each `X₃ʲ`-component of an `X₀`-free polynomial is an eigenvector of `D_W`. -/
theorem dW_coeffX3_mul_X_pow (γ : ℂ) {P : MvPolynomial (Fin 4) ℂ} (h0 : P.degreeOf 0 = 0)
    (j : ℕ) :
    dW γ (coeffX3 j P * X 3 ^ j) = (-(γ * (j : ℂ))) • (coeffX3 j P * X 3 ^ j) := by
  ext n
  rw [coeff_dW, coeff_smul, coeff_coeffX3_mul_X_pow, coeff_coeffX3_mul_X_pow, smul_eq_mul]
  have h1 : P.coeff (n + Finsupp.single 0 1) = 0 :=
    coeff_eq_zero_of_degreeOf_lt (i := 0) (by simp [h0])
  by_cases hn : n 3 = j
  · have h2 : (n + Finsupp.single 0 1 : Fin 4 →₀ ℕ) 3 = j := by simp [hn]
    simp only [h2, hn, ↓reduceIte, h1]
    ring
  · have h2 : ¬ (n + Finsupp.single 0 1 : Fin 4 →₀ ℕ) 3 = j := by simpa using hn
    simp only [h2, hn, ↓reduceIte]
    ring

/-! ## Section 3: Vandermonde decoupling of the `X₃`-components (works across torsion) -/

open MvPolynomial in
/-- **Vandermonde decoupling.** Let `P` be `X₀`-free with `deg_{X₃} P ≤ D₁`, `γ ≠ 0`, and let
`x` be any point with `x 3 ≠ 0`. If `D_W^t P` vanishes at `x` for all `t < T` with
`D₁ + 1 ≤ T`, then every `X₃`-coefficient `coeffX3 j P` vanishes at `x`.

The `D₁ + 1` eigenvalues `-γ j` are pairwise distinct whatever the value of `x 3` is, so the
conclusion holds in particular at lattice points where `e^{γ τ}` is a root of unity. -/
theorem eval_coeffX3_eq_zero_of_iterate_dW {γ : ℂ} (hγ : γ ≠ 0) {P : MvPolynomial (Fin 4) ℂ}
    {D₁ T : ℕ} (h0 : P.degreeOf 0 = 0) (h3 : P.degreeOf 3 ≤ D₁) (hT : D₁ + 1 ≤ T)
    {x : Fin 4 → ℂ} (hx : x 3 ≠ 0)
    (hvan : ∀ t < T, eval x ((⇑(dW γ))^[t] P) = 0) (j : ℕ) :
    eval x (coeffX3 j P) = 0 := by
  by_cases hj : D₁ < j
  · rw [coeffX3_eq_zero_of_degreeOf_lt (lt_of_le_of_lt h3 hj), map_zero]
  · have hj' : j < D₁ + 1 := by omega
    let f : Fin (D₁ + 1) → ℂ := fun i => -(γ * ((i : ℕ) : ℂ))
    let v : Fin (D₁ + 1) → ℂ := fun i => eval x (coeffX3 (i : ℕ) P) * x 3 ^ (i : ℕ)
    have hf : Function.Injective f := by
      intro i i' h
      have h1 : γ * ((i : ℕ) : ℂ) = γ * ((i' : ℕ) : ℂ) := neg_injective h
      have h2 : ((i : ℕ) : ℂ) = ((i' : ℕ) : ℂ) := mul_left_cancel₀ hγ h1
      exact Fin.ext (by exact_mod_cast h2)
    have hv : v = 0 := by
      apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
      intro t
      have ht := hvan (t : ℕ) (lt_of_lt_of_le t.2 hT)
      rw [iterate_dW_eq_sum γ h0 h3, map_sum, Finset.sum_range] at ht
      rw [← ht]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [v, f, smul_eval, map_mul, map_pow, eval_X]
      ring
    have hvj := congrFun hv ⟨j, hj'⟩
    simp only [v, Pi.zero_apply] at hvj
    exact (mul_eq_zero.mp hvj).resolve_right (pow_ne_zero _ hx)

/-! ## Section 4: the 2D additive grid on `𝔾_m²` (Tijdeman's zero estimate in the variable
`ζ = z₁ + z₂`) -/

/-- The frequencies `a l + b m` are pairwise distinct. -/
theorem freq_injective {a b : ℂ} (hab : LinearIndependent ℚ ![a, b]) {l m l' m' : ℕ}
    (h : a * (l : ℂ) + b * (m : ℂ) = a * (l' : ℂ) + b * (m' : ℂ)) : l = l' ∧ m = m' := by
  have h1 := (LinearIndependent.pair_iff.mp hab) ((l : ℚ) - (l' : ℚ)) ((m : ℚ) - (m' : ℚ)) (by
    simp only [Rat.smul_def]
    push_cast
    linear_combination h)
  constructor
  · have : (l : ℚ) = (l' : ℚ) := by linarith [h1.1]
    exact_mod_cast this
  · have : (m : ℚ) = (m' : ℚ) := by linarith [h1.2]
    exact_mod_cast this

/-- The lattice points `k₁ + k₂ τ` are pairwise distinct. -/
theorem latticePoint_injective {τ : ℂ} (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ)) {k₁ k₂ k₁' k₂' : ℕ}
    (h : (k₁ : ℂ) + (k₂ : ℂ) * τ = (k₁' : ℂ) + (k₂' : ℂ) * τ) : k₁ = k₁' ∧ k₂ = k₂' := by
  by_contra hne
  have hk : ((k₁ : ℤ) - (k₁' : ℤ)) ≠ 0 ∨ ((k₂ : ℤ) - (k₂' : ℤ)) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne ⟨by omega, by omega⟩
  refine lattice_sum_ne_zero hτ hk ?_
  push_cast
  linear_combination h

theorem norm_latticePoint_le {τ : ℂ} {S k₁ k₂ : ℕ} (h₁ : k₁ < S) (h₂ : k₂ < S) :
    ‖(k₁ : ℂ) + (k₂ : ℂ) * τ‖ ≤ (S : ℝ) * (1 + ‖τ‖) := by
  have h1 : ‖(k₁ : ℂ) + (k₂ : ℂ) * τ‖ ≤ (k₁ : ℝ) + (k₂ : ℝ) * ‖τ‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have h2 : (k₁ : ℝ) ≤ S := by exact_mod_cast h₁.le
  have h3 : (k₂ : ℝ) ≤ S := by exact_mod_cast h₂.le
  nlinarith [norm_nonneg τ]

/-- **2D additive grid.** A pure exponential sum `ζ ↦ ∑_{l,m ≤ D₁} c_{l,m} e^{(l a + m b) ζ}`
with `ℚ`-independent `a, b` that vanishes at the `S²` lattice points `k₁ + k₂ τ`
(`0 ≤ k₁, k₂ < S`, `τ ∉ ℚ`) has all coefficients zero, as soon as
`S² > (5/2)(D₁+1)² + 9 S (1+‖τ‖) D₁ (‖a‖+‖b‖)` (Tijdeman's zero estimate with `(D₁+1)²`
frequencies in the disc of radius `S (1 + ‖τ‖)`). -/
theorem expSum_grid_eq_zero {a b τ : ℂ} (hab : LinearIndependent ℚ ![a, b])
    (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ)) {D₁ S : ℕ}
    (hS : (5 / 2 : ℝ) * ((D₁ : ℝ) + 1) ^ 2 +
      9 * (S : ℝ) * (1 + ‖τ‖) * (D₁ : ℝ) * (‖a‖ + ‖b‖) < (S : ℝ) ^ 2)
    (c : Fin (D₁ + 1) × Fin (D₁ + 1) → ℂ)
    (hzero : ∀ k₁ < S, ∀ k₂ < S, ∑ x : Fin (D₁ + 1) × Fin (D₁ + 1),
      c x * Complex.exp ((a * ((x.1 : ℕ) : ℂ) + b * ((x.2 : ℕ) : ℂ)) *
        ((k₁ : ℂ) + (k₂ : ℂ) * τ)) = 0) :
    c = 0 := by
  classical
  by_contra hc
  let ω : Fin (D₁ + 1) × Fin (D₁ + 1) → ℂ :=
    fun x => a * ((x.1 : ℕ) : ℂ) + b * ((x.2 : ℕ) : ℂ)
  let Q : Fin (D₁ + 1) × Fin (D₁ + 1) → Polynomial ℂ := fun x => Polynomial.C (c x)
  have hωinj : ∀ x ∈ (Finset.univ : Finset (Fin (D₁ + 1) × Fin (D₁ + 1))),
      ∀ y ∈ (Finset.univ : Finset (Fin (D₁ + 1) × Fin (D₁ + 1))), ω x = ω y → x = y := by
    intro x _ y _ h
    obtain ⟨h1, h2⟩ := freq_injective hab h
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hne : ∃ z : ℂ, (∑ x, (Q x).eval z * Complex.exp (ω x * z)) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hc
    funext x
    have := expPoly_eq_zero_forall_imp Finset.univ Q ω hωinj hall x (Finset.mem_univ x)
    simpa [Q] using this
  let Z : Finset ℂ :=
    ((range S) ×ˢ (range S)).image (fun k : ℕ × ℕ => (k.1 : ℂ) + (k.2 : ℂ) * τ)
  have hZcard : Z.card = S * S := by
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
    intro k _ k' _ h
    obtain ⟨h1, h2⟩ := latticePoint_injective hτ h
    exact Prod.ext h1 h2
  have hZnorm : ∀ z ∈ Z, ‖z‖ ≤ (S : ℝ) * (1 + ‖τ‖) := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hk
    exact norm_latticePoint_le hk.1 hk.2
  have hZzero : ∀ z ∈ Z, (∑ x, (Q x).eval z * Complex.exp (ω x * z)) = 0 := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hk
    have := hzero k.1 hk.1 k.2 hk.2
    simpa [Q, ω] using this
  have hω : ∀ x, ‖ω x‖ ≤ (D₁ : ℝ) * (‖a‖ + ‖b‖) := by
    intro x
    have h1 : ((x.1 : ℕ) : ℝ) ≤ D₁ := by exact_mod_cast Nat.lt_succ_iff.mp x.1.2
    have h2 : ((x.2 : ℕ) : ℝ) ≤ D₁ := by exact_mod_cast Nat.lt_succ_iff.mp x.2.2
    calc ‖ω x‖ ≤ ‖a * ((x.1 : ℕ) : ℂ)‖ + ‖b * ((x.2 : ℕ) : ℂ)‖ := norm_add_le _ _
      _ = ‖a‖ * ((x.1 : ℕ) : ℝ) + ‖b‖ * ((x.2 : ℕ) : ℝ) := by
          rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      _ ≤ ‖a‖ * (D₁ : ℝ) + ‖b‖ * (D₁ : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg a))
            (mul_le_mul_of_nonneg_left h2 (norm_nonneg b))
      _ = (D₁ : ℝ) * (‖a‖ + ‖b‖) := by ring
  have hr : (0 : ℝ) ≤ (S : ℝ) * (1 + ‖τ‖) := by positivity
  have hΩ : (0 : ℝ) ≤ (D₁ : ℝ) * (‖a‖ + ‖b‖) := by positivity
  have h1 := tijdeman_fintype_simple_zero_count_bound Q ω (fun _ => 0)
    (fun x => by simp [Q]) hne hr hω Z hZnorm hZzero
  have h2 := rat_bound_of_log_bound hr hΩ h1
  have hsum : ((∑ _i : Fin (D₁ + 1) × Fin (D₁ + 1), (0 + 1) : ℕ) : ℝ) = ((D₁ : ℝ) + 1) ^ 2 := by
    simp
    ring
  rw [hsum, hZcard] at h2
  push_cast at h2
  nlinarith

/-! ## Section 5: one `W`-line per lattice point (ODE uniqueness) and the general engine -/

theorem expo_self (n : Fin 4 →₀ ℕ) : expo (n 0) (n 1) (n 2) (n 3) = n := by
  ext i
  fin_cases i
  · exact expo_apply_zero _ _ _ _
  · exact expo_apply_one _ _ _ _
  · exact expo_apply_two _ _ _ _
  · exact expo_apply_three _ _ _ _

theorem expo_eq_iff (i l m j : ℕ) (n : Fin 4 →₀ ℕ) :
    expo i l m j = n ↔ (j, i, l, m) = (n 3, n 0, n 1, n 2) := by
  constructor
  · intro h
    rw [← h, expo_apply_zero, expo_apply_one, expo_apply_two, expo_apply_three]
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hj, hi, hl, hm⟩ := h
    rw [hj, hi, hl, hm, expo_self]

open MvPolynomial in
/-- **Monomial expansion in a box.** A polynomial with partial degrees `≤ (D₀, D₁, D₂, D₃)` is
the sum of its monomials `X₀ⁱ X₁ˡ X₂ᵐ X₃ʲ` over the box (indexed as `(j, i, l, m)`). -/
theorem eq_sum_box_of_degreeOf_le {P : MvPolynomial (Fin 4) ℂ} {D₀ D₁ D₂ D₃ : ℕ}
    (h0 : P.degreeOf 0 ≤ D₀) (h1 : P.degreeOf 1 ≤ D₁) (h2 : P.degreeOf 2 ≤ D₂)
    (h3 : P.degreeOf 3 ≤ D₃) :
    P = ∑ x ∈ range (D₃ + 1) ×ˢ range (D₀ + 1) ×ˢ range (D₁ + 1) ×ˢ range (D₂ + 1),
      P.coeff (expo x.2.1 x.2.2.1 x.2.2.2 x.1) • monom4 x.2.1 x.2.2.1 x.2.2.2 x.1 := by
  classical
  ext n
  rw [coeff_sum]
  have hterm : ∀ x : ℕ × ℕ × ℕ × ℕ,
      (P.coeff (expo x.2.1 x.2.2.1 x.2.2.2 x.1) • monom4 x.2.1 x.2.2.1 x.2.2.2 x.1).coeff n =
        if x = (n 3, n 0, n 1, n 2) then P.coeff n else 0 := by
    rintro ⟨j, i, l, m⟩
    rw [coeff_smul, monom4_eq_monomial, coeff_monomial, smul_eq_mul]
    by_cases h : expo i l m j = n
    · have h' : (j, i, l, m) = (n 3, n 0, n 1, n 2) := (expo_eq_iff i l m j n).mp h
      simp only [h, ↓reduceIte, mul_one, h']
    · have h' : ¬ (j, i, l, m) = (n 3, n 0, n 1, n 2) := fun h' => h ((expo_eq_iff i l m j n).mpr h')
      simp only [h, ↓reduceIte, mul_zero, h']
  rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_ite_eq']
  by_cases hmem : (n 3, n 0, n 1, n 2) ∈
      range (D₃ + 1) ×ˢ range (D₀ + 1) ×ˢ range (D₁ + 1) ×ˢ range (D₂ + 1)
  · simp only [hmem, ↓reduceIte]
  · simp only [hmem, ↓reduceIte]
    simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hmem
    rcases hmem with h | h | h | h
    · exact coeff_eq_zero_of_degreeOf_lt (i := 3) (by omega)
    · exact coeff_eq_zero_of_degreeOf_lt (i := 0) (by omega)
    · exact coeff_eq_zero_of_degreeOf_lt (i := 1) (by omega)
    · exact coeff_eq_zero_of_degreeOf_lt (i := 2) (by omega)

open MvPolynomial in
/-- A polynomial in the box all of whose box coefficients vanish is zero. -/
theorem eq_zero_of_box_coeff_eq_zero {P : MvPolynomial (Fin 4) ℂ} {D₀ D₁ D₂ D₃ : ℕ}
    (h0 : P.degreeOf 0 ≤ D₀) (h1 : P.degreeOf 1 ≤ D₁) (h2 : P.degreeOf 2 ≤ D₂)
    (h3 : P.degreeOf 3 ≤ D₃)
    (hc : ∀ i ≤ D₀, ∀ l ≤ D₁, ∀ m ≤ D₂, ∀ j ≤ D₃, P.coeff (expo i l m j) = 0) : P = 0 := by
  rw [eq_sum_box_of_degreeOf_le h0 h1 h2 h3]
  refine Finset.sum_eq_zero fun x hx => ?_
  simp only [Finset.mem_product, Finset.mem_range] at hx
  rw [hc x.2.1 (by omega) x.2.2.1 (by omega) x.2.2.2 (by omega) x.1 (by omega), zero_smul]

open MvPolynomial in
/-- **Evaluation in a box**, sorted as `∑ⱼ ∑ᵢ (∑ₗ ∑ₘ c_{i l m j} x₁ˡ x₂ᵐ) x₀ⁱ x₃ʲ`. -/
theorem eval_eq_sum_box {P : MvPolynomial (Fin 4) ℂ} {D₀ D₁ D₂ D₃ : ℕ}
    (h0 : P.degreeOf 0 ≤ D₀) (h1 : P.degreeOf 1 ≤ D₁) (h2 : P.degreeOf 2 ≤ D₂)
    (h3 : P.degreeOf 3 ≤ D₃) (x : Fin 4 → ℂ) :
    eval x P = ∑ j ∈ range (D₃ + 1), ∑ i ∈ range (D₀ + 1),
      (∑ l ∈ range (D₁ + 1), ∑ m ∈ range (D₂ + 1),
        P.coeff (expo i l m j) * (x 1 ^ l * x 2 ^ m)) * x 0 ^ i * x 3 ^ j := by
  conv_lhs => rw [eq_sum_box_of_degreeOf_le h0 h1 h2 h3]
  rw [map_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_product, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [smul_eval, monom4, map_mul, map_pow, eval_X]
  ring

/-- The coefficient of `X₀ⁱ X₃ʲ` of `P`, evaluated at `(X₁, X₂) = (c₁, c₂)`. -/
noncomputable def boxCoeff (P : MvPolynomial (Fin 4) ℂ) (D₁ D₂ : ℕ) (c₁ c₂ : ℂ) (i j : ℕ) : ℂ :=
  ∑ l ∈ range (D₁ + 1), ∑ m ∈ range (D₂ + 1), P.coeff (expo i l m j) * (c₁ ^ l * c₂ ^ m)

open Polynomial in
/-- The polynomial coefficients `Rⱼ(s)` of the exponential polynomial
`s ↦ P(z₁ + s, c₁, c₂, e^{γ(z₂ - s)}) = ∑ⱼ Rⱼ(s) e^{-γ j s}`. -/
noncomputable def linePoly (P : MvPolynomial (Fin 4) ℂ) (D₀ D₁ D₂ : ℕ) (γ z₁ z₂ c₁ c₂ : ℂ)
    (j : ℕ) : ℂ[X] :=
  Polynomial.taylor z₁ (∑ i ∈ range (D₀ + 1),
    Polynomial.C (Complex.exp (γ * z₂) ^ j * boxCoeff P D₁ D₂ c₁ c₂ i j) * Polynomial.X ^ i)

open Polynomial in
theorem natDegree_linePoly_le (P : MvPolynomial (Fin 4) ℂ) (D₀ D₁ D₂ : ℕ) (γ z₁ z₂ c₁ c₂ : ℂ)
    (j : ℕ) : (linePoly P D₀ D₁ D₂ γ z₁ z₂ c₁ c₂ j).natDegree ≤ D₀ := by
  unfold linePoly
  rw [Polynomial.natDegree_taylor]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  rw [Finset.mem_range] at hi
  omega

open Polynomial in
theorem linePoly_eq_zero_imp {P : MvPolynomial (Fin 4) ℂ} {D₀ D₁ D₂ : ℕ} {γ z₁ z₂ c₁ c₂ : ℂ}
    {j : ℕ} (h : linePoly P D₀ D₁ D₂ γ z₁ z₂ c₁ c₂ j = 0) {i : ℕ} (hi : i ≤ D₀) :
    boxCoeff P D₁ D₂ c₁ c₂ i j = 0 := by
  classical
  unfold linePoly at h
  have h1 : (∑ i ∈ range (D₀ + 1),
      Polynomial.C (Complex.exp (γ * z₂) ^ j * boxCoeff P D₁ D₂ c₁ c₂ i j) * Polynomial.X ^ i :
        ℂ[X]) = 0 := by
    apply Polynomial.taylor_injective z₁
    rw [h, map_zero]
  have h2 := congrArg (fun p : ℂ[X] => p.coeff i) h1
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h2
  have hmem : i ∈ range (D₀ + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_ite_eq] at h2
  simp only [hmem, ↓reduceIte] at h2
  exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ (Complex.exp_ne_zero _))

open MvPolynomial in
/-- Along the `W`-line through `φ(z₁, z₂)` the polynomial `P` restricts to an exponential
polynomial with the `D₃ + 1` frequencies `0, -γ, …, -D₃ γ` and polynomial coefficients of degree
`≤ D₀`. -/
theorem eval_curve_eq_expPoly (a b γ z₁ z₂ : ℂ) {P : MvPolynomial (Fin 4) ℂ} {D₀ D₁ D₂ D₃ : ℕ}
    (h0 : P.degreeOf 0 ≤ D₀) (h1 : P.degreeOf 1 ≤ D₁) (h2 : P.degreeOf 2 ≤ D₂)
    (h3 : P.degreeOf 3 ≤ D₃) :
    (fun s : ℂ => eval (curve a b γ z₁ z₂ s) P) =
      expPoly (fun j : Fin (D₃ + 1) => linePoly P D₀ D₁ D₂ γ z₁ z₂
          (Complex.exp (a * (z₁ + z₂))) (Complex.exp (b * (z₁ + z₂))) (j : ℕ))
        (fun j : Fin (D₃ + 1) => -(γ * ((j : ℕ) : ℂ))) := by
  funext s
  rw [eval_eq_sum_box h0 h1 h2 h3]
  unfold expPoly
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hE : Complex.exp (γ * (z₂ - s)) ^ (j : ℕ) =
      Complex.exp (γ * z₂) ^ (j : ℕ) * Complex.exp (-(γ * ((j : ℕ) : ℂ)) * s) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    ring
  simp only [linePoly, Polynomial.taylor_eval, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, curve, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, boxCoeff]
  rw [hE, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

open MvPolynomial in
/-- **One `W`-line (ODE uniqueness).** If `s ↦ P(φ(z₁ + s, z₂ - s))` vanishes at `s = 0` to
order `T ≥ (D₀ + 1)(D₃ + 1)` (the order of the constant-coefficient differential equation
`∏_{j ≤ D₃} (d/ds + γ j)^{D₀+1}` that it satisfies) and `γ ≠ 0`, then every coefficient
polynomial of `X₀ⁱ X₃ʲ` vanishes at `(e^{a(z₁+z₂)}, e^{b(z₁+z₂)})`. No metric condition and no
condition on `e^{γ z₂}` (torsion) is needed. -/
theorem boxCoeff_eq_zero_of_jet {a b γ : ℂ} (hγ : γ ≠ 0) (z₁ z₂ : ℂ)
    {P : MvPolynomial (Fin 4) ℂ} {D₀ D₁ D₂ D₃ T : ℕ}
    (h0 : P.degreeOf 0 ≤ D₀) (h1 : P.degreeOf 1 ≤ D₁) (h2 : P.degreeOf 2 ≤ D₂)
    (h3 : P.degreeOf 3 ≤ D₃) (hT : (D₀ + 1) * (D₃ + 1) ≤ T)
    (hjet : ∀ t < T, iteratedDeriv t (fun s : ℂ => eval (curve a b γ z₁ z₂ s) P) 0 = 0)
    {i j : ℕ} (hi : i ≤ D₀) (hj : j ≤ D₃) :
    boxCoeff P D₁ D₂ (Complex.exp (a * (z₁ + z₂))) (Complex.exp (b * (z₁ + z₂))) i j = 0 := by
  classical
  set R : Fin (D₃ + 1) → Polynomial ℂ := fun j => linePoly P D₀ D₁ D₂ γ z₁ z₂
    (Complex.exp (a * (z₁ + z₂))) (Complex.exp (b * (z₁ + z₂))) (j : ℕ) with hR
  set ω : Fin (D₃ + 1) → ℂ := fun j => -(γ * ((j : ℕ) : ℂ)) with hω
  have hH : (fun s : ℂ => eval (curve a b γ z₁ z₂ s) P) = expPoly R ω :=
    eval_curve_eq_expPoly a b γ z₁ z₂ h0 h1 h2 h3
  have hdeg : ∀ j : Fin (D₃ + 1), (R j).natDegree ≤ (fun _ : Fin (D₃ + 1) => D₀) j :=
    fun j => natDegree_linePoly_le _ _ _ _ _ _ _ _ _ _
  have hode := diffOp_expPoly_eq_zero R ω (fun _ => D₀) hdeg
  have hN : (∑ _j : Fin (D₃ + 1), (D₀ + 1)) = (D₀ + 1) * (D₃ + 1) := by
    simp [mul_comm]
  have hall : ∀ z : ℂ, expPoly R ω z = 0 := by
    refine eq_zero_of_diffOp_eq_zero_and_iteratedDeriv_zero _ (differentiable_expPoly R ω) hode
      fun t ht => ?_
    rw [← hH]
    exact hjet t (lt_of_lt_of_le (hN ▸ ht) hT)
  have hωinj : ∀ x ∈ (Finset.univ : Finset (Fin (D₃ + 1))),
      ∀ y ∈ (Finset.univ : Finset (Fin (D₃ + 1))), ω x = ω y → x = y := by
    intro x _ y _ h
    have h1 : γ * ((x : ℕ) : ℂ) = γ * ((y : ℕ) : ℂ) := neg_injective h
    have h2 : ((x : ℕ) : ℂ) = ((y : ℕ) : ℂ) := mul_left_cancel₀ hγ h1
    exact Fin.ext (by exact_mod_cast h2)
  have hRj := expPoly_eq_zero_forall_imp Finset.univ R ω hωinj hall ⟨j, by omega⟩
    (Finset.mem_univ _)
  exact linePoly_eq_zero_imp hRj hi

/-! ## Section 6: the general engine and the two unconditional regimes -/

open MvPolynomial in
/-- **General engine (anisotropic form).** Let `a, b` be `ℚ`-linearly independent, `γ ≠ 0`,
`τ ∉ ℚ`. A polynomial of degree `≤ D₀` in `X₀`, `≤ D₁` in `X₁, X₂` and `≤ D₃` in `X₃` that
vanishes to order `T ≥ (D₀ + 1)(D₃ + 1)` along `D_W` at the `S²` lattice points is zero, as
soon as `S² > (5/2)(D₁+1)² + 9 S (1+‖τ‖) D₁ (‖a‖+‖b‖)`.

Each lattice point is treated on its own `W`-line (ODE uniqueness, `boxCoeff_eq_zero_of_jet`);
the points are then combined only through the variable `ζ = k₁ + k₂ τ`
(`expSum_grid_eq_zero`). -/
theorem eq_zero_of_vanishing_of_bounds {a b γ τ : ℂ} (hab : LinearIndependent ℚ ![a, b])
    (hγ : γ ≠ 0) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ)) {D₀ D₁ D₃ T S : ℕ}
    (hT : (D₀ + 1) * (D₃ + 1) ≤ T)
    (hS : (5 / 2 : ℝ) * ((D₁ : ℝ) + 1) ^ 2 +
      9 * (S : ℝ) * (1 + ‖τ‖) * (D₁ : ℝ) * (‖a‖ + ‖b‖) < (S : ℝ) ^ 2)
    {P : MvPolynomial (Fin 4) ℂ} (h0 : P.degreeOf 0 ≤ D₀) (h1 : P.degreeOf 1 ≤ D₁)
    (h2 : P.degreeOf 2 ≤ D₁) (h3 : P.degreeOf 3 ≤ D₃)
    (hvan : ∀ t < T, ∀ k₁ < S, ∀ k₂ < S,
      eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] P) = 0) :
    P = 0 := by
  apply eq_zero_of_box_coeff_eq_zero h0 h1 h2 h3
  intro i hi l hl m hm j hj
  have hc := expSum_grid_eq_zero hab hτ hS
    (fun x : Fin (D₁ + 1) × Fin (D₁ + 1) => P.coeff (expo i (x.1 : ℕ) (x.2 : ℕ) j)) (by
      intro k₁ hk₁ k₂ hk₂
      have hjet : ∀ t < T, iteratedDeriv t
          (fun s : ℂ => eval (curve a b γ (k₁ : ℂ) ((k₂ : ℂ) * τ) s) P) 0 = 0 := by
        intro t ht
        rw [iteratedDeriv_eval_curve_gridPoint, dWpow_apply]
        exact hvan t ht k₁ hk₁ k₂ hk₂
      have hbox := boxCoeff_eq_zero_of_jet (a := a) (b := b) hγ (k₁ : ℂ) ((k₂ : ℂ) * τ)
        h0 h1 h2 h3 hT hjet hi hj
      rw [← hbox]
      unfold boxCoeff
      rw [Fintype.sum_prod_type, Finset.sum_range]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      ring)
  exact congrFun hc (⟨l, by omega⟩, ⟨m, by omega⟩)

/-- Monotonicity of the multiplicity estimate: fewer monomials and more conditions. -/
theorem gaGm3ZeroEstimateAt_mono {a b γ τ : ℂ} {D₀ D₁ T S D₀' D₁' T' S' : ℕ}
    (h : GaGm3ZeroEstimateAt a b γ τ D₀ D₁ T S) (h0 : D₀' ≤ D₀) (h1 : D₁' ≤ D₁) (hT : T ≤ T')
    (hS : S ≤ S') : GaGm3ZeroEstimateAt a b γ τ D₀' D₁' T' S' :=
  fun P p0 p1 p2 p3 hvan => h P (p0.trans h0) (p1.trans h1) (p2.trans h1) (p3.trans h1)
    (fun t ht k₁ hk₁ k₂ hk₂ => hvan t (lt_of_lt_of_le ht hT) k₁ (lt_of_lt_of_le hk₁ hS) k₂
      (lt_of_lt_of_le hk₂ hS))

/-- **Part 2: the large-`T` regime.** For `ℚ`-independent `a, b`, `γ ≠ 0`, `τ ∉ ℚ`, the
multiplicity estimate `GaGm3ZeroEstimateAt a b γ τ D₀ D₁ T S` holds unconditionally for all
`D₀, D₁` as soon as `T ≥ (D₀ + 1)(D₁ + 1)` (the exact order of the differential equation along
one `W`-line; no metric term) and `S² > (5/2)(D₁+1)² + 9 S (1+‖τ‖) D₁ (‖a‖+‖b‖)`. The triple
`(a, b, γ)` need not be `ℚ`-independent and `e^{γτ}` may be a root of unity. -/
theorem gaGm3ZeroEstimateAt_of_large_T {a b γ τ : ℂ} (hab : LinearIndependent ℚ ![a, b])
    (hγ : γ ≠ 0) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ)) {D₀ D₁ T S : ℕ}
    (hT : (D₀ + 1) * (D₁ + 1) ≤ T)
    (hS : (5 / 2 : ℝ) * ((D₁ : ℝ) + 1) ^ 2 +
      9 * (S : ℝ) * (1 + ‖τ‖) * (D₁ : ℝ) * (‖a‖ + ‖b‖) < (S : ℝ) ^ 2) :
    GaGm3ZeroEstimateAt a b γ τ D₀ D₁ T S :=
  fun _ h0 h1 h2 h3 hvan => eq_zero_of_vanishing_of_bounds hab hγ hτ hT hS h0 h1 h2 h3 hvan

open MvPolynomial in
/-- **Part 1, explicit form: the complete pure-torus multiplicity estimate.** Let `a, b` be
`ℚ`-linearly independent, `γ ≠ 0`, `τ ∉ ℚ`. A polynomial `P` not involving `X₀`, of degree
`≤ D₁` in each of `X₁, X₂, X₃`, that vanishes to order `T ≥ D₁ + 1` along `D_W` at the `S²`
lattice points is zero, as soon as `S² > (5/2)(D₁+1)² + 9 S (1+‖τ‖) D₁ (‖a‖+‖b‖)`.

Full `ℚ`-independence of `(a, b, γ)` is not needed, and `e^{γτ}` may be a root of unity (such
as `e^{iπ} = -1`): the Vandermonde decoupling `eval_coeffX3_eq_zero_of_iterate_dW` separates the
`X₃`-components at each lattice point, and the 2D grid `expSum_grid_eq_zero` kills each
component. The statement does not mention the predicate `GaGm3ZeroEstimateAt`. -/
theorem pureTorus_eq_zero_of_vanishing {a b γ τ : ℂ} (hab : LinearIndependent ℚ ![a, b])
    (hγ : γ ≠ 0) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ)) {D₁ T S : ℕ} (hT : D₁ + 1 ≤ T)
    (hS : (5 / 2 : ℝ) * ((D₁ : ℝ) + 1) ^ 2 +
      9 * (S : ℝ) * (1 + ‖τ‖) * (D₁ : ℝ) * (‖a‖ + ‖b‖) < (S : ℝ) ^ 2)
    {P : MvPolynomial (Fin 4) ℂ} (h0 : P.degreeOf 0 = 0) (h1 : P.degreeOf 1 ≤ D₁)
    (h2 : P.degreeOf 2 ≤ D₁) (h3 : P.degreeOf 3 ≤ D₁)
    (hvan : ∀ t < T, ∀ k₁ < S, ∀ k₂ < S,
      eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] P) = 0) :
    P = 0 := by
  rw [eq_sum_coeffX3_mul_X_pow h3]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hQ : coeffX3 j P = 0 := by
    refine eq_zero_of_vanishing_of_bounds hab hγ hτ (D₀ := 0) (D₁ := D₁) (D₃ := 0) (T := 1)
      (S := S) (by norm_num) hS (h0 ▸ degreeOf_coeffX3_le j P 0)
      ((degreeOf_coeffX3_le j P 1).trans h1) ((degreeOf_coeffX3_le j P 2).trans h2)
      (degreeOf_three_coeffX3 j P).le ?_
    intro t ht k₁ hk₁ k₂ hk₂
    obtain rfl : t = 0 := by omega
    simp only [Function.iterate_zero, id_eq]
    refine eval_coeffX3_eq_zero_of_iterate_dW hγ h0 h3 hT (x := gridPoint a b γ τ k₁ k₂) ?_
      (fun t ht => hvan t ht k₁ hk₁ k₂ hk₂) j
    simp [gridPoint, Complex.exp_ne_zero]
  rw [hQ, zero_mul]

/-- **Part 1: the complete pure-torus multiplicity estimate (`D₀ = 0`)**, in terms of the
Stage-2 predicate: for `ℚ`-independent `a, b`, `γ ≠ 0`, `τ ∉ ℚ`,
`GaGm3ZeroEstimateAt a b γ τ 0 D₁ T S` holds as soon as `D₁ + 1 ≤ T` and
`S² > (5/2)(D₁+1)² + 9 S (1+‖τ‖) D₁ (‖a‖+‖b‖)` (see `pureTorus_eq_zero_of_vanishing`). -/
theorem gaGm3ZeroEstimateAt_zero_of_bounds {a b γ τ : ℂ} (hab : LinearIndependent ℚ ![a, b])
    (hγ : γ ≠ 0) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ)) {D₁ T S : ℕ} (hT : D₁ + 1 ≤ T)
    (hS : (5 / 2 : ℝ) * ((D₁ : ℝ) + 1) ^ 2 +
      9 * (S : ℝ) * (1 + ‖τ‖) * (D₁ : ℝ) * (‖a‖ + ‖b‖) < (S : ℝ) ^ 2) :
    GaGm3ZeroEstimateAt a b γ τ 0 D₁ T S :=
  fun _ h0 h1 h2 h3 hvan =>
    pureTorus_eq_zero_of_vanishing hab hγ hτ hT hS (Nat.le_zero.mp h0) h1 h2 h3 hvan

/-- The Tijdeman condition of `expSum_grid_eq_zero` holds as soon as `S ≥ C (D₁ + 1)`, with a
constant `C` depending only on `a, b, τ`. -/
theorem exists_grid_constant (a b τ : ℂ) : ∃ C : ℕ, 1 ≤ C ∧ ∀ D₁ S : ℕ, C * (D₁ + 1) ≤ S →
    (5 / 2 : ℝ) * ((D₁ : ℝ) + 1) ^ 2 +
      9 * (S : ℝ) * (1 + ‖τ‖) * (D₁ : ℝ) * (‖a‖ + ‖b‖) < (S : ℝ) ^ 2 := by
  obtain ⟨K, hK⟩ := exists_nat_ge (9 * (1 + ‖τ‖) * (‖a‖ + ‖b‖))
  refine ⟨K + 3, by omega, fun D₁ S hS => ?_⟩
  have hS' : ((K : ℝ) + 3) * ((D₁ : ℝ) + 1) ≤ (S : ℝ) := by exact_mod_cast hS
  have hD : (0 : ℝ) ≤ (D₁ : ℝ) := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg _
  have h1 : 9 * (S : ℝ) * (1 + ‖τ‖) * (D₁ : ℝ) * (‖a‖ + ‖b‖) ≤ (K : ℝ) * ((S : ℝ) * (D₁ : ℝ)) := by
    have h : 9 * (S : ℝ) * (1 + ‖τ‖) * (D₁ : ℝ) * (‖a‖ + ‖b‖) =
        (9 * (1 + ‖τ‖) * (‖a‖ + ‖b‖)) * ((S : ℝ) * (D₁ : ℝ)) := by ring
    rw [h]
    exact mul_le_mul_of_nonneg_right hK (mul_nonneg hS0 hD)
  have h2 : (S : ℝ) * (((K : ℝ) + 3) * ((D₁ : ℝ) + 1)) ≤ (S : ℝ) * (S : ℝ) :=
    mul_le_mul_of_nonneg_left hS' hS0
  have h3 : (D₁ : ℝ) + 1 ≤ (S : ℝ) := by nlinarith
  have h4 : ((D₁ : ℝ) + 1) * ((D₁ : ℝ) + 1) ≤ (S : ℝ) * ((D₁ : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right h3 (by linarith)
  have h5 : (0 : ℝ) ≤ (K : ℝ) * (S : ℝ) := mul_nonneg hK0 hS0
  nlinarith

/-- **Part 1, regime form**, in the shape of `GaGm3ZeroEstimate`: one constant `C`, the
conditions `C (D₁ + 1) ≤ S` and `D₁ + 1 ≤ T`. -/
theorem exists_const_gaGm3ZeroEstimateAt_zero {a b γ τ : ℂ} (hab : LinearIndependent ℚ ![a, b])
    (hγ : γ ≠ 0) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ)) :
    ∃ C : ℕ, ∀ D₁ T S : ℕ, C * (D₁ + 1) ≤ S → D₁ + 1 ≤ T →
      GaGm3ZeroEstimateAt a b γ τ 0 D₁ T S := by
  obtain ⟨C, -, hC⟩ := exists_grid_constant a b τ
  exact ⟨C, fun D₁ T S hS hT => gaGm3ZeroEstimateAt_zero_of_bounds hab hγ hτ hT (hC D₁ S hS)⟩

/-- **Part 2, regime form**, in the shape of `GaGm3ZeroEstimate`: one constant `C`, the
conditions `C (D₁ + 1) ≤ S` and `(D₀ + 1)(D₁ + 1) ≤ T`. -/
theorem exists_const_gaGm3ZeroEstimateAt_of_large_T {a b γ τ : ℂ}
    (hab : LinearIndependent ℚ ![a, b]) (hγ : γ ≠ 0) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ)) :
    ∃ C : ℕ, ∀ D₀ D₁ T S : ℕ, C * (D₁ + 1) ≤ S → (D₀ + 1) * (D₁ + 1) ≤ T →
      GaGm3ZeroEstimateAt a b γ τ D₀ D₁ T S := by
  obtain ⟨C, -, hC⟩ := exists_grid_constant a b τ
  exact ⟨C, fun D₀ D₁ T S hS hT => gaGm3ZeroEstimateAt_of_large_T hab hγ hτ hT (hC D₁ S hS)⟩

theorem scale_S_bound {C N : ℕ} (hN : 2 * C ≤ N) : C * (N ^ 7 + 1) ≤ N ^ 11 := by
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · have hC : C = 0 := by omega
    simp [hC]
  have h1 : 1 ≤ N ^ 7 := Nat.one_le_pow 7 N hN0
  calc C * (N ^ 7 + 1) ≤ C * (2 * N ^ 7) := Nat.mul_le_mul_left _ (by omega)
    _ = (2 * C) * N ^ 7 := by ring
    _ ≤ N * N ^ 7 := Nat.mul_le_mul_right _ hN
    _ = N ^ 8 := by ring
    _ ≤ N ^ 11 := Nat.pow_le_pow_right hN0 (by norm_num)

theorem scale_T_bound {N : ℕ} (hN : 2 ≤ N) : N ^ 7 + 1 ≤ N ^ 18 := by
  have h1 : 1 ≤ N ^ 7 := Nat.one_le_pow 7 N (by omega)
  calc N ^ 7 + 1 ≤ 2 * N ^ 7 := by omega
    _ ≤ N * N ^ 7 := Nat.mul_le_mul_right _ hN
    _ = N ^ 8 := by ring
    _ ≤ N ^ 18 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem scale_lowX0_T_bound {N : ℕ} (hN : 4 ≤ N) : (N ^ 10 + 1) * (N ^ 7 + 1) ≤ N ^ 18 := by
  have h1 : 1 ≤ N ^ 7 := Nat.one_le_pow 7 N (by omega)
  have h2 : 1 ≤ N ^ 10 := Nat.one_le_pow 10 N (by omega)
  calc (N ^ 10 + 1) * (N ^ 7 + 1) ≤ (2 * N ^ 10) * (2 * N ^ 7) :=
        Nat.mul_le_mul (by omega) (by omega)
    _ = 4 * N ^ 17 := by ring
    _ ≤ N * N ^ 17 := Nat.mul_le_mul_right _ hN
    _ = N ^ 18 := by ring

open MvPolynomial in
/-- **Part 1 on the engine's scale, explicit form.** For `ℚ`-independent `a, b`, `γ ≠ 0`,
`τ ∉ ℚ` and all large `N`: a polynomial not involving `X₀`, of degree `≤ N⁷` in `X₁, X₂, X₃`,
vanishing to order `N¹⁸` along `D_W` at the lattice points `φ(k₁, k₂τ)`, `0 ≤ k₁, k₂ < N¹¹`, is
zero. This is the `X₀`-free part of the Stage-2 target, and it is unconditional. -/
theorem pureTorus_eq_zero_onScale {a b γ τ : ℂ} (hab : LinearIndependent ℚ ![a, b])
    (hγ : γ ≠ 0) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ P : MvPolynomial (Fin 4) ℂ,
      P.degreeOf 0 = 0 → P.degreeOf 1 ≤ N ^ 7 → P.degreeOf 2 ≤ N ^ 7 → P.degreeOf 3 ≤ N ^ 7 →
      (∀ t < N ^ 18, ∀ k₁ < N ^ 11, ∀ k₂ < N ^ 11,
        eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] P) = 0) → P = 0 := by
  obtain ⟨C, hC1, hC⟩ := exists_grid_constant a b τ
  refine ⟨2 * C, fun N hN P h0 h1 h2 h3 hvan => ?_⟩
  exact pureTorus_eq_zero_of_vanishing hab hγ hτ (scale_T_bound (by omega))
    (hC _ _ (scale_S_bound hN)) h0 h1 h2 h3 hvan

/-- **Part 1 on the engine's scale**, in terms of the Stage-2 predicate:
`GaGm3ZeroEstimateAt a b γ τ 0 N⁷ N¹⁸ N¹¹` for all large `N`. -/
theorem gaGm3ZeroEstimateOnScale_zero {a b γ τ : ℂ} (hab : LinearIndependent ℚ ![a, b])
    (hγ : γ ≠ 0) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → GaGm3ZeroEstimateAt a b γ τ 0 (N ^ 7) (N ^ 18) (N ^ 11) := by
  obtain ⟨N₀, hN₀⟩ := pureTorus_eq_zero_onScale hab hγ hτ
  exact ⟨N₀, fun N hN P h0 h1 h2 h3 hvan => hN₀ N hN P (Nat.le_zero.mp h0) h1 h2 h3 hvan⟩

open MvPolynomial in
/-- **Part 2 on the engine's scale with the `X₀`-degree cut from `N¹⁸` to `N¹⁰`, explicit
form.** For `ℚ`-independent `a, b`, `γ ≠ 0`, `τ ∉ ℚ` and all large `N`: a polynomial of degree
`≤ N¹⁰` in `X₀` and `≤ N⁷` in `X₁, X₂, X₃`, vanishing to order `N¹⁸` along `D_W` at the lattice
points `φ(k₁, k₂τ)`, `0 ≤ k₁, k₂ < N¹¹`, is zero. (The Stage-2 target needs the `X₀`-degree
`N¹⁸`; there `T = N¹⁸ < (D₀+1)(D₁+1)` and the lattice points have to be combined.) -/
theorem lowX0Degree_eq_zero_onScale {a b γ τ : ℂ} (hab : LinearIndependent ℚ ![a, b])
    (hγ : γ ≠ 0) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ P : MvPolynomial (Fin 4) ℂ,
      P.degreeOf 0 ≤ N ^ 10 → P.degreeOf 1 ≤ N ^ 7 → P.degreeOf 2 ≤ N ^ 7 →
      P.degreeOf 3 ≤ N ^ 7 →
      (∀ t < N ^ 18, ∀ k₁ < N ^ 11, ∀ k₂ < N ^ 11,
        eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] P) = 0) → P = 0 := by
  obtain ⟨C, hC1, hC⟩ := exists_grid_constant a b τ
  refine ⟨2 * C + 4, fun N hN P h0 h1 h2 h3 hvan => ?_⟩
  exact eq_zero_of_vanishing_of_bounds hab hγ hτ (scale_lowX0_T_bound (by omega))
    (hC _ _ (scale_S_bound (by omega))) h0 h1 h2 h3 hvan

/-- **Part 2 on the engine's scale with the `X₀`-degree cut to `N¹⁰`**, in terms of the Stage-2
predicate: `GaGm3ZeroEstimateAt a b γ τ N¹⁰ N⁷ N¹⁸ N¹¹` for all large `N`. -/
theorem gaGm3ZeroEstimateOnScale_lowX0Degree {a b γ τ : ℂ} (hab : LinearIndependent ℚ ![a, b])
    (hγ : γ ≠ 0) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      GaGm3ZeroEstimateAt a b γ τ (N ^ 10) (N ^ 7) (N ^ 18) (N ^ 11) := by
  obtain ⟨N₀, hN₀⟩ := lowX0Degree_eq_zero_onScale hab hγ hτ
  exact ⟨N₀, fun N hN P h0 h1 h2 h3 hvan => hN₀ N hN P h0 h1 h2 h3 hvan⟩

open MvPolynomial in
/-- Unfolding of the negated predicate: the multiplicity estimate fails at `(D₀, D₁, T, S)` iff
some non-zero polynomial in the box satisfies all the vanishing conditions. -/
theorem not_gaGm3ZeroEstimateAt_iff_exists {a b γ τ : ℂ} {D₀ D₁ T S : ℕ} :
    ¬ GaGm3ZeroEstimateAt a b γ τ D₀ D₁ T S ↔
      ∃ P : MvPolynomial (Fin 4) ℂ, P ≠ 0 ∧ P.degreeOf 0 ≤ D₀ ∧ P.degreeOf 1 ≤ D₁ ∧
        P.degreeOf 2 ≤ D₁ ∧ P.degreeOf 3 ≤ D₁ ∧
        ∀ t < T, ∀ k₁ < S, ∀ k₂ < S,
          eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] P) = 0 := by
  constructor
  · intro h
    by_contra hne
    apply h
    intro P h0 h1 h2 h3 hvan
    by_contra hP
    exact hne ⟨P, hP, h0, h1, h2, h3, hvan⟩
  · rintro ⟨P, hP, h0, h1, h2, h3, hvan⟩ hZ
    exact hP (hZ P h0 h1 h2 h3 hvan)

/-! ## Section 7: exact Darboux classification of `D_W` and coprimality -/

open MvPolynomial in
/-- A polynomial all of whose partial degrees vanish is a constant. -/
theorem eq_C_of_degreeOf_eq_zero {Q : MvPolynomial (Fin 4) ℂ} (h : ∀ i, Q.degreeOf i = 0) :
    Q = C (Q.coeff 0) := by
  classical
  ext m
  rw [coeff_C]
  by_cases hm : 0 = m
  · subst hm
    simp
  · simp only [hm, ↓reduceIte]
    by_contra hne
    apply hm
    have hmem : m ∈ Q.support := mem_support_iff.mpr hne
    ext i
    have := monomial_le_degreeOf i hmem
    rw [h i] at this
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega

open MvPolynomial in
/-- If `P ∣ D_W P`, the cofactor is a constant: `P` is an eigenvector of `D_W` (no hypothesis on
`γ`). -/
theorem exists_dW_eq_C_mul_of_dvd {γ : ℂ} {P : MvPolynomial (Fin 4) ℂ} (h : P ∣ dW γ P) :
    ∃ c : ℂ, dW γ P = C c * P := by
  by_cases hP : P = 0
  · exact ⟨0, by simp [hP]⟩
  obtain ⟨Q, hQ⟩ := h
  by_cases hQ0 : Q = 0
  · exact ⟨0, by rw [hQ, hQ0]; simp⟩
  have hdeg : ∀ i, Q.degreeOf i = 0 := by
    intro i
    have h1 := degreeOf_dW_le γ P i
    rw [hQ, degreeOf_mul_eq hP hQ0] at h1
    omega
  refine ⟨Q.coeff 0, ?_⟩
  rw [hQ, mul_comm]
  congr 1
  exact eq_C_of_degreeOf_eq_zero hdeg

open MvPolynomial in
/-- **Structure of the eigenvectors of `D_W`.** If `P ≠ 0` and `D_W P = c P`, then `P` does not
involve `X₀`, the eigenvalue is `c = -γ j` for some `j : ℕ`, and `γ (m₃ - j) = 0` for every
monomial `m` of `P`. -/
theorem eigen_dW_structure {γ c : ℂ} {P : MvPolynomial (Fin 4) ℂ} (hP : P ≠ 0)
    (h : dW γ P = C c * P) :
    P.degreeOf 0 = 0 ∧ ∃ j : ℕ, c = -(γ * (j : ℂ)) ∧
      ∀ m ∈ P.support, γ * ((m 3 : ℂ) - (j : ℂ)) = 0 := by
  classical
  have hstar : ∀ m : Fin 4 →₀ ℕ,
      ((m 0 : ℂ) + 1) * P.coeff (m + Finsupp.single 0 1) - γ * (m 3 : ℂ) * P.coeff m =
        c * P.coeff m := by
    intro m
    rw [← coeff_dW, h, coeff_C_mul]
  have hsupp : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    exact hP (support_eq_empty.mp he)
  obtain ⟨mstar, hmem, hmax⟩ := Finset.exists_mem_eq_sup P.support hsupp (fun m => m 0)
  have hd : P.degreeOf 0 = mstar 0 := by rw [degreeOf_eq_sup, hmax]
  have hcoeff : P.coeff mstar ≠ 0 := mem_support_iff.mp hmem
  have htop : P.coeff (mstar + Finsupp.single 0 1) = 0 :=
    coeff_eq_zero_of_degreeOf_lt (i := 0) (by simp [hd])
  have hc : c = -(γ * (mstar 3 : ℂ)) := by
    have h1 := hstar mstar
    rw [htop, mul_zero, zero_sub] at h1
    have h2 : (c + γ * (mstar 3 : ℂ)) * P.coeff mstar = 0 := by linear_combination -h1
    have h3 := (mul_eq_zero.mp h2).resolve_right hcoeff
    linear_combination h3
  have hd0 : P.degreeOf 0 = 0 := by
    by_contra hne
    have hpos : 1 ≤ mstar 0 := by omega
    have h1 : mstar - Finsupp.single 0 1 + Finsupp.single 0 1 = mstar :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hpos)
    have h2 : (((mstar - Finsupp.single 0 1 : Fin 4 →₀ ℕ) 0 : ℕ) : ℂ) + 1 = (mstar 0 : ℂ) := by
      have : (mstar - Finsupp.single 0 1 : Fin 4 →₀ ℕ) 0 + 1 = mstar 0 := by
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
        omega
      exact_mod_cast this
    have h3 : (mstar - Finsupp.single 0 1 : Fin 4 →₀ ℕ) 3 = mstar 3 := by
      simp
    have h4 := hstar (mstar - Finsupp.single 0 1)
    rw [h1, h2, h3, hc] at h4
    have h5 : (mstar 0 : ℂ) * P.coeff mstar = 0 := by linear_combination h4
    rcases mul_eq_zero.mp h5 with h6 | h6
    · have : mstar 0 = 0 := by exact_mod_cast h6
      omega
    · exact hcoeff h6
  refine ⟨hd0, mstar 3, hc, fun m hm => ?_⟩
  have htop' : P.coeff (m + Finsupp.single 0 1) = 0 :=
    coeff_eq_zero_of_degreeOf_lt (i := 0) (by simp [hd0])
  have h1 := hstar m
  rw [htop', hc] at h1
  have h2 : (γ * ((m 3 : ℂ) - (mstar 3 : ℂ))) * P.coeff m = 0 := by linear_combination -h1
  exact (mul_eq_zero.mp h2).resolve_right (mem_support_iff.mp hm)

open MvPolynomial in
/-- `P` is a single `X₃ʲ`-component iff all its monomials have `X₃`-exponent `j`. -/
theorem eq_coeffX3_mul_X_pow_iff {P : MvPolynomial (Fin 4) ℂ} {j : ℕ} :
    P = coeffX3 j P * X 3 ^ j ↔ ∀ m ∈ P.support, m 3 = j := by
  constructor
  · intro h m hm
    by_contra hne
    apply mem_support_iff.mp hm
    have h1 : P.coeff m = (coeffX3 j P * X 3 ^ j).coeff m := by rw [← h]
    rw [h1, coeff_coeffX3_mul_X_pow]
    simp only [hne, ↓reduceIte]
  · intro h
    ext n
    rw [coeff_coeffX3_mul_X_pow]
    by_cases hn : n 3 = j
    · simp only [hn, ↓reduceIte]
    · simp only [hn, ↓reduceIte]
      by_contra hne
      exact hn (h n (mem_support_iff.mpr hne))

open MvPolynomial in
/-- The eigen-relation `D_W (Q · X₃ʲ) = -γ j · (Q · X₃ʲ)` for `X₀`-free `P = Q · X₃ʲ`. -/
theorem dW_eq_of_eq_coeffX3_mul_X_pow (γ : ℂ) {P : MvPolynomial (Fin 4) ℂ}
    (h0 : P.degreeOf 0 = 0) {j : ℕ} (hj : P = coeffX3 j P * X 3 ^ j) :
    dW γ P = -(C (γ * (j : ℂ))) * P := by
  have h1 := dW_coeffX3_mul_X_pow γ h0 j
  rw [← hj] at h1
  rw [h1, smul_eq_C_mul, map_neg]

open MvPolynomial in
/-- `P ∣ D_W P` forces `P` to be free of `X₀`, for every `γ`. -/
theorem degreeOf_zero_of_dvd_dW {γ : ℂ} {P : MvPolynomial (Fin 4) ℂ} (h : P ∣ dW γ P) :
    P.degreeOf 0 = 0 := by
  by_cases hP : P = 0
  · rw [hP, degreeOf_zero]
  obtain ⟨c, hc⟩ := exists_dW_eq_C_mul_of_dvd h
  exact (eigen_dW_structure hP hc).1

open MvPolynomial in
/-- **Exact `D_W`-Darboux classification** (`γ ≠ 0`): `P ∣ D_W P` if and only if `P` does not
involve `X₀` and `P = coeffX3 j P * X₃ʲ` for some `j` (a polynomial in `X₁, X₂` times a power of
`X₃`); then `D_W P = -γ j · P` (`dW_eq_of_eq_coeffX3_mul_X_pow`). -/
theorem dW_dvd_iff {γ : ℂ} (hγ : γ ≠ 0) (P : MvPolynomial (Fin 4) ℂ) :
    P ∣ dW γ P ↔ P.degreeOf 0 = 0 ∧ ∃ j : ℕ, P = coeffX3 j P * X 3 ^ j := by
  constructor
  · intro h
    by_cases hP : P = 0
    · subst hP
      exact ⟨by simp, 0, by simp⟩
    obtain ⟨c, hc⟩ := exists_dW_eq_C_mul_of_dvd h
    obtain ⟨hd0, j, -, hj⟩ := eigen_dW_structure hP hc
    refine ⟨hd0, j, eq_coeffX3_mul_X_pow_iff.mpr fun m hm => ?_⟩
    have h1 := (mul_eq_zero.mp (hj m hm)).resolve_left hγ
    have h2 : (m 3 : ℂ) = (j : ℂ) := sub_eq_zero.mp h1
    exact_mod_cast h2
  · rintro ⟨h0, j, hj⟩
    rw [dW_eq_of_eq_coeffX3_mul_X_pow γ h0 hj]
    exact Dvd.intro_left _ rfl

open MvPolynomial in
/-- **Coprimality (any `γ`).** An irreducible polynomial that involves `X₀` is relatively prime
to its `D_W`-derivative: `{P = 0} ∩ {D_W P = 0}` has no component of codimension one. -/
theorem isRelPrime_dW_of_irreducible (γ : ℂ) {P : MvPolynomial (Fin 4) ℂ} (hP : Irreducible P)
    (h0 : 0 < P.degreeOf 0) : IsRelPrime P (dW γ P) := by
  rw [hP.isRelPrime_iff_not_dvd]
  intro hdvd
  have := degreeOf_zero_of_dvd_dW hdvd
  omega

open MvPolynomial in
/-- **Coprimality, exact form for irreducible `P`** (`γ ≠ 0`): `P` and `D_W P` are relatively
prime unless `P` is an `X₀`-free polynomial in `X₁, X₂` times a power of `X₃`. -/
theorem isRelPrime_dW_iff_of_irreducible {γ : ℂ} (hγ : γ ≠ 0) {P : MvPolynomial (Fin 4) ℂ}
    (hP : Irreducible P) :
    IsRelPrime P (dW γ P) ↔ ¬ (P.degreeOf 0 = 0 ∧ ∃ j : ℕ, P = coeffX3 j P * X 3 ^ j) := by
  rw [hP.isRelPrime_iff_not_dvd, dW_dvd_iff hγ]

open MvPolynomial in
/-- **Coprimality away from the two invariant families** (`γ ≠ 0`): an irreducible `P` that is
not divisible by `X₃` and is not a polynomial in `X₁, X₂` alone is relatively prime to
`D_W P`. -/
theorem isRelPrime_dW_of_irreducible_of_not_X_dvd {γ : ℂ} (hγ : γ ≠ 0)
    {P : MvPolynomial (Fin 4) ℂ} (hP : Irreducible P) (hX : ¬ (X 3 ∣ P))
    (h : ¬ (P.degreeOf 0 = 0 ∧ P.degreeOf 3 = 0)) : IsRelPrime P (dW γ P) := by
  rw [isRelPrime_dW_iff_of_irreducible hγ hP]
  rintro ⟨h0, j, hj⟩
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · apply h
    refine ⟨h0, ?_⟩
    rw [hj, pow_zero, mul_one]
    exact degreeOf_three_coeffX3 0 P
  · apply hX
    rw [hj]
    exact Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _

/-! ## Section 8: the Stage-2 hypotheses class (`X₀`-free slice) and the `π`-data -/

/-- The first two entries of a `ℚ`-independent triple are `ℚ`-independent. -/
theorem linearIndependent_pair_of_triple {a b γ : ℂ} (h3 : LinearIndependent ℚ ![a, b, γ]) :
    LinearIndependent ℚ ![a, b] := by
  have h := h3.comp (Fin.castSucc : Fin 2 → Fin 3) (Fin.castSucc_injective 2)
  have he : (![a, b, γ] ∘ (Fin.castSucc : Fin 2 → Fin 3)) = ![a, b] := by
    funext i
    fin_cases i <;> rfl
  rwa [he] at h

/-- **The `X₀`-free slice of `GaGm3ZeroEstimateOnScaleStatement` is a theorem.** Under exactly
the hypotheses of the Stage-2 statement (`(a, b, γ)` `ℚ`-independent, `τ ∉ ℚ`), the multiplicity
estimate on the engine's scale holds for all polynomials not involving `X₀`. -/
theorem gaGm3ZeroEstimateOnScaleStatement_zero_slice :
    ∀ a b γ τ : ℂ, LinearIndependent ℚ ![a, b, γ] → (¬ ∃ q : ℚ, τ = (q : ℂ)) →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → GaGm3ZeroEstimateAt a b γ τ 0 (N ^ 7) (N ^ 18) (N ^ 11) :=
  fun _ _ _ _ h3 hτ => gaGm3ZeroEstimateOnScale_zero (linearIndependent_pair_of_triple h3)
    (by simpa using h3.ne_zero 2) hτ

/-- **The low-`X₀`-degree slice of `GaGm3ZeroEstimateOnScaleStatement` is a theorem**
(`X₀`-degree `N¹⁰` instead of `N¹⁸`). -/
theorem gaGm3ZeroEstimateOnScaleStatement_lowX0Degree_slice :
    ∀ a b γ τ : ℂ, LinearIndependent ℚ ![a, b, γ] → (¬ ∃ q : ℚ, τ = (q : ℂ)) →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        GaGm3ZeroEstimateAt a b γ τ (N ^ 10) (N ^ 7) (N ^ 18) (N ^ 11) :=
  fun _ _ _ _ h3 hτ => gaGm3ZeroEstimateOnScale_lowX0Degree (linearIndependent_pair_of_triple h3)
    (by simpa using h3.ne_zero 2) hτ

/-! ## Section 9: O3 sharpness and hypothesis-necessity witnesses -/

open MvPolynomial in
/-- A derivation lowers the order of divisibility by at most one. -/
theorem pow_dvd_dW (γ : ℂ) (A : MvPolynomial (Fin 4) ℂ) (k : ℕ) {Q : MvPolynomial (Fin 4) ℂ}
    (h : A ^ (k + 1) ∣ Q) : A ^ k ∣ dW γ Q := by
  obtain ⟨R, rfl⟩ := h
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
  refine dvd_add ?_ ?_
  · exact Dvd.dvd.mul_right (pow_dvd_pow A (Nat.le_succ k)) _
  · exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_refl _) _) _) _

open MvPolynomial in
theorem pow_sub_dvd_iterate_dW (γ : ℂ) (A : MvPolynomial (Fin 4) ℂ) (n : ℕ) :
    ∀ t : ℕ, t ≤ n → A ^ (n - t) ∣ (⇑(dW γ))^[t] (A ^ n)
  | 0, _ => by simp
  | t + 1, ht => by
    rw [Function.iterate_succ_apply']
    apply pow_dvd_dW
    have h := pow_sub_dvd_iterate_dW γ A n t (by omega)
    rwa [show n - (t + 1) + 1 = n - t by omega]

open MvPolynomial in
theorem X3_pow_sub_one_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    (X 3 ^ n + C (-1) : MvPolynomial (Fin 4) ℂ) ≠ 0 := by
  intro h
  have h1 := congrArg (eval (fun _ : Fin 4 => (2 : ℂ))) h
  simp only [map_add, map_pow, eval_X, eval_C, map_zero] at h1
  have h2 : (2 : ℂ) ^ n = 1 := by linear_combination h1
  have h3 : ((2 ^ n : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
    push_cast
    exact h2
  have h4 : 2 ^ n = 1 := by exact_mod_cast h3
  have h5 : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  omega

open MvPolynomial in
theorem degreeOf_X3_pow_sub_one_le (n : ℕ) (i : Fin 4) :
    (X 3 ^ n + C (-1) : MvPolynomial (Fin 4) ℂ).degreeOf i ≤ if i = 3 then n else 0 := by
  classical
  refine (degreeOf_add_le _ _ _).trans ?_
  rw [degreeOf_C, max_eq_left (Nat.zero_le _)]
  refine (degreeOf_pow_le _ _ _).trans ?_
  rw [degreeOf_X]
  split_ifs <;> simp

open MvPolynomial in
theorem degreeOf_three_X3_pow_sub_one_pow_le (n T : ℕ) :
    ((X 3 ^ n + C (-1) : MvPolynomial (Fin 4) ℂ) ^ T).degreeOf 3 ≤ n * T := by
  refine (degreeOf_pow_le _ _ _).trans ?_
  have h1 := degreeOf_X3_pow_sub_one_le n 3
  simp only [↓reduceIte] at h1
  calc T * _ ≤ T * n := Nat.mul_le_mul_left _ h1
    _ = n * T := Nat.mul_comm _ _

open MvPolynomial in
theorem degreeOf_X3_pow_sub_one_pow_of_ne (n T : ℕ) {i : Fin 4} (hi : i ≠ 3) :
    ((X 3 ^ n + C (-1) : MvPolynomial (Fin 4) ℂ) ^ T).degreeOf i = 0 := by
  apply Nat.le_zero.mp
  refine (degreeOf_pow_le _ _ _).trans ?_
  have h1 := degreeOf_X3_pow_sub_one_le n i
  simp only [hi, ↓reduceIte] at h1
  rw [Nat.le_zero.mp h1, mul_zero]

open MvPolynomial in
/-- If `e^{γτ}` is an `n`-th root of unity, `(X₃ⁿ - 1)^T` vanishes to order `T` along `D_W` at
every lattice point `φ(k₁, k₂τ)`. -/
theorem eval_iterate_dW_torsion_poly {a b γ τ : ℂ} {n : ℕ} (hβ : Complex.exp (γ * τ) ^ n = 1)
    {T t : ℕ} (ht : t < T) (k₁ k₂ : ℕ) :
    eval (gridPoint a b γ τ k₁ k₂)
      ((⇑(dW γ))^[t] ((X 3 ^ n + C (-1) : MvPolynomial (Fin 4) ℂ) ^ T)) = 0 := by
  have hdvd := pow_sub_dvd_iterate_dW γ (X 3 ^ n + C (-1) : MvPolynomial (Fin 4) ℂ) T t ht.le
  have hA : (X 3 ^ n + C (-1) : MvPolynomial (Fin 4) ℂ) ∣
      (X 3 ^ n + C (-1) : MvPolynomial (Fin 4) ℂ) ^ (T - t) := dvd_pow_self _ (by omega)
  obtain ⟨R, hR⟩ := hA.trans hdvd
  have hx : Complex.exp (γ * ((k₂ : ℂ) * τ)) ^ n = 1 := by
    have h1 : Complex.exp (γ * ((k₂ : ℂ) * τ)) = Complex.exp (γ * τ) ^ k₂ := by
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    rw [h1, ← pow_mul, Nat.mul_comm k₂ n, pow_mul, hβ, one_pow]
  rw [hR, map_mul]
  simp only [map_add, map_pow, eval_X, eval_C, gridPoint, Matrix.cons_val]
  rw [hx]
  ring

open MvPolynomial in
/-- **Torsion obstruction, explicit form.** If `e^{γτ}` is an `n`-th root of unity (`n ≥ 1`),
there is a non-zero polynomial in `X₃` alone, of degree `≤ n T`, vanishing to order `T` along
`D_W` at every lattice point `φ(k₁, k₂τ)`, `k₁, k₂ ∈ ℕ`. -/
theorem exists_torsion_witness {a b γ τ : ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hβ : Complex.exp (γ * τ) ^ n = 1) (T : ℕ) :
    ∃ P : MvPolynomial (Fin 4) ℂ, P ≠ 0 ∧ P.degreeOf 0 = 0 ∧ P.degreeOf 1 = 0 ∧
      P.degreeOf 2 = 0 ∧ P.degreeOf 3 ≤ n * T ∧
      ∀ t < T, ∀ k₁ k₂ : ℕ, eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] P) = 0 :=
  ⟨_, pow_ne_zero T (X3_pow_sub_one_ne_zero hn),
    degreeOf_X3_pow_sub_one_pow_of_ne n T (by decide),
    degreeOf_X3_pow_sub_one_pow_of_ne n T (by decide),
    degreeOf_X3_pow_sub_one_pow_of_ne n T (by decide),
    degreeOf_three_X3_pow_sub_one_pow_le n T,
    fun _ ht k₁ k₂ => eval_iterate_dW_torsion_poly hβ ht k₁ k₂⟩

/-- **Torsion obstruction.** If `e^{γτ}` is an `n`-th root of unity, the multiplicity estimate
fails as soon as `n T ≤ D₁`, for every `D₀` and every `S`: a lower bound for `T` in terms of
`D₁` is necessary whatever the size of `S` is. For `n = 1` this shows that the hypothesis
`D₁ + 1 ≤ T` of `gaGm3ZeroEstimateAt_zero_of_bounds` is sharp. -/
theorem not_gaGm3ZeroEstimateAt_of_torsion {a b γ τ : ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hβ : Complex.exp (γ * τ) ^ n = 1) {D₁ T : ℕ} (hT : n * T ≤ D₁) (D₀ S : ℕ) :
    ¬ GaGm3ZeroEstimateAt a b γ τ D₀ D₁ T S := by
  obtain ⟨P, hP, h0, h1, h2, h3, hvan⟩ := exists_torsion_witness (a := a) (b := b) hn hβ T
  exact not_gaGm3ZeroEstimateAt_iff_exists.mpr ⟨P, hP, by omega, by omega, by omega,
    h3.trans hT, fun t ht k₁ _ k₂ _ => hvan t ht k₁ k₂⟩

theorem exp_I_mul_pi_sq : Complex.exp (Complex.I * (Real.pi : ℂ)) ^ 2 = 1 := by
  rw [← Complex.exp_nat_mul]
  have h : ((2 : ℕ) : ℂ) * (Complex.I * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_two_pi_mul_I]

/-- **O3 (torsion kills `T = 1`).** At `γ = i`, `τ = π` (`e^{γτ} = -1`, the value occurring in
the `π`-tower instance) the polynomial `X₃² - 1` of degree `(0, 0, 0, 2)` vanishes at every
lattice point, so `GaGm3ZeroEstimateAt a b i π 0 2 1 S` fails for every `S` and all `a, b`:
`T = 1` does not suffice at `D₁ = 2`. Because of torsion a lower bound on `T` in terms of `D₁`
is necessary (`n T > D₁` when `e^{γτ}` is an `n`-th root of unity,
`not_gaGm3ZeroEstimateAt_of_torsion`); `D₁ + 1 ≤ T` is sufficient
(`gaGm3ZeroEstimateAt_zero_of_bounds`). -/
theorem o3_torsion_kills_T_eq_one_at_zero_deg0 (a b : ℂ) (S : ℕ) :
    ¬ GaGm3ZeroEstimateAt a b Complex.I (Real.pi : ℂ) 0 2 1 S :=
  not_gaGm3ZeroEstimateAt_of_torsion (n := 2) (by norm_num) exp_I_mul_pi_sq (by norm_num) 0 S

open MvPolynomial in
/-- **O3 on the `π`-data, explicit form.** For the quadruple
`(a, b, γ, τ) = (π log π, π² log π, i, π)` of the pure-`π` instance: the data satisfy the
hypotheses of the Stage-2 statement; `e^{γτ} = -1` is a `2`-torsion point; a non-zero polynomial
of degree `(0, 0, 0, ≤ 2)` vanishes at every lattice point (so no estimate with `T = 1` can
hold); and nevertheless every `X₀`-free polynomial of degree `≤ N⁷` vanishing to order `N¹⁸` on
the `N¹¹ × N¹¹` grid is zero, for all large `N`. The statement does not mention the predicate
`GaGm3ZeroEstimateAt`. -/
theorem o3_torsion_threshold_on_pi_data :
    LinearIndependent ℚ ![((Real.pi * Real.log Real.pi : ℝ) : ℂ),
        ((Real.pi ^ 2 * Real.log Real.pi : ℝ) : ℂ), Complex.I] ∧
      (¬ ∃ q : ℚ, (Real.pi : ℂ) = (q : ℂ)) ∧
      Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 ∧
      (∃ P : MvPolynomial (Fin 4) ℂ, P ≠ 0 ∧ P.degreeOf 0 = 0 ∧ P.degreeOf 1 = 0 ∧
        P.degreeOf 2 = 0 ∧ P.degreeOf 3 ≤ 2 ∧
        ∀ k₁ k₂ : ℕ, eval (gridPoint ((Real.pi * Real.log Real.pi : ℝ) : ℂ)
          ((Real.pi ^ 2 * Real.log Real.pi : ℝ) : ℂ) Complex.I (Real.pi : ℂ) k₁ k₂) P = 0) ∧
      (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ P : MvPolynomial (Fin 4) ℂ,
        P.degreeOf 0 = 0 → P.degreeOf 1 ≤ N ^ 7 → P.degreeOf 2 ≤ N ^ 7 → P.degreeOf 3 ≤ N ^ 7 →
        (∀ t < N ^ 18, ∀ k₁ < N ^ 11, ∀ k₂ < N ^ 11,
          eval (gridPoint ((Real.pi * Real.log Real.pi : ℝ) : ℂ)
            ((Real.pi ^ 2 * Real.log Real.pi : ℝ) : ℂ) Complex.I (Real.pi : ℂ) k₁ k₂)
            ((⇑(dW Complex.I))^[t] P) = 0) → P = 0) := by
  refine ⟨pi_data_nondegenerate.1, pi_data_nondegenerate.2, ?_, ?_,
    pureTorus_eq_zero_onScale (linearIndependent_pair_of_triple pi_data_nondegenerate.1)
      Complex.I_ne_zero pi_data_nondegenerate.2⟩
  · rw [mul_comm, Complex.exp_pi_mul_I]
  · obtain ⟨P, hP, h0, h1, h2, h3, hvan⟩ := exists_torsion_witness
      (a := ((Real.pi * Real.log Real.pi : ℝ) : ℂ))
      (b := ((Real.pi ^ 2 * Real.log Real.pi : ℝ) : ℂ)) (n := 2) (by norm_num)
      exp_I_mul_pi_sq 1
    exact ⟨P, hP, h0, h1, h2, by simpa using h3, fun k₁ k₂ => by
      simpa using hvan 0 (by norm_num) k₁ k₂⟩

/-- **O3 (the threshold `D₁ + 1 ≤ T` is sharp).** For `γ = 1`, `τ = 2πi` (so `γ ≠ 0`, `τ ∉ ℚ`,
`e^{γτ} = 1`) the estimate `GaGm3ZeroEstimateAt a b 1 (2πi) 0 D₁ T S` fails for every `T ≤ D₁`,
every `S` and all `a, b`, while it holds for `T = D₁ + 1` and large `S` when `a, b` are
`ℚ`-independent (`gaGm3ZeroEstimateAt_zero_of_bounds`). -/
theorem o3_T_threshold_sharp (a b : ℂ) {D₁ T : ℕ} (hT : T ≤ D₁) (S : ℕ) :
    (1 : ℂ) ≠ 0 ∧ (¬ ∃ q : ℚ, (2 * Real.pi * Complex.I : ℂ) = (q : ℂ)) ∧
      ¬ GaGm3ZeroEstimateAt a b 1 (2 * Real.pi * Complex.I) 0 D₁ T S := by
  refine ⟨one_ne_zero, ?_, ?_⟩
  · rintro ⟨q, hq⟩
    have him := congrArg Complex.im hq
    simp [Real.pi_ne_zero] at him
  · refine not_gaGm3ZeroEstimateAt_of_torsion (n := 1) le_rfl ?_ (by omega) 0 S
    rw [one_mul, pow_one, Complex.exp_two_pi_mul_I]

open MvPolynomial in
/-- **O3 (`γ ≠ 0` is necessary), explicit form.** For `γ = 0` the non-zero polynomial `X₃ - 1`
is killed by `D_W` and vanishes at every lattice point: it satisfies the vanishing conditions
of every order `t`, for all `a, b, τ`. -/
theorem exists_gamma_zero_witness (a b τ : ℂ) :
    ∃ P : MvPolynomial (Fin 4) ℂ, P ≠ 0 ∧ P.degreeOf 0 = 0 ∧ P.degreeOf 1 = 0 ∧
      P.degreeOf 2 = 0 ∧ P.degreeOf 3 ≤ 1 ∧
      ∀ t k₁ k₂ : ℕ, eval (gridPoint a b 0 τ k₁ k₂) ((⇑(dW 0))^[t] P) = 0 := by
  classical
  have hP0 : (X 3 + C (-1) : MvPolynomial (Fin 4) ℂ) ≠ 0 := by
    have := X3_pow_sub_one_ne_zero (n := 1) le_rfl
    rwa [pow_one] at this
  have hd : dW 0 (X 3 + C (-1) : MvPolynomial (Fin 4) ℂ) = 0 := by
    have h0 : dW 0 (C (-1) : MvPolynomial (Fin 4) ℂ) = 0 := by
      rw [← MvPolynomial.algebraMap_eq]
      exact Derivation.map_algebraMap _ _
    rw [map_add, dW_X3, h0, add_zero]
    simp
  refine ⟨X 3 + C (-1), hP0, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.le_zero.mp ((degreeOf_add_le _ _ _).trans (by simp [degreeOf_X]))
  · exact Nat.le_zero.mp ((degreeOf_add_le _ _ _).trans (by simp [degreeOf_X]))
  · exact Nat.le_zero.mp ((degreeOf_add_le _ _ _).trans (by simp [degreeOf_X]))
  · exact (degreeOf_add_le _ _ _).trans (by simp)
  · intro t k₁ k₂
    rcases t with _ | t
    · simp [gridPoint]
    · rw [Function.iterate_succ_apply, hd, ← dWpow_apply, map_zero, map_zero]

/-- **O3 (`γ ≠ 0` is necessary).** For `γ = 0` the `X₀`-free estimate fails for all `a, b, τ`,
all `T, S` and every `D₁ ≥ 1`: the derivative conditions give no information at all. -/
theorem o3_gamma_ne_zero_necessary_at_zero_deg0 (a b τ : ℂ) {D₁ : ℕ} (hD : 1 ≤ D₁) (T S : ℕ) :
    ¬ GaGm3ZeroEstimateAt a b 0 τ 0 D₁ T S := by
  obtain ⟨P, hP, h0, h1, h2, h3, hvan⟩ := exists_gamma_zero_witness a b τ
  exact not_gaGm3ZeroEstimateAt_iff_exists.mpr ⟨P, hP, by omega, by omega, by omega, by omega,
    fun t _ k₁ _ k₂ _ => hvan t k₁ k₂⟩

open MvPolynomial in
/-- **O3 (independence of `a, b` is necessary), explicit form.** For `a = b = 0` the non-zero
polynomial `X₁ - 1` is killed by `D_W` and vanishes at every lattice point, for all `γ, τ`. -/
theorem exists_ab_zero_witness (γ τ : ℂ) :
    ∃ P : MvPolynomial (Fin 4) ℂ, P ≠ 0 ∧ P.degreeOf 0 = 0 ∧ P.degreeOf 1 ≤ 1 ∧
      P.degreeOf 2 = 0 ∧ P.degreeOf 3 = 0 ∧
      ∀ t k₁ k₂ : ℕ, eval (gridPoint 0 0 γ τ k₁ k₂) ((⇑(dW γ))^[t] P) = 0 := by
  classical
  have hP0 : (X 1 + C (-1) : MvPolynomial (Fin 4) ℂ) ≠ 0 := by
    intro h
    have h1 := congrArg (eval (fun _ : Fin 4 => (2 : ℂ))) h
    simp only [map_add, eval_X, eval_C, map_zero] at h1
    norm_num at h1
  have hd : dW γ (X 1 + C (-1) : MvPolynomial (Fin 4) ℂ) = 0 := by
    have h0 : dW γ (C (-1) : MvPolynomial (Fin 4) ℂ) = 0 := by
      rw [← MvPolynomial.algebraMap_eq]
      exact Derivation.map_algebraMap _ _
    rw [map_add, dW_X1, h0, add_zero]
  refine ⟨X 1 + C (-1), hP0, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.le_zero.mp ((degreeOf_add_le _ _ _).trans (by simp [degreeOf_X]))
  · exact (degreeOf_add_le _ _ _).trans (by simp)
  · exact Nat.le_zero.mp ((degreeOf_add_le _ _ _).trans (by simp [degreeOf_X]))
  · exact Nat.le_zero.mp ((degreeOf_add_le _ _ _).trans (by simp [degreeOf_X]))
  · intro t k₁ k₂
    rcases t with _ | t
    · simp [gridPoint]
    · rw [Function.iterate_succ_apply, hd, ← dWpow_apply, map_zero, map_zero]

/-- **O3 (independence of `a, b` is necessary).** For `a = b = 0` the `X₀`-free estimate fails
for all `γ, τ`, all `T, S` and every `D₁ ≥ 1`. -/
theorem o3_ab_independence_necessary_at_zero_deg0 (γ τ : ℂ) {D₁ : ℕ} (hD : 1 ≤ D₁) (T S : ℕ) :
    ¬ GaGm3ZeroEstimateAt 0 0 γ τ 0 D₁ T S := by
  obtain ⟨P, hP, h0, h1, h2, h3, hvan⟩ := exists_ab_zero_witness γ τ
  exact not_gaGm3ZeroEstimateAt_iff_exists.mpr ⟨P, hP, by omega, by omega, by omega, by omega,
    fun t _ k₁ _ k₂ _ => hvan t k₁ k₂⟩

theorem dcoef_zero_right (θ k : ℂ) : ∀ t : ℕ, dcoef θ k t 0 = θ ^ t
  | 0 => by simp
  | t + 1 => by
    rw [dcoef_succ, dcoef_zero_right θ k t, pow_succ]
    push_cast
    ring

/-- **O3 (`τ ∉ ℚ` is necessary), dimension count.** For `τ = 0` the lattice points
`φ(k₁, 0)` do not depend on `k₂`; the `(D₁+1)²` monomials `X₁ˡ X₂ᵐ` are killed by `D_W`, and
some non-trivial combination of them vanishes at the `S` points as soon as `S < (D₁+1)²`. So
the `X₀`-free estimate fails for all `a, b, γ` and every `T`. -/
theorem not_gaGm3ZeroEstimateAt_zero_tau_zero (a b γ : ℂ) {D₁ S : ℕ} (hS : S < (D₁ + 1) ^ 2)
    (T : ℕ) : ¬ GaGm3ZeroEstimateAt a b γ 0 0 D₁ T S := by
  classical
  intro hZ
  let w : Fin (D₁ + 1) × Fin (D₁ + 1) → Fin S → ℂ := fun x k =>
    Complex.exp a ^ ((x.1 : ℕ) * (k : ℕ)) * Complex.exp b ^ ((x.2 : ℕ) * (k : ℕ))
  let Φ : (Fin (D₁ + 1) × Fin (D₁ + 1) → ℂ) →ₗ[ℂ] (Fin S → ℂ) :=
    LinearMap.pi (fun k => ∑ x : Fin (D₁ + 1) × Fin (D₁ + 1),
      w x k • (LinearMap.proj x : (Fin (D₁ + 1) × Fin (D₁ + 1) → ℂ) →ₗ[ℂ] ℂ))
  have hΦ : ∀ (c : Fin (D₁ + 1) × Fin (D₁ + 1) → ℂ) (k : Fin S),
      Φ c k = ∑ x : Fin (D₁ + 1) × Fin (D₁ + 1), w x k * c x := by
    intro c k
    simp [Φ, LinearMap.sum_apply]
  have hninj : ¬ Function.Injective Φ := by
    intro hinj
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
    nlinarith
  rw [injective_iff_map_eq_zero] at hninj
  push Not at hninj
  obtain ⟨c, hc0, hcne⟩ := hninj
  let p : Idx 0 D₁ → ℂ := fun x => if (x.2.2.2 : ℕ) = 0 then c (x.2.1, x.2.2.1) else 0
  have hp : p = 0 := by
    apply rows_independent_of_zeroEstimate a b γ 0 hZ
    intro μ
    have hk := congrFun hc0 μ.2.1
    rw [hΦ] at hk
    simp only [Pi.zero_apply] at hk
    set F : Idx 0 D₁ → ℂ := fun x =>
      p x * algEntry (gens a b γ 0) x.1 x.2.1 x.2.2.1 x.2.2.2 μ.1 μ.2.1 μ.2.2 with hF
    have hL : ∑ x : Idx 0 D₁, F x =
        ∑ l : Fin (D₁ + 1), ∑ m : Fin (D₁ + 1), ∑ j : Fin (D₁ + 1), F (0, l, m, j) := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Fintype.sum_prod_type]
    have hR : dcoef (0 : ℂ) ((μ.2.1 : ℕ) : ℂ) (μ.1 : ℕ) 0 *
          ∑ x : Fin (D₁ + 1) × Fin (D₁ + 1), w x μ.2.1 * c x =
        ∑ l : Fin (D₁ + 1), ∑ m : Fin (D₁ + 1),
          dcoef (0 : ℂ) ((μ.2.1 : ℕ) : ℂ) (μ.1 : ℕ) 0 * (w (l, m) μ.2.1 * c (l, m)) := by
      rw [Finset.mul_sum, Fintype.sum_prod_type]
    have hinner : ∀ l m : Fin (D₁ + 1), ∑ j : Fin (D₁ + 1), F (0, l, m, j) =
        dcoef (0 : ℂ) ((μ.2.1 : ℕ) : ℂ) (μ.1 : ℕ) 0 * (w (l, m) μ.2.1 * c (l, m)) := by
      intro l m
      rw [Finset.sum_eq_single (0 : Fin (D₁ + 1))]
      · simp only [hF, p, algEntry, gens, w, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Fin.val_zero, ↓reduceIte, mul_zero, Complex.exp_zero, one_pow, mul_one,
          Nat.cast_zero, neg_zero]
        ring
      · intro j _ hj
        have hj' : ¬ ((j : ℕ) = 0) := fun h => hj (Fin.ext h)
        simp only [hF, p, hj', ↓reduceIte, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    change ∑ x : Idx 0 D₁, F x = 0
    rw [hL]
    simp only [hinner]
    rw [← hR, hk, mul_zero]
  apply hcne
  funext x
  have h := congrFun hp (0, x.1, x.2, 0)
  simpa [p] using h

open MvPolynomial in
/-- **O3 (`τ ∉ ℚ` is necessary), explicit form** of `not_gaGm3ZeroEstimateAt_zero_tau_zero`: for
`τ = 0` and `S < (D₁+1)²` some non-zero `X₀`-free polynomial of degree `≤ D₁` satisfies all the
vanishing conditions. -/
theorem exists_tau_zero_witness (a b γ : ℂ) {D₁ S : ℕ} (hS : S < (D₁ + 1) ^ 2) (T : ℕ) :
    ∃ P : MvPolynomial (Fin 4) ℂ, P ≠ 0 ∧ P.degreeOf 0 ≤ 0 ∧ P.degreeOf 1 ≤ D₁ ∧
      P.degreeOf 2 ≤ D₁ ∧ P.degreeOf 3 ≤ D₁ ∧
      ∀ t < T, ∀ k₁ < S, ∀ k₂ < S,
        eval (gridPoint a b γ 0 k₁ k₂) ((⇑(dW γ))^[t] P) = 0 :=
  not_gaGm3ZeroEstimateAt_iff_exists.mp (not_gaGm3ZeroEstimateAt_zero_tau_zero a b γ hS T)

/-- **O3 (`τ ∉ ℚ` is necessary on the engine's scale).** For `τ = 0` the `X₀`-free estimate
fails on the whole scale `(0, N⁷, N¹⁸, N¹¹)`, for all `a, b, γ`. -/
theorem not_gaGm3ZeroEstimateOnScale_zero_tau_zero (a b γ : ℂ) :
    ¬ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → GaGm3ZeroEstimateAt a b γ 0 0 (N ^ 7) (N ^ 18) (N ^ 11) := by
  rintro ⟨N₀, hN₀⟩
  have hN1 : 1 ≤ max N₀ 1 := le_max_right _ _
  refine not_gaGm3ZeroEstimateAt_zero_tau_zero a b γ ?_ _ (hN₀ (max N₀ 1) (le_max_left _ _))
  calc (max N₀ 1) ^ 11 ≤ (max N₀ 1) ^ 14 := Nat.pow_le_pow_right hN1 (by norm_num)
    _ = ((max N₀ 1) ^ 7) ^ 2 := by ring
    _ < ((max N₀ 1) ^ 7 + 1) ^ 2 := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by norm_num)

/-- **O3 (a condition `T S ≳ (D₀+1)(D₁+1)` is necessary).** If `e^{γτ} = 1`, the monomials
`X₀ⁱ X₃ʲ` see only the first lattice coordinate `k₁`, so the estimate fails as soon as
`T S < (D₀+1)(D₁+1)`. Compare with the sufficient condition `(D₀+1)(D₁+1) ≤ T` of
`gaGm3ZeroEstimateAt_of_large_T`: the missing factor `S` is exactly what a genuine
several-variable multiplicity estimate has to provide. -/
theorem not_gaGm3ZeroEstimateAt_of_exp_eq_one {a b γ τ : ℂ} (hβ : Complex.exp (γ * τ) = 1)
    {D₀ D₁ T S : ℕ} (hcard : T * S < (D₀ + 1) * (D₁ + 1)) :
    ¬ GaGm3ZeroEstimateAt a b γ τ D₀ D₁ T S := by
  classical
  let f : Fin (D₀ + 1) × Fin (D₁ + 1) → Idx D₀ D₁ := fun y => (y.1, 0, 0, y.2)
  have hf : Function.Injective f := by
    intro y y' h
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.2.2
  refine not_zeroEstimateAt_of_collapse a b γ τ (Finset.univ.image f) ?_ ?_
  · intro x hx t k₁ k₂
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
    simp only [algEntry, gens, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, f,
      hβ, one_pow, mul_one, mul_zero, pow_zero, Fin.val_zero, zero_mul]
  · rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
    simpa [Fintype.card_prod, Fintype.card_fin] using hcard

open MvPolynomial in
/-- **O3 (a condition `T S ≳ (D₀+1)(D₁+1)` is necessary), explicit form** of
`not_gaGm3ZeroEstimateAt_of_exp_eq_one`. -/
theorem exists_exp_eq_one_witness {a b γ τ : ℂ} (hβ : Complex.exp (γ * τ) = 1)
    {D₀ D₁ T S : ℕ} (hcard : T * S < (D₀ + 1) * (D₁ + 1)) :
    ∃ P : MvPolynomial (Fin 4) ℂ, P ≠ 0 ∧ P.degreeOf 0 ≤ D₀ ∧ P.degreeOf 1 ≤ D₁ ∧
      P.degreeOf 2 ≤ D₁ ∧ P.degreeOf 3 ≤ D₁ ∧
      ∀ t < T, ∀ k₁ < S, ∀ k₂ < S,
        eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] P) = 0 :=
  not_gaGm3ZeroEstimateAt_iff_exists.mp (not_gaGm3ZeroEstimateAt_of_exp_eq_one hβ hcard)

/-! ## Section 10: `D_W`-stable subspaces and ideals (the `D`-property in all codimensions) -/

open MvPolynomial in
/-- The `ℂ`-space of polynomials with partial degrees `≤ d`. -/
def degBox (d : Fin 4 → ℕ) : Submodule ℂ (MvPolynomial (Fin 4) ℂ) where
  carrier := {R | ∀ i, R.degreeOf i ≤ d i}
  add_mem' := by
    intro R R' hR hR' i
    exact (degreeOf_add_le i R R').trans (max_le (hR i) (hR' i))
  zero_mem' := by
    intro i
    simp
  smul_mem' := by
    intro c R hR i
    rw [smul_eq_C_mul]
    exact (degreeOf_C_mul_le R i c).trans (hR i)

theorem mem_degBox {d : Fin 4 → ℕ} {R : MvPolynomial (Fin 4) ℂ} :
    R ∈ degBox d ↔ ∀ i, R.degreeOf i ≤ d i := Iff.rfl

theorem finiteDimensional_degBox (d : Fin 4 → ℕ) : FiniteDimensional ℂ (degBox d) := by
  classical
  let s : Finset (MvPolynomial (Fin 4) ℂ) :=
    (range (d 3 + 1) ×ˢ range (d 0 + 1) ×ˢ range (d 1 + 1) ×ˢ range (d 2 + 1)).image
      (fun x => monom4 x.2.1 x.2.2.1 x.2.2.2 x.1)
  have hle : degBox d ≤ Submodule.span ℂ (s : Set (MvPolynomial (Fin 4) ℂ)) := by
    intro R hR
    rw [eq_sum_box_of_degreeOf_le (hR 0) (hR 1) (hR 2) (hR 3)]
    refine Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx)
  exact Submodule.finiteDimensional_of_le hle

open MvPolynomial in
/-- **Every `D_W`-stable subspace contains an eigenvector with controlled degrees.** If a
`ℂ`-subspace `U` of `ℂ[X₀, X₁, X₂, X₃]` is stable under `D_W` and contains `P ≠ 0`, it contains
an eigenvector `Q ≠ 0` of `D_W` whose partial degrees are bounded by those of `P`. -/
theorem exists_eigenvector_of_dW_stable {γ : ℂ} (U : Submodule ℂ (MvPolynomial (Fin 4) ℂ))
    (hU : ∀ R ∈ U, dW γ R ∈ U) {P : MvPolynomial (Fin 4) ℂ} (hP : P ≠ 0) (hPU : P ∈ U) :
    ∃ Q ∈ U, Q ≠ 0 ∧ (∀ i, Q.degreeOf i ≤ P.degreeOf i) ∧ ∃ c : ℂ, dW γ Q = C c * Q := by
  let V : Submodule ℂ (MvPolynomial (Fin 4) ℂ) := degBox (fun i => P.degreeOf i) ⊓ U
  have hV : ∀ R ∈ V,
      (dW γ : MvPolynomial (Fin 4) ℂ →ₗ[ℂ] MvPolynomial (Fin 4) ℂ) R ∈ V := by
    intro R hR
    exact ⟨fun i => (degreeOf_dW_le γ R i).trans (hR.1 i), hU R hR.2⟩
  have : FiniteDimensional ℂ (degBox (fun i => P.degreeOf i)) := finiteDimensional_degBox _
  have : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le inf_le_left
  have : Nontrivial V :=
    ⟨⟨⟨P, fun i => le_rfl, hPU⟩, 0, fun h => hP (congrArg Subtype.val h)⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue
    ((dW γ : MvPolynomial (Fin 4) ℂ →ₗ[ℂ] MvPolynomial (Fin 4) ℂ).restrict hV)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  refine ⟨v.1, v.2.2, fun h => hv.2 (Subtype.ext h), v.2.1, c, ?_⟩
  have h1 := congrArg Subtype.val hv.apply_eq_smul
  rw [← smul_eq_C_mul]
  exact h1

open MvPolynomial in
/-- **The `D`-property of `D_W` in all codimensions** (`γ ≠ 0`). Every `D_W`-stable ideal
containing `P ≠ 0` contains a non-zero polynomial `Q = Q₀(X₁, X₂) · X₃ʲ` (free of `X₀`, a single
`X₃`-component) whose partial degrees are bounded by those of `P`. Geometrically: every proper
`W`-invariant subvariety lies in the union of `{X₃ = 0}` and the pull-back of a proper
subvariety of the `(X₁, X₂)`-plane. For principal ideals this is `dW_dvd_iff`. -/
theorem exists_torus_poly_mem_of_dW_stable {γ : ℂ} (hγ : γ ≠ 0)
    (I : Ideal (MvPolynomial (Fin 4) ℂ)) (hI : ∀ R ∈ I, dW γ R ∈ I)
    {P : MvPolynomial (Fin 4) ℂ} (hP : P ≠ 0) (hPI : P ∈ I) :
    ∃ Q ∈ I, Q ≠ 0 ∧ Q.degreeOf 0 = 0 ∧ (∀ i, Q.degreeOf i ≤ P.degreeOf i) ∧
      ∃ j : ℕ, Q = coeffX3 j Q * X 3 ^ j := by
  obtain ⟨Q, hQI, hQ0, hdeg, c, hc⟩ :=
    exists_eigenvector_of_dW_stable (γ := γ) (I.restrictScalars ℂ) (fun R hR => hI R hR) hP hPI
  obtain ⟨hd0, j, -, hj⟩ := eigen_dW_structure hQ0 hc
  refine ⟨Q, hQI, hQ0, hd0, hdeg, j, eq_coeffX3_mul_X_pow_iff.mpr fun m hm => ?_⟩
  have h1 := (mul_eq_zero.mp (hj m hm)).resolve_left hγ
  have h2 : (m 3 : ℂ) = (j : ℂ) := sub_eq_zero.mp h1
  exact_mod_cast h2

open MvPolynomial in
/-- **`D_W`-stable prime ideals** (`γ ≠ 0`): a non-zero `D_W`-stable prime ideal contains `X₃`
or a non-zero polynomial in `X₁, X₂` alone. -/
theorem dW_stable_prime_ideal {γ : ℂ} (hγ : γ ≠ 0) (I : Ideal (MvPolynomial (Fin 4) ℂ))
    [hprime : I.IsPrime] (hI : ∀ R ∈ I, dW γ R ∈ I) (hne : I ≠ ⊥) :
    (X 3 : MvPolynomial (Fin 4) ℂ) ∈ I ∨
      ∃ Q₀ ∈ I, Q₀ ≠ 0 ∧ Q₀.degreeOf 0 = 0 ∧ Q₀.degreeOf 3 = 0 := by
  obtain ⟨P, hPI, hP⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨Q, hQI, hQ0, hd0, -, j, hj⟩ := exists_torus_poly_mem_of_dW_stable hγ I hI hP hPI
  rw [hj] at hQI
  rcases hprime.mem_or_mem hQI with h | h
  · right
    refine ⟨coeffX3 j Q, h, ?_, ?_, degreeOf_three_coeffX3 j Q⟩
    · intro h0
      apply hQ0
      rw [hj, h0, zero_mul]
    · exact Nat.le_zero.mp (hd0 ▸ degreeOf_coeffX3_le j Q 0)
  · left
    exact hprime.mem_of_pow_mem j h

open MvPolynomial in
/-- **The lattice grid lies in no `W`-invariant subvariety of small degree.** Let `a, b` be
`ℚ`-independent, `γ ≠ 0`, `τ ∉ ℚ`, and `S² > (5/2)(D₁+1)² + 9 S (1+‖τ‖) D₁ (‖a‖+‖b‖)`. If a
`D_W`-stable ideal contains a non-zero polynomial of degree `≤ D₁` in `X₁` and in `X₂`, then some
element of the ideal does not vanish at some lattice point `φ(k₁, k₂ τ)`, `0 ≤ k₁, k₂ < S`. -/
theorem exists_gridPoint_ne_zero_of_dW_stable {a b γ τ : ℂ} (hab : LinearIndependent ℚ ![a, b])
    (hγ : γ ≠ 0) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ)) {D₁ S : ℕ}
    (hS : (5 / 2 : ℝ) * ((D₁ : ℝ) + 1) ^ 2 +
      9 * (S : ℝ) * (1 + ‖τ‖) * (D₁ : ℝ) * (‖a‖ + ‖b‖) < (S : ℝ) ^ 2)
    (I : Ideal (MvPolynomial (Fin 4) ℂ)) (hI : ∀ R ∈ I, dW γ R ∈ I)
    {P : MvPolynomial (Fin 4) ℂ} (hP : P ≠ 0) (hPI : P ∈ I) (h1 : P.degreeOf 1 ≤ D₁)
    (h2 : P.degreeOf 2 ≤ D₁) :
    ∃ Q ∈ I, ∃ k₁ < S, ∃ k₂ < S, eval (gridPoint a b γ τ k₁ k₂) Q ≠ 0 := by
  obtain ⟨Q, hQI, hQ0, hd0, hdeg, j, hj⟩ := exists_torus_poly_mem_of_dW_stable hγ I hI hP hPI
  refine ⟨Q, hQI, ?_⟩
  by_contra hall
  push Not at hall
  apply hQ0
  have hQ₀ : coeffX3 j Q = 0 := by
    refine eq_zero_of_vanishing_of_bounds hab hγ hτ (D₀ := 0) (D₁ := D₁) (D₃ := 0) (T := 1)
      (S := S) (by norm_num) hS (hd0 ▸ degreeOf_coeffX3_le j Q 0)
      ((degreeOf_coeffX3_le j Q 1).trans ((hdeg 1).trans h1))
      ((degreeOf_coeffX3_le j Q 2).trans ((hdeg 2).trans h2))
      (degreeOf_three_coeffX3 j Q).le ?_
    intro t ht k₁ hk₁ k₂ hk₂
    obtain rfl : t = 0 := by omega
    simp only [Function.iterate_zero, id_eq]
    have h3 := hall k₁ hk₁ k₂ hk₂
    rw [hj, map_mul, map_pow, eval_X] at h3
    refine (mul_eq_zero.mp h3).resolve_right (pow_ne_zero _ ?_)
    simp [gridPoint, Complex.exp_ne_zero]
  rw [hj, hQ₀, zero_mul]

open MvPolynomial in
/-- **Codimension-one descent step.** Under the hypotheses of the 2D grid, a non-zero polynomial
of degree `≤ D₁` in `X₁` and in `X₂` that vanishes at all `S²` lattice points is not a
`D_W`-eigenvector: `P ∤ D_W P`. -/
theorem not_dvd_dW_of_vanishing {a b γ τ : ℂ} (hab : LinearIndependent ℚ ![a, b])
    (hγ : γ ≠ 0) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ)) {D₁ S : ℕ}
    (hS : (5 / 2 : ℝ) * ((D₁ : ℝ) + 1) ^ 2 +
      9 * (S : ℝ) * (1 + ‖τ‖) * (D₁ : ℝ) * (‖a‖ + ‖b‖) < (S : ℝ) ^ 2)
    {P : MvPolynomial (Fin 4) ℂ} (hP : P ≠ 0) (h1 : P.degreeOf 1 ≤ D₁) (h2 : P.degreeOf 2 ≤ D₁)
    (hvan : ∀ k₁ < S, ∀ k₂ < S, eval (gridPoint a b γ τ k₁ k₂) P = 0) :
    ¬ (P ∣ dW γ P) := by
  intro hdvd
  have hI : ∀ R ∈ Ideal.span ({P} : Set (MvPolynomial (Fin 4) ℂ)),
      dW γ R ∈ Ideal.span ({P} : Set (MvPolynomial (Fin 4) ℂ)) := by
    intro R hR
    obtain ⟨A, rfl⟩ := Ideal.mem_span_singleton'.mp hR
    obtain ⟨B, hB⟩ := hdvd
    rw [Ideal.mem_span_singleton']
    refine ⟨dW γ A + A * B, ?_⟩
    rw [Derivation.leibniz, hB, smul_eq_mul, smul_eq_mul]
    ring
  obtain ⟨Q, hQ, k₁, hk₁, k₂, hk₂, hne⟩ := exists_gridPoint_ne_zero_of_dW_stable hab hγ hτ hS _ hI
    hP (Ideal.subset_span rfl) h1 h2
  obtain ⟨A, rfl⟩ := Ideal.mem_span_singleton'.mp hQ
  apply hne
  rw [map_mul, hvan k₁ hk₁ k₂ hk₂, mul_zero]

open MvPolynomial in
/-- **Entry point of the height descent.** Under the hypotheses of the 2D grid, every
irreducible polynomial of degree `≤ D₁` in `X₁` and in `X₂` that vanishes at all `S²` lattice
points is relatively prime to its `D_W`-derivative. -/
theorem isRelPrime_dW_of_irreducible_of_vanishing {a b γ τ : ℂ}
    (hab : LinearIndependent ℚ ![a, b]) (hγ : γ ≠ 0) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ)) {D₁ S : ℕ}
    (hS : (5 / 2 : ℝ) * ((D₁ : ℝ) + 1) ^ 2 +
      9 * (S : ℝ) * (1 + ‖τ‖) * (D₁ : ℝ) * (‖a‖ + ‖b‖) < (S : ℝ) ^ 2)
    {P : MvPolynomial (Fin 4) ℂ} (hP : Irreducible P) (h1 : P.degreeOf 1 ≤ D₁)
    (h2 : P.degreeOf 2 ≤ D₁)
    (hvan : ∀ k₁ < S, ∀ k₂ < S, eval (gridPoint a b γ τ k₁ k₂) P = 0) :
    IsRelPrime P (dW γ P) := by
  rw [hP.isRelPrime_iff_not_dvd]
  exact not_dvd_dW_of_vanishing hab hγ hτ hS hP.ne_zero h1 h2 hvan

end PiTower.GaGm3TorusAndSubgroupZeroEstimate
