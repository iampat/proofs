import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import PiTower.Verified.ZeroEstimateGaGm3TwoVar
import PiTower.Verified.GaGm3TorusAndSubgroupZeroEstimate

/-!
# Five Exponentials, Stage 2B (track C): Hilbert functions on degree boxes, the multiplicity
estimate on `𝔾_a × 𝔾_m`, and the rank form of the Stage-2 target
(`PiTower.Verified.GaGm3BigradedHilbertAndDescent`)

## Scope (read first)

**Neither `FrozenRound5.T_R5_five_exponentials` nor the Stage-2 target
`GaGm3ZeroEstimateOnScaleStatement` of `ZeroEstimateGaGm3TwoVar` is proved here.** No
implication *into* `GaGm3ZeroEstimateOnScaleStatement` is proved either: this module contains no
statement of commutative algebra from which the Stage-2 target is deduced (the equivalence
`gaGm3JetRankAt_full_iff` only rewrites single instances of the estimate). The four-variable
estimate is still open in this repository; see "What is still missing".

Symbols as in `ZeroEstimateGaGm3TwoVar`: `D_W = ∂/∂X₀ - γ X₃ ∂/∂X₃` (`dW γ`), lattice points
`φ(k₁, k₂ τ) = (k₁, e^{a(k₁+k₂τ)}, e^{b(k₁+k₂τ)}, e^{γ k₂ τ})` (`gridPoint`), and the box
`B(d)` of polynomials with partial degrees `≤ d` (`degBox d`, of dimension
`N(d) = ∏ᵢ (dᵢ + 1)`, `finrank_degBox`). `JetVanish γ x m P` abbreviates
`(D_W^t P)(x) = 0` for all `t < m`.

## Results without any unproved hypothesis

* **The complete multiplicity estimate on `𝔾_a × 𝔾_m`** (polynomials in `X₀, X₃` alone; the
  `X₁, X₂`-free slice of the estimate on `𝔾_a × 𝔾_m³`). For every `a, b, τ` and every `γ ≠ 0`:
  a polynomial `P ∈ ℂ[X₀, X₃]` of bidegree `≤ (D₀, D₃)` vanishing to order `≥ T` along `D_W`
  at `φ(k₁, 0)`, `0 ≤ k₁ < S`, is zero as soon as `2 D₀ D₃ + D₀ + S D₃ < S T`
  (`x0x3_zero_estimate_of_bounds`). The three terms are the three obstruction subgroups
  `{0} × {1}`, `{0} × 𝔾_m`, `𝔾_a × {1}` of `𝔾_a × 𝔾_m`. Consequences:
  `x0x3_eq_zero_onScale` (the engine's scale `(N¹⁸, N⁷, N¹⁸, N¹¹)`, every `N ≥ 2`; there
  `T < (D₀+1)(D₃+1)`, so several lattice points have to be combined),
  `gaGm3ZeroEstimateOnScale_x0x3_slice` (the same under exactly the hypotheses of the Stage-2
  statement), `x0x3_eq_zero_of_general_conditions` (two of the four conditions of the general
  form `GaGm3ZeroEstimate` suffice on this slice, with the absolute constant `4`).
  Counting forms for arbitrary orders: `sum_order_le_of_two_var` (one horizontal line),
  `sum_order_grid_le_of_two_var`, `sum_range_order_grid_le_of_two_var` (the grid) and
  `x0x3_weighted_grid_bound_onScale` (the weighted inequality used by a weighted pigeonhole over
  irreducible factors). The estimate uses only the row `k₂ = 0`, so it holds whether or not
  `e^{γτ}` is a root of unity.
* **Two-variable multiplicity Bézout inequality** (`sum_le_bidegree_of_isRelPrime`, any `γ`):
  if `Q, R ∈ ℂ[X₀, X₃]` are relatively prime and both vanish to order `≥ nᵢ` along `D_W` at
  finitely many points with distinct `(X₀, X₃)`-coordinates, then
  `∑ nᵢ ≤ deg₀ Q · deg₃ R + deg₃ Q · deg₀ R`.
* **Four variables, all codimensions: Hermite jet lower bound**
  (`sum_add_finrank_le_of_jetVanish`, quotient form `sum_le_finrank_quotient_of_jetVanish`,
  lattice form `grid_jet_lower_bound`). If `K ⊆ B(d)` consists of polynomials vanishing to
  order `≥ nᵢ` at pairwise distinct points `pᵢ ∈ ℂ⁴`, and `d` is at least `∑ nᵢ` in `X₀` and
  in the coordinates used to separate the points, then `∑ nᵢ + dim K ≤ N(d)`. The dimension
  count `exists_ne_zero_jetVanish_of_card_lt` is the converse.
* **Four variables, codimension two: exact Koszul count** (`finrank_mulBox_sup_add`). For
  relatively prime `Q, R ≠ 0` and every box `d ≥ deg Q + deg R`:
  `dim (Q·B(d - deg Q) + R·B(d - deg R)) + N(d - deg Q - deg R) = N(d - deg Q) + N(d - deg R)`.
  With `R = D_W Q` for an irreducible `Q` involving `X₀` this is the descent step from
  codimension one to two in Hilbert-function form (`codim_two_descent_of_irreducible`,
  `grid_card_mul_le_codim_two_hilbert`).
* **The rank that is proved on the engine's scale** (`finrank_solution_space_add_le_onScale`):
  for `ℚ`-independent `a, b`, `γ ≠ 0`, `τ ∉ ℚ` and all large `N`, every space of solutions in the
  box `(N¹⁸, N⁷, N⁷, N⁷)` has codimension `≥ N¹⁸ (N⁷ + 1)²`.
* **O3 witnesses.** `o3_x0x3_gamma_ne_zero_necessary` (`γ = 0`),
  `exists_x0x3_witness_of_card_lt` (the estimate fails when `S T < (D₀+1)(D₃+1)`: sharp up to
  the factor two), `exists_x0x3_witness_of_T_le` (`(X₃ - 1)^T`: the term `S D₃` is needed),
  `o3_isRelPrime_necessary`; for the rank form `exists_large_solution_space_zero_zero`,
  `exists_large_solution_space_tau_zero`, `o3_jetRank_hypotheses_necessary`.

## Conditional results (`restatement (conditional)`)

`GaGm3JetRankAt a b γ τ D₀ D₁ T S R` says that every space of solutions in the box has
codimension `≥ R` (the jet conditions have rank `≥ R` on the box); for `R = (D₀+1)(D₁+1)³` it
is the zero estimate (`gaGm3JetRankAt_full_iff`). `GaGm3JetRankOnScale` asks for
`R = 2 (N¹⁸ + N¹⁹) N¹⁹` on the scale `(N¹⁸, N⁷, N¹⁸, N¹¹)`, about `2/N` of the dimension
`(N¹⁸+1)(N⁷+1)³` of the box. These statements are NOT proved here.

* `five_exponentials_of_jetRankOnScale :
    GaGm3JetRankOnScaleStatement → FrozenRound5.T_R5_five_exponentials`,
  with the pointwise forms `not_forall_isAlgebraic_gens_of_jetRankOnScale`,
  `five_exponentials_of_jetRankOnScale_at`, `pi_three_value_of_jetRankOnScale_at`,
  `pi_three_value_of_jetRankOnScale`. The engine of `ZeroEstimateGaGm3TwoVar` is run on a
  non-zero minor with at least `2 (D₀ + A) A` rows instead of a maximal one
  (`exists_minor_of_jetRankAt`).
* `jetRankOnScaleStatement_of_zeroEstimateOnScaleStatement :
    GaGm3ZeroEstimateOnScaleStatement → GaGm3JetRankOnScaleStatement`. Hence the hypothesis of
  `five_exponentials_of_jetRankOnScale` is implied by the hypothesis of
  `ZeroEstimateGaGm3TwoVar.five_exponentials_of_zeroEstimateOnScale`. The converse implication
  is not proved, and no claim is made that the two statements differ.

Proved against needed, on the engine's scale: rank `≥ N¹⁸ (N⁷+1)²` (about `N³²`) is a theorem,
rank `≥ 2 (N¹⁸ + N¹⁹) N¹⁹` (about `2 N³⁸`) is what the engine uses, and full rank (about `N³⁹`)
is the zero estimate.

## Method

1. Leibniz rule for the iterates of `D_W` (`iterate_dW_mul`); orders of vanishing add up
   (`jetVanish_mul`, `eval_iterate_dW_mul_of_jetVanish`) and cancel (`jetVanish_of_mul`).
2. Hermite interpolation: `Sepᵢ · (X₀ - x₀(pᵢ))ʳ`, with `Sepᵢ` a product of powers of coordinate
   functions vanishing at the other points, is a triangular system for the jet functionals
   (`hermite_coeff_eq_zero`). No local rings, power series or primary decomposition are used.
3. Koszul: for relatively prime `Q, R`, `Q A = R B` forces `A = R C`, `B = Q C`, and partial
   degrees are additive, so `Q·B(d - deg Q) ∩ R·B(d - deg R) = Q R·B(d - deg Q - deg R)`
   (`mulBox_inf_mulBox`).
4. In two variables the Koszul count is the constant `deg₀ Q · deg₃ R + deg₃ Q · deg₀ R`, and
   comparing it with the Hermite bound on a large box gives the Bézout inequality.
5. For an irreducible `Q ∈ ℂ[X₀, X₃]` take `R = D_W Q` (relatively prime to `Q` unless `Q` is a
   unit multiple of `X₃`, by the Darboux classification of
   `GaGm3TorusAndSubgroupZeroEstimate`): `∑ (mᵢ - 1) ≤ 2 deg₀ Q · deg₃ Q`; the number of zeros
   on a horizontal line is bounded by Bézout against `X₃ - z` (`card_zeros_on_row_le`); together
   they give `sum_order_le_of_irreducible`. Induction over the irreducible factors
   (`sum_order_le_of_two_var`): orders split between factors (`exists_split_order`) and the
   bound is superadditive in the bidegree.

## What is still missing for the Stage-2 target

In four variables the Koszul count of `(Q, D_W Q)` is a polynomial of degree two in the box,
while the Hermite bound needs a box that is large compared with the number of jet conditions
(`grid_card_mul_le_codim_two_hilbert`): this is no contradiction. Two further codimensions are
missing, and the complete intersection `(Q, D_W Q)` can contain positive-dimensional components
through lattice points (translates of obstruction subgroups). Treating them is the content of
Philippon's multiplicity estimate (isolated components, degrees, stabilisers), which is not
formalized. A Koszul count for three or more polynomials on boxes would need a regular sequence
at infinity and is not available by the present method. A lower bound for the jets on a box
that is not large (the dual form of the zero estimate on that box) would be circular. Remark on
the shape of the codimension-two count: expanding the products in `finrank_mulBox_sup_add` for
the box `(U, V, V, V)`, with `q = deg Q` and `r = deg R`, the terms of degree two are
`(q₀ rⱼ + qⱼ r₀) (V+1)²` for `j = 1, 2, 3` and `(qᵢ rⱼ + qⱼ rᵢ) (U+1)(V+1)` for
`1 ≤ i < j ≤ 3`; the terms in `U V` are present.

## Rule C4 of the Gate 5 audit

Conditional theorems (not to be enrolled as unconditional audit roots):

* with a type that mentions a constant banned today (`GaGm3ZeroEstimate…` or
  `T_R5_five_exponentials`): `gaGm3JetRankAt_of_zeroEstimateAt`,
  `jetRankOnScale_of_zeroEstimateOnScale`,
  `jetRankOnScaleStatement_of_zeroEstimateOnScaleStatement`,
  `five_exponentials_of_jetRankOnScale`;
* with a type that mentions only the new statements `GaGm3JetRankAt`, `GaGm3JetRankOnScale`,
  `GaGm3JetRankOnScaleStatement`: `gaGm3JetRankAt_mono`, `exists_minor_of_jetRankAt`,
  `not_forall_isAlgebraic_gens_of_jetRankOnScale`, `five_exponentials_of_jetRankOnScale_at`,
  `pi_three_value_of_jetRankOnScale_at`, `pi_three_value_of_jetRankOnScale`. The three new
  statements are unproved hypotheses of the same kind as `GaGm3ZeroEstimate…`; they were not on
  the list of banned constants when this module was written, so these six theorems pass Rule C4
  for that reason only. The three statements are candidates for that list.

Theorems without unproved hypotheses whose types nevertheless mention these constants:
`gaGm3JetRankAt_full_iff` (an equivalence between two instances), and
`gaGm3JetRankAt_onScale_of_large_T`, `not_gaGm3JetRankAt_zero_zero`,
`not_gaGm3JetRankOnScale_zero_zero`, `not_gaGm3JetRankAt_tau_zero`,
`not_gaGm3JetRankOnScale_tau_zero`, `o3_jetRank_hypotheses_necessary`, with the explicit twins
`finrank_solution_space_add_le_onScale`, `exists_large_solution_space_zero_zero`,
`exists_large_solution_space_tau_zero`. Every other result of the first list of this docstring
is free of all these constants (the name `gaGm3ZeroEstimateOnScale_x0x3_slice` refers to the
slice; its statement is written out).

## Relation to the sibling tracks

Besides Mathlib this module imports only `ZeroEstimateGaGm3TwoVar` and
`GaGm3TorusAndSubgroupZeroEstimate`. The
Leibniz rule and an order calculus are also proved, in another form (a truncated order
function), in the sibling module `GaGm3IrreducibleWeightedReduction`, which was not on the base
of this work; the two were written in parallel and neither imports the other.
`x0x3_weighted_grid_bound_onScale` is stated in the shape of the weighted bound to which that
module reduces the Stage-2 target, for the factors in `X₀, X₃` alone.

## O5

`restatement (conditional)`: the theorems of the section "Conditional results" (explicit
hypotheses `GaGm3JetRankOnScale…`, `GaGm3ZeroEstimate…`). `first formalization` (within this
repository and the pinned Mathlib only; no wider literature search was made): the multiplicity
estimate on `𝔾_a × 𝔾_m`, the two-variable multiplicity Bézout inequality, the Hermite jet lower
bound, the Koszul count and `finrank_degBox`. `routine`: the order calculus, the parameter
arithmetic, the translations between forms and the O3 witnesses. All statements are special
cases or elementary companions of known results (Bézout's theorem on `ℙ¹ × ℙ¹`, Hermite
interpolation, Philippon's multiplicity estimate); nothing here is new mathematics. Evidence
class: Lean kernel.
-/

namespace PiTower.GaGm3BigradedHilbertAndDescent

open Complex Finset
open PiTower.ZeroEstimateGaGm3TwoVar PiTower.GaGm3TorusAndSubgroupZeroEstimate

/-! ## Section 1: the general Leibniz rule and the `D_W`-order calculus -/

/-- Pascal reindexing behind the general Leibniz rule. -/
theorem sum_choose_succ_mul {M : Type*} [CommSemiring M] (a b : ℕ → M) (n : ℕ) :
    ∑ k ∈ range (n + 1), n.choose k • (a (n - k + 1) * b k) +
        ∑ k ∈ range (n + 1), n.choose k • (a (n - k) * b (k + 1)) =
      ∑ k ∈ range (n + 1 + 1), (n + 1).choose k • (a (n + 1 - k) * b k) := by
  have h1 : ∑ k ∈ range (n + 1), n.choose k • (a (n - k + 1) * b k) =
      a (n + 1) * b 0 + ∑ k ∈ range (n + 1), n.choose (k + 1) • (a (n - k) * b (k + 1)) := by
    rw [Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n]
    simp only [Nat.choose_zero_right, one_smul, Nat.sub_zero, Nat.choose_succ_self, zero_smul,
      add_zero]
    rw [add_comm]
    refine congrArg (fun z => a (n + 1) * b 0 + z) ?_
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have : n - (k + 1) + 1 = n - k := by omega
    rw [this]
  have h2 : ∑ k ∈ range (n + 1 + 1), (n + 1).choose k • (a (n + 1 - k) * b k) =
      a (n + 1) * b 0 +
        ∑ k ∈ range (n + 1), (n + 1).choose (k + 1) • (a (n - k) * b (k + 1)) := by
    rw [Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.choose_zero_right, one_smul, Nat.sub_zero, Nat.add_sub_add_right]
    rw [add_comm]
  rw [h1, h2, add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (fun z => a (n + 1) * b 0 + z) ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.choose_succ_succ, add_smul, add_comm]

theorem dW_nsmul_mul (γ : ℂ) (c : ℕ) (A B : MvPolynomial (Fin 4) ℂ) :
    dW γ (c • (A * B)) = c • (dW γ A * B) + c • (A * dW γ B) := by
  rw [map_nsmul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← smul_add, add_comm, mul_comm B]

/-- Leibniz rule along two `D_W`-chains. -/
theorem iterate_dW_mul_seq (γ : ℂ) (a b : ℕ → MvPolynomial (Fin 4) ℂ)
    (ha : ∀ i, dW γ (a i) = a (i + 1)) (hb : ∀ i, dW γ (b i) = b (i + 1)) (n : ℕ) :
    (⇑(dW γ))^[n] (a 0 * b 0) = ∑ k ∈ range (n + 1), n.choose k • (a (n - k) * b k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum, ← sum_choose_succ_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dW_nsmul_mul, ha, hb]

/-- **General Leibniz rule** for the iterates of `D_W`. -/
theorem iterate_dW_mul (γ : ℂ) (P Q : MvPolynomial (Fin 4) ℂ) (n : ℕ) :
    (⇑(dW γ))^[n] (P * Q) =
      ∑ k ∈ range (n + 1), n.choose k • ((⇑(dW γ))^[n - k] P * (⇑(dW γ))^[k] Q) :=
  iterate_dW_mul_seq γ (fun i => (⇑(dW γ))^[i] P) (fun i => (⇑(dW γ))^[i] Q)
    (fun _ => (Function.iterate_succ_apply' _ _ _).symm)
    (fun _ => (Function.iterate_succ_apply' _ _ _).symm) n

/-- `P` vanishes to order `≥ m` along `D_W` at the point `x`:
`(D_W^t P)(x) = 0` for all `t < m`. -/
def JetVanish (γ : ℂ) (x : Fin 4 → ℂ) (m : ℕ) (P : MvPolynomial (Fin 4) ℂ) : Prop :=
  ∀ t < m, MvPolynomial.eval x ((⇑(dW γ))^[t] P) = 0

theorem jetVanish_iff {γ : ℂ} {x : Fin 4 → ℂ} {m : ℕ} {P : MvPolynomial (Fin 4) ℂ} :
    JetVanish γ x m P ↔ ∀ t < m, MvPolynomial.eval x ((⇑(dW γ))^[t] P) = 0 := Iff.rfl

theorem jetVanish_zero_order (γ : ℂ) (x : Fin 4 → ℂ) (P : MvPolynomial (Fin 4) ℂ) :
    JetVanish γ x 0 P := fun t ht => absurd ht (Nat.not_lt_zero t)

theorem jetVanish_mono {γ : ℂ} {x : Fin 4 → ℂ} {m m' : ℕ} {P : MvPolynomial (Fin 4) ℂ}
    (h : JetVanish γ x m P) (hm : m' ≤ m) : JetVanish γ x m' P :=
  fun t ht => h t (lt_of_lt_of_le ht hm)

theorem iterate_dW_add (γ : ℂ) (P Q : MvPolynomial (Fin 4) ℂ) (t : ℕ) :
    (⇑(dW γ))^[t] (P + Q) = (⇑(dW γ))^[t] P + (⇑(dW γ))^[t] Q := by
  induction t generalizing P Q with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, map_add, ih]

theorem iterate_dW_zero (γ : ℂ) (t : ℕ) :
    (⇑(dW γ))^[t] (0 : MvPolynomial (Fin 4) ℂ) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, map_zero, ih]

theorem jetVanish_zero (γ : ℂ) (x : Fin 4 → ℂ) (m : ℕ) : JetVanish γ x m 0 := by
  intro t _
  rw [iterate_dW_zero, map_zero]

theorem jetVanish_add {γ : ℂ} {x : Fin 4 → ℂ} {m : ℕ} {P Q : MvPolynomial (Fin 4) ℂ}
    (hP : JetVanish γ x m P) (hQ : JetVanish γ x m Q) : JetVanish γ x m (P + Q) := by
  intro t ht
  rw [iterate_dW_add, map_add, hP t ht, hQ t ht, add_zero]

theorem jetVanish_sum {γ : ℂ} {x : Fin 4 → ℂ} {m : ℕ} {κ : Type*} (s : Finset κ)
    (f : κ → MvPolynomial (Fin 4) ℂ) (h : ∀ k ∈ s, JetVanish γ x m (f k)) :
    JetVanish γ x m (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using jetVanish_zero γ x m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact jetVanish_add (h a (Finset.mem_insert_self a s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- **Product rule for orders.** -/
theorem jetVanish_mul {γ : ℂ} {x : Fin 4 → ℂ} {p q : ℕ} {P Q : MvPolynomial (Fin 4) ℂ}
    (hP : JetVanish γ x p P) (hQ : JetVanish γ x q Q) : JetVanish γ x (p + q) (P * Q) := by
  intro t ht
  rw [iterate_dW_mul, map_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [map_nsmul, map_mul]
  by_cases hkq : k < q
  · rw [hQ k hkq, mul_zero, smul_zero]
  · rw [hP (t - k) (by omega), zero_mul, smul_zero]

/-- The polynomials vanishing to order `≥ m` at `x` form an ideal. -/
theorem jetVanish_mul_left {γ : ℂ} {x : Fin 4 → ℂ} {m : ℕ} {Q : MvPolynomial (Fin 4) ℂ}
    (hQ : JetVanish γ x m Q) (A : MvPolynomial (Fin 4) ℂ) : JetVanish γ x m (A * Q) := by
  have h := jetVanish_mul (jetVanish_zero_order γ x A) hQ
  rwa [zero_add] at h

theorem jetVanish_mul_right {γ : ℂ} {x : Fin 4 → ℂ} {m : ℕ} {Q : MvPolynomial (Fin 4) ℂ}
    (hQ : JetVanish γ x m Q) (A : MvPolynomial (Fin 4) ℂ) : JetVanish γ x m (Q * A) := by
  rw [mul_comm]
  exact jetVanish_mul_left hQ A

theorem jetVanish_smul {γ : ℂ} {x : Fin 4 → ℂ} {m : ℕ} {Q : MvPolynomial (Fin 4) ℂ}
    (hQ : JetVanish γ x m Q) (c : ℂ) : JetVanish γ x m (c • Q) := by
  rw [MvPolynomial.smul_eq_C_mul]
  exact jetVanish_mul_left hQ _

/-- `D_W` lowers the order by at most one. -/
theorem jetVanish_dW {γ : ℂ} {x : Fin 4 → ℂ} {m : ℕ} {Q : MvPolynomial (Fin 4) ℂ}
    (hQ : JetVanish γ x (m + 1) Q) : JetVanish γ x m (dW γ Q) := by
  intro t ht
  rw [← Function.iterate_succ_apply]
  exact hQ (t + 1) (by omega)

theorem jetVanish_dW_pred {γ : ℂ} {x : Fin 4 → ℂ} {m : ℕ} {Q : MvPolynomial (Fin 4) ℂ}
    (hQ : JetVanish γ x m Q) : JetVanish γ x (m - 1) (dW γ Q) := by
  intro t ht
  rw [← Function.iterate_succ_apply]
  exact hQ (t + 1) (by omega)

theorem eval_eq_zero_of_jetVanish {γ : ℂ} {x : Fin 4 → ℂ} {m : ℕ} {Q : MvPolynomial (Fin 4) ℂ}
    (hQ : JetVanish γ x m Q) (hm : 1 ≤ m) : MvPolynomial.eval x Q = 0 :=
  hQ 0 (by omega)

theorem jetVanish_one_of_eval_eq_zero {γ : ℂ} {x : Fin 4 → ℂ} {Q : MvPolynomial (Fin 4) ℂ}
    (h : MvPolynomial.eval x Q = 0) : JetVanish γ x 1 Q := by
  intro t ht
  obtain rfl : t = 0 := by omega
  exact h

/-- `(D_W^{p+q} (P Q))(x) = C(p+q, q) (D_W^p P)(x) (D_W^q Q)(x)` when `P`, `Q` vanish to orders
`≥ p`, `≥ q` at `x`: leading jet coefficients multiply. -/
theorem eval_iterate_dW_mul_of_jetVanish {γ : ℂ} {x : Fin 4 → ℂ} {p q : ℕ}
    {P Q : MvPolynomial (Fin 4) ℂ} (hP : JetVanish γ x p P) (hQ : JetVanish γ x q Q) :
    MvPolynomial.eval x ((⇑(dW γ))^[p + q] (P * Q)) =
      ((p + q).choose q : ℂ) *
        (MvPolynomial.eval x ((⇑(dW γ))^[p] P) * MvPolynomial.eval x ((⇑(dW γ))^[q] Q)) := by
  rw [iterate_dW_mul, map_sum, Finset.sum_eq_single q]
  · rw [map_nsmul, map_mul, Nat.add_sub_cancel, nsmul_eq_mul]
  · intro k hk hkq
    rw [Finset.mem_range] at hk
    rw [map_nsmul, map_mul]
    rcases Nat.lt_or_gt_of_ne hkq with h | h
    · rw [hQ k h, mul_zero, smul_zero]
    · rw [hP (p + q - k) (by omega), zero_mul, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-- **Cancellation.** If `Q` has exact order `q` at `x` and `Q * A` vanishes to order `≥ m`, then
`A` vanishes to order `≥ m - q`. -/
theorem jetVanish_of_mul {γ : ℂ} {x : Fin 4 → ℂ} {q m : ℕ} {Q A : MvPolynomial (Fin 4) ℂ}
    (hQ : JetVanish γ x q Q) (hQne : MvPolynomial.eval x ((⇑(dW γ))^[q] Q) ≠ 0)
    (hQA : JetVanish γ x m (Q * A)) : JetVanish γ x (m - q) A := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    have hA : JetVanish γ x t A := fun t' ht' => ih t' ht' (by omega)
    have h1 := eval_iterate_dW_mul_of_jetVanish hQ hA
    rw [hQA (q + t) (by omega)] at h1
    have hc : ((q + t).choose t : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_add_left t q)).ne'
    have h2 := mul_eq_zero.mp h1.symm
    rcases h2 with h2 | h2
    · exact absurd h2 hc
    · exact (mul_eq_zero.mp h2).resolve_left hQne

/-- Powers of a polynomial vanishing at `x`. -/
theorem jetVanish_pow {γ : ℂ} {x : Fin 4 → ℂ} {L : MvPolynomial (Fin 4) ℂ}
    (hL : MvPolynomial.eval x L = 0) : ∀ n : ℕ, JetVanish γ x n (L ^ n)
  | 0 => jetVanish_zero_order γ x _
  | n + 1 => by
    rw [pow_succ]
    exact jetVanish_mul (jetVanish_pow hL n) (jetVanish_one_of_eval_eq_zero hL)

/-- Exact leading jet of a power: if `L(x) = 0` then
`(D_W^n Lⁿ)(x) = n! · ((D_W L)(x))ⁿ`. -/
theorem eval_iterate_dW_pow {γ : ℂ} {x : Fin 4 → ℂ} {L : MvPolynomial (Fin 4) ℂ}
    (hL : MvPolynomial.eval x L = 0) : ∀ n : ℕ,
    MvPolynomial.eval x ((⇑(dW γ))^[n] (L ^ n)) =
      (n.factorial : ℂ) * MvPolynomial.eval x (dW γ L) ^ n
  | 0 => by simp
  | n + 1 => by
    have h := eval_iterate_dW_mul_of_jetVanish (jetVanish_pow (γ := γ) hL n)
      (jetVanish_one_of_eval_eq_zero (γ := γ) hL)
    rw [pow_succ, h, eval_iterate_dW_pow hL n, Function.iterate_one, Nat.choose_one_right,
      Nat.factorial_succ]
    push_cast
    ring

/-! ## Section 2: the dimension of a degree box -/

theorem degBox_eq_restrictSupport (d : Fin 4 → ℕ) :
    degBox d = MvPolynomial.restrictSupport ℂ {m : Fin 4 →₀ ℕ | ∀ i, m i ≤ d i} := by
  ext R
  rw [mem_degBox, MvPolynomial.mem_restrictSupport_iff]
  constructor
  · intro h m hm i
    exact (MvPolynomial.degreeOf_le_iff.mp (h i)) m (Finset.mem_coe.mp hm)
  · intro h i
    rw [MvPolynomial.degreeOf_le_iff]
    intro m hm
    exact h (Finset.mem_coe.mpr hm) i

/-- Exponent vectors in a box are the same as tuples of bounded naturals. -/
noncomputable def boxExpEquiv (d : Fin 4 → ℕ) :
    {m : Fin 4 →₀ ℕ | ∀ i, m i ≤ d i} ≃ (∀ i : Fin 4, Fin (d i + 1)) where
  toFun m := fun i => ⟨m.1 i, Nat.lt_succ_of_le (m.2 i)⟩
  invFun f := ⟨Finsupp.equivFunOnFinite.symm (fun i => ((f i : Fin (d i + 1)) : ℕ)),
    fun i => by
      simpa using Nat.lt_succ_iff.mp (f i).2⟩
  left_inv m := by
    apply Subtype.ext
    ext i
    simp
  right_inv f := by
    funext i
    apply Fin.ext
    simp

/-- **Dimension of a box**: `dim B(d) = ∏ᵢ (dᵢ + 1)`. -/
theorem finrank_degBox (d : Fin 4 → ℕ) :
    Module.finrank ℂ (degBox d) = ∏ i, (d i + 1) := by
  rw [degBox_eq_restrictSupport,
    Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport ℂ _),
    Nat.card_congr (boxExpEquiv d), Nat.card_pi]
  simp

/-! ## Section 3: the Koszul count in codimension two -/

/-- `Q · B(e)`: the multiples `Q * A` with `A` in the box `B(e)`. -/
noncomputable def mulBox (Q : MvPolynomial (Fin 4) ℂ) (e : Fin 4 → ℕ) :
    Submodule ℂ (MvPolynomial (Fin 4) ℂ) :=
  (degBox e).map (LinearMap.mulLeft ℂ Q)

theorem mem_mulBox {Q F : MvPolynomial (Fin 4) ℂ} {e : Fin 4 → ℕ} :
    F ∈ mulBox Q e ↔ ∃ A ∈ degBox e, Q * A = F := by
  simp [mulBox, Submodule.mem_map]

theorem mulLeft_injective {Q : MvPolynomial (Fin 4) ℂ} (hQ : Q ≠ 0) :
    Function.Injective (LinearMap.mulLeft ℂ Q) := by
  intro A B h
  exact mul_right_injective₀ hQ (by simpa using h)

theorem finiteDimensional_mulBox (Q : MvPolynomial (Fin 4) ℂ) (e : Fin 4 → ℕ) :
    FiniteDimensional ℂ (mulBox Q e) := by
  have := finiteDimensional_degBox e
  unfold mulBox
  infer_instance

theorem finrank_mulBox {Q : MvPolynomial (Fin 4) ℂ} (hQ : Q ≠ 0) (e : Fin 4 → ℕ) :
    Module.finrank ℂ (mulBox Q e) = ∏ i, (e i + 1) := by
  rw [← finrank_degBox e]
  exact (LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective (LinearMap.mulLeft ℂ Q) (mulLeft_injective hQ) (degBox e))).symm

/-- `Q · B(d - deg Q) ⊆ B(d)`. -/
theorem mulBox_le_degBox (Q : MvPolynomial (Fin 4) ℂ) {d e : Fin 4 → ℕ}
    (h : ∀ i, Q.degreeOf i + e i ≤ d i) : mulBox Q e ≤ degBox d := by
  intro F hF
  obtain ⟨A, hA, rfl⟩ := mem_mulBox.mp hF
  intro i
  exact (MvPolynomial.degreeOf_mul_le i Q A).trans ((Nat.add_le_add_left (hA i) _).trans (h i))

/-- **Koszul syzygies.** For relatively prime `Q, R ≠ 0` the common multiples in the two boxes
are exactly the multiples of `Q R` in the smaller box. -/
theorem mulBox_inf_mulBox {Q R : MvPolynomial (Fin 4) ℂ} (hQ : Q ≠ 0) (hR : R ≠ 0)
    (hrel : IsRelPrime Q R) (d : Fin 4 → ℕ) (hd : ∀ i, Q.degreeOf i + R.degreeOf i ≤ d i) :
    mulBox Q (fun i => d i - Q.degreeOf i) ⊓ mulBox R (fun i => d i - R.degreeOf i) =
      mulBox (Q * R) (fun i => d i - Q.degreeOf i - R.degreeOf i) := by
  apply le_antisymm
  · rintro F ⟨hFQ, hFR⟩
    obtain ⟨A, hA, rfl⟩ := mem_mulBox.mp hFQ
    obtain ⟨B, -, hB⟩ := mem_mulBox.mp hFR
    obtain ⟨C, hC⟩ := hrel.mul_dvd (Dvd.intro A rfl) (Dvd.intro B hB)
    have hAC : A = R * C := by
      apply mul_right_injective₀ hQ
      change Q * A = Q * (R * C)
      rw [hC, mul_assoc]
    refine mem_mulBox.mpr ⟨C, ?_, hC.symm⟩
    intro i
    by_cases hC0 : C = 0
    · simp [hC0]
    · have h1 := hA i
      rw [hAC, MvPolynomial.degreeOf_mul_eq hR hC0] at h1
      have h2 := hd i
      change C.degreeOf i ≤ d i - Q.degreeOf i - R.degreeOf i
      change R.degreeOf i + C.degreeOf i ≤ d i - Q.degreeOf i at h1
      omega
  · intro F hF
    obtain ⟨C, hC, rfl⟩ := mem_mulBox.mp hF
    refine ⟨mem_mulBox.mpr ⟨R * C, ?_, by ring⟩, mem_mulBox.mpr ⟨Q * C, ?_, by ring⟩⟩
    · intro i
      have h1 := MvPolynomial.degreeOf_mul_le i R C
      have h2 : C.degreeOf i ≤ d i - Q.degreeOf i - R.degreeOf i := hC i
      have h3 := hd i
      change (R * C).degreeOf i ≤ d i - Q.degreeOf i
      omega
    · intro i
      have h1 := MvPolynomial.degreeOf_mul_le i Q C
      have h2 : C.degreeOf i ≤ d i - Q.degreeOf i - R.degreeOf i := hC i
      have h3 := hd i
      change (Q * C).degreeOf i ≤ d i - R.degreeOf i
      omega

/-- **Koszul count in codimension two (exact Hilbert function on boxes).** For relatively prime
`Q, R ≠ 0` and every box `d ≥ deg Q + deg R`:
`dim (Q·B(d - deg Q) + R·B(d - deg R)) + N(d - deg Q - deg R) = N(d - deg Q) + N(d - deg R)`,
where `N(e) = ∏ᵢ (eᵢ + 1)`. -/
theorem finrank_mulBox_sup_add {Q R : MvPolynomial (Fin 4) ℂ} (hQ : Q ≠ 0) (hR : R ≠ 0)
    (hrel : IsRelPrime Q R) (d : Fin 4 → ℕ) (hd : ∀ i, Q.degreeOf i + R.degreeOf i ≤ d i) :
    Module.finrank ℂ
        ↥(mulBox Q (fun i => d i - Q.degreeOf i) ⊔ mulBox R (fun i => d i - R.degreeOf i)) +
      ∏ i, (d i - Q.degreeOf i - R.degreeOf i + 1) =
      ∏ i, (d i - Q.degreeOf i + 1) + ∏ i, (d i - R.degreeOf i + 1) := by
  have := finiteDimensional_mulBox Q (fun i => d i - Q.degreeOf i)
  have := finiteDimensional_mulBox R (fun i => d i - R.degreeOf i)
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (mulBox Q (fun i => d i - Q.degreeOf i)) (mulBox R (fun i => d i - R.degreeOf i))
  rw [mulBox_inf_mulBox hQ hR hrel d hd, finrank_mulBox hQ, finrank_mulBox hR,
    finrank_mulBox (mul_ne_zero hQ hR)] at h
  exact h

/-! ## Section 4: Hermite interpolation along `D_W` (jet lower bound) -/

theorem iterate_dW_smul (γ : ℂ) (c : ℂ) (P : MvPolynomial (Fin 4) ℂ) (t : ℕ) :
    (⇑(dW γ))^[t] (c • P) = c • (⇑(dW γ))^[t] P := by
  induction t generalizing P with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Derivation.map_smul, ih]

/-- The jet functional `P ↦ (D_W^t P)(x)`. -/
noncomputable def jetFun (γ : ℂ) (x : Fin 4 → ℂ) (t : ℕ) : MvPolynomial (Fin 4) ℂ →ₗ[ℂ] ℂ where
  toFun P := MvPolynomial.eval x ((⇑(dW γ))^[t] P)
  map_add' P Q := by rw [iterate_dW_add, map_add]
  map_smul' c P := by rw [iterate_dW_smul, MvPolynomial.smul_eval, RingHom.id_apply, smul_eq_mul]

theorem jetFun_apply (γ : ℂ) (x : Fin 4 → ℂ) (t : ℕ) (P : MvPolynomial (Fin 4) ℂ) :
    jetFun γ x t P = MvPolynomial.eval x ((⇑(dW γ))^[t] P) := rfl

theorem dW_C (γ : ℂ) (c : ℂ) : dW γ (MvPolynomial.C c : MvPolynomial (Fin 4) ℂ) = 0 := by
  rw [← MvPolynomial.algebraMap_eq]
  exact Derivation.map_algebraMap _ _

theorem degreeOf_X_sub_C_le (c e : Fin 4) (a : ℂ) :
    (MvPolynomial.X c - MvPolynomial.C a : MvPolynomial (Fin 4) ℂ).degreeOf e ≤
      if e = c then 1 else 0 := by
  refine (MvPolynomial.degreeOf_sub_le e _ _).trans ?_
  rw [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_C]
  simp

section Hermite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The separator at `pts i`: for every other point `pts j` a power of a coordinate function
vanishing at `pts j` (the coordinate `c i j` separates the two points). -/
noncomputable def sepPoly (pts : ι → Fin 4 → ℂ) (n : ι → ℕ) (c : ι → ι → Fin 4) (i : ι) :
    MvPolynomial (Fin 4) ℂ :=
  ∏ j ∈ Finset.univ.erase i,
    (MvPolynomial.X (c i j) - MvPolynomial.C (pts j (c i j))) ^ n j

/-- The Hermite interpolation polynomials `Sepᵢ · (X₀ - x₀(pᵢ))ʳ`. -/
noncomputable def hermitePoly (pts : ι → Fin 4 → ℂ) (n : ι → ℕ) (c : ι → ι → Fin 4) (i : ι)
    (r : ℕ) : MvPolynomial (Fin 4) ℂ :=
  sepPoly pts n c i * (MvPolynomial.X 0 - MvPolynomial.C (pts i 0)) ^ r

theorem jetVanish_hermitePoly_of_ne (γ : ℂ) (pts : ι → Fin 4 → ℂ) (n : ι → ℕ)
    (c : ι → ι → Fin 4) {i j : ι} (hij : j ≠ i) (r : ℕ) :
    JetVanish γ (pts j) (n j) (hermitePoly pts n c i r) := by
  have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩
  have hL : MvPolynomial.eval (pts j)
      (MvPolynomial.X (c i j) - MvPolynomial.C (pts j (c i j)) : MvPolynomial (Fin 4) ℂ) = 0 := by
    simp
  unfold hermitePoly sepPoly
  rw [← Finset.mul_prod_erase _ _ hmem]
  exact jetVanish_mul_right (jetVanish_mul_right (jetVanish_pow hL (n j)) _) _

theorem jetVanish_hermitePoly_self (γ : ℂ) (pts : ι → Fin 4 → ℂ) (n : ι → ℕ)
    (c : ι → ι → Fin 4) (i : ι) (r : ℕ) :
    JetVanish γ (pts i) r (hermitePoly pts n c i r) := by
  have hL : MvPolynomial.eval (pts i)
      (MvPolynomial.X 0 - MvPolynomial.C (pts i 0) : MvPolynomial (Fin 4) ℂ) = 0 := by
    simp
  exact jetVanish_mul_left (jetVanish_pow hL r) _

theorem eval_iterate_hermitePoly_self_ne_zero (γ : ℂ) (pts : ι → Fin 4 → ℂ) (n : ι → ℕ)
    (c : ι → ι → Fin 4) (i : ι) (hc : ∀ j, i ≠ j → pts i (c i j) ≠ pts j (c i j)) (r : ℕ) :
    MvPolynomial.eval (pts i) ((⇑(dW γ))^[r] (hermitePoly pts n c i r)) ≠ 0 := by
  have hL : MvPolynomial.eval (pts i)
      (MvPolynomial.X 0 - MvPolynomial.C (pts i 0) : MvPolynomial (Fin 4) ℂ) = 0 := by
    simp
  have hdL : dW γ (MvPolynomial.X 0 - MvPolynomial.C (pts i 0) : MvPolynomial (Fin 4) ℂ) = 1 := by
    rw [map_sub, dW_X0, dW_C, sub_zero]
  have h := eval_iterate_dW_mul_of_jetVanish (jetVanish_zero_order γ (pts i) (sepPoly pts n c i))
    (jetVanish_pow (γ := γ) hL r)
  rw [zero_add] at h
  unfold hermitePoly
  rw [h, eval_iterate_dW_pow hL r, hdL, map_one, one_pow, mul_one, Nat.choose_self,
    Function.iterate_zero, id_eq]
  refine mul_ne_zero (by norm_num) (mul_ne_zero ?_ ?_)
  · unfold sepPoly
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [map_pow, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hc j (Ne.symm hji)))
  · exact_mod_cast (Nat.factorial_pos r).ne'

theorem hermitePoly_mem_degBox (pts : ι → Fin 4 → ℂ) (n : ι → ℕ) (c : ι → ι → Fin 4)
    (d : Fin 4 → ℕ) (hd0 : ∑ k, n k ≤ d 0) (hc : ∀ i j, i ≠ j → ∑ k, n k ≤ d (c i j))
    (i : ι) {r : ℕ} (hr : r < n i) : hermitePoly pts n c i r ∈ degBox d := by
  intro e
  have hsum : ∑ j ∈ Finset.univ.erase i, n j + n i = ∑ k, n k :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have h1 : (sepPoly pts n c i).degreeOf e ≤
      ∑ j ∈ Finset.univ.erase i, n j * (if e = c i j then 1 else 0) := by
    unfold sepPoly
    refine (MvPolynomial.degreeOf_prod_le e _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact (MvPolynomial.degreeOf_pow_le e _ _).trans
      (Nat.mul_le_mul_left _ (degreeOf_X_sub_C_le _ _ _))
  have h2 : ((MvPolynomial.X 0 - MvPolynomial.C (pts i 0) : MvPolynomial (Fin 4) ℂ) ^ r).degreeOf e
      ≤ r * (if e = 0 then 1 else 0) :=
    (MvPolynomial.degreeOf_pow_le e _ _).trans (Nat.mul_le_mul_left _ (degreeOf_X_sub_C_le _ _ _))
  have h3 : (hermitePoly pts n c i r).degreeOf e ≤
      ∑ j ∈ Finset.univ.erase i, n j * (if e = c i j then 1 else 0) +
        r * (if e = 0 then 1 else 0) :=
    (MvPolynomial.degreeOf_mul_le e _ _).trans (Nat.add_le_add h1 h2)
  have h4 : ∑ j ∈ Finset.univ.erase i, n j * (if e = c i j then 1 else 0) ≤
      ∑ j ∈ Finset.univ.erase i, n j :=
    Finset.sum_le_sum fun j _ => by split_ifs <;> simp
  by_cases hbig : ∑ k, n k ≤ d e
  · have h5 : r * (if e = 0 then 1 else 0) ≤ r := by split_ifs <;> simp
    omega
  · have he0 : e ≠ 0 := fun h => hbig (h ▸ hd0)
    have h6 : ∑ j ∈ Finset.univ.erase i, n j * (if e = c i j then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have : e ≠ c i j := fun h => hbig (h ▸ hc i j (Ne.symm hji))
      simp [this]
    rw [h6] at h3
    simp only [he0, ↓reduceIte, mul_zero, add_zero] at h3
    exact h3.trans (Nat.zero_le _)

/-- **Triangularity of the Hermite system.** A combination of the Hermite polynomials that
vanishes to order `≥ n i` along `D_W` at every `pts i` has all coefficients zero. -/
theorem hermite_coeff_eq_zero (γ : ℂ) (pts : ι → Fin 4 → ℂ) (n : ι → ℕ) (c : ι → ι → Fin 4)
    (hc : ∀ i j, i ≠ j → pts i (c i j) ≠ pts j (c i j)) (a : (Σ i, Fin (n i)) → ℂ)
    (hF : ∀ i, JetVanish γ (pts i) (n i)
      (∑ x : Σ i, Fin (n i), a x • hermitePoly pts n c x.1 (x.2 : ℕ))) :
    a = 0 := by
  have key : ∀ i : ι, ∀ r : ℕ, ∀ hr : r < n i, a ⟨i, ⟨r, hr⟩⟩ = 0 := by
    intro i r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro hr
      have h0 : jetFun γ (pts i) r
          (∑ x : Σ i, Fin (n i), a x • hermitePoly pts n c x.1 (x.2 : ℕ)) = 0 := hF i r hr
      rw [map_sum, Fintype.sum_sigma, Finset.sum_eq_single i, Finset.sum_eq_single ⟨r, hr⟩]
        at h0
      · rw [map_smul, smul_eq_mul, jetFun_apply] at h0
        exact (mul_eq_zero.mp h0).resolve_right
          (eval_iterate_hermitePoly_self_ne_zero γ pts n c i (fun j hj => hc i j hj) r)
      · intro r' _ hr'
        rw [map_smul, smul_eq_mul]
        rcases Nat.lt_or_gt_of_ne (fun h : (r' : ℕ) = r => hr' (Fin.ext h)) with h | h
        · have : a ⟨i, r'⟩ = 0 := ih (r' : ℕ) h r'.2
          rw [this, zero_mul]
        · rw [jetFun_apply, jetVanish_hermitePoly_self γ pts n c i (r' : ℕ) r h, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun r' _ => ?_
        rw [map_smul, smul_eq_mul, jetFun_apply,
          jetVanish_hermitePoly_of_ne γ pts n c (Ne.symm hi') (r' : ℕ) r hr, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
  funext x
  obtain ⟨i, r, hr⟩ := x
  exact key i r hr

/-- **Hermite jet lower bound (all codimensions, four variables).** Let `pts i` be finitely many
points of `ℂ⁴`, `n i` orders with `N = ∑ n i`, and `d` a box such that `d 0 ≥ N` and any two of
the points are separated by a coordinate `e` with `d e ≥ N`. If `K` is a subspace of the box
`B(d)` all of whose elements vanish to order `≥ n i` along `D_W` at `pts i`, then
`N + dim K ≤ dim B(d) = ∏ₑ (d e + 1)`: the `N` jet conditions are linearly independent on
`B(d)`. -/
theorem sum_add_finrank_le_of_jetVanish (γ : ℂ) (pts : ι → Fin 4 → ℂ) (n : ι → ℕ)
    (d : Fin 4 → ℕ) (hd0 : ∑ k, n k ≤ d 0)
    (hsep : ∀ i j, i ≠ j → ∃ e, ∑ k, n k ≤ d e ∧ pts i e ≠ pts j e)
    (K : Submodule ℂ (MvPolynomial (Fin 4) ℂ)) (hK : K ≤ degBox d)
    (hjet : ∀ R ∈ K, ∀ i, JetVanish γ (pts i) (n i) R) :
    ∑ i, n i + Module.finrank ℂ K ≤ ∏ e, (d e + 1) := by
  classical
  have hex : ∀ i j, ∃ e : Fin 4, i ≠ j → (∑ k, n k ≤ d e ∧ pts i e ≠ pts j e) := by
    intro i j
    by_cases h : i = j
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨e, he⟩ := hsep i j h
      exact ⟨e, fun _ => he⟩
  choose c hc using hex
  let H : (Σ i, Fin (n i)) → MvPolynomial (Fin 4) ℂ := fun x => hermitePoly pts n c x.1 (x.2 : ℕ)
  have hli : LinearIndependent ℂ H := by
    rw [Fintype.linearIndependent_iff]
    intro g hg x
    have h := hermite_coeff_eq_zero γ pts n c (fun i j hij => (hc i j hij).2) g (by
      intro i
      have : (∑ x : Σ i, Fin (n i), g x • hermitePoly pts n c x.1 (x.2 : ℕ)) = 0 := hg
      rw [this]
      exact jetVanish_zero γ _ _)
    exact congrFun h x
  have hW : Submodule.span ℂ (Set.range H) ≤ degBox d := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact hermitePoly_mem_degBox pts n c d hd0 (fun i j hij => (hc i j hij).1) x.1 x.2.2
  have hdisj : K ⊓ Submodule.span ℂ (Set.range H) = ⊥ := by
    rw [eq_bot_iff]
    rintro F ⟨hFK, hFW⟩
    obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hFW
    have h := hermite_coeff_eq_zero γ pts n c (fun i j hij => (hc i j hij).2) g
      (fun i => hjet _ hFK i)
    simp [h]
  have := finiteDimensional_degBox d
  have : FiniteDimensional ℂ K := Submodule.finiteDimensional_of_le hK
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range H)) :=
    Submodule.finiteDimensional_of_le hW
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq K (Submodule.span ℂ (Set.range H))
  rw [hdisj, finrank_bot, add_zero] at h1
  have h2 : Module.finrank ℂ (Submodule.span ℂ (Set.range H)) = ∑ i, n i := by
    rw [finrank_span_eq_card hli, Fintype.card_sigma]
    simp
  have h3 := Submodule.finrank_mono (sup_le hK hW)
  rw [finrank_degBox] at h3
  omega

end Hermite

/-! ## Section 5: the two-variable multiplicity Bézout inequality on `𝔾_a × 𝔾_m` -/

theorem fin_four_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i
  decide

section TwoVar

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Two-variable multiplicity Bézout inequality** (Koszul count against Hermite jets). Let
`Q, R ∈ ℂ[X₀, X₃]` be non-zero and relatively prime, and let `pts i` be finitely many points
with pairwise distinct `(X₀, X₃)`-coordinates. If `Q` and `R` both vanish to order `≥ n i` along
`D_W` at `pts i`, then `∑ n i ≤ deg₀ Q · deg₃ R + deg₃ Q · deg₀ R` (the intersection number of
the two curves in `ℙ¹ × ℙ¹`). No hypothesis on `γ`. -/
theorem sum_le_bidegree_of_isRelPrime (γ : ℂ) {Q R : MvPolynomial (Fin 4) ℂ}
    (hQ : Q ≠ 0) (hR : R ≠ 0) (hrel : IsRelPrime Q R)
    (hQ1 : Q.degreeOf 1 = 0) (hQ2 : Q.degreeOf 2 = 0) (hR1 : R.degreeOf 1 = 0)
    (hR2 : R.degreeOf 2 = 0) (pts : ι → Fin 4 → ℂ)
    (hpts : ∀ i j, i ≠ j → pts i 0 ≠ pts j 0 ∨ pts i 3 ≠ pts j 3) (n : ι → ℕ)
    (hQn : ∀ i, JetVanish γ (pts i) (n i) Q) (hRn : ∀ i, JetVanish γ (pts i) (n i) R) :
    ∑ i, n i ≤ Q.degreeOf 0 * R.degreeOf 3 + Q.degreeOf 3 * R.degreeOf 0 := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∑ i, n i := ⟨_, rfl⟩
  obtain ⟨q₀, hq₀⟩ : ∃ q : ℕ, q = Q.degreeOf 0 := ⟨_, rfl⟩
  obtain ⟨q₃, hq₃⟩ : ∃ q : ℕ, q = Q.degreeOf 3 := ⟨_, rfl⟩
  obtain ⟨r₀, hr₀⟩ : ∃ r : ℕ, r = R.degreeOf 0 := ⟨_, rfl⟩
  obtain ⟨r₃, hr₃⟩ : ∃ r : ℕ, r = R.degreeOf 3 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin 4 → ℕ, d = ![q₀ + r₀ + N, 0, 0, q₃ + r₃ + N] := ⟨_, rfl⟩
  have hd0 : d 0 = q₀ + r₀ + N := by rw [hd]; rfl
  have hd1 : d 1 = 0 := by rw [hd]; rfl
  have hd2 : d 2 = 0 := by rw [hd]; rfl
  have hd3 : d 3 = q₃ + r₃ + N := by rw [hd]; rfl
  have hdle : ∀ i, Q.degreeOf i + R.degreeOf i ≤ d i := by
    intro i
    rcases fin_four_cases i with rfl | rfl | rfl | rfl
    · rw [hd0, ← hq₀, ← hr₀]; omega
    · rw [hd1, hQ1, hR1]
    · rw [hd2, hQ2, hR2]
    · rw [hd3, ← hq₃, ← hr₃]; omega
  have hK : mulBox Q (fun i => d i - Q.degreeOf i) ⊔ mulBox R (fun i => d i - R.degreeOf i) ≤
      degBox d :=
    sup_le (mulBox_le_degBox Q fun i => by have := hdle i; omega)
      (mulBox_le_degBox R fun i => by have := hdle i; omega)
  have hjet : ∀ F ∈ mulBox Q (fun i => d i - Q.degreeOf i) ⊔
      mulBox R (fun i => d i - R.degreeOf i), ∀ i, JetVanish γ (pts i) (n i) F := by
    intro F hF i
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.mp hF
    obtain ⟨A, -, rfl⟩ := mem_mulBox.mp hF₁
    obtain ⟨B, -, rfl⟩ := mem_mulBox.mp hF₂
    exact jetVanish_add (jetVanish_mul_right (hQn i) A) (jetVanish_mul_right (hRn i) B)
  have hH := sum_add_finrank_le_of_jetVanish γ pts n d (by rw [hd0, ← hN]; omega) (by
    intro i j hij
    rcases hpts i j hij with h | h
    · exact ⟨0, by rw [hd0, ← hN]; omega, h⟩
    · exact ⟨3, by rw [hd3, ← hN]; omega, h⟩) _ hK hjet
  have hKz := finrank_mulBox_sup_add hQ hR hrel d hdle
  rw [Fin.prod_univ_four] at hH
  rw [Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_four] at hKz
  rw [hd0, hd1, hd2, hd3, ← hN] at hH
  rw [hd0, hd1, hd2, hd3, hQ1, hQ2, hR1, hR2, ← hq₀, ← hq₃, ← hr₀, ← hr₃] at hKz
  have e1 : q₀ + r₀ + N - q₀ - r₀ = N := by omega
  have e2 : q₃ + r₃ + N - q₃ - r₃ = N := by omega
  have e3 : q₀ + r₀ + N - q₀ = r₀ + N := by omega
  have e4 : q₃ + r₃ + N - q₃ = r₃ + N := by omega
  have e5 : q₀ + r₀ + N - r₀ = q₀ + N := by omega
  have e6 : q₃ + r₃ + N - r₃ = q₃ + N := by omega
  rw [e1, e2, e3, e4, e5, e6] at hKz
  simp only [Nat.sub_self, zero_add, mul_one] at hH hKz
  rw [← hN, ← hq₀, ← hq₃, ← hr₀, ← hr₃]
  nlinarith [hH, hKz]

/-- For an irreducible `Q ∈ ℂ[X₀, X₃]` relatively prime to `D_W Q`, the excess orders satisfy
`∑ (m i - 1) ≤ 2 · deg₀ Q · deg₃ Q`. -/
theorem sum_sub_one_le_of_isRelPrime_dW (γ : ℂ) {Q : MvPolynomial (Fin 4) ℂ}
    (hQ : Irreducible Q) (hrel : IsRelPrime Q (dW γ Q)) (hQ1 : Q.degreeOf 1 = 0)
    (hQ2 : Q.degreeOf 2 = 0) (pts : ι → Fin 4 → ℂ)
    (hpts : ∀ i j, i ≠ j → pts i 0 ≠ pts j 0 ∨ pts i 3 ≠ pts j 3) (m : ι → ℕ)
    (hm : ∀ i, JetVanish γ (pts i) (m i) Q) :
    ∑ i, (m i - 1) ≤ 2 * Q.degreeOf 0 * Q.degreeOf 3 := by
  have hR : dW γ Q ≠ 0 := by
    intro h
    rw [h, isRelPrime_zero_right] at hrel
    exact hQ.not_isUnit hrel
  have h := sum_le_bidegree_of_isRelPrime γ hQ.ne_zero hR hrel hQ1 hQ2
    (Nat.le_zero.mp (hQ1 ▸ degreeOf_dW_le γ Q 1)) (Nat.le_zero.mp (hQ2 ▸ degreeOf_dW_le γ Q 2))
    pts hpts (fun i => m i - 1) (fun i => jetVanish_mono (hm i) (Nat.sub_le _ _))
    (fun i => jetVanish_dW_pred (hm i))
  have h0 := degreeOf_dW_le γ Q 0
  have h3 := degreeOf_dW_le γ Q 3
  calc ∑ i, (m i - 1) ≤ Q.degreeOf 0 * (dW γ Q).degreeOf 3 + Q.degreeOf 3 * (dW γ Q).degreeOf 0 := h
    _ ≤ Q.degreeOf 0 * Q.degreeOf 3 + Q.degreeOf 3 * Q.degreeOf 0 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h3) (Nat.mul_le_mul_left _ h0)
    _ = 2 * Q.degreeOf 0 * Q.degreeOf 3 := by ring

theorem X3_sub_C_ne_zero (z : ℂ) :
    (MvPolynomial.X 3 - MvPolynomial.C z : MvPolynomial (Fin 4) ℂ) ≠ 0 := by
  intro h
  have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 4 => z + 1)) h
  simp at h1

/-- **Zeros on a horizontal line.** An irreducible `Q ∈ ℂ[X₀, X₃]` involving `X₀` vanishes at
no more than `deg₀ Q` points of a family with pairwise distinct `X₀`-coordinates and a common
`X₃`-coordinate. -/
theorem card_zeros_on_row_le (γ : ℂ) {Q : MvPolynomial (Fin 4) ℂ} (hQ : Irreducible Q)
    (h0 : 0 < Q.degreeOf 0) (hQ1 : Q.degreeOf 1 = 0) (hQ2 : Q.degreeOf 2 = 0)
    (pts : ι → Fin 4 → ℂ) (hx0 : ∀ i j, i ≠ j → pts i 0 ≠ pts j 0) {z : ℂ}
    (hrow : ∀ i, pts i 3 = z) :
    (Finset.univ.filter fun i => MvPolynomial.eval (pts i) Q = 0).card ≤ Q.degreeOf 0 := by
  classical
  have hRne := X3_sub_C_ne_zero z
  have hR0 : (MvPolynomial.X 3 - MvPolynomial.C z : MvPolynomial (Fin 4) ℂ).degreeOf 0 = 0 :=
    Nat.le_zero.mp ((degreeOf_X_sub_C_le 3 0 z).trans (by simp))
  have hR1 : (MvPolynomial.X 3 - MvPolynomial.C z : MvPolynomial (Fin 4) ℂ).degreeOf 1 = 0 :=
    Nat.le_zero.mp ((degreeOf_X_sub_C_le 3 1 z).trans (by simp))
  have hR2 : (MvPolynomial.X 3 - MvPolynomial.C z : MvPolynomial (Fin 4) ℂ).degreeOf 2 = 0 :=
    Nat.le_zero.mp ((degreeOf_X_sub_C_le 3 2 z).trans (by simp))
  have hR3 : (MvPolynomial.X 3 - MvPolynomial.C z : MvPolynomial (Fin 4) ℂ).degreeOf 3 ≤ 1 :=
    (degreeOf_X_sub_C_le 3 3 z).trans (by simp)
  have hrel : IsRelPrime Q (MvPolynomial.X 3 - MvPolynomial.C z : MvPolynomial (Fin 4) ℂ) := by
    rw [hQ.isRelPrime_iff_not_dvd]
    rintro ⟨A, hA⟩
    have hA0 : A ≠ 0 := by
      intro h
      rw [h, mul_zero] at hA
      exact hRne hA
    have h1 := MvPolynomial.degreeOf_mul_eq (n := 0) hQ.ne_zero hA0
    rw [← hA, hR0] at h1
    omega
  have h := sum_le_bidegree_of_isRelPrime γ hQ.ne_zero hRne hrel hQ1 hQ2 hR1 hR2
    (fun i : {i // MvPolynomial.eval (pts i) Q = 0} => pts i.1)
    (fun i j hij => Or.inl (hx0 i.1 j.1 fun h => hij (Subtype.ext h))) (fun _ => 1)
    (fun i => jetVanish_one_of_eval_eq_zero i.2)
    (fun i => jetVanish_one_of_eval_eq_zero (by simp [hrow i.1]))
  rw [hR0, mul_zero, add_zero] at h
  have hcard : (Finset.univ.filter fun i => MvPolynomial.eval (pts i) Q = 0).card =
      ∑ _i : {i // MvPolynomial.eval (pts i) Q = 0}, 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_subtype]
    simp
  rw [hcard]
  exact h.trans ((Nat.mul_le_mul_left _ hR3).trans (by simp))

/-- A unit of the polynomial ring vanishes nowhere. -/
theorem eval_ne_zero_of_isUnit {u : MvPolynomial (Fin 4) ℂ} (hu : IsUnit u) (x : Fin 4 → ℂ) :
    MvPolynomial.eval x u ≠ 0 :=
  (hu.map (MvPolynomial.eval x)).ne_zero

theorem not_isUnit_X3 : ¬ IsUnit (MvPolynomial.X 3 : MvPolynomial (Fin 4) ℂ) := by
  intro h
  have := eval_ne_zero_of_isUnit h (fun _ => 0)
  simp at this

/-- An irreducible polynomial has a positive partial degree. -/
theorem exists_degreeOf_pos_of_irreducible {Q : MvPolynomial (Fin 4) ℂ} (hQ : Irreducible Q) :
    ∃ i, 0 < Q.degreeOf i := by
  by_contra h
  push Not at h
  have hC := eq_C_of_degreeOf_eq_zero (Q := Q) fun i => Nat.le_zero.mp (h i)
  have hc : Q.coeff 0 ≠ 0 := by
    intro h0
    apply hQ.ne_zero
    rw [hC, h0, map_zero]
  apply hQ.not_isUnit
  rw [hC]
  exact (IsUnit.mk0 _ hc).map MvPolynomial.C

/-- **One irreducible factor on a horizontal line** (`γ ≠ 0`). Let `Q ∈ ℂ[X₀, X₃]` be
irreducible and let `pts i` be points with pairwise distinct `X₀`-coordinates and a common
`X₃`-coordinate `z ≠ 0`. If `Q` vanishes to order `≥ m i` along `D_W` at `pts i`, then
`∑ m i ≤ 2 deg₀ Q · deg₃ Q + deg₀ Q + (number of points) · deg₃ Q`. -/
theorem sum_order_le_of_irreducible {γ : ℂ} (hγ : γ ≠ 0) {Q : MvPolynomial (Fin 4) ℂ}
    (hQ : Irreducible Q) (hQ1 : Q.degreeOf 1 = 0) (hQ2 : Q.degreeOf 2 = 0)
    (pts : ι → Fin 4 → ℂ) (hx0 : ∀ i j, i ≠ j → pts i 0 ≠ pts j 0) {z : ℂ} (hz : z ≠ 0)
    (hrow : ∀ i, pts i 3 = z) (m : ι → ℕ) (hm : ∀ i, JetVanish γ (pts i) (m i) Q) :
    ∑ i, m i ≤ 2 * Q.degreeOf 0 * Q.degreeOf 3 + Q.degreeOf 0 +
      Fintype.card ι * Q.degreeOf 3 := by
  classical
  by_cases hrel : IsRelPrime Q (dW γ Q)
  · have h1 := sum_sub_one_le_of_isRelPrime_dW γ hQ hrel hQ1 hQ2 pts
      (fun i j hij => Or.inl (hx0 i j hij)) m hm
    have h2 : ∑ i, m i ≤ ∑ i, (m i - 1) +
        (Finset.univ.filter fun i => MvPolynomial.eval (pts i) Q = 0).card := by
      rw [Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hmi : 1 ≤ m i
      · have := eval_eq_zero_of_jetVanish (hm i) hmi
        simp only [this, ↓reduceIte]
        omega
      · have : m i = 0 := by omega
        simp [this]
    have h3 : (Finset.univ.filter fun i => MvPolynomial.eval (pts i) Q = 0).card ≤
        Q.degreeOf 0 + Fintype.card ι * Q.degreeOf 3 := by
      by_cases h0 : 0 < Q.degreeOf 0
      · exact (card_zeros_on_row_le γ hQ h0 hQ1 hQ2 pts hx0 hrow).trans (Nat.le_add_right _ _)
      · have h3pos : 0 < Q.degreeOf 3 := by
          obtain ⟨i, hi⟩ := exists_degreeOf_pos_of_irreducible hQ
          rcases fin_four_cases i with rfl | rfl | rfl | rfl
          · exact absurd hi h0
          · omega
          · omega
          · exact hi
        calc (Finset.univ.filter fun i => MvPolynomial.eval (pts i) Q = 0).card
            ≤ Fintype.card ι := by
              rw [← Finset.card_univ]
              exact Finset.card_filter_le _ _
          _ ≤ Fintype.card ι * Q.degreeOf 3 := Nat.le_mul_of_pos_right _ h3pos
          _ ≤ Q.degreeOf 0 + Fintype.card ι * Q.degreeOf 3 := Nat.le_add_left _ _
    omega
  · -- `Q` is a unit multiple of `X₃`: it vanishes at none of the points
    have hstruct := (not_iff_not.mpr (isRelPrime_dW_iff_of_irreducible hγ hQ)).mp hrel
    rw [not_not] at hstruct
    obtain ⟨h0, j, hj⟩ := hstruct
    have hne : ∀ i, MvPolynomial.eval (pts i) Q ≠ 0 := by
      intro i
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exfalso
        obtain ⟨e, he⟩ := exists_degreeOf_pos_of_irreducible hQ
        have h3 : Q.degreeOf 3 = 0 := by
          rw [hj, pow_zero, mul_one]
          exact degreeOf_three_coeffX3 0 Q
        rcases fin_four_cases e with rfl | rfl | rfl | rfl <;> omega
      · have hfac : Q = MvPolynomial.X 3 * (coeffX3 j Q * MvPolynomial.X 3 ^ (j - 1)) := by
          conv_lhs => rw [hj]
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          rw [Nat.add_sub_cancel, pow_succ]
          ring
        rcases hQ.isUnit_or_isUnit hfac with hu | hu
        · exact absurd hu not_isUnit_X3
        · rw [hfac, map_mul, MvPolynomial.eval_X, hrow i]
          exact mul_ne_zero hz (eval_ne_zero_of_isUnit hu _)
    have hzero : ∀ i, m i = 0 := by
      intro i
      by_contra hmi
      exact hne i (eval_eq_zero_of_jetVanish (hm i) (by omega))
    simp [hzero]

end TwoVar

/-! ## Section 6: the complete multiplicity estimate on `𝔾_a × 𝔾_m` (the `(X₀, X₃)`-slice) -/

section Slice

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Splitting an order of vanishing of a product `Q * A` between the two factors. -/
theorem exists_split_order {γ : ℂ} {x : Fin 4 → ℂ} {Q A : MvPolynomial (Fin 4) ℂ} {m : ℕ}
    (h : JetVanish γ x m (Q * A)) :
    ∃ m' ≤ m, JetVanish γ x m' Q ∧ JetVanish γ x (m - m') A := by
  classical
  refine ⟨Nat.findGreatest (fun j => JetVanish γ x j Q) m, Nat.findGreatest_le m, ?_, ?_⟩
  · exact Nat.findGreatest_spec (P := fun j => JetVanish γ x j Q) (Nat.zero_le m)
      (jetVanish_zero_order γ x Q)
  · have hspec : JetVanish γ x (Nat.findGreatest (fun j => JetVanish γ x j Q) m) Q :=
      Nat.findGreatest_spec (P := fun j => JetVanish γ x j Q) (Nat.zero_le m)
        (jetVanish_zero_order γ x Q)
    rcases Nat.lt_or_ge (Nat.findGreatest (fun j => JetVanish γ x j Q) m) m with hlt | hge
    · have hnot : ¬ JetVanish γ x (Nat.findGreatest (fun j => JetVanish γ x j Q) m + 1) Q :=
        Nat.findGreatest_is_greatest (P := fun j => JetVanish γ x j Q) (Nat.lt_succ_self _) hlt
      have hne : MvPolynomial.eval x
          ((⇑(dW γ))^[Nat.findGreatest (fun j => JetVanish γ x j Q) m] Q) ≠ 0 := by
        intro h0
        apply hnot
        intro t ht
        rcases Nat.lt_or_ge t (Nat.findGreatest (fun j => JetVanish γ x j Q) m) with h1 | h1
        · exact hspec t h1
        · have : t = Nat.findGreatest (fun j => JetVanish γ x j Q) m := by omega
          rw [this]
          exact h0
      exact jetVanish_of_mul hspec hne h
    · have : m - Nat.findGreatest (fun j => JetVanish γ x j Q) m = 0 := by omega
      rw [this]
      exact jetVanish_zero_order γ x A

theorem two_var_bound_superadditive (S q₀ q₃ a₀ a₃ : ℕ) :
    (2 * q₀ * q₃ + q₀ + S * q₃) + (2 * a₀ * a₃ + a₀ + S * a₃) ≤
      2 * (q₀ + a₀) * (q₃ + a₃) + (q₀ + a₀) + S * (q₃ + a₃) := by
  nlinarith [Nat.zero_le (q₀ * a₃), Nat.zero_le (a₀ * q₃)]

/-- **Multiplicity estimate on a horizontal line, counting form** (`γ ≠ 0`). Let
`P ∈ ℂ[X₀, X₃]` be non-zero and let `pts i` be points with pairwise distinct `X₀`-coordinates
and a common `X₃`-coordinate `z ≠ 0`. If `P` vanishes to order `≥ m i` along `D_W` at `pts i`,
then `∑ m i ≤ 2 deg₀ P · deg₃ P + deg₀ P + (number of points) · deg₃ P`.

Proof: induction over the irreducible factors of `P` (orders add up, and the bound is
superadditive in the bidegree); each irreducible factor is handled by
`sum_order_le_of_irreducible`. -/
theorem sum_order_le_of_two_var {γ : ℂ} (hγ : γ ≠ 0) (pts : ι → Fin 4 → ℂ)
    (hx0 : ∀ i j, i ≠ j → pts i 0 ≠ pts j 0) {z : ℂ} (hz : z ≠ 0) (hrow : ∀ i, pts i 3 = z)
    (P : MvPolynomial (Fin 4) ℂ) :
    P ≠ 0 → P.degreeOf 1 = 0 → P.degreeOf 2 = 0 → ∀ m : ι → ℕ,
      (∀ i, JetVanish γ (pts i) (m i) P) →
      ∑ i, m i ≤ 2 * P.degreeOf 0 * P.degreeOf 3 + P.degreeOf 0 +
        Fintype.card ι * P.degreeOf 3 := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact fun h => absurd rfl h
  | unit u hu =>
    intro _ _ _ m hm
    have hzero : ∀ i, m i = 0 := by
      intro i
      by_contra hmi
      exact eval_ne_zero_of_isUnit hu (pts i) (eval_eq_zero_of_jetVanish (hm i) (by omega))
    simp [hzero]
  | mul A Q hA hQ ih =>
    intro _ h1 h2 m hm
    have hdeg : ∀ e, (Q * A).degreeOf e = Q.degreeOf e + A.degreeOf e :=
      fun e => MvPolynomial.degreeOf_mul_eq hQ.ne_zero hA
    have hQ1 : Q.degreeOf 1 = 0 := by have := hdeg 1; omega
    have hQ2 : Q.degreeOf 2 = 0 := by have := hdeg 2; omega
    have hA1 : A.degreeOf 1 = 0 := by have := hdeg 1; omega
    have hA2 : A.degreeOf 2 = 0 := by have := hdeg 2; omega
    choose m' hm'le hm'Q hm'A using fun i => exists_split_order (hm i)
    have hsumQ := sum_order_le_of_irreducible hγ hQ hQ1 hQ2 pts hx0 hz hrow m' hm'Q
    have hsumA := ih hA hA1 hA2 (fun i => m i - m' i) hm'A
    have hsplit : ∑ i, m i = ∑ i, m' i + ∑ i, (m i - m' i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hm'le i
      omega
    rw [hsplit, hdeg 0, hdeg 3]
    exact (Nat.add_le_add hsumQ hsumA).trans (two_var_bound_superadditive _ _ _ _ _)

end Slice

theorem gridPoint_row_zero (a b γ τ : ℂ) (k : ℕ) : gridPoint a b γ τ k 0 0 = (k : ℂ) := by
  simp [gridPoint]

theorem gridPoint_row_three (a b γ τ : ℂ) (k : ℕ) : gridPoint a b γ τ k 0 3 = 1 := by
  simp [gridPoint]

/-- **The complete multiplicity estimate on `𝔾_a × 𝔾_m`** (the `X₁, X₂`-free slice of the
multiplicity estimate on `𝔾_a × 𝔾_m³`), for every `a, b, τ` and every `γ ≠ 0`. A polynomial
`P ∈ ℂ[X₀, X₃]` of degree `≤ D₀` in `X₀` and `≤ D₃` in `X₃` that vanishes to order `≥ T` along
`D_W = ∂/∂X₀ - γ X₃ ∂/∂X₃` at the `S` lattice points `φ(k₁, 0)`, `0 ≤ k₁ < S`, is zero as soon
as `2 D₀ D₃ + D₀ + S D₃ < S T`.

The three terms correspond to the three obstruction subgroups of `𝔾_a × 𝔾_m`:
`{0} × {1}` (`T S ≫ D₀ D₃`), `{0} × 𝔾_m` (`T S ≫ D₀`) and `𝔾_a × {1}` (`T ≫ D₃`). Only the
row `k₂ = 0` of the grid is used, so the statement holds whether or not `e^{γτ}` is a root of
unity. -/
theorem x0x3_zero_estimate_of_bounds (a b τ : ℂ) {γ : ℂ} (hγ : γ ≠ 0) {D₀ D₃ T S : ℕ}
    (hpar : 2 * D₀ * D₃ + D₀ + S * D₃ < S * T) {P : MvPolynomial (Fin 4) ℂ}
    (h0 : P.degreeOf 0 ≤ D₀) (h1 : P.degreeOf 1 = 0) (h2 : P.degreeOf 2 = 0)
    (h3 : P.degreeOf 3 ≤ D₃)
    (hvan : ∀ t < T, ∀ k₁ < S,
      MvPolynomial.eval (gridPoint a b γ τ k₁ 0) ((⇑(dW γ))^[t] P) = 0) :
    P = 0 := by
  by_contra hP
  have h := sum_order_le_of_two_var hγ (fun k : Fin S => gridPoint a b γ τ (k : ℕ) 0)
    (fun i j hij => by
      rw [gridPoint_row_zero, gridPoint_row_zero]
      intro h
      exact hij (Fin.ext (by exact_mod_cast h)))
    one_ne_zero (fun i => gridPoint_row_three a b γ τ (i : ℕ)) P hP h1 h2 (fun _ => T)
    (fun i t ht => hvan t ht (i : ℕ) i.2)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  have hb : 2 * P.degreeOf 0 * P.degreeOf 3 + P.degreeOf 0 + S * P.degreeOf 3 ≤
      2 * D₀ * D₃ + D₀ + S * D₃ := by
    have e1 : 2 * P.degreeOf 0 * P.degreeOf 3 ≤ 2 * D₀ * D₃ :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h0) h3
    have e2 : S * P.degreeOf 3 ≤ S * D₃ := Nat.mul_le_mul_left _ h3
    omega
  omega

/-! ## Section 7: the `(X₀, X₃)`-slice of the Stage-2 target -/

theorem x0x3_scale_arith {N : ℕ} (hN : 2 ≤ N) :
    2 * N ^ 18 * N ^ 7 + N ^ 18 + N ^ 11 * N ^ 7 < N ^ 11 * N ^ 18 := by
  have h4 : 2 ^ 4 ≤ N ^ 4 := Nat.pow_le_pow_left hN 4
  have h18 : N ^ 18 ≤ N ^ 25 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h25 : 1 ≤ N ^ 25 := Nat.one_le_pow _ _ (by omega)
  have h29 : 2 ^ 4 * N ^ 25 ≤ N ^ 4 * N ^ 25 := Nat.mul_le_mul_right _ h4
  have e1 : 2 * N ^ 18 * N ^ 7 = 2 * N ^ 25 := by ring
  have e2 : N ^ 11 * N ^ 7 = N ^ 18 := by ring
  have e3 : N ^ 11 * N ^ 18 = N ^ 4 * N ^ 25 := by ring
  rw [e1, e2, e3]
  omega

/-- **The `(X₀, X₃)`-slice on the engine's scale, explicit form.** For every `a, b, τ`, every
`γ ≠ 0` and every `N ≥ 2`: a polynomial not involving `X₁, X₂`, of degree `≤ N¹⁸` in `X₀` and
`≤ N⁷` in `X₃`, vanishing to order `N¹⁸` along `D_W` at the lattice points `φ(k₁, k₂ τ)`,
`0 ≤ k₁, k₂ < N¹¹`, is zero. Here `T = N¹⁸ < (D₀ + 1)(D₃ + 1)`, so the lattice points have to be
combined (`T S = N²⁹ > 2 D₀ D₃ = 2 N²⁵`). -/
theorem x0x3_eq_zero_onScale (a b τ : ℂ) {γ : ℂ} (hγ : γ ≠ 0) {N : ℕ} (hN : 2 ≤ N)
    {P : MvPolynomial (Fin 4) ℂ} (h0 : P.degreeOf 0 ≤ N ^ 18) (h1 : P.degreeOf 1 = 0)
    (h2 : P.degreeOf 2 = 0) (h3 : P.degreeOf 3 ≤ N ^ 7)
    (hvan : ∀ t < N ^ 18, ∀ k₁ < N ^ 11, ∀ k₂ < N ^ 11,
      MvPolynomial.eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] P) = 0) :
    P = 0 :=
  x0x3_zero_estimate_of_bounds a b τ hγ (x0x3_scale_arith hN) h0 h1 h2 h3
    (fun t ht k₁ hk₁ => hvan t ht k₁ hk₁ 0 (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))))

/-- **The `X₁, X₂`-free slice of `GaGm3ZeroEstimateOnScaleStatement` is a theorem.** Under
exactly the hypotheses of the Stage-2 statement, the multiplicity estimate on the engine's scale
`(N¹⁸, N⁷, N¹⁸, N¹¹)` holds for all polynomials in `X₀, X₃` alone, for every `N ≥ 2`. (The
statement is written out: the predicate `GaGm3ZeroEstimateAt` has one bound for the three torus
degrees and cannot express this slice.) -/
theorem gaGm3ZeroEstimateOnScale_x0x3_slice :
    ∀ a b γ τ : ℂ, LinearIndependent ℚ ![a, b, γ] → (¬ ∃ q : ℚ, τ = (q : ℂ)) →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ P : MvPolynomial (Fin 4) ℂ,
        P.degreeOf 0 ≤ N ^ 18 → P.degreeOf 1 = 0 → P.degreeOf 2 = 0 → P.degreeOf 3 ≤ N ^ 7 →
        (∀ t < N ^ 18, ∀ k₁ < N ^ 11, ∀ k₂ < N ^ 11,
          MvPolynomial.eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] P) = 0) → P = 0 :=
  fun a b _ τ h3 _ => ⟨2, fun _ hN _ h0 h1 h2 h3' hvan =>
    x0x3_eq_zero_onScale a b τ (by simpa using h3.ne_zero 2) hN h0 h1 h2 h3' hvan⟩

/-- **The `X₁, X₂`-free slice of the general form `GaGm3ZeroEstimate`.** On polynomials in
`X₀, X₃` alone, two of the four numerical conditions of the general form suffice, with the
absolute constant `C = 4` (no dependence on the data, no condition on `a, b, τ`). -/
theorem x0x3_eq_zero_of_general_conditions (a b τ : ℂ) {γ : ℂ} (hγ : γ ≠ 0) {D₀ D₁ T S : ℕ}
    (hT : 4 * (D₁ + 1) ≤ T) (hTS : 4 * ((D₀ + 1) * (D₁ + 1)) ≤ T * S)
    {P : MvPolynomial (Fin 4) ℂ} (h0 : P.degreeOf 0 ≤ D₀) (h1 : P.degreeOf 1 = 0)
    (h2 : P.degreeOf 2 = 0) (h3 : P.degreeOf 3 ≤ D₁)
    (hvan : ∀ t < T, ∀ k₁ < S, ∀ k₂ < S,
      MvPolynomial.eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] P) = 0) :
    P = 0 := by
  have hS : 0 < S := by
    rcases Nat.eq_zero_or_pos S with rfl | h
    · simp at hTS
    · exact h
  refine x0x3_zero_estimate_of_bounds a b τ hγ ?_ h0 h1 h2 h3
    (fun t ht k₁ hk₁ => hvan t ht k₁ hk₁ 0 hS)
  have e1 : 4 * ((D₀ + 1) * (D₁ + 1)) = 4 * (D₀ * D₁) + 4 * D₀ + 4 * D₁ + 4 := by ring
  have e2 : S * (4 * (D₁ + 1)) ≤ S * T := Nat.mul_le_mul_left _ hT
  have e3 : S * (4 * (D₁ + 1)) = 4 * (S * D₁) + 4 * S := by ring
  have e4 : 2 * D₀ * D₁ = 2 * (D₀ * D₁) := by ring
  have e5 : T * S = S * T := Nat.mul_comm _ _
  rw [e1, e5] at hTS
  rw [e3] at e2
  rw [e4]
  omega

/-- **Counting form on the full grid** (`γ ≠ 0`, any `a, b, τ`). If `P ∈ ℂ[X₀, X₃]`, `P ≠ 0`,
vanishes to order `≥ m k₁ k₂` along `D_W` at `φ(k₁, k₂ τ)` for `0 ≤ k₁, k₂ < S`, then
`∑ m k₁ k₂ ≤ S · (2 deg₀ P · deg₃ P + deg₀ P + S · deg₃ P)`. (Each row `k₂` is a horizontal
line `X₃ = e^{γ k₂ τ}`.) -/
theorem sum_order_grid_le_of_two_var (a b τ : ℂ) {γ : ℂ} (hγ : γ ≠ 0) {S : ℕ}
    {P : MvPolynomial (Fin 4) ℂ} (hP : P ≠ 0) (h1 : P.degreeOf 1 = 0) (h2 : P.degreeOf 2 = 0)
    (m : Fin S → Fin S → ℕ)
    (hm : ∀ k₁ k₂ : Fin S, ∀ t < m k₁ k₂,
      MvPolynomial.eval (gridPoint a b γ τ (k₁ : ℕ) (k₂ : ℕ)) ((⇑(dW γ))^[t] P) = 0) :
    ∑ k₂ : Fin S, ∑ k₁ : Fin S, m k₁ k₂ ≤
      S * (2 * P.degreeOf 0 * P.degreeOf 3 + P.degreeOf 0 + S * P.degreeOf 3) := by
  have hrow : ∀ k₂ : Fin S, ∑ k₁ : Fin S, m k₁ k₂ ≤
      2 * P.degreeOf 0 * P.degreeOf 3 + P.degreeOf 0 + S * P.degreeOf 3 := by
    intro k₂
    have h := sum_order_le_of_two_var hγ (fun k₁ : Fin S => gridPoint a b γ τ (k₁ : ℕ) (k₂ : ℕ))
      (fun i j hij => by
        simp only [gridPoint, Matrix.cons_val_zero]
        intro h
        exact hij (Fin.ext (by exact_mod_cast h)))
      (z := Complex.exp (γ * (((k₂ : ℕ) : ℂ) * τ))) (Complex.exp_ne_zero _)
      (fun i => by simp [gridPoint]) P hP h1 h2 (fun k₁ => m k₁ k₂) (fun k₁ => hm k₁ k₂)
    rwa [Fintype.card_fin] at h
  calc ∑ k₂ : Fin S, ∑ k₁ : Fin S, m k₁ k₂
      ≤ ∑ _k₂ : Fin S, (2 * P.degreeOf 0 * P.degreeOf 3 + P.degreeOf 0 + S * P.degreeOf 3) :=
        Finset.sum_le_sum fun k₂ _ => hrow k₂
    _ = S * (2 * P.degreeOf 0 * P.degreeOf 3 + P.degreeOf 0 + S * P.degreeOf 3) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-! ## Section 8: four variables — the jet lower bound on the lattice grid and the
codimension-two descent step -/

section FourVar

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Hermite jet lower bound in quotient form:
`∑ n i ≤ dim B(d) / K` for every subspace `K ⊆ B(d)` of polynomials vanishing to order `≥ n i`
at `pts i`. -/
theorem sum_le_finrank_quotient_of_jetVanish (γ : ℂ) (pts : ι → Fin 4 → ℂ) (n : ι → ℕ)
    (d : Fin 4 → ℕ) (hd0 : ∑ k, n k ≤ d 0)
    (hsep : ∀ i j, i ≠ j → ∃ e, ∑ k, n k ≤ d e ∧ pts i e ≠ pts j e)
    (K : Submodule ℂ (MvPolynomial (Fin 4) ℂ)) (hK : K ≤ degBox d)
    (hjet : ∀ R ∈ K, ∀ i, JetVanish γ (pts i) (n i) R) :
    ∑ i, n i ≤ Module.finrank ℂ (↥(degBox d) ⧸ K.comap (degBox d).subtype) := by
  have := finiteDimensional_degBox d
  have h := sum_add_finrank_le_of_jetVanish γ pts n d hd0 hsep K hK hjet
  have hq := Submodule.finrank_quotient_add_finrank (K.comap (degBox d).subtype)
  rw [(Submodule.comapSubtypeEquivOfLe hK).finrank_eq, finrank_degBox] at hq
  omega

end FourVar

/-- **Converse (dimension count).** If the number of jet conditions is smaller than the dimension
of the box, a non-zero polynomial of the box satisfies all of them. Together with
`sum_add_finrank_le_of_jetVanish` this determines the Hilbert function of the jet conditions on
large boxes. -/
theorem exists_ne_zero_jetVanish_of_card_lt {ι : Type*} [Fintype ι] (γ : ℂ)
    (pts : ι → Fin 4 → ℂ) (n : ι → ℕ)
    (d : Fin 4 → ℕ) (h : ∑ i, n i < ∏ e, (d e + 1)) :
    ∃ P ∈ degBox d, P ≠ 0 ∧ ∀ i, JetVanish γ (pts i) (n i) P := by
  have := finiteDimensional_degBox d
  let J : ↥(degBox d) →ₗ[ℂ] ((Σ i, Fin (n i)) → ℂ) :=
    LinearMap.pi fun x => (jetFun γ (pts x.1) (x.2 : ℕ)).comp (degBox d).subtype
  have hker : LinearMap.ker J ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma, finrank_degBox]
    simpa using h
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hker
  refine ⟨v.1, v.2, fun h0 => hv0 (Subtype.ext h0), fun i t ht => ?_⟩
  have h1 := congrFun (LinearMap.mem_ker.mp hv) ⟨i, ⟨t, ht⟩⟩
  exact h1

/-- **Hermite jet lower bound on the lattice grid** (four variables, all codimensions). Let
`a, b` be `ℚ`-linearly independent and `τ ≠ 0`, so that the `S²` lattice points are pairwise
distinct. If `K` is a subspace of a box `B(d)` with all `d e ≥ S² m`, and every element of `K`
vanishes to order `≥ m` along `D_W` on the `S × S` grid, then
`S² m + dim K ≤ dim B(d) = ∏ₑ (d e + 1)`. -/
theorem grid_jet_lower_bound {a b γ τ : ℂ} (hab : LinearIndependent ℚ ![a, b]) (hτ0 : τ ≠ 0)
    (S m : ℕ) (d : Fin 4 → ℕ) (hd : ∀ e, S * S * m ≤ d e)
    (K : Submodule ℂ (MvPolynomial (Fin 4) ℂ)) (hK : K ≤ degBox d)
    (hjet : ∀ R ∈ K, ∀ t < m, ∀ k₁ < S, ∀ k₂ < S,
      MvPolynomial.eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] R) = 0) :
    S * S * m + Module.finrank ℂ K ≤ ∏ e, (d e + 1) := by
  have hsum : ∑ _x : Fin S × Fin S, m = S * S * m := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  have h := sum_add_finrank_le_of_jetVanish γ
    (fun x : Fin S × Fin S => gridPoint a b γ τ (x.1 : ℕ) (x.2 : ℕ)) (fun _ => m) d
    (by rw [hsum]; exact hd 0)
    (by
      intro i j hij
      have hne : gridPoint a b γ τ (i.1 : ℕ) (i.2 : ℕ) ≠ gridPoint a b γ τ (j.1 : ℕ) (j.2 : ℕ) := by
        intro h
        obtain ⟨h1, h2⟩ := gridPoint_injective hab hτ0 h
        exact hij (Prod.ext (Fin.ext h1) (Fin.ext h2))
      obtain ⟨e, he⟩ := Function.ne_iff.mp hne
      exact ⟨e, by rw [hsum]; exact hd e, he⟩)
    K hK (fun R hR x t ht => hjet R hR t ht (x.1 : ℕ) x.1.2 (x.2 : ℕ) x.2.2)
  rwa [hsum] at h

/-- **Codimension-two descent step (Hilbert-function form).** Let `Q` be irreducible and involve
`X₀`. Then `Q` and `D_W Q` are relatively prime, the space
`K = Q · B(d - deg Q) + D_W Q · B(d - deg D_W Q)` lies in `B(d)`, its dimension is given by the
Koszul count, and every element of `K` vanishes to order `≥ m` at every point where `Q` vanishes
to order `≥ m + 1`. -/
theorem codim_two_descent_of_irreducible (γ : ℂ) {Q : MvPolynomial (Fin 4) ℂ}
    (hQ : Irreducible Q) (h0 : 0 < Q.degreeOf 0) (d : Fin 4 → ℕ)
    (hd : ∀ i, Q.degreeOf i + (dW γ Q).degreeOf i ≤ d i) :
    mulBox Q (fun i => d i - Q.degreeOf i) ⊔
        mulBox (dW γ Q) (fun i => d i - (dW γ Q).degreeOf i) ≤ degBox d ∧
      Module.finrank ℂ ↥(mulBox Q (fun i => d i - Q.degreeOf i) ⊔
          mulBox (dW γ Q) (fun i => d i - (dW γ Q).degreeOf i)) +
        ∏ i, (d i - Q.degreeOf i - (dW γ Q).degreeOf i + 1) =
        ∏ i, (d i - Q.degreeOf i + 1) + ∏ i, (d i - (dW γ Q).degreeOf i + 1) ∧
      ∀ (x : Fin 4 → ℂ) (m : ℕ), JetVanish γ x (m + 1) Q →
        ∀ F ∈ mulBox Q (fun i => d i - Q.degreeOf i) ⊔
          mulBox (dW γ Q) (fun i => d i - (dW γ Q).degreeOf i), JetVanish γ x m F := by
  have hrel := isRelPrime_dW_of_irreducible γ hQ h0
  have hR : dW γ Q ≠ 0 := by
    intro h
    rw [h, isRelPrime_zero_right] at hrel
    exact hQ.not_isUnit hrel
  refine ⟨sup_le (mulBox_le_degBox Q fun i => by have := hd i; omega)
    (mulBox_le_degBox _ fun i => by have := hd i; omega),
    finrank_mulBox_sup_add hQ.ne_zero hR hrel d hd, ?_⟩
  intro x m hx F hF
  obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.mp hF
  obtain ⟨A, -, rfl⟩ := mem_mulBox.mp hF₁
  obtain ⟨B, -, rfl⟩ := mem_mulBox.mp hF₂
  exact jetVanish_add (jetVanish_mul_right (jetVanish_mono hx (Nat.le_succ m)) A)
    (jetVanish_mul_right (jetVanish_dW hx) B)

/-- **What the Koszul–Hermite method gives in four variables.** Let `a, b` be `ℚ`-independent,
`τ ≠ 0`, and let `Q` be irreducible, involve `X₀`, and vanish to order `≥ T + 1` along `D_W` on
the `S × S` grid. Then for every box `d` with `d i ≥ deg Q + deg D_W Q + S² T`:
`S² T + N(d - deg Q) + N(d - deg D_W Q) ≤ N(d) + N(d - deg Q - deg D_W Q)`, i.e. `S² T` is at
most the value at `d` of the Hilbert function of the complete intersection `(Q, D_W Q)`. That
function is a polynomial of degree two in `d`, and `d` has to be large, so in four variables this
is not a contradiction: two further codimensions are missing (see the module docstring). -/
theorem grid_card_mul_le_codim_two_hilbert {a b γ τ : ℂ} (hab : LinearIndependent ℚ ![a, b])
    (hτ0 : τ ≠ 0) {Q : MvPolynomial (Fin 4) ℂ} (hQ : Irreducible Q) (h0 : 0 < Q.degreeOf 0)
    {S T : ℕ}
    (hvan : ∀ t < T + 1, ∀ k₁ < S, ∀ k₂ < S,
      MvPolynomial.eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] Q) = 0)
    (d : Fin 4 → ℕ) (hd : ∀ i, Q.degreeOf i + (dW γ Q).degreeOf i + S * S * T ≤ d i) :
    S * S * T + (∏ i, (d i - Q.degreeOf i + 1) + ∏ i, (d i - (dW γ Q).degreeOf i + 1)) ≤
      ∏ i, (d i + 1) + ∏ i, (d i - Q.degreeOf i - (dW γ Q).degreeOf i + 1) := by
  obtain ⟨hK, hfin, hjet⟩ := codim_two_descent_of_irreducible γ hQ h0 d
    (fun i => by have := hd i; omega)
  have h := grid_jet_lower_bound hab hτ0 S T d (fun e => by have := hd e; omega) _ hK
    (fun R hR t ht k₁ hk₁ k₂ hk₂ =>
      hjet (gridPoint a b γ τ k₁ k₂) T (fun t' ht' => hvan t' ht' k₁ hk₁ k₂ hk₂) R hR t ht)
  omega

/-! ## Section 9: O3 sharpness and hypothesis-necessity witnesses -/

/-- **O3 (`γ ≠ 0` is necessary).** For `γ = 0` the polynomial `X₃ - 1` is non-zero, lies in the
`(X₀, X₃)`-slice with bidegree `(0, 1)`, and vanishes to every order along `D_W = ∂/∂X₀` at every
lattice point `φ(k₁, 0)`: the hypothesis `γ ≠ 0` of `x0x3_zero_estimate_of_bounds` cannot be
dropped. -/
theorem o3_x0x3_gamma_ne_zero_necessary (a b τ : ℂ) :
    ∃ P : MvPolynomial (Fin 4) ℂ, P ≠ 0 ∧ P.degreeOf 0 = 0 ∧ P.degreeOf 1 = 0 ∧
      P.degreeOf 2 = 0 ∧ P.degreeOf 3 ≤ 1 ∧
      ∀ t k₁ : ℕ, MvPolynomial.eval (gridPoint a b 0 τ k₁ 0) ((⇑(dW 0))^[t] P) = 0 := by
  have hd : dW 0 (MvPolynomial.X 3 - MvPolynomial.C 1 : MvPolynomial (Fin 4) ℂ) = 0 := by
    rw [map_sub, dW_X3, dW_C]
    simp
  refine ⟨MvPolynomial.X 3 - MvPolynomial.C 1, X3_sub_C_ne_zero 1,
    Nat.le_zero.mp ((degreeOf_X_sub_C_le 3 0 1).trans (by simp)),
    Nat.le_zero.mp ((degreeOf_X_sub_C_le 3 1 1).trans (by simp)),
    Nat.le_zero.mp ((degreeOf_X_sub_C_le 3 2 1).trans (by simp)),
    (degreeOf_X_sub_C_le 3 3 1).trans (by simp), ?_⟩
  intro t k₁
  rcases t with _ | t
  · simp [gridPoint]
  · rw [Function.iterate_succ_apply, hd, iterate_dW_zero, map_zero]

/-- **O3 (sharpness up to the factor two).** For all data, if `S T < (D₀ + 1)(D₃ + 1)` there is
a non-zero polynomial in `X₀, X₃` of bidegree `≤ (D₀, D₃)` vanishing to order `≥ T` along `D_W`
at the `S` points `φ(k₁, 0)`: the sufficient condition `2 D₀ D₃ + D₀ + S D₃ < S T` of
`x0x3_zero_estimate_of_bounds` cannot be relaxed below `(D₀ + 1)(D₃ + 1) ≤ S T`. -/
theorem exists_x0x3_witness_of_card_lt (a b γ τ : ℂ) {D₀ D₃ T S : ℕ}
    (hcard : S * T < (D₀ + 1) * (D₃ + 1)) :
    ∃ P : MvPolynomial (Fin 4) ℂ, P ≠ 0 ∧ P.degreeOf 0 ≤ D₀ ∧ P.degreeOf 1 = 0 ∧
      P.degreeOf 2 = 0 ∧ P.degreeOf 3 ≤ D₃ ∧
      ∀ t < T, ∀ k₁ < S, MvPolynomial.eval (gridPoint a b γ τ k₁ 0) ((⇑(dW γ))^[t] P) = 0 := by
  obtain ⟨P, hPd, hP0, hjet⟩ := exists_ne_zero_jetVanish_of_card_lt γ
    (fun k : Fin S => gridPoint a b γ τ (k : ℕ) 0) (fun _ => T) ![D₀, 0, 0, D₃] (by
      rw [Fin.prod_univ_four, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      simpa using hcard)
  refine ⟨P, hP0, hPd 0, Nat.le_zero.mp (hPd 1), Nat.le_zero.mp (hPd 2), hPd 3, ?_⟩
  intro t ht k₁ hk₁
  exact hjet ⟨k₁, hk₁⟩ t ht

/-- **O3 (the term `S D₃` is necessary).** For all data and all `S`, if `T ≤ D₃` the polynomial
`(X₃ - 1)^T` is a non-zero element of the `(X₀, X₃)`-slice of bidegree `≤ (0, D₃)` vanishing to
order `≥ T` along `D_W` at every `φ(k₁, 0)`: a condition `T > D₃` is necessary whatever `S` is
(obstruction subgroup `𝔾_a × {1}`). -/
theorem exists_x0x3_witness_of_T_le (a b γ τ : ℂ) {D₃ T : ℕ} (hT : T ≤ D₃) :
    ∃ P : MvPolynomial (Fin 4) ℂ, P ≠ 0 ∧ P.degreeOf 0 = 0 ∧ P.degreeOf 1 = 0 ∧
      P.degreeOf 2 = 0 ∧ P.degreeOf 3 ≤ D₃ ∧
      ∀ t < T, ∀ k₁ : ℕ, MvPolynomial.eval (gridPoint a b γ τ k₁ 0) ((⇑(dW γ))^[t] P) = 0 := by
  have hdeg : ∀ e : Fin 4,
      ((MvPolynomial.X 3 - MvPolynomial.C 1 : MvPolynomial (Fin 4) ℂ) ^ T).degreeOf e ≤
        T * (if e = 3 then 1 else 0) := fun e =>
    (MvPolynomial.degreeOf_pow_le e _ _).trans (Nat.mul_le_mul_left _ (degreeOf_X_sub_C_le _ _ _))
  refine ⟨(MvPolynomial.X 3 - MvPolynomial.C 1) ^ T, pow_ne_zero _ (X3_sub_C_ne_zero 1),
    Nat.le_zero.mp ((hdeg 0).trans (by simp)), Nat.le_zero.mp ((hdeg 1).trans (by simp)),
    Nat.le_zero.mp ((hdeg 2).trans (by simp)), (hdeg 3).trans (by simpa using hT), ?_⟩
  intro t ht k₁
  have hL : MvPolynomial.eval (gridPoint a b γ τ k₁ 0)
      (MvPolynomial.X 3 - MvPolynomial.C 1 : MvPolynomial (Fin 4) ℂ) = 0 := by
    rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, gridPoint_row_three, sub_self]
  exact jetVanish_pow hL T t ht

/-- **O3 (relative primality is necessary in the Bézout inequality).** `Q = R = X₀` both vanish
at the origin, but `deg₀ Q · deg₃ R + deg₃ Q · deg₀ R = 0`: without `IsRelPrime Q R` the
conclusion of `sum_le_bidegree_of_isRelPrime` fails already for one point of order one. -/
theorem o3_isRelPrime_necessary :
    ∃ Q R : MvPolynomial (Fin 4) ℂ, Q ≠ 0 ∧ R ≠ 0 ∧ Q.degreeOf 1 = 0 ∧ Q.degreeOf 2 = 0 ∧
      R.degreeOf 1 = 0 ∧ R.degreeOf 2 = 0 ∧ MvPolynomial.eval (0 : Fin 4 → ℂ) Q = 0 ∧
      MvPolynomial.eval (0 : Fin 4 → ℂ) R = 0 ∧
      Q.degreeOf 0 * R.degreeOf 3 + Q.degreeOf 3 * R.degreeOf 0 < 1 := by
  have h3 : (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℂ).degreeOf 3 = 0 :=
    MvPolynomial.degreeOf_X_of_ne (by decide)
  refine ⟨MvPolynomial.X 0, MvPolynomial.X 0, MvPolynomial.X_ne_zero 0, MvPolynomial.X_ne_zero 0,
    MvPolynomial.degreeOf_X_of_ne (by decide), MvPolynomial.degreeOf_X_of_ne (by decide),
    MvPolynomial.degreeOf_X_of_ne (by decide), MvPolynomial.degreeOf_X_of_ne (by decide),
    by simp, by simp, ?_⟩
  rw [h3]
  simp

/-! ## Section 10: the Hilbert-function (rank) form of the Stage-2 target -/

/-- **Rank form of the multiplicity estimate at the parameters `(D₀, D₁, T, S)`.** Every space
`K` of polynomials of degree `≤ D₀` in `X₀` and `≤ D₁` in `X₁, X₂, X₃` that vanish to order
`≥ T` along `D_W` on the `S × S` grid has codimension `≥ R` in the box:
`dim K + R ≤ (D₀ + 1)(D₁ + 1)³`. Equivalently, the `T S²` jet conditions have rank `≥ R` on the
box (the value of the Hilbert function of the jet conditions at the box is `≥ R`). For
`R = (D₀ + 1)(D₁ + 1)³` this is the zero estimate `GaGm3ZeroEstimateAt`
(`gaGm3JetRankAt_full_iff`). -/
def GaGm3JetRankAt (a b γ τ : ℂ) (D₀ D₁ T S R : ℕ) : Prop :=
  ∀ K : Submodule ℂ (MvPolynomial (Fin 4) ℂ), K ≤ degBox ![D₀, D₁, D₁, D₁] →
    (∀ P ∈ K, ∀ t < T, ∀ k₁ < S, ∀ k₂ < S,
      MvPolynomial.eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] P) = 0) →
    Module.finrank ℂ K + R ≤ (D₀ + 1) * (D₁ + 1) ^ 3

/-- **Stage-2 target, rank form on the engine's scale.** For all large `N` the jet conditions
of order `N¹⁸` on the `N¹¹ × N¹¹` grid have rank at least `2 (N¹⁸ + N¹⁹) N¹⁹` on the box
`(N¹⁸, N⁷, N⁷, N⁷)`, whose dimension is `(N¹⁸ + 1)(N⁷ + 1)³`: a fraction of about `2/N` of
full rank. This is all that the transcendence engine of `ZeroEstimateGaGm3TwoVar` uses
(`not_forall_isAlgebraic_gens_of_jetRankOnScale`), and it follows from the zero estimate
`GaGm3ZeroEstimateOnScale` (`jetRankOnScale_of_zeroEstimateOnScale`). It is NOT proved in this
module. -/
def GaGm3JetRankOnScale (a b γ τ : ℂ) : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    GaGm3JetRankAt a b γ τ (N ^ 18) (N ^ 7) (N ^ 18) (N ^ 11) (2 * ((N ^ 18 + N ^ 19) * N ^ 19))

/-- The rank form of the Stage-2 target for all non-degenerate data. -/
def GaGm3JetRankOnScaleStatement : Prop :=
  ∀ a b γ τ : ℂ, LinearIndependent ℚ ![a, b, γ] → (¬ ∃ q : ℚ, τ = (q : ℂ)) →
    GaGm3JetRankOnScale a b γ τ

theorem box_prod_eq (D₀ D₁ : ℕ) :
    ∏ e, ((![D₀, D₁, D₁, D₁] : Fin 4 → ℕ) e + 1) = (D₀ + 1) * (D₁ + 1) ^ 3 := by
  rw [Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem gaGm3JetRankAt_mono {a b γ τ : ℂ} {D₀ D₁ T S R R' : ℕ}
    (hRankHypothesis : GaGm3JetRankAt a b γ τ D₀ D₁ T S R) (hR : R' ≤ R) :
    GaGm3JetRankAt a b γ τ D₀ D₁ T S R' := fun K hK hjet => by
  have := hRankHypothesis K hK hjet
  omega

/-- The zero estimate gives every rank up to the dimension of the box. -/
theorem gaGm3JetRankAt_of_zeroEstimateAt {a b γ τ : ℂ} {D₀ D₁ T S R : ℕ}
    (hZeroEstimateHypothesis : GaGm3ZeroEstimateAt a b γ τ D₀ D₁ T S)
    (hR : R ≤ (D₀ + 1) * (D₁ + 1) ^ 3) : GaGm3JetRankAt a b γ τ D₀ D₁ T S R := by
  intro K hK hjet
  have hbot : K = ⊥ := by
    rw [eq_bot_iff]
    intro P hP
    have hd := hK hP
    exact hZeroEstimateHypothesis P (hd 0) (hd 1) (hd 2) (hd 3) (hjet P hP)
  rw [hbot, finrank_bot, zero_add]
  exact hR

/-- The rank form with `R` the dimension of the box is the zero estimate. -/
theorem gaGm3JetRankAt_full_iff {a b γ τ : ℂ} {D₀ D₁ T S : ℕ} :
    GaGm3JetRankAt a b γ τ D₀ D₁ T S ((D₀ + 1) * (D₁ + 1) ^ 3) ↔
      GaGm3ZeroEstimateAt a b γ τ D₀ D₁ T S := by
  constructor
  · intro h P h0 h1 h2 h3 hvan
    have hmem : P ∈ degBox ![D₀, D₁, D₁, D₁] := by
      intro i
      rcases fin_four_cases i with rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    have hK : Submodule.span ℂ {P} ≤ degBox ![D₀, D₁, D₁, D₁] :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
    have := finiteDimensional_degBox ![D₀, D₁, D₁, D₁]
    have hfd : FiniteDimensional ℂ (Submodule.span ℂ {P}) := Submodule.finiteDimensional_of_le hK
    have hr := h (Submodule.span ℂ {P}) hK (by
      intro R hR t ht k₁ hk₁ k₂ hk₂
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hR
      rw [iterate_dW_smul, MvPolynomial.smul_eval, hvan t ht k₁ hk₁ k₂ hk₂, mul_zero])
    have h0' : Module.finrank ℂ (Submodule.span ℂ {P}) = 0 := by omega
    have hbot : Submodule.span ℂ {P} = ⊥ := Submodule.finrank_eq_zero.mp h0'
    exact Submodule.span_singleton_eq_bot.mp hbot
  · intro h
    exact gaGm3JetRankAt_of_zeroEstimateAt h le_rfl

/-- The zero estimate on the engine's scale implies its rank form. -/
theorem jetRankOnScale_of_zeroEstimateOnScale {a b γ τ : ℂ}
    (hZeroEstimateHypothesis : GaGm3ZeroEstimateOnScale a b γ τ) :
    GaGm3JetRankOnScale a b γ τ := by
  obtain ⟨N₀, hN₀⟩ := hZeroEstimateHypothesis
  refine ⟨max 4 N₀, fun N hN => ?_⟩
  exact gaGm3JetRankAt_of_zeroEstimateAt (hN₀ N ((le_max_right _ _).trans hN))
    (params_card_bounds ((le_max_left _ _).trans hN)).1

theorem jetRankOnScaleStatement_of_zeroEstimateOnScaleStatement
    (hZeroEstimateHypothesis : GaGm3ZeroEstimateOnScaleStatement) :
    GaGm3JetRankOnScaleStatement :=
  fun a b γ τ h3 hτ => jetRankOnScale_of_zeroEstimateOnScale (hZeroEstimateHypothesis a b γ τ h3 hτ)

/-- The coefficient-to-polynomial map of a box, as a linear map. -/
noncomputable def polyOfL (D₀ D₁ : ℕ) : (Idx D₀ D₁ → ℂ) →ₗ[ℂ] MvPolynomial (Fin 4) ℂ :=
  Fintype.linearCombination ℂ (fun x : Idx D₀ D₁ => monom4 x.1 x.2.1 x.2.2.1 x.2.2.2)

theorem polyOfL_apply {D₀ D₁ : ℕ} (p : Idx D₀ D₁ → ℂ) : polyOfL D₀ D₁ p = polyOf p := by
  rw [polyOfL, Fintype.linearCombination_apply]
  rfl

theorem polyOfL_injective (D₀ D₁ : ℕ) : Function.Injective (polyOfL D₀ D₁) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  rw [polyOfL_apply] at hp
  funext x
  rw [← coeff_polyOf p x, hp]
  rfl

theorem polyOf_mem_degBox {D₀ D₁ : ℕ} (p : Idx D₀ D₁ → ℂ) :
    polyOf p ∈ degBox ![D₀, D₁, D₁, D₁] := by
  intro i
  rcases fin_four_cases i with rfl | rfl | rfl | rfl
  · exact degreeOf_polyOf_le p 0 D₀ fun x => by
      rw [expo_apply_zero]; exact Nat.lt_succ_iff.mp x.1.2
  · exact degreeOf_polyOf_le p 1 D₁ fun x => by
      rw [expo_apply_one]; exact Nat.lt_succ_iff.mp x.2.1.2
  · exact degreeOf_polyOf_le p 2 D₁ fun x => by
      rw [expo_apply_two]; exact Nat.lt_succ_iff.mp x.2.2.1.2
  · exact degreeOf_polyOf_le p 3 D₁ fun x => by
      rw [expo_apply_three]; exact Nat.lt_succ_iff.mp x.2.2.2.2

/-- The row of the interpolation matrix attached to a monomial of the box. -/
noncomputable def jetRow (a b γ τ : ℂ) (D₀ D₁ T S : ℕ) (x : Idx D₀ D₁) :
    Fin T × Fin S × Fin S → ℂ :=
  fun μ => algEntry (gens a b γ τ) x.1 x.2.1 x.2.2.1 x.2.2.2 μ.1 μ.2.1 μ.2.2

theorem linearCombination_jetRow_apply (a b γ τ : ℂ) {D₀ D₁ T S : ℕ} (p : Idx D₀ D₁ → ℂ)
    (μ : Fin T × Fin S × Fin S) :
    Fintype.linearCombination ℂ (jetRow a b γ τ D₀ D₁ T S) p μ =
      MvPolynomial.eval (gridPoint a b γ τ μ.2.1 μ.2.2) ((⇑(dW γ))^[(μ.1 : ℕ)] (polyOf p)) := by
  rw [Fintype.linearCombination_apply, Finset.sum_apply, ← dWpow_apply, eval_dWpow_polyOf]
  rfl

/-- **Rank form ⟹ a large non-zero minor.** If the jet conditions have rank `≥ R` on the box,
the interpolation matrix has a non-zero square minor with at least `R` rows (monomials of the
box) and columns (jet conditions on the grid). -/
theorem exists_minor_of_jetRankAt {a b γ τ : ℂ} {D₀ D₁ T S R : ℕ}
    (hRankHypothesis : GaGm3JetRankAt a b γ τ D₀ D₁ T S R) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (ri rl rm rj ct ck₁ ck₂ : κ → ℕ),
      (∀ x, ri x ≤ D₀) ∧ (∀ x, rl x ≤ D₁) ∧ (∀ x, rm x ≤ D₁) ∧ (∀ x, rj x ≤ D₁) ∧
      (∀ y, ct y < T) ∧ (∀ y, ck₁ y < S) ∧ (∀ y, ck₂ y < S) ∧
      R ≤ Fintype.card κ ∧ Fintype.card κ ≤ (D₀ + 1) * (D₁ + 1) ^ 3 ∧
      (Matrix.of fun x y => algEntry (gens a b γ τ) (ri x) (rl x) (rm x) (rj x)
        (ct y) (ck₁ y) (ck₂ y)).det ≠ 0 := by
  classical
  set v := jetRow a b γ τ D₀ D₁ T S with hv
  -- the kernel of the row map is a space of solutions in the box
  have hKle : (LinearMap.ker (Fintype.linearCombination ℂ v)).map (polyOfL D₀ D₁) ≤
      degBox ![D₀, D₁, D₁, D₁] := by
    rintro _ ⟨p, -, rfl⟩
    rw [polyOfL_apply]
    exact polyOf_mem_degBox p
  have hKjet : ∀ P ∈ (LinearMap.ker (Fintype.linearCombination ℂ v)).map (polyOfL D₀ D₁),
      ∀ t < T, ∀ k₁ < S, ∀ k₂ < S,
        MvPolynomial.eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] P) = 0 := by
    rintro _ ⟨p, hp, rfl⟩ t ht k₁ hk₁ k₂ hk₂
    rw [polyOfL_apply]
    have h1 := congrFun (LinearMap.mem_ker.mp hp) (⟨t, ht⟩, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩)
    rw [hv, linearCombination_jetRow_apply] at h1
    exact h1
  have hrank := hRankHypothesis _ hKle hKjet
  rw [(Submodule.equivMapOfInjective (polyOfL D₀ D₁) (polyOfL_injective D₀ D₁)
    (LinearMap.ker (Fintype.linearCombination ℂ v))).symm.finrank_eq] at hrank
  have hrn := LinearMap.finrank_range_add_finrank_ker (Fintype.linearCombination ℂ v)
  rw [Module.finrank_fintype_fun_eq_card, card_Idx, Fintype.range_linearCombination] at hrn
  -- linearly independent rows spanning the row space
  obtain ⟨κ, α, hα, hspan, hli⟩ := exists_linearIndependent' ℂ v
  have : Fintype κ := Fintype.ofInjective α hα
  have hcard : Fintype.card κ = Module.finrank ℂ (Submodule.span ℂ (Set.range v)) := by
    rw [← hspan, finrank_span_eq_card hli]
  have hM : ∀ p : κ → ℂ, (∀ μ, ∑ x, p x * (Matrix.of fun (x : κ) μ => v (α x) μ) x μ = 0) →
      p = 0 := by
    intro p hp
    funext x
    refine Fintype.linearIndependent_iff.mp hli p ?_ x
    funext μ
    have := hp μ
    simpa [Finset.sum_apply, Matrix.of_apply] using this
  obtain ⟨e, he⟩ := exists_minor_det_ne_zero (Matrix.of fun (x : κ) μ => v (α x) μ) hM
  refine ⟨κ, inferInstance, inferInstance, fun x => ((α x).1 : ℕ), fun x => ((α x).2.1 : ℕ),
    fun x => ((α x).2.2.1 : ℕ), fun x => ((α x).2.2.2 : ℕ), fun y => ((e y).1 : ℕ),
    fun y => ((e y).2.1 : ℕ), fun y => ((e y).2.2 : ℕ),
    fun x => Nat.lt_succ_iff.mp (α x).1.2, fun x => Nat.lt_succ_iff.mp (α x).2.1.2,
    fun x => Nat.lt_succ_iff.mp (α x).2.2.1.2, fun x => Nat.lt_succ_iff.mp (α x).2.2.2.2,
    fun y => (e y).1.2, fun y => (e y).2.1.2, fun y => (e y).2.2.2, ?_, ?_, he⟩
  · omega
  · rw [← card_Idx]
    exact Fintype.card_le_of_injective α hα

/-- **Stage-1 engine from the rank form.** If the
jet conditions on the engine's scale have rank `≥ 2 (N¹⁸ + N¹⁹) N¹⁹` for all large `N`, then the
six numbers `γ, e^a, e^b, e^{aτ}, e^{bτ}, e^{γτ}` are not all algebraic. The proof is that of
`ZeroEstimateGaGm3TwoVar.not_forall_isAlgebraic_gens_of_zeroEstimateOnScale`, applied to a
non-zero minor with at least `2 (D₀ + A) A` rows instead of a maximal one. -/
theorem not_forall_isAlgebraic_gens_of_jetRankOnScale (a b γ τ : ℂ)
    (hRankHypothesis : GaGm3JetRankOnScale a b γ τ) :
    ¬ ∀ r, IsAlgebraic ℚ (gens a b γ τ r) := by
  classical
  intro hg
  obtain ⟨q, h, d, hq1, hh1, hL⟩ := exists_liouville_package (gens a b γ τ) hg
  obtain ⟨N₁, hN₁⟩ := hRankHypothesis
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = 83 * d + 78 := ⟨_, rfl⟩
  obtain ⟨N, hN₀, hbig⟩ := exists_nat_pow_lt_exp ((q : ℝ) * h) w
    (max 4 (max N₁ (Nat.ceil (8 * ((‖a‖ + ‖b‖ + ‖γ‖) * (1 + ‖τ‖))))))
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN₀
  have hNN₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN₀
  have hNc : 8 * ((‖a‖ + ‖b‖ + ‖γ‖) * (1 + ‖τ‖)) ≤ (N : ℝ) := by
    have h1 : Nat.ceil (8 * ((‖a‖ + ‖b‖ + ‖γ‖) * (1 + ‖τ‖))) ≤ N :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hN₀
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  obtain ⟨-, c2, -⟩ := params_card_bounds hN4
  have hS : 1 ≤ N ^ 11 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨κ, _, _, ri, rl, rm, rj, ct, ck₁, ck₂, hri, hrl, hrm, hrj, hct, hck₁, hck₂, hJ, hcard,
    he⟩ := exists_minor_of_jetRankAt (hN₁ N hNN₁)
  have hliou := hL (n := κ) (D₀ := N ^ 18) (D₁ := N ^ 7) (T := N ^ 18) (S := N ^ 11) hS
    ri rl rm rj ct ck₁ ck₂ hri hrl hrm hrj hct hck₁ hck₂ he
  have hA : 8 * ((‖a‖ + ‖b‖ + ‖γ‖) * ((N ^ 7 : ℕ) : ℝ) * (((N ^ 11 : ℕ) : ℝ) * (1 + ‖τ‖))) ≤
      ((N ^ 19 : ℕ) : ℝ) := by
    push_cast
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    calc 8 * ((‖a‖ + ‖b‖ + ‖γ‖) * (N : ℝ) ^ 7 * ((N : ℝ) ^ 11 * (1 + ‖τ‖)))
        = 8 * ((‖a‖ + ‖b‖ + ‖γ‖) * (1 + ‖τ‖)) * (N : ℝ) ^ 18 := by ring
      _ ≤ (N : ℝ) * (N : ℝ) ^ 18 := mul_le_mul_of_nonneg_right hNc (by positivity)
      _ = (N : ℝ) ^ 19 := by ring
  have hana := norm_det_entry_le a b γ τ (D₀ := N ^ 18) (D₁ := N ^ 7) (T := N ^ 18)
    (S := N ^ 11) (A := N ^ 19) hS hA ri rl rm rj ct ck₁ ck₂ hri hrl hrm hrj hct hck₁ hck₂ hJ
  have hn1 : 1 ≤ Fintype.card κ := by
    have h19 : 1 ≤ N ^ 19 := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 * 1 ≤ (N ^ 18 + N ^ 19) * N ^ 19 := Nat.mul_le_mul (by omega) h19
    omega
  have hn : Fintype.card κ ≤ 16 * N ^ 39 := hcard.trans c2
  have hh0 : (0 : ℝ) ≤ h := by linarith
  rw [pow_mul] at hliou
  have hcomb := one_le_of_liouville_of_analytic (d := d) hn1 (by positivity) (by positivity)
    (by positivity) (Real.exp_pos _).le hliou hana
  exact param_contradiction hq1 hh1 hN4 hw hbig hn1 hn hcomb

/-- **Pointwise reduction from the rank form.** -/
theorem five_exponentials_of_jetRankOnScale_at {x₁ x₂ y₁ y₂ γ : ℂ} (hx₁ : x₁ ≠ 0)
    (hγ : IsAlgebraic ℚ γ)
    (hRankHypothesis : GaGm3JetRankOnScale (x₁ * y₁) (x₁ * y₂) γ (x₂ / x₁)) :
    Transcendental ℚ (Complex.exp (x₁ * y₁)) ∨ Transcendental ℚ (Complex.exp (x₁ * y₂)) ∨
      Transcendental ℚ (Complex.exp (x₂ * y₁)) ∨ Transcendental ℚ (Complex.exp (x₂ * y₂)) ∨
      Transcendental ℚ (Complex.exp (γ * x₂ / x₁)) := by
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨h11, h12, h21, h22, h5⟩ := hcon
  refine not_forall_isAlgebraic_gens_of_jetRankOnScale _ _ _ _ hRankHypothesis ?_
  have e21 : x₁ * y₁ * (x₂ / x₁) = x₂ * y₁ := by field_simp
  have e22 : x₁ * y₂ * (x₂ / x₁) = x₂ * y₂ := by field_simp
  have e5 : γ * (x₂ / x₁) = γ * x₂ / x₁ := by ring
  intro r
  fin_cases r
  · exact hγ
  · exact of_not_not h11
  · exact of_not_not h12
  · change IsAlgebraic ℚ (Complex.exp (x₁ * y₁ * (x₂ / x₁)))
    rw [e21]; exact of_not_not h21
  · change IsAlgebraic ℚ (Complex.exp (x₁ * y₂ * (x₂ / x₁)))
    rw [e22]; exact of_not_not h22
  · change IsAlgebraic ℚ (Complex.exp (γ * (x₂ / x₁)))
    rw [e5]; exact of_not_not h5

/-- **`T_R5_five_exponentials` from the rank form of the Stage-2 target
(`restatement (conditional)`).** Waldschmidt's Five Exponentials Theorem follows from
`GaGm3JetRankOnScaleStatement`, a hypothesis implied by `GaGm3ZeroEstimateOnScaleStatement`
(`jetRankOnScaleStatement_of_zeroEstimateOnScaleStatement`; the converse is not proved): a
fraction of about `2/N` of the full rank of the jet conditions suffices. -/
theorem five_exponentials_of_jetRankOnScale (hRankHypothesis : GaGm3JetRankOnScaleStatement) :
    PiTower.FrozenRound5.T_R5_five_exponentials := by
  intro x₁ x₂ y₁ y₂ γ hx hy hγ hγ0
  by_contra hcon
  have hx₁ := PiTower.FiveExponentialsTheorem.ne_zero_left_of_linIndep hx
  have hτ := PiTower.FiveExponentialsTheorem.ratio_not_rat_of_linIndep hx
  have hcon' := hcon
  simp only [not_or] at hcon'
  have ha : IsAlgebraic ℚ (Complex.exp (x₁ * y₁)) := of_not_not hcon'.1
  have hb : IsAlgebraic ℚ (Complex.exp (x₁ * y₂)) := of_not_not hcon'.2.1
  have h3 := linearIndependent_triple_of_isAlgebraic_exp (linearIndependent_mul_left hx₁ hy)
    ha hb hγ hγ0
  exact hcon (five_exponentials_of_jetRankOnScale_at hx₁ hγ (hRankHypothesis _ _ _ _ h3 hτ))

/-- **Pinpoint pure-`π` payoff from the rank form (`restatement (conditional)`).** One instance
of the rank form, for the explicit quadruple `(π log π, π² log π, i, π)`, already implies that
one of `π^π`, `π^{π²}`, `π^{π³}` is transcendental. -/
theorem pi_three_value_of_jetRankOnScale_at
    (hRankHypothesis : GaGm3JetRankOnScale ((Real.pi * Real.log Real.pi : ℝ) : ℂ)
      ((Real.pi ^ 2 * Real.log Real.pi : ℝ) : ℂ) Complex.I (Real.pi : ℂ)) :
    Transcendental ℚ (Real.pi ^ Real.pi) ∨ Transcendental ℚ (Real.pi ^ (Real.pi ^ 2)) ∨
      Transcendental ℚ (Real.pi ^ (Real.pi ^ 3)) := by
  have hI : IsAlgebraic ℚ Complex.I := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · exact Polynomial.X_pow_add_C_ne_zero (by norm_num) 1
    · simp
  have hR' : GaGm3JetRankOnScale ((1 : ℂ) * ((Real.pi * Real.log Real.pi : ℝ) : ℂ))
      ((1 : ℂ) * ((Real.pi ^ 2 * Real.log Real.pi : ℝ) : ℂ)) Complex.I
      ((Real.pi : ℂ) / 1) := by
    rw [one_mul, one_mul, div_one]; exact hRankHypothesis
  have h5 := five_exponentials_of_jetRankOnScale_at (x₁ := 1) (x₂ := (Real.pi : ℂ))
    (y₁ := ((Real.pi * Real.log Real.pi : ℝ) : ℂ))
    (y₂ := ((Real.pi ^ 2 * Real.log Real.pi : ℝ) : ℂ)) one_ne_zero hI hR'
  have e₁₁ : (1 : ℂ) * ((Real.pi * Real.log Real.pi : ℝ) : ℂ) =
      ((Real.log Real.pi * Real.pi : ℝ) : ℂ) := by push_cast; ring
  have e₁₂ : (1 : ℂ) * ((Real.pi ^ 2 * Real.log Real.pi : ℝ) : ℂ) =
      ((Real.log Real.pi * Real.pi ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have e₂₁ : (Real.pi : ℂ) * ((Real.pi * Real.log Real.pi : ℝ) : ℂ) =
      ((Real.log Real.pi * Real.pi ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have e₂₂ : (Real.pi : ℂ) * ((Real.pi ^ 2 * Real.log Real.pi : ℝ) : ℂ) =
      ((Real.log Real.pi * Real.pi ^ 3 : ℝ) : ℂ) := by push_cast; ring
  have e₅ : Complex.I * (Real.pi : ℂ) / 1 = (Real.pi : ℂ) * Complex.I := by ring
  rw [e₁₁, e₁₂, e₂₁, e₂₂, e₅, Complex.exp_pi_mul_I,
    PiTower.FiveExponentialsTheorem.exp_ofReal_eq_pi_rpow,
    PiTower.FiveExponentialsTheorem.exp_ofReal_eq_pi_rpow,
    PiTower.FiveExponentialsTheorem.exp_ofReal_eq_pi_rpow] at h5
  rcases h5 with h | h | h | h | h
  · exact Or.inl (PiTower.FiveExponentialsTheorem.transcendental_real_of_ofReal h)
  · exact Or.inr (Or.inl (PiTower.FiveExponentialsTheorem.transcendental_real_of_ofReal h))
  · exact Or.inr (Or.inl (PiTower.FiveExponentialsTheorem.transcendental_real_of_ofReal h))
  · exact Or.inr (Or.inr (PiTower.FiveExponentialsTheorem.transcendental_real_of_ofReal h))
  · exact absurd (isAlgebraic_one.neg) h

/-- The pure-`π` three-value disjunction from the rank form of the Stage-2 statement
(`restatement (conditional)`). -/
theorem pi_three_value_of_jetRankOnScale (hRankHypothesis : GaGm3JetRankOnScaleStatement) :
    Transcendental ℚ (Real.pi ^ Real.pi) ∨ Transcendental ℚ (Real.pi ^ (Real.pi ^ 2)) ∨
      Transcendental ℚ (Real.pi ^ (Real.pi ^ 3)) :=
  pi_three_value_of_jetRankOnScale_at
    (hRankHypothesis _ _ _ _ pi_data_nondegenerate.1 pi_data_nondegenerate.2)

/-! ## Section 11: what is proved about the rank, and O3 witnesses for the rank form -/

/-- A subspace of the box that meets a space `K` only in `0` bounds the dimension of `K`. -/
theorem finrank_add_finrank_le_of_inf_eq_bot {d : Fin 4 → ℕ}
    {K U : Submodule ℂ (MvPolynomial (Fin 4) ℂ)} (hK : K ≤ degBox d) (hU : U ≤ degBox d)
    (h : K ⊓ U = ⊥) : Module.finrank ℂ K + Module.finrank ℂ U ≤ ∏ e, (d e + 1) := by
  have := finiteDimensional_degBox d
  have : FiniteDimensional ℂ K := Submodule.finiteDimensional_of_le hK
  have : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le hU
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq K U
  rw [h, finrank_bot, add_zero] at h1
  have h3 := Submodule.finrank_mono (sup_le hK hU)
  rw [finrank_degBox] at h3
  omega

/-- **The rank that is proved on the engine's scale (explicit form).** For `ℚ`-independent
`a, b`, `γ ≠ 0`, `τ ∉ ℚ` and all large `N`, every space of solutions in the box
`(N¹⁸, N⁷, N⁷, N⁷)` has codimension at least `N¹⁸ (N⁷ + 1)²` (the dimension of the sub-box
`(N¹⁸ - 1, N⁷, N⁷, 0)`, on which the large-`T` regime of
`GaGm3TorusAndSubgroupZeroEstimate.eq_zero_of_vanishing_of_bounds` applies). The engine needs
codimension `2 (N¹⁸ + N¹⁹) N¹⁹`: a factor of about `2 N⁶` more. -/
theorem finrank_solution_space_add_le_onScale {a b γ τ : ℂ} (hab : LinearIndependent ℚ ![a, b])
    (hγ : γ ≠ 0) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ K : Submodule ℂ (MvPolynomial (Fin 4) ℂ),
      K ≤ degBox ![N ^ 18, N ^ 7, N ^ 7, N ^ 7] →
      (∀ P ∈ K, ∀ t < N ^ 18, ∀ k₁ < N ^ 11, ∀ k₂ < N ^ 11,
        MvPolynomial.eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] P) = 0) →
      Module.finrank ℂ K + N ^ 18 * (N ^ 7 + 1) ^ 2 ≤ (N ^ 18 + 1) * (N ^ 7 + 1) ^ 3 := by
  obtain ⟨C, -, hC⟩ := exists_grid_constant a b τ
  refine ⟨2 * C + 1, fun N hN K hK hjet => ?_⟩
  have h18 : 1 ≤ N ^ 18 := Nat.one_le_pow _ _ (by omega)
  have hU : degBox ![N ^ 18 - 1, N ^ 7, N ^ 7, 0] ≤ degBox ![N ^ 18, N ^ 7, N ^ 7, N ^ 7] := by
    intro P hP i
    rcases fin_four_cases i with rfl | rfl | rfl | rfl
    · exact (hP 0).trans (Nat.sub_le _ _)
    · exact hP 1
    · exact hP 2
    · exact (hP 3).trans (Nat.zero_le _)
  have hinf : K ⊓ degBox ![N ^ 18 - 1, N ^ 7, N ^ 7, 0] = ⊥ := by
    rw [eq_bot_iff]
    rintro P ⟨hPK, hPU⟩
    have hT : (N ^ 18 - 1 + 1) * (0 + 1) ≤ N ^ 18 := by omega
    exact eq_zero_of_vanishing_of_bounds hab hγ hτ (D₀ := N ^ 18 - 1) (D₁ := N ^ 7) (D₃ := 0)
      (T := N ^ 18) (S := N ^ 11) hT (hC _ _ (scale_S_bound (by omega))) (hPU 0) (hPU 1)
      (hPU 2) (hPU 3) (hjet P hPK)
  have h := finrank_add_finrank_le_of_inf_eq_bot hK hU hinf
  rw [finrank_degBox, box_prod_eq, Fin.prod_univ_four] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  have e : (N ^ 18 - 1 + 1) * (N ^ 7 + 1) * (N ^ 7 + 1) * (0 + 1) = N ^ 18 * (N ^ 7 + 1) ^ 2 := by
    rw [Nat.sub_add_cancel h18]
    ring
  rw [e] at h
  exact h

/-- The same in terms of the rank predicate: `GaGm3JetRankAt` holds on the engine's scale with
`R = N¹⁸ (N⁷ + 1)²`, unconditionally. -/
theorem gaGm3JetRankAt_onScale_of_large_T {a b γ τ : ℂ} (hab : LinearIndependent ℚ ![a, b])
    (hγ : γ ≠ 0) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      GaGm3JetRankAt a b γ τ (N ^ 18) (N ^ 7) (N ^ 18) (N ^ 11) (N ^ 18 * (N ^ 7 + 1) ^ 2) := by
  obtain ⟨N₀, hN₀⟩ := finrank_solution_space_add_le_onScale hab hγ hτ
  exact ⟨N₀, fun N hN K hK hjet => hN₀ N hN K hK hjet⟩

theorem jetVanish_of_dW_eq_zero {γ : ℂ} {x : Fin 4 → ℂ} {L : MvPolynomial (Fin 4) ℂ}
    (hd : dW γ L = 0) (h : MvPolynomial.eval x L = 0) (m : ℕ) : JetVanish γ x m L := by
  intro t _
  rcases t with _ | t
  · exact h
  · rw [Function.iterate_succ_apply, hd, iterate_dW_zero, map_zero]

/-- **O3 (independence of `a, b` is necessary for the rank form), explicit form.** For
`a = b = 0` the multiples of `X₁ - 1` in the box vanish to every order at every lattice point;
they form a space of dimension `(D₀ + 1) D₁ (D₁ + 1)²`, of codimension only `(D₀ + 1)(D₁ + 1)²`
in the box. -/
theorem exists_large_solution_space_zero_zero (γ τ : ℂ) (D₀ : ℕ) {D₁ : ℕ} (hD₁ : 1 ≤ D₁) :
    ∃ K : Submodule ℂ (MvPolynomial (Fin 4) ℂ), K ≤ degBox ![D₀, D₁, D₁, D₁] ∧
      (∀ P ∈ K, ∀ t k₁ k₂ : ℕ,
        MvPolynomial.eval (gridPoint 0 0 γ τ k₁ k₂) ((⇑(dW γ))^[t] P) = 0) ∧
      Module.finrank ℂ K = (D₀ + 1) * D₁ * (D₁ + 1) ^ 2 := by
  have hX1 : dW γ (MvPolynomial.X 1 - MvPolynomial.C 1 : MvPolynomial (Fin 4) ℂ) = 0 := by
    rw [map_sub, dW_X1, dW_C, sub_zero]
  have hne : (MvPolynomial.X 1 - MvPolynomial.C 1 : MvPolynomial (Fin 4) ℂ) ≠ 0 := by
    intro h
    have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 4 => (2 : ℂ))) h
    norm_num at h1
  have hdeg0 : (MvPolynomial.X 1 - MvPolynomial.C 1 : MvPolynomial (Fin 4) ℂ).degreeOf 0 = 0 :=
    Nat.le_zero.mp ((degreeOf_X_sub_C_le 1 0 1).trans (by simp))
  have hdeg1 : (MvPolynomial.X 1 - MvPolynomial.C 1 : MvPolynomial (Fin 4) ℂ).degreeOf 1 ≤ 1 :=
    (degreeOf_X_sub_C_le 1 1 1).trans (by simp)
  have hdeg2 : (MvPolynomial.X 1 - MvPolynomial.C 1 : MvPolynomial (Fin 4) ℂ).degreeOf 2 = 0 :=
    Nat.le_zero.mp ((degreeOf_X_sub_C_le 1 2 1).trans (by simp))
  have hdeg3 : (MvPolynomial.X 1 - MvPolynomial.C 1 : MvPolynomial (Fin 4) ℂ).degreeOf 3 = 0 :=
    Nat.le_zero.mp ((degreeOf_X_sub_C_le 1 3 1).trans (by simp))
  refine ⟨mulBox (MvPolynomial.X 1 - MvPolynomial.C 1) ![D₀, D₁ - 1, D₁, D₁], ?_, ?_, ?_⟩
  · apply mulBox_le_degBox
    intro i
    rcases fin_four_cases i with rfl | rfl | rfl | rfl
    · rw [hdeg0]; exact (Nat.zero_add _).le
    · change _ + (D₁ - 1) ≤ D₁
      omega
    · rw [hdeg2]; exact (Nat.zero_add _).le
    · rw [hdeg3]; exact (Nat.zero_add _).le
  · intro P hP t k₁ k₂
    obtain ⟨A, -, rfl⟩ := mem_mulBox.mp hP
    have h0 : MvPolynomial.eval (gridPoint 0 0 γ τ k₁ k₂)
        (MvPolynomial.X 1 - MvPolynomial.C 1 : MvPolynomial (Fin 4) ℂ) = 0 := by
      simp [gridPoint]
    exact jetVanish_mul_right (jetVanish_of_dW_eq_zero hX1 h0 (t + 1)) A t (Nat.lt_succ_self t)
  · rw [finrank_mulBox hne, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Nat.sub_add_cancel hD₁]
    ring

/-- For `a = b = 0` the rank form fails as soon as `R > (D₀ + 1)(D₁ + 1)²`. -/
theorem not_gaGm3JetRankAt_zero_zero (γ τ : ℂ) {D₀ D₁ T S R : ℕ} (hD₁ : 1 ≤ D₁)
    (hR : (D₀ + 1) * (D₁ + 1) ^ 2 < R) : ¬ GaGm3JetRankAt 0 0 γ τ D₀ D₁ T S R := by
  intro h
  obtain ⟨K, hK, hjet, hfin⟩ := exists_large_solution_space_zero_zero γ τ D₀ hD₁
  have h1 := h K hK (fun P hP t _ k₁ _ k₂ _ => hjet P hP t k₁ k₂)
  rw [hfin] at h1
  have e : (D₀ + 1) * (D₁ + 1) ^ 3 =
      (D₀ + 1) * D₁ * (D₁ + 1) ^ 2 + (D₀ + 1) * (D₁ + 1) ^ 2 := by ring
  omega

theorem scale_rank_gt {N : ℕ} (hN : 2 ≤ N) :
    (N ^ 18 + 1) * (N ^ 7 + 1) ^ 2 < 2 * ((N ^ 18 + N ^ 19) * N ^ 19) := by
  have hN1 : 1 ≤ N := by omega
  have h7 : N ^ 7 + 1 ≤ 2 * N ^ 7 := by
    have : 1 ≤ N ^ 7 := Nat.one_le_pow _ _ hN1
    omega
  have h18 : N ^ 18 + 1 ≤ 2 * N ^ 18 := by
    have : 1 ≤ N ^ 18 := Nat.one_le_pow _ _ hN1
    omega
  have h5 : 2 ^ 5 ≤ N ^ 5 := Nat.pow_le_pow_left hN 5
  have h32 : 1 ≤ N ^ 32 := Nat.one_le_pow _ _ hN1
  have h38 : 1 ≤ N ^ 38 := Nat.one_le_pow _ _ hN1
  calc (N ^ 18 + 1) * (N ^ 7 + 1) ^ 2 ≤ (2 * N ^ 18) * (2 * N ^ 7) ^ 2 :=
        Nat.mul_le_mul h18 (Nat.pow_le_pow_left h7 2)
    _ = 8 * N ^ 32 := by ring
    _ ≤ 2 ^ 5 * N ^ 32 := Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ N ^ 5 * N ^ 32 := Nat.mul_le_mul_right _ h5
    _ = N ^ 37 := by ring
    _ < 2 * N ^ 37 + 2 * N ^ 38 := by omega
    _ = 2 * ((N ^ 18 + N ^ 19) * N ^ 19) := by ring

/-- **O3 (independence of `a, b` is necessary for the rank form).** For `a = b = 0` the rank
form of the Stage-2 target fails for every `γ, τ`. -/
theorem not_gaGm3JetRankOnScale_zero_zero (γ τ : ℂ) : ¬ GaGm3JetRankOnScale 0 0 γ τ := by
  rintro ⟨N₀, hN₀⟩
  have hN2 : 2 ≤ max N₀ 2 := le_max_right _ _
  exact not_gaGm3JetRankAt_zero_zero γ τ (Nat.one_le_pow _ _ (by omega)) (scale_rank_gt hN2)
    (hN₀ (max N₀ 2) (le_max_left _ _))

/-- **O3 (`τ ∉ ℚ` is necessary for the rank form), explicit form.** For `τ = 0` the lattice
points `φ(k₁, k₂ τ)` do not depend on `k₂`, so only `S T` jet conditions remain: there is a space
of solutions in the box of codimension at most `S T`. -/
theorem exists_large_solution_space_tau_zero (a b γ : ℂ) (D₀ D₁ T S : ℕ) :
    ∃ K : Submodule ℂ (MvPolynomial (Fin 4) ℂ), K ≤ degBox ![D₀, D₁, D₁, D₁] ∧
      (∀ P ∈ K, ∀ t < T, ∀ k₁ < S, ∀ k₂ : ℕ,
        MvPolynomial.eval (gridPoint a b γ 0 k₁ k₂) ((⇑(dW γ))^[t] P) = 0) ∧
      (D₀ + 1) * (D₁ + 1) ^ 3 ≤ Module.finrank ℂ K + S * T := by
  have := finiteDimensional_degBox ![D₀, D₁, D₁, D₁]
  let J : ↥(degBox ![D₀, D₁, D₁, D₁]) →ₗ[ℂ] (Fin S × Fin T → ℂ) :=
    LinearMap.pi fun x => (jetFun γ (gridPoint a b γ 0 (x.1 : ℕ) 0) (x.2 : ℕ)).comp
      (degBox ![D₀, D₁, D₁, D₁]).subtype
  refine ⟨(LinearMap.ker J).map (degBox ![D₀, D₁, D₁, D₁]).subtype, ?_, ?_, ?_⟩
  · rintro _ ⟨v, -, rfl⟩
    exact v.2
  · rintro _ ⟨v, hv, rfl⟩ t ht k₁ hk₁ k₂
    have h1 := congrFun (LinearMap.mem_ker.mp hv) (⟨k₁, hk₁⟩, ⟨t, ht⟩)
    have hpt : gridPoint a b γ 0 k₁ k₂ = gridPoint a b γ 0 k₁ 0 := by simp [gridPoint]
    rw [hpt]
    exact h1
  · have hrn := LinearMap.finrank_range_add_finrank_ker J
    have hle : Module.finrank ℂ (LinearMap.range J) ≤ S * T := by
      have h2 := Submodule.finrank_le (LinearMap.range J)
      rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin] at h2
    rw [finrank_degBox, box_prod_eq] at hrn
    rw [(Submodule.equivMapOfInjective _ (Submodule.subtype_injective _)
      (LinearMap.ker J)).symm.finrank_eq]
    omega

/-- For `τ = 0` the rank form fails as soon as `R > S T`. -/
theorem not_gaGm3JetRankAt_tau_zero (a b γ : ℂ) {D₀ D₁ T S R : ℕ} (hR : S * T < R) :
    ¬ GaGm3JetRankAt a b γ 0 D₀ D₁ T S R := by
  intro h
  obtain ⟨K, hK, hjet, hfin⟩ := exists_large_solution_space_tau_zero a b γ D₀ D₁ T S
  have h1 := h K hK (fun P hP t ht k₁ hk₁ k₂ _ => hjet P hP t ht k₁ hk₁ k₂)
  omega

/-- **O3 (`τ ∉ ℚ` is necessary for the rank form).** For `τ = 0` the rank form of the Stage-2
target fails for all `a, b, γ`. -/
theorem not_gaGm3JetRankOnScale_tau_zero (a b γ : ℂ) : ¬ GaGm3JetRankOnScale a b γ 0 := by
  rintro ⟨N₀, hN₀⟩
  have hN1 : 1 ≤ max N₀ 1 := le_max_right _ _
  refine not_gaGm3JetRankAt_tau_zero a b γ ?_ (hN₀ (max N₀ 1) (le_max_left _ _))
  have h29 : (max N₀ 1) ^ 29 ≤ (max N₀ 1) ^ 38 := Nat.pow_le_pow_right hN1 (by norm_num)
  have h38 : 1 ≤ (max N₀ 1) ^ 38 := Nat.one_le_pow _ _ hN1
  calc (max N₀ 1) ^ 11 * (max N₀ 1) ^ 18 = (max N₀ 1) ^ 29 := by ring
    _ < 2 * (max N₀ 1) ^ 37 + 2 * (max N₀ 1) ^ 38 := by omega
    _ = 2 * (((max N₀ 1) ^ 18 + (max N₀ 1) ^ 19) * (max N₀ 1) ^ 19) := by ring

/-- **O3 (both hypotheses of `GaGm3JetRankOnScaleStatement` are necessary).** The statement
without `LinearIndependent ℚ ![a, b, γ]` is false (`a = b = 0`, `τ = i`), and the statement
without `τ ∉ ℚ` is false (`τ = 0` with the `ℚ`-independent triple `(π log π, π² log π, i)`). -/
theorem o3_jetRank_hypotheses_necessary :
    (¬ ∀ a b γ τ : ℂ, (¬ ∃ q : ℚ, τ = (q : ℂ)) → GaGm3JetRankOnScale a b γ τ) ∧
      ¬ ∀ a b γ τ : ℂ, LinearIndependent ℚ ![a, b, γ] → GaGm3JetRankOnScale a b γ τ := by
  constructor
  · intro h
    refine not_gaGm3JetRankOnScale_zero_zero 1 Complex.I (h 0 0 1 Complex.I ?_)
    rintro ⟨q, hq⟩
    have him := congrArg Complex.im hq
    simp at him
  · intro h
    exact not_gaGm3JetRankOnScale_tau_zero _ _ _ (h _ _ _ 0 pi_data_nondegenerate.1)

/-! ## Section 12: the `(X₀, X₃)`-slice in weighted counting form (for the reduction to
irreducible factors) -/

/-- The counting form on the full grid, with sums over `Finset.range`. -/
theorem sum_range_order_grid_le_of_two_var (a b τ : ℂ) {γ : ℂ} (hγ : γ ≠ 0) {S : ℕ}
    {P : MvPolynomial (Fin 4) ℂ} (hP : P ≠ 0) (h1 : P.degreeOf 1 = 0) (h2 : P.degreeOf 2 = 0)
    (m : ℕ → ℕ → ℕ)
    (hm : ∀ k₁ < S, ∀ k₂ < S, ∀ t < m k₁ k₂,
      MvPolynomial.eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] P) = 0) :
    ∑ k₁ ∈ range S, ∑ k₂ ∈ range S, m k₁ k₂ ≤
      S * (2 * P.degreeOf 0 * P.degreeOf 3 + P.degreeOf 0 + S * P.degreeOf 3) := by
  have h := sum_order_grid_le_of_two_var a b τ hγ hP h1 h2
    (fun k₁ k₂ : Fin S => m (k₁ : ℕ) (k₂ : ℕ)) (fun k₁ k₂ t ht => hm k₁ k₁.2 k₂ k₂.2 t ht)
  rw [Finset.sum_comm] at h
  rw [Finset.sum_range]
  have e : ∀ k₁ : Fin S, ∑ k₂ ∈ range S, m (k₁ : ℕ) k₂ = ∑ k₂ : Fin S, m (k₁ : ℕ) (k₂ : ℕ) :=
    fun k₁ => Finset.sum_range _
  rw [Finset.sum_congr rfl fun k₁ _ => e k₁]
  exact h

/-- **The `(X₀, X₃)`-slice in the weighted form of the reduction to irreducible factors**
(`γ ≠ 0`, any `a, b, τ`, `N ≥ 4`). Let `Q ≠ 0` be a polynomial in `X₀, X₃` alone with
`deg₃ Q ≤ N⁷`, and let `m k₁ k₂` be lower bounds for its orders of vanishing along `D_W` on the
`N¹¹ × N¹¹` grid. Then
`8 (N¹⁸ + 1)(N⁷ + 1) ∑ m ≤ ((N⁷ + 1) deg₀ Q + (N¹⁸ + 1)(deg₁ Q + deg₂ Q + deg₃ Q)) · N¹⁸ (N¹¹)²`.
This is the weighted multiplicity bound to which a weighted pigeonhole over the irreducible
factors reduces the Stage-2 target, here proved for every factor that does not involve
`X₁, X₂`. -/
theorem x0x3_weighted_grid_bound_onScale (a b τ : ℂ) {γ : ℂ} (hγ : γ ≠ 0) {N : ℕ} (hN : 4 ≤ N)
    {Q : MvPolynomial (Fin 4) ℂ} (hQ : Q ≠ 0) (h1 : Q.degreeOf 1 = 0) (h2 : Q.degreeOf 2 = 0)
    (h3 : Q.degreeOf 3 ≤ N ^ 7) (m : ℕ → ℕ → ℕ)
    (hm : ∀ k₁ < N ^ 11, ∀ k₂ < N ^ 11, ∀ t < m k₁ k₂,
      MvPolynomial.eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] Q) = 0) :
    8 * (N ^ 18 + 1) * (N ^ 7 + 1) * (∑ k₁ ∈ range (N ^ 11), ∑ k₂ ∈ range (N ^ 11), m k₁ k₂) ≤
      ((N ^ 7 + 1) * Q.degreeOf 0 +
        (N ^ 18 + 1) * (Q.degreeOf 1 + Q.degreeOf 2 + Q.degreeOf 3)) *
          (N ^ 18 * (N ^ 11) ^ 2) := by
  have hB := sum_range_order_grid_le_of_two_var a b τ hγ hQ h1 h2 m hm
  obtain ⟨q₀, hq₀⟩ : ∃ q : ℕ, q = Q.degreeOf 0 := ⟨_, rfl⟩
  obtain ⟨q₃, hq₃⟩ : ∃ q : ℕ, q = Q.degreeOf 3 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ∑ k₁ ∈ range (N ^ 11), ∑ k₂ ∈ range (N ^ 11), m k₁ k₂ :=
    ⟨_, rfl⟩
  rw [h1, h2, ← hq₀, ← hq₃, ← hs]
  rw [← hq₀, ← hq₃, ← hs] at hB
  rw [← hq₃] at h3
  have hN1 : 1 ≤ N := by omega
  have h7 : N ^ 7 + 1 ≤ 2 * N ^ 7 := by
    have : 1 ≤ N ^ 7 := Nat.one_le_pow _ _ hN1
    omega
  have h18 : N ^ 18 + 1 ≤ 2 * N ^ 18 := by
    have : 1 ≤ N ^ 18 := Nat.one_le_pow _ _ hN1
    omega
  have h4 : 96 ≤ N ^ 4 := (by norm_num : 96 ≤ 4 ^ 4).trans (Nat.pow_le_pow_left hN 4)
  have h11 : 32 ≤ N ^ 11 := (by norm_num : 32 ≤ 4 ^ 11).trans (Nat.pow_le_pow_left hN 11)
  have h36 : N ^ 36 ≤ N ^ 43 := Nat.pow_le_pow_right hN1 (by norm_num)
  -- step 1: insert the counting bound and the bounds `N^k + 1 ≤ 2 N^k`
  have s1 : 8 * (N ^ 18 + 1) * (N ^ 7 + 1) * s ≤
      8 * (2 * N ^ 18) * (2 * N ^ 7) * (N ^ 11 * (2 * q₀ * q₃ + q₀ + N ^ 11 * q₃)) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h18) h7) hB
  have e1 : 8 * (2 * N ^ 18) * (2 * N ^ 7) * (N ^ 11 * (2 * q₀ * q₃ + q₀ + N ^ 11 * q₃)) =
      64 * N ^ 36 * (q₀ * q₃) + 32 * N ^ 36 * q₀ + 32 * N ^ 47 * q₃ := by ring
  -- step 2: `q₃ ≤ N⁷`
  have s2 : 64 * N ^ 36 * (q₀ * q₃) ≤ 64 * N ^ 43 * q₀ := by
    calc 64 * N ^ 36 * (q₀ * q₃) ≤ 64 * N ^ 36 * (q₀ * N ^ 7) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
      _ = 64 * N ^ 43 * q₀ := by ring
  have s3 : 32 * N ^ 36 * q₀ ≤ 32 * N ^ 43 * q₀ :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h36)
  have s4 : 64 * N ^ 43 * q₀ + 32 * N ^ 43 * q₀ ≤ N ^ 47 * q₀ := by
    calc 64 * N ^ 43 * q₀ + 32 * N ^ 43 * q₀ = 96 * (N ^ 43 * q₀) := by ring
      _ ≤ N ^ 4 * (N ^ 43 * q₀) := Nat.mul_le_mul_right _ h4
      _ = N ^ 47 * q₀ := by ring
  have s5 : 32 * N ^ 47 * q₃ ≤ N ^ 58 * q₃ := by
    calc 32 * N ^ 47 * q₃ = 32 * (N ^ 47 * q₃) := by ring
      _ ≤ N ^ 11 * (N ^ 47 * q₃) := Nat.mul_le_mul_right _ h11
      _ = N ^ 58 * q₃ := by ring
  have e2 : ((N ^ 7 + 1) * q₀ + (N ^ 18 + 1) * (0 + 0 + q₃)) * (N ^ 18 * (N ^ 11) ^ 2) =
      N ^ 47 * q₀ + N ^ 58 * q₃ + (N ^ 40 * q₀ + N ^ 40 * q₃) := by ring
  rw [e2]
  rw [e1] at s1
  omega

end PiTower.GaGm3BigradedHilbertAndDescent
