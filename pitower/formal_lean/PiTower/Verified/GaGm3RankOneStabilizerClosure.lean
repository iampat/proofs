import PiTower.Verified.GaGm3IrreducibleWeightedReduction
import PiTower.Verified.GaGm3TranslationAndStabilizer
import PiTower.Verified.GaGm3BigradedHilbertAndDescent

/-!
# Five Exponentials, Stage 2B-D: Unification of Tracks `R6.5E-A + B + C` and Unconditional
Closure of All `(X₀, X₃)` and Rank-1 Torus-Stabilizer Factors
(`PiTower.Verified.GaGm3RankOneStabilizerClosure`)

## Scope (read first)

**Neither `GaGm3ZeroEstimateOnScaleStatement` nor `FrozenRound5.T_R5_five_exponentials` is proved
unconditionally here.** This module unifies the three preceding Stage-2B tracks:

* `PiTower.Verified.GaGm3IrreducibleWeightedReduction` (`108`, UFD weighted pigeonhole & complete
  `deg₀ = 0` torus-stripping reduction to irreducible `1 ≤ deg₀ Q` polynomials);
* `PiTower.Verified.GaGm3TranslationAndStabilizer` (`109`, translation equivariance, principal
  `X₀`-rigidity `l₁ = 0`, and rank-1 exponent differences under nontrivial torus stabilizers);
* `PiTower.Verified.GaGm3BigradedHilbertAndDescent` (`110`, two-variable multiplicity Bézout
  inequality `sum_le_bidegree_of_isRelPrime` for arbitrary `γ` and `(X₀, X₃)` weighted closure);

and **unconditionally discharges** ALL irreducible factors `Q ∈ ℂ[X₀, X₁, X₂, X₃]` (`1 ≤ deg₀ Q`,
`deg₁, deg₂, deg₃ ≤ N⁷`, `N ≥ 4`) that EITHER lie in the `(X₀, X₃)`-slice (`deg₁ Q = deg₂ Q = 0`)
OR have a nontrivial lattice stabilizer `gridElem a b γ τ l₁ l₂ ∈ idealStabilizer (Ideal.span {Q})`
with `(l₁, l₂) ≠ (0, 0)` (more generally, any rank-1 torus-exponent pattern).

Consequently, `GaGm3ZeroEstimateOnScaleStatement`, Waldschmidt's Five Exponentials Theorem
(`FrozenRound5.T_R5_five_exponentials`), and its pure-`π` three-value consequence reduce
unconditionally to **ONLY** irreducible polynomials `Q` satisfying:
1. `1 ≤ Q.degreeOf 0 ≤ N¹⁸`, `1 ≤ Q.degreeOf 1 + Q.degreeOf 2`, `Q.degreeOf 1, 2, 3 ≤ N⁷`,
2. `IsRelPrime Q (dW γ Q)`, AND
3. **trivial lattice stabilizer**: `∀ l₁ l₂ : ℤ, (l₁ ≠ 0 ∨ l₂ ≠ 0) →
   gridElem a b γ τ l₁ l₂ ∉ idealStabilizer (Ideal.span {Q})` (hence all `S²` lattice translates of
   `(Q)` are pairwise distinct prime ideals with pairwise relatively prime generators).

## Architecture

1. **Section 1 (`S1_JetBridgeAndX0X3Closure`):** Bridges `jetOrder` (`108`) with `JetVanish`
   (`110`) (`jetVanish_jetOrder`, `le_jetOrder_iff_jetVanish`, `jetOrder_eq_of_jetVanish_iff`) and
   closes ALL `Q.degreeOf 1 = 0 ∧ Q.degreeOf 2 = 0` polynomials in `gridJetSum` / `polyDegWeight`
   form (`x0x3_gridJetSum_le`, `x0x3_weighted_gridJetSum_le_onScale`).
2. **Section 2 (`S2_RankOneLiftAndGaugeTwist`):** Defines the rank-1 torus monomial `monomTorus v`
   and the lift `liftRankOne vp vm r F = ∑_{k ≤ r} coeffX3 k F · M_+^k · M_-^(r - k)`. Proves:
   - the exact gauge-twist commutation identity
     `dW γ (liftRankOne vp vm r F) = liftRankOne vp vm r (dW (γ * (vp 2 - vm 2)) F) - (γ * r * vm 2) • liftRankOne vp vm r F`,
   - exact forward and reverse binomial iterate identities,
   - the evaluation pullback `eval p (liftRankOne vp vm r F) = (eval p M_-)^r * eval (rankOneProjPt vp vm p) F`,
   - exact `JetVanish` and `jetOrder` equivalence (`jetVanish_liftRankOne_iff`, `jetOrder_liftRankOne`),
   - multiplicativity (`liftRankOne_mul`), exact monomial-coefficient formula (`coeff_liftRankOne`),
     exact partial-degree formulas (`degreeOf_zero_liftRankOne_eq`, `degreeOf_succ_liftRankOne_eq`),
     and irreducibility descent (`irreducible_of_irreducible_liftRankOne`).
3. **Section 3 (`S3_SupportDiffExtractionAndGridBound`):** For any irreducible `Q` with
   `1 ≤ Q.degreeOf 0`, `1 ≤ Q.degreeOf 1 + Q.degreeOf 2 + Q.degreeOf 3`, and pairwise
   `ℤ`-proportional `supportDiff`, extracts the primitive integer direction `v ∈ ℤ³ \ {0}` and
   proves `Q = liftRankOne vp vm r Q̃` with `Q̃` irreducible, `Q̃.degreeOf 1 = Q̃.degreeOf 2 = 0`,
   `Q̃.degreeOf 0 = Q.degreeOf 0`, `1 ≤ r = Q̃.degreeOf 3 ≤ Q.degreeOf 1 + Q.degreeOf 2 + Q.degreeOf 3`.
   Grouping `range S × range S` by fibers of the 2D projection `(k₁, M_+/M_-)` (each fiber of size
   `≤ S`) and applying `sum_sub_one_le_of_isRelPrime_dW` to `Q̃` (valid for ALL `γ'`, including
   `γ' = 0` when `v₃ = 0`) yields:
   `gridJetSum a b γ τ T S Q ≤ S² + S * (2 * Q.degreeOf 0 * (Q.degreeOf 1 + Q.degreeOf 2 + Q.degreeOf 3))`,
   which implies the exact `polyDegWeight` inequality for ALL `N ≥ 4`
   (`rankOne_weighted_gridJetSum_le_onScale_of_proportional_supportDiff` and
   `nontrivial_stabilizer_weighted_gridJetSum_le_onScale`).
4. **Section 4 (`S4_MasterZeroStabilizerReduction`):** Unifies `R6.5E-A + B + C` into:
   - `zero_stabilizer_translates_card_and_coprime` (`S²` distinct translates and pairwise
     `IsRelPrime` generators on all of `ℤ²`),
   - explicit C4-clean reduction `eq_zero_onScale_of_zero_stabilizer_irreducible`,
   - predicate and Five-Exponentials reductions
     `gaGm3ZeroEstimateOnScale_of_zero_stabilizer_irreducible`,
     `gaGm3ZeroEstimateOnScaleStatement_of_zero_stabilizer_irreducible`,
     `five_exponentials_of_zero_stabilizer_irreducible`, and
     `pi_three_value_of_zero_stabilizer_irreducible_at`.
5. **Section 5 (`S5_O3Witnesses`):** Four genuine O3 witnesses:
   - `o3_rankOne_stabilizer_nondegenerate_witness`: `Q = X₀ X₁ - X₂ X₃` on non-degenerate
     `π`-derived data (`LinearIndependent ℚ ![a, b, γ]`, `τ = π ∉ ℚ`), genuinely outside the
     `(X₀, X₃)`-slice, stabilized by `(0, 2)`, lifted from `X₀ X₃ - 1`, and unconditionally closed
     for all `N ≥ 4`;
   - `o3_v3_zero_rankOne_witness`: `Q = X₀ X₁ - X₂` with `v₃ = 0` (`γ' = 0` branch!) on
     non-degenerate data, stabilized by `(0, 2)` and closed for all `N ≥ 4`;
   - `o3_gauge_twist_nonzero_c_witness`: nonzero gauge shift `c = i ≠ 0` preserving exact higher
     jet order `jetOrder = 2`;
   - `o3_coeffX3_zero_ne_zero_necessary`: necessity of `coeffX3 0 Q̃ ≠ 0` in
     `irreducible_of_irreducible_liftRankOne` (`Q̃ = X₃ (X₀ - X₃)` reducible, lift `X₀ X₁ - 1`
     irreducible).

## Rule C4 of the Gate 5 audit

The four conditional/predicate wrappers whose types mention `GaGm3ZeroEstimateOnScale`,
`GaGm3ZeroEstimateOnScaleStatement`, or `FrozenRound5.T_R5_five_exponentials` are:
`gaGm3ZeroEstimateOnScale_of_zero_stabilizer_irreducible`,
`gaGm3ZeroEstimateOnScaleStatement_of_zero_stabilizer_irreducible`,
`five_exponentials_of_zero_stabilizer_irreducible`, and
`pi_three_value_of_zero_stabilizer_irreducible_at`.
Every other declaration in this module — including the explicit reduction
`eq_zero_onScale_of_zero_stabilizer_irreducible`, all gauge-twist / rank-1 / stabilizer-closure
theorems, and all O3 witnesses — is completely free of banned C4 constants.

## O5 Claims Ledger

* `first formalization` (unconditional, within this repository and pinned Mathlib): gauge-twisted
  rank-1 torus lift calculus, primitive `ℤ³` support-difference extraction, unconditional closure
  of all `(X₀, X₃)` and nontrivial-stabilizer / rank-1 irreducible factors on the Five-Exponentials
  scale, and explicit reduction `eq_zero_onScale_of_zero_stabilizer_irreducible`.
* `restatement (conditional)`: `five_exponentials_of_zero_stabilizer_irreducible` and
  `pi_three_value_of_zero_stabilizer_irreducible_at` (explicitly conditional on the single
  zero-stabilizer `1 ≤ deg₁ + deg₂` irreducible weighted multiplicity estimate).
* `routine`: bridge lemmas, monomial/degree helper lemmas, scale arithmetic, and O3 witnesses.
* Evidence class: Lean kernel. External / Human Gate: no.
-/

namespace PiTower.GaGm3RankOneStabilizerClosure

open Complex Finset
open PiTower.ZeroEstimateGaGm3TwoVar
open PiTower.GaGm3TorusAndSubgroupZeroEstimate
open PiTower.GaGm3IrreducibleWeightedReduction
open PiTower.GaGm3TranslationAndStabilizer
open PiTower.GaGm3BigradedHilbertAndDescent

/-! ## Section 1: Bridging `jetOrder` ↔ `JetVanish` and unconditional `(X₀, X₃)` weighted closure -/

section S1_JetBridgeAndX0X3Closure

open MvPolynomial

/-- `P` vanishes along `D_W` at `x` to order at least `jetOrder γ x T P`. -/
theorem jetVanish_jetOrder (γ : ℂ) (x : Fin 4 → ℂ) (T : ℕ) (P : MvPolynomial (Fin 4) ℂ) :
    JetVanish γ x (jetOrder γ x T P) P :=
  fun _ ht => eval_iterate_dW_eq_zero_of_lt_jetOrder ht

/-- Characterization of `m ≤ jetOrder γ x T P` via `JetVanish` whenever `m ≤ T`. -/
theorem le_jetOrder_iff_jetVanish {γ : ℂ} {x : Fin 4 → ℂ} {T : ℕ}
    {P : MvPolynomial (Fin 4) ℂ} {m : ℕ} (hm : m ≤ T) :
    m ≤ jetOrder γ x T P ↔ JetVanish γ x m P :=
  le_jetOrder_iff hm

/-- Characterization of maximal truncated jet order `jetOrder = T` via `JetVanish`. -/
theorem jetOrder_eq_T_iff_jetVanish (γ : ℂ) (x : Fin 4 → ℂ) (T : ℕ) (P : MvPolynomial (Fin 4) ℂ) :
    jetOrder γ x T P = T ↔ JetVanish γ x T P :=
  jetOrder_eq_T_iff γ x T P

/-- Two pairs `(γ₁, x₁, P₁)` and `(γ₂, x₂, P₂)` with equivalent `JetVanish` predicates up to `T`
have identical truncated `jetOrder` at cap `T`. -/
theorem jetOrder_eq_of_jetVanish_iff {γ₁ γ₂ : ℂ} {x₁ x₂ : Fin 4 → ℂ} {T : ℕ}
    {P₁ P₂ : MvPolynomial (Fin 4) ℂ}
    (hiff : ∀ m ≤ T, JetVanish γ₁ x₁ m P₁ ↔ JetVanish γ₂ x₂ m P₂) :
    jetOrder γ₁ x₁ T P₁ = jetOrder γ₂ x₂ T P₂ := by
  have h1 : jetOrder γ₁ x₁ T P₁ ≤ jetOrder γ₂ x₂ T P₂ := by
    rw [le_jetOrder_iff_jetVanish (jetOrder_le γ₁ x₁ T P₁)]
    exact (hiff _ (jetOrder_le γ₁ x₁ T P₁)).mp (jetVanish_jetOrder γ₁ x₁ T P₁)
  have h2 : jetOrder γ₂ x₂ T P₂ ≤ jetOrder γ₁ x₁ T P₁ := by
    rw [le_jetOrder_iff_jetVanish (jetOrder_le γ₂ x₂ T P₂)]
    exact (hiff _ (jetOrder_le γ₂ x₂ T P₂)).mpr (jetVanish_jetOrder γ₂ x₂ T P₂)
  omega

/-- Grid jet-sum bound for any nonzero polynomial in `ℂ[X₀, X₃]` (`γ ≠ 0`). -/
theorem x0x3_gridJetSum_le (a b τ : ℂ) {γ : ℂ} (hγ : γ ≠ 0) (T S : ℕ)
    {Q : MvPolynomial (Fin 4) ℂ} (hQ : Q ≠ 0) (h1 : Q.degreeOf 1 = 0) (h2 : Q.degreeOf 2 = 0) :
    gridJetSum a b γ τ T S Q ≤
      S * (2 * Q.degreeOf 0 * Q.degreeOf 3 + Q.degreeOf 0 + S * Q.degreeOf 3) :=
  sum_range_order_grid_le_of_two_var a b τ hγ hQ h1 h2
    (fun k₁ k₂ => jetOrder γ (gridPoint a b γ τ k₁ k₂) T Q)
    (fun k₁ _ k₂ _ => jetVanish_jetOrder γ (gridPoint a b γ τ k₁ k₂) T Q)

/-- **Unconditional `(X₀, X₃)` weighted closure in `gridJetSum` / `polyDegWeight` form.**
For every `γ ≠ 0`, `N ≥ 4`, and every nonzero `Q ∈ ℂ[X₀, X₃]` with `deg₃ Q ≤ N⁷`, `Q` satisfies
the exact weighted multiplicity inequality of `GaGm3IrreducibleWeightedReduction`. -/
theorem x0x3_weighted_gridJetSum_le_onScale (a b τ : ℂ) {γ : ℂ} (hγ : γ ≠ 0) {N : ℕ}
    (hN : 4 ≤ N) {Q : MvPolynomial (Fin 4) ℂ} (hQ : Q ≠ 0)
    (h1 : Q.degreeOf 1 = 0) (h2 : Q.degreeOf 2 = 0) (h3 : Q.degreeOf 3 ≤ N ^ 7) :
    8 * (N ^ 18 + 1) * (N ^ 7 + 1) * gridJetSum a b γ τ (N ^ 18) (N ^ 11) Q ≤
      polyDegWeight (N ^ 18) (N ^ 7) Q * (N ^ 18 * (N ^ 11) ^ 2) :=
  x0x3_weighted_grid_bound_onScale a b τ hγ hN hQ h1 h2 h3
    (fun k₁ k₂ => jetOrder γ (gridPoint a b γ τ k₁ k₂) (N ^ 18) Q)
    (fun k₁ _ k₂ _ => jetVanish_jetOrder γ (gridPoint a b γ τ k₁ k₂) (N ^ 18) Q)

end S1_JetBridgeAndX0X3Closure

/-! ## Section 2: Rank-1 torus lift, gauge-twisted `D_W` calculus, and irreducibility descent -/

section S2_RankOneLiftAndGaugeTwist

open MvPolynomial

/-- Pure torus monomial `X₁^{v 0} X₂^{v 1} X₃^{v 2}`. -/
noncomputable def monomTorus (v : Fin 3 → ℕ) : MvPolynomial (Fin 4) ℂ :=
  X 1 ^ v 0 * X 2 ^ v 1 * X 3 ^ v 2

/-- Exponent vector `(0, v 0, v 1, v 2) : Fin 4 →₀ ℕ` of `monomTorus v`. -/
noncomputable def torusVec (v : Fin 3 → ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![0, v 0, v 1, v 2]

/-- Combined torus exponent vector `(0, k * vp + (r - k) * vm) : Fin 4 →₀ ℕ`. -/
noncomputable def rankOneTorusExp (vp vm : Fin 3 → ℕ) (r k : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    ![0, k * vp 0 + (r - k) * vm 0, k * vp 1 + (r - k) * vm 1, k * vp 2 + (r - k) * vm 2]

@[simp] theorem rankOneTorusExp_zero (vp vm : Fin 3 → ℕ) (r k : ℕ) :
    rankOneTorusExp vp vm r k 0 = 0 := rfl

@[simp] theorem rankOneTorusExp_succ (vp vm : Fin 3 → ℕ) (r k : ℕ) (j : Fin 3) :
    rankOneTorusExp vp vm r k j.succ = k * vp j + (r - k) * vm j := by
  fin_cases j <;> rfl

theorem eval_monomTorus (v : Fin 3 → ℕ) (p : Fin 4 → ℂ) :
    eval p (monomTorus v) = p 1 ^ v 0 * p 2 ^ v 1 * p 3 ^ v 2 := by
  simp [monomTorus]

theorem eval_monomTorus_ne_zero (v : Fin 3 → ℕ) {p : Fin 4 → ℂ}
    (h1 : p 1 ≠ 0) (h2 : p 2 ≠ 0) (h3 : p 3 ≠ 0) :
    eval p (monomTorus v) ≠ 0 := by
  rw [eval_monomTorus]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)) (pow_ne_zero _ h3)

theorem monomTorus_eq_monomial (v : Fin 3 → ℕ) :
    monomTorus v = monomial (torusVec v) 1 := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_four]
  simp [monomTorus, torusVec, mul_assoc]

theorem monomTorus_pow_mul_pow_eq_monomial (vp vm : Fin 3 → ℕ) (r k : ℕ) :
    monomTorus vp ^ k * monomTorus vm ^ (r - k) = monomial (rankOneTorusExp vp vm r k) 1 := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_four]
  simp [rankOneTorusExp, monomTorus, mul_pow, ← pow_mul, pow_add]
  ring

theorem dW_X_pow_zero_of_ne (γ : ℂ) {i : Fin 4} (hd : dW γ (X i) = 0) :
    ∀ n : ℕ, dW γ (X i ^ n) = 0
  | 0 => by
    rw [pow_zero, ← MvPolynomial.C_1, dW_C]
  | n + 1 => by
    rw [pow_succ, Derivation.leibniz, hd, dW_X_pow_zero_of_ne γ hd n]
    simp

theorem dW_X3_pow (γ : ℂ) : ∀ n : ℕ,
    dW γ ((X 3 : MvPolynomial (Fin 4) ℂ) ^ n) = (-(γ * (n : ℂ))) • (X 3 ^ n)
  | 0 => by
    rw [pow_zero, ← MvPolynomial.C_1, dW_C]
    simp
  | n + 1 => by
    rw [pow_succ, Derivation.leibniz, dW_X3_pow γ n, dW_X3]
    simp only [smul_eq_mul, MvPolynomial.smul_eq_C_mul]
    push_cast
    simp only [map_neg, map_mul, map_add, map_one]
    ring

theorem dW_monomTorus (γ : ℂ) (v : Fin 3 → ℕ) :
    dW γ (monomTorus v) = (-(γ * (v 2 : ℂ))) • monomTorus v := by
  unfold monomTorus
  rw [Derivation.leibniz, Derivation.leibniz, dW_X_pow_zero_of_ne γ (dW_X1 γ),
    dW_X_pow_zero_of_ne γ (dW_X2 γ), dW_X3_pow]
  simp only [smul_eq_mul, mul_zero, MvPolynomial.smul_eq_C_mul]
  ring

theorem dW_monomTorus_pow (γ : ℂ) (v : Fin 3 → ℕ) : ∀ k : ℕ,
    dW γ (monomTorus v ^ k) = (-(γ * (k : ℂ) * (v 2 : ℂ))) • (monomTorus v ^ k)
  | 0 => by
    rw [pow_zero, ← MvPolynomial.C_1, dW_C]
    simp
  | k + 1 => by
    rw [pow_succ, Derivation.leibniz, dW_monomTorus_pow γ v k, dW_monomTorus]
    simp only [smul_eq_mul, MvPolynomial.smul_eq_C_mul]
    push_cast
    simp only [map_neg, map_mul, map_add, map_one]
    ring

theorem dW_monomTorus_mul_pow (γ : ℂ) (vp vm : Fin 3 → ℕ) (r k : ℕ) :
    dW γ (monomTorus vp ^ k * monomTorus vm ^ (r - k)) =
      (-(γ * ((k : ℂ) * (vp 2 : ℂ) + ((r - k : ℕ) : ℂ) * (vm 2 : ℂ)))) •
        (monomTorus vp ^ k * monomTorus vm ^ (r - k)) := by
  rw [Derivation.leibniz, dW_monomTorus_pow, dW_monomTorus_pow]
  simp only [smul_eq_mul, MvPolynomial.smul_eq_C_mul]
  simp only [map_neg, map_mul, map_add]
  ring

/-- Rank-1 torus lift of a polynomial `F` (truncated at `X₃`-degree `r`):
`liftRankOne vp vm r F = ∑_{k ≤ r} coeffX3 k F · M_+^k · M_-^{r - k}`. -/
noncomputable def liftRankOne (vp vm : Fin 3 → ℕ) (r : ℕ) (F : MvPolynomial (Fin 4) ℂ) :
    MvPolynomial (Fin 4) ℂ :=
  ∑ k ∈ range (r + 1), coeffX3 k F * (monomTorus vp ^ k * monomTorus vm ^ (r - k))

@[simp] theorem liftRankOne_zero (vp vm : Fin 3 → ℕ) (r : ℕ) :
    liftRankOne vp vm r 0 = 0 := by
  simp [liftRankOne]

theorem liftRankOne_add (vp vm : Fin 3 → ℕ) (r : ℕ) (F G : MvPolynomial (Fin 4) ℂ) :
    liftRankOne vp vm r (F + G) = liftRankOne vp vm r F + liftRankOne vp vm r G := by
  unfold liftRankOne
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeffX3_add, add_mul]

theorem liftRankOne_smul (vp vm : Fin 3 → ℕ) (r : ℕ) (c : ℂ) (F : MvPolynomial (Fin 4) ℂ) :
    liftRankOne vp vm r (c • F) = c • liftRankOne vp vm r F := by
  unfold liftRankOne
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeffX3_smul, smul_mul_assoc]

theorem liftRankOne_sum {κ : Type*} (vp vm : Fin 3 → ℕ) (r : ℕ) (s : Finset κ)
    (f : κ → MvPolynomial (Fin 4) ℂ) :
    liftRankOne vp vm r (∑ i ∈ s, f i) = ∑ i ∈ s, liftRankOne vp vm r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, liftRankOne_add, ih, Finset.sum_insert ha]

theorem liftRankOne_zero_deg (vp vm : Fin 3 → ℕ) {F : MvPolynomial (Fin 4) ℂ}
    (h3 : F.degreeOf 3 = 0) :
    liftRankOne vp vm 0 F = F := by
  unfold liftRankOne
  simp only [zero_add, range_one, sum_singleton, pow_zero, Nat.sub_self, mul_one]
  have h := eq_sum_coeffX3_mul_X_pow (P := F) (D := 0) (by omega)
  simpa using h.symm

/-- On `X₃`-free polynomials, `dW γ` is independent of `γ`. -/
theorem dW_eq_of_degreeOf_three_zero (γ₁ γ₂ : ℂ) {A : MvPolynomial (Fin 4) ℂ}
    (h3 : A.degreeOf 3 = 0) : dW γ₁ A = dW γ₂ A := by
  ext m
  rw [coeff_dW, coeff_dW]
  by_cases hm3 : m 3 = 0
  · simp [hm3]
  · have hA0 : A.coeff m = 0 := coeff_eq_zero_of_degreeOf_lt (i := 3) (by omega)
    simp [hA0]

/-- Action of `dW γ` on the `k`-th `X₃`-coefficient:
`coeffX3 k (dW γ F) = dW 0 (coeffX3 k F) - (γ * k) • coeffX3 k F`. -/
theorem coeffX3_dW (γ : ℂ) (k : ℕ) (F : MvPolynomial (Fin 4) ℂ) :
    coeffX3 k (dW γ F) = dW 0 (coeffX3 k F) - (γ * (k : ℂ)) • coeffX3 k F := by
  ext n
  rw [coeff_sub, coeff_smul, smul_eq_mul, coeff_coeffX3, coeff_coeffX3]
  by_cases hn3 : n 3 = 0
  · simp only [hn3, ↓reduceIte]
    rw [coeff_dW, coeff_dW, coeff_coeffX3]
    have hn03 : (n + Finsupp.single 0 1 : Fin 4 →₀ ℕ) 3 = 0 := by simp [hn3]
    simp only [hn03, ↓reduceIte, zero_mul, sub_zero]
    have h0 : (n + Finsupp.single 3 k : Fin 4 →₀ ℕ) 0 = n 0 := by simp
    have h3 : (n + Finsupp.single 3 k : Fin 4 →₀ ℕ) 3 = k := by simp [hn3]
    have hadd : n + Finsupp.single 3 k + Finsupp.single 0 1 =
        n + Finsupp.single 0 1 + Finsupp.single 3 k := by
      rw [add_assoc, add_comm (Finsupp.single 3 k), ← add_assoc]
    rw [h0, h3, hadd]
  · simp only [hn3, ↓reduceIte, mul_zero, sub_zero]
    rw [coeff_dW, coeff_coeffX3, coeff_coeffX3]
    simp [hn3]

/-- **Exact gauge-twist commutation identity:**
`dW γ (liftRankOne vp vm r F) = liftRankOne vp vm r (dW (γ * (vp 2 - vm 2)) F) - (γ * r * vm 2) • liftRankOne vp vm r F`. -/
theorem dW_liftRankOne (γ : ℂ) (vp vm : Fin 3 → ℕ) (r : ℕ) (F : MvPolynomial (Fin 4) ℂ) :
    dW γ (liftRankOne vp vm r F) =
      liftRankOne vp vm r (dW (γ * ((vp 2 : ℂ) - (vm 2 : ℂ))) F) -
        (γ * (r : ℂ) * (vm 2 : ℂ)) • liftRankOne vp vm r F := by
  unfold liftRankOne
  rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Derivation.leibniz, dW_eq_of_degreeOf_three_zero γ 0 (degreeOf_three_coeffX3 k F),
    dW_monomTorus_mul_pow, coeffX3_dW]
  have hsub : ((r - k : ℕ) : ℂ) = (r : ℂ) - (k : ℂ) := Nat.cast_sub hkr
  rw [hsub]
  simp only [smul_eq_mul, MvPolynomial.smul_eq_C_mul]
  simp only [map_neg, map_mul, map_sub, map_add]
  ring

/-- Abstract forward binomial iterate identity: if `L` is `ℂ`-linear and
`L (B F) = A (L F) + c • L F` for all `F`, then
`L (B^[t] F) = ∑_{j ≤ t} C(t, j) * c^{t - j} • A^[j] (L F)`. -/
theorem linear_iterate_gauge_fwd
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (L A B : M →ₗ[ℂ] M) (c : ℂ)
    (hcomm : ∀ F, L (B F) = A (L F) + c • L F) (F : M) :
    ∀ t : ℕ, L ((⇑B)^[t] F) =
      ∑ j ∈ range (t + 1), ((t.choose j : ℂ) * c ^ (t - j)) • ((⇑A)^[j] (L F))
  | 0 => by simp
  | t + 1 => by
    rw [Function.iterate_succ_apply', hcomm, linear_iterate_gauge_fwd L A B c hcomm F t,
      map_sum, Finset.smul_sum]
    have hA : ∀ j ∈ range (t + 1),
        A (((t.choose j : ℂ) * c ^ (t - j)) • (⇑A)^[j] (L F)) =
          ((t.choose j : ℂ) * c ^ (t - j)) • (⇑A)^[j + 1] (L F) := by
      intro j _
      rw [map_smul, Function.iterate_succ_apply']
    have hC : ∀ j ∈ range (t + 1),
        c • (((t.choose j : ℂ) * c ^ (t - j)) • (⇑A)^[j] (L F)) =
          ((t.choose j : ℂ) * c ^ (t + 1 - j)) • (⇑A)^[j] (L F) := by
      intro j hj
      have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [smul_smul, show t + 1 - j = (t - j) + 1 by omega, pow_succ]
      congr 1
      ring
    rw [Finset.sum_congr rfl hA, Finset.sum_congr rfl hC]
    set g : ℕ → M := fun j => (⇑A)^[j] (L F)
    have h1 :
        ∑ j ∈ range (t + 1), ((t.choose j : ℂ) * c ^ (t - j)) • g (j + 1) =
          (∑ k ∈ range t, ((t.choose k : ℂ) * c ^ (t - k)) • g (k + 1)) +
            ((t.choose t : ℂ) * c ^ 0) • g (t + 1) := by
      rw [Finset.sum_range_succ, Nat.sub_self]
    have h2 :
        ∑ j ∈ range (t + 1), ((t.choose j : ℂ) * c ^ (t + 1 - j)) • g j =
          ((t.choose 0 : ℂ) * c ^ (t + 1)) • g 0 +
            ∑ k ∈ range t, ((t.choose (k + 1) : ℂ) * c ^ (t - k)) • g (k + 1) := by
      rw [Finset.sum_range_succ', Nat.sub_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show t + 1 - (k + 1) = t - k by omega]
    have hrhs :
        ∑ j ∈ range (t + 1 + 1), (((t + 1).choose j : ℂ) * c ^ (t + 1 - j)) • g j =
          (((t + 1).choose 0 : ℂ) * c ^ (t + 1)) • g 0 +
            (∑ k ∈ range t, (((t + 1).choose (k + 1) : ℂ) * c ^ (t - k)) • g (k + 1)) +
              (((t + 1).choose (t + 1) : ℂ) * c ^ 0) • g (t + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.sub_self, Nat.sub_zero]
      rw [add_comm (∑ k ∈ range t, _)]
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show t + 1 - (k + 1) = t - k by omega]
    have hmid :
        (∑ k ∈ range t, ((t.choose k : ℂ) * c ^ (t - k)) • g (k + 1)) +
          (∑ k ∈ range t, ((t.choose (k + 1) : ℂ) * c ^ (t - k)) • g (k + 1)) =
        ∑ k ∈ range t, (((t + 1).choose (k + 1) : ℂ) * c ^ (t - k)) • g (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← add_smul, Nat.choose_succ_succ]
      push_cast
      congr 1
      ring
    have h0 : ((t + 1).choose 0 : ℂ) = (t.choose 0 : ℂ) := by simp
    have hlast : ((t + 1).choose (t + 1) : ℂ) = (t.choose t : ℂ) := by simp
    rw [h1, h2, hrhs, ← hmid, h0, hlast]
    abel

/-- Abstract reverse binomial iterate identity: if `L` is `ℂ`-linear and
`A (L F) = L (B F) + c • L F` for all `F`, then
`A^[t] (L F) = ∑_{j ≤ t} C(t, j) * c^{t - j} • L (B^[j] F)`. -/
theorem linear_iterate_gauge_rev
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (L A B : M →ₗ[ℂ] M) (c : ℂ)
    (hcomm : ∀ F, A (L F) = L (B F) + c • L F) (F : M) :
    ∀ t : ℕ, (⇑A)^[t] (L F) =
      ∑ j ∈ range (t + 1), ((t.choose j : ℂ) * c ^ (t - j)) • L ((⇑B)^[j] F)
  | 0 => by simp
  | t + 1 => by
    rw [Function.iterate_succ_apply', linear_iterate_gauge_rev L A B c hcomm F t, map_sum]
    have hterm : ∀ j ∈ range (t + 1),
        A (((t.choose j : ℂ) * c ^ (t - j)) • L ((⇑B)^[j] F)) =
          ((t.choose j : ℂ) * c ^ (t - j)) • L ((⇑B)^[j + 1] F) +
            ((t.choose j : ℂ) * c ^ (t + 1 - j)) • L ((⇑B)^[j] F) := by
      intro j hj
      have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [map_smul, hcomm, smul_add, Function.iterate_succ_apply', smul_smul,
        show t + 1 - j = (t - j) + 1 by omega, pow_succ]
      congr 2
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    set g : ℕ → M := fun j => L ((⇑B)^[j] F)
    have h1 :
        ∑ j ∈ range (t + 1), ((t.choose j : ℂ) * c ^ (t - j)) • g (j + 1) =
          (∑ k ∈ range t, ((t.choose k : ℂ) * c ^ (t - k)) • g (k + 1)) +
            ((t.choose t : ℂ) * c ^ 0) • g (t + 1) := by
      rw [Finset.sum_range_succ, Nat.sub_self]
    have h2 :
        ∑ j ∈ range (t + 1), ((t.choose j : ℂ) * c ^ (t + 1 - j)) • g j =
          ((t.choose 0 : ℂ) * c ^ (t + 1)) • g 0 +
            ∑ k ∈ range t, ((t.choose (k + 1) : ℂ) * c ^ (t - k)) • g (k + 1) := by
      rw [Finset.sum_range_succ', Nat.sub_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show t + 1 - (k + 1) = t - k by omega]
    have hrhs :
        ∑ j ∈ range (t + 1 + 1), (((t + 1).choose j : ℂ) * c ^ (t + 1 - j)) • g j =
          (((t + 1).choose 0 : ℂ) * c ^ (t + 1)) • g 0 +
            (∑ k ∈ range t, (((t + 1).choose (k + 1) : ℂ) * c ^ (t - k)) • g (k + 1)) +
              (((t + 1).choose (t + 1) : ℂ) * c ^ 0) • g (t + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.sub_self, Nat.sub_zero]
      rw [add_comm (∑ k ∈ range t, _)]
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show t + 1 - (k + 1) = t - k by omega]
    have hmid :
        (∑ k ∈ range t, ((t.choose k : ℂ) * c ^ (t - k)) • g (k + 1)) +
          (∑ k ∈ range t, ((t.choose (k + 1) : ℂ) * c ^ (t - k)) • g (k + 1)) =
        ∑ k ∈ range t, (((t + 1).choose (k + 1) : ℂ) * c ^ (t - k)) • g (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← add_smul, Nat.choose_succ_succ]
      push_cast
      congr 1
      ring
    have h0 : ((t + 1).choose 0 : ℂ) = (t.choose 0 : ℂ) := by simp
    have hlast : ((t + 1).choose (t + 1) : ℂ) = (t.choose t : ℂ) := by simp
    rw [h1, h2, hrhs, ← hmid, h0, hlast]
    abel

/-- `liftRankOne vp vm r` bundled as a `ℂ`-linear endomorphism. -/
noncomputable def liftRankOneLinear (vp vm : Fin 3 → ℕ) (r : ℕ) :
    MvPolynomial (Fin 4) ℂ →ₗ[ℂ] MvPolynomial (Fin 4) ℂ where
  toFun := liftRankOne vp vm r
  map_add' := liftRankOne_add vp vm r
  map_smul' := liftRankOne_smul vp vm r

/-- **Forward gauge-twisted binomial iterate formula:** expresses the lift of `(D_W')^t F` as a
triangular linear combination of `(D_W)^j (liftRankOne F)` (`j ≤ t`). -/
theorem liftRankOne_iterate_dW (γ : ℂ) (vp vm : Fin 3 → ℕ) (r : ℕ)
    (F : MvPolynomial (Fin 4) ℂ) (t : ℕ) :
    liftRankOne vp vm r ((⇑(dW (γ * ((vp 2 : ℂ) - (vm 2 : ℂ)))))^[t] F) =
      ∑ j ∈ range (t + 1),
        ((t.choose j : ℂ) * (γ * (r : ℂ) * (vm 2 : ℂ)) ^ (t - j)) •
          ((⇑(dW γ))^[j] (liftRankOne vp vm r F)) := by
  exact linear_iterate_gauge_fwd (liftRankOneLinear vp vm r) (dW γ).toLinearMap
    (dW (γ * ((vp 2 : ℂ) - (vm 2 : ℂ)))).toLinearMap (γ * (r : ℂ) * (vm 2 : ℂ))
    (fun G => by
      change liftRankOne vp vm r (dW (γ * ((vp 2 : ℂ) - (vm 2 : ℂ))) G) =
        dW γ (liftRankOne vp vm r G) + (γ * (r : ℂ) * (vm 2 : ℂ)) • liftRankOne vp vm r G
      rw [dW_liftRankOne]
      abel) F t

/-- **Reverse gauge-twisted binomial iterate formula:** expresses `(D_W)^t (liftRankOne F)` as a
triangular linear combination of lifts of `(D_W')^j F` (`j ≤ t`). -/
theorem iterate_dW_liftRankOne (γ : ℂ) (vp vm : Fin 3 → ℕ) (r : ℕ)
    (F : MvPolynomial (Fin 4) ℂ) (t : ℕ) :
    (⇑(dW γ))^[t] (liftRankOne vp vm r F) =
      ∑ j ∈ range (t + 1),
        ((t.choose j : ℂ) * (-(γ * (r : ℂ) * (vm 2 : ℂ))) ^ (t - j)) •
          liftRankOne vp vm r ((⇑(dW (γ * ((vp 2 : ℂ) - (vm 2 : ℂ)))))^[j] F) := by
  exact linear_iterate_gauge_rev (liftRankOneLinear vp vm r) (dW γ).toLinearMap
    (dW (γ * ((vp 2 : ℂ) - (vm 2 : ℂ)))).toLinearMap (-(γ * (r : ℂ) * (vm 2 : ℂ)))
    (fun G => by
      change dW γ (liftRankOne vp vm r G) =
        liftRankOne vp vm r (dW (γ * ((vp 2 : ℂ) - (vm 2 : ℂ))) G) +
          (-(γ * (r : ℂ) * (vm 2 : ℂ))) • liftRankOne vp vm r G
      rw [dW_liftRankOne, neg_smul, sub_eq_add_neg]) F t

/-- The projected 2D point `(p 0, 0, 0, M_+(p) / M_-(p))` attached to `p ∈ ℂ⁴`. -/
noncomputable def rankOneProjPt (vp vm : Fin 3 → ℕ) (p : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![p 0, 0, 0, eval p (monomTorus vp) / eval p (monomTorus vm)]

theorem eval_eq_of_degreeOf_123_zero {A : MvPolynomial (Fin 4) ℂ}
    (h1 : A.degreeOf 1 = 0) (h2 : A.degreeOf 2 = 0) (h3 : A.degreeOf 3 = 0)
    {p q : Fin 4 → ℂ} (hpq : p 0 = q 0) :
    eval p A = eval q A := by
  rw [A.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four, Fin.prod_univ_four]
  have hm1 : m 1 = 0 := Nat.le_zero.mp ((monomial_le_degreeOf 1 hm).trans h1.le)
  have hm2 : m 2 = 0 := Nat.le_zero.mp ((monomial_le_degreeOf 2 hm).trans h2.le)
  have hm3 : m 3 = 0 := Nat.le_zero.mp ((monomial_le_degreeOf 3 hm).trans h3.le)
  simp [hm1, hm2, hm3, hpq]

/-- **Evaluation pullback identity:** for `F ∈ ℂ[X₀, X₃]` of `X₃`-degree `≤ r` and any `p` with
`M_-(p) ≠ 0`, `eval p (liftRankOne vp vm r F) = (eval p M_-)^r * eval (rankOneProjPt vp vm p) F`. -/
theorem eval_liftRankOne (vp vm : Fin 3 → ℕ) (r : ℕ) {F : MvPolynomial (Fin 4) ℂ}
    (h1 : F.degreeOf 1 = 0) (h2 : F.degreeOf 2 = 0) (h3 : F.degreeOf 3 ≤ r)
    {p : Fin 4 → ℂ} (hm : eval p (monomTorus vm) ≠ 0) :
    eval p (liftRankOne vp vm r F) =
      eval p (monomTorus vm) ^ r * eval (rankOneProjPt vp vm p) F := by
  have hF := eq_sum_coeffX3_mul_X_pow (P := F) h3
  conv_rhs => rw [hF]
  rw [map_sum, Finset.mul_sum]
  unfold liftRankOne
  rw [map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hc1 : (coeffX3 k F).degreeOf 1 = 0 :=
    Nat.le_zero.mp ((degreeOf_coeffX3_le k F 1).trans h1.le)
  have hc2 : (coeffX3 k F).degreeOf 2 = 0 :=
    Nat.le_zero.mp ((degreeOf_coeffX3_le k F 2).trans h2.le)
  have hc3 : (coeffX3 k F).degreeOf 3 = 0 := degreeOf_three_coeffX3 k F
  have heq : eval p (coeffX3 k F) = eval (rankOneProjPt vp vm p) (coeffX3 k F) :=
    eval_eq_of_degreeOf_123_zero hc1 hc2 hc3 rfl
  rw [map_mul, map_mul, map_pow, map_pow, map_mul, map_pow, eval_X]
  have h3pt : rankOneProjPt vp vm p 3 = eval p (monomTorus vp) / eval p (monomTorus vm) := rfl
  rw [h3pt, heq, div_pow]
  have hpow : eval p (monomTorus vm) ^ r =
      eval p (monomTorus vm) ^ (r - k) * eval p (monomTorus vm) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkr]
  rw [hpow]
  have hk_ne : eval p (monomTorus vm) ^ k ≠ 0 := pow_ne_zero k hm
  field_simp [hk_ne]

theorem degreeOf_iterate_dW_le (γ : ℂ) (P : MvPolynomial (Fin 4) ℂ) (i : Fin 4) :
    ∀ t : ℕ, ((⇑(dW γ))^[t] P).degreeOf i ≤ P.degreeOf i
  | 0 => le_rfl
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    exact (degreeOf_dW_le γ _ i).trans (degreeOf_iterate_dW_le γ P i t)

/-- **Exact `JetVanish` equivalence under rank-1 lift (all `γ`, including `v₃ = 0`):**
at every point `p` with `M_-(p) ≠ 0`, `liftRankOne vp vm r F` vanishes to order `≥ m` along `D_W`
at `p` if and only if `F` vanishes to order `≥ m` along `D_{W, γ * v₃}` at `rankOneProjPt vp vm p`. -/
theorem jetVanish_liftRankOne_iff (γ : ℂ) (vp vm : Fin 3 → ℕ) (r : ℕ)
    {F : MvPolynomial (Fin 4) ℂ} (h1 : F.degreeOf 1 = 0) (h2 : F.degreeOf 2 = 0)
    (h3 : F.degreeOf 3 ≤ r) {p : Fin 4 → ℂ} (hm : eval p (monomTorus vm) ≠ 0) (m : ℕ) :
    JetVanish γ p m (liftRankOne vp vm r F) ↔
      JetVanish (γ * ((vp 2 : ℂ) - (vm 2 : ℂ))) (rankOneProjPt vp vm p) m F := by
  set γ' : ℂ := γ * ((vp 2 : ℂ) - (vm 2 : ℂ))
  constructor
  · intro hQ t ht
    have h1t : ((⇑(dW γ'))^[t] F).degreeOf 1 = 0 :=
      Nat.le_zero.mp ((degreeOf_iterate_dW_le γ' F 1 t).trans h1.le)
    have h2t : ((⇑(dW γ'))^[t] F).degreeOf 2 = 0 :=
      Nat.le_zero.mp ((degreeOf_iterate_dW_le γ' F 2 t).trans h2.le)
    have h3t : ((⇑(dW γ'))^[t] F).degreeOf 3 ≤ r :=
      (degreeOf_iterate_dW_le γ' F 3 t).trans h3
    have hev := eval_liftRankOne vp vm r h1t h2t h3t hm
    rw [liftRankOne_iterate_dW γ vp vm r F t, map_sum] at hev
    have hzero :
        ∑ j ∈ range (t + 1),
          eval p (((t.choose j : ℂ) * (γ * (r : ℂ) * (vm 2 : ℂ)) ^ (t - j)) •
            ((⇑(dW γ))^[j] (liftRankOne vp vm r F))) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjt : j < m := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) ht
      rw [smul_eval, hQ j hjt, mul_zero]
    rw [hzero] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero r hm)
  · intro hF t ht
    rw [iterate_dW_liftRankOne γ vp vm r F t, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjt : j < m := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) ht
    have h1j : ((⇑(dW γ'))^[j] F).degreeOf 1 = 0 :=
      Nat.le_zero.mp ((degreeOf_iterate_dW_le γ' F 1 j).trans h1.le)
    have h2j : ((⇑(dW γ'))^[j] F).degreeOf 2 = 0 :=
      Nat.le_zero.mp ((degreeOf_iterate_dW_le γ' F 2 j).trans h2.le)
    have h3j : ((⇑(dW γ'))^[j] F).degreeOf 3 ≤ r :=
      (degreeOf_iterate_dW_le γ' F 3 j).trans h3
    rw [smul_eval, eval_liftRankOne vp vm r h1j h2j h3j hm, hF j hjt, mul_zero, mul_zero]

/-- **Exact `jetOrder` equality under rank-1 lift.** -/
theorem jetOrder_liftRankOne (γ : ℂ) (vp vm : Fin 3 → ℕ) (r T : ℕ)
    {F : MvPolynomial (Fin 4) ℂ} (h1 : F.degreeOf 1 = 0) (h2 : F.degreeOf 2 = 0)
    (h3 : F.degreeOf 3 ≤ r) {p : Fin 4 → ℂ} (hm : eval p (monomTorus vm) ≠ 0) :
    jetOrder γ p T (liftRankOne vp vm r F) =
      jetOrder (γ * ((vp 2 : ℂ) - (vm 2 : ℂ))) (rankOneProjPt vp vm p) T F :=
  jetOrder_eq_of_jetVanish_iff fun m _ => jetVanish_liftRankOne_iff γ vp vm r h1 h2 h3 hm m

/-! ### Multiplicativity, exact coefficient formula, and irreducibility descent for `liftRankOne` -/

theorem coeffX3_mul_X3_pow {A : MvPolynomial (Fin 4) ℂ} (hA : A.degreeOf 3 = 0) (m k : ℕ) :
    coeffX3 k (A * (X 3 : MvPolynomial (Fin 4) ℂ) ^ m) = if m = k then A else 0 := by
  ext n
  rw [coeff_coeffX3]
  by_cases hn3 : n 3 = 0
  · simp only [hn3, ↓reduceIte]
    have hA_eq : coeffX3 m (A * (X 3 : MvPolynomial (Fin 4) ℂ) ^ m) = A := by
      ext u
      rw [coeff_coeffX3]
      by_cases hu3 : u 3 = 0
      · simp only [hu3, ↓reduceIte]
        rw [show (X 3 : MvPolynomial (Fin 4) ℂ) ^ m = monomial (Finsupp.single 3 m) 1 by
            rw [X_pow_eq_monomial],
          coeff_mul_monomial, mul_one]
      · simp only [hu3, ↓reduceIte]
        exact (coeff_eq_zero_of_degreeOf_lt (i := 3) (by omega)).symm
    have hcoef : (A * (X 3 : MvPolynomial (Fin 4) ℂ) ^ m).coeff (n + Finsupp.single 3 k) =
        if m = k then A.coeff n else 0 := by
      rw [show (X 3 : MvPolynomial (Fin 4) ℂ) ^ m = monomial (Finsupp.single 3 m) 1 by
          rw [X_pow_eq_monomial],
        coeff_mul_monomial']
      by_cases hmk : m = k
      · subst hmk
        have hle : Finsupp.single (3 : Fin 4) m ≤ n + Finsupp.single 3 m := le_add_self
        simp only [hle, ↓reduceIte, add_tsub_cancel_right, mul_one]
      · split_ifs with hle
        · have hsub3 : (n + Finsupp.single 3 k - Finsupp.single 3 m : Fin 4 →₀ ℕ) 3 ≠ 0 := by
            have hle3 : m ≤ k := by simpa [hn3] using hle 3
            simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
              Finsupp.single_eq_same, hn3, zero_add]
            omega
          rw [coeff_eq_zero_of_degreeOf_lt (i := 3) (by omega), zero_mul]
        · rfl
    rw [hcoef]
    split_ifs <;> simp
  · simp only [hn3, ↓reduceIte]
    split_ifs
    · exact (coeff_eq_zero_of_degreeOf_lt (i := 3) (by omega)).symm
    · simp

theorem liftRankOne_mul_X3_pow (vp vm : Fin 3 → ℕ) {r m : ℕ} (hm : m ≤ r)
    {A : MvPolynomial (Fin 4) ℂ} (hA : A.degreeOf 3 = 0) :
    liftRankOne vp vm r (A * (X 3 : MvPolynomial (Fin 4) ℂ) ^ m) =
      A * (monomTorus vp ^ m * monomTorus vm ^ (r - m)) := by
  unfold liftRankOne
  rw [Finset.sum_eq_single m]
  · rw [coeffX3_mul_X3_pow hA m m]; simp
  · intro k _ hkm
    rw [coeffX3_mul_X3_pow hA m k]; simp [Ne.symm hkm]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hnot

/-- **Multiplicativity of `liftRankOne`:** for `deg₃ A ≤ d₁` and `deg₃ B ≤ d₂`,
`liftRankOne vp vm (d₁ + d₂) (A * B) = liftRankOne vp vm d₁ A * liftRankOne vp vm d₂ B`. -/
theorem liftRankOne_mul (vp vm : Fin 3 → ℕ) {d₁ d₂ : ℕ} {A B : MvPolynomial (Fin 4) ℂ}
    (hA : A.degreeOf 3 ≤ d₁) (hB : B.degreeOf 3 ≤ d₂) :
    liftRankOne vp vm (d₁ + d₂) (A * B) =
      liftRankOne vp vm d₁ A * liftRankOne vp vm d₂ B := by
  have hAB : A * B =
      ∑ i ∈ range (d₁ + 1), ∑ j ∈ range (d₂ + 1),
        (coeffX3 i A * coeffX3 j B) * (X 3 : MvPolynomial (Fin 4) ℂ) ^ (i + j) := by
    conv_lhs => rw [eq_sum_coeffX3_mul_X_pow hA, eq_sum_coeffX3_mul_X_pow hB]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  rw [hAB, liftRankOne_sum]
  have hinner : ∀ i ∈ range (d₁ + 1),
      liftRankOne vp vm (d₁ + d₂)
          (∑ j ∈ range (d₂ + 1),
            (coeffX3 i A * coeffX3 j B) * (X 3 : MvPolynomial (Fin 4) ℂ) ^ (i + j)) =
        (coeffX3 i A * (monomTorus vp ^ i * monomTorus vm ^ (d₁ - i))) *
          liftRankOne vp vm d₂ B := by
    intro i hi
    have hi' : i ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [liftRankOne_sum]
    conv_rhs => unfold liftRankOne
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hdeg3 : (coeffX3 i A * coeffX3 j B).degreeOf 3 = 0 := by
      refine Nat.le_zero.mp ((degreeOf_mul_le 3 _ _).trans ?_)
      rw [degreeOf_three_coeffX3, degreeOf_three_coeffX3]
    rw [liftRankOne_mul_X3_pow vp vm (by omega) hdeg3]
    have hsub : d₁ + d₂ - (i + j) = (d₁ - i) + (d₂ - j) := by omega
    rw [hsub, pow_add, pow_add]
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
  rfl

/-- Constant-in-`X₃` coefficient is multiplicative: `coeffX3 0 (A * B) = coeffX3 0 A * coeffX3 0 B`. -/
theorem coeffX3_zero_mul (A B : MvPolynomial (Fin 4) ℂ) :
    coeffX3 0 (A * B) = coeffX3 0 A * coeffX3 0 B := by
  have hAB : A * B =
      ∑ i ∈ range (A.degreeOf 3 + 1), ∑ j ∈ range (B.degreeOf 3 + 1),
        (coeffX3 i A * coeffX3 j B) * (X 3 : MvPolynomial (Fin 4) ℂ) ^ (i + j) := by
    conv_lhs =>
      rw [eq_sum_coeffX3_mul_X_pow (P := A) le_rfl, eq_sum_coeffX3_mul_X_pow (P := B) le_rfl]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → MvPolynomial (Fin 4) ℂ),
      coeffX3 0 (∑ x ∈ s, f x) = ∑ x ∈ s, coeffX3 0 (f x) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, coeffX3_add, ih, Finset.sum_insert ha]
  rw [hAB, hsum]
  rw [Finset.sum_eq_single 0]
  · rw [hsum, Finset.sum_eq_single 0]
    · have hd : (coeffX3 0 A * coeffX3 0 B).degreeOf 3 = 0 := by
        refine Nat.le_zero.mp ((degreeOf_mul_le 3 _ _).trans ?_)
        rw [degreeOf_three_coeffX3, degreeOf_three_coeffX3]
      rw [coeffX3_mul_X3_pow hd 0 0]; simp
    · intro j _ hj
      have hd : (coeffX3 0 A * coeffX3 j B).degreeOf 3 = 0 := by
        refine Nat.le_zero.mp ((degreeOf_mul_le 3 _ _).trans ?_)
        rw [degreeOf_three_coeffX3, degreeOf_three_coeffX3]
      rw [zero_add, coeffX3_mul_X3_pow hd j 0]; simp [hj]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot
  · intro i _ hi
    rw [hsum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hd : (coeffX3 i A * coeffX3 j B).degreeOf 3 = 0 := by
      refine Nat.le_zero.mp ((degreeOf_mul_le 3 _ _).trans ?_)
      rw [degreeOf_three_coeffX3, degreeOf_three_coeffX3]
    rw [coeffX3_mul_X3_pow hd (i + j) 0]
    exact ite_eq_right_iff.mpr fun h => absurd (by omega) hi
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot

/-- Injectivity of `k ↦ rankOneTorusExp vp vm r k` on `{0, …, r}` when `vp` and `vm` have disjoint
supports and are not both zero. -/
theorem rankOneTorusExp_inj {vp vm : Fin 3 → ℕ}
    (hdisj : ∀ j : Fin 3, vp j = 0 ∨ vm j = 0)
    (hne : ∃ j : Fin 3, 0 < vp j ∨ 0 < vm j)
    {r k₁ k₂ : ℕ} (hk₁ : k₁ ≤ r) (hk₂ : k₂ ≤ r)
    (heq : rankOneTorusExp vp vm r k₁ = rankOneTorusExp vp vm r k₂) : k₁ = k₂ := by
  obtain ⟨j, hj⟩ := hne
  have hval := congrArg (fun f : Fin 4 →₀ ℕ => f j.succ) heq
  simp only [rankOneTorusExp_succ] at hval
  rcases hdisj j with hvp | hvm
  · rw [hvp] at hval hj
    have hvm_pos : 0 < vm j := hj.resolve_left (by omega)
    simp only [mul_zero, zero_add] at hval
    have hsub : r - k₁ = r - k₂ := Nat.eq_of_mul_eq_mul_right hvm_pos hval
    omega
  · rw [hvm] at hval hj
    have hvp_pos : 0 < vp j := hj.resolve_right (by omega)
    simp only [mul_zero, add_zero] at hval
    exact Nat.eq_of_mul_eq_mul_right hvp_pos hval

theorem degreeOf_monomial_le' (i : Fin 4) (m : Fin 4 →₀ ℕ) (c : ℂ) :
    (monomial m c).degreeOf i ≤ m i := by
  rw [degreeOf_le_iff]
  intro n hn
  rw [mem_support_iff, coeff_monomial] at hn
  by_cases h : m = n
  · rw [h]
  · simp [h] at hn

/-- Exact monomial evaluation of `liftRankOne vp vm r` on `single 0 a + single 3 b` (`b ≤ r`). -/
theorem liftRankOne_monomial_x0x3 (vp vm : Fin 3 → ℕ) {r a b : ℕ} (hb : b ≤ r) (c : ℂ) :
    liftRankOne vp vm r (monomial (Finsupp.single 0 a + Finsupp.single 3 b) c) =
      monomial (Finsupp.single 0 a + rankOneTorusExp vp vm r b) c := by
  have hfact : monomial (Finsupp.single (0 : Fin 4) a + Finsupp.single 3 b) c =
      monomial (Finsupp.single 0 a) c * (X 3 : MvPolynomial (Fin 4) ℂ) ^ b := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  have hdeg : (monomial (Finsupp.single (0 : Fin 4) a) c).degreeOf 3 = 0 := by
    refine Nat.le_zero.mp ((degreeOf_monomial_le' 3 _ _).trans ?_)
    simp
  rw [hfact, liftRankOne_mul_X3_pow vp vm hb hdeg, monomTorus_pow_mul_pow_eq_monomial,
    monomial_mul_monomial, mul_one]

/-- Every monomial in `support` of a `ℂ[X₀, X₃]` polynomial has the form `single 0 (m 0) + single 3 (m 3)`. -/
theorem eq_single_zero_add_single_three {m : Fin 4 →₀ ℕ} (h1 : m 1 = 0) (h2 : m 2 = 0) :
    m = Finsupp.single 0 (m 0) + Finsupp.single 3 (m 3) := by
  ext i
  fin_cases i <;> simp [h1, h2]

theorem liftRankOne_eq_sum_support (vp vm : Fin 3 → ℕ) {r : ℕ} {A : MvPolynomial (Fin 4) ℂ}
    (h1 : A.degreeOf 1 = 0) (h2 : A.degreeOf 2 = 0) (h3 : A.degreeOf 3 ≤ r) :
    liftRankOne vp vm r A =
      ∑ m ∈ A.support, monomial (Finsupp.single 0 (m 0) + rankOneTorusExp vp vm r (m 3)) (A.coeff m) := by
  conv_lhs => rw [A.as_sum, liftRankOne_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 : m 1 = 0 := Nat.le_zero.mp ((monomial_le_degreeOf 1 hm).trans h1.le)
  have hm2 : m 2 = 0 := Nat.le_zero.mp ((monomial_le_degreeOf 2 hm).trans h2.le)
  have hm3 : m 3 ≤ r := (monomial_le_degreeOf 3 hm).trans h3
  have hmeq : m = Finsupp.single 0 (m 0) + Finsupp.single 3 (m 3) :=
    eq_single_zero_add_single_three hm1 hm2
  calc liftRankOne vp vm r (monomial m (A.coeff m))
      = liftRankOne vp vm r (monomial (Finsupp.single 0 (m 0) + Finsupp.single 3 (m 3)) (A.coeff m)) := by
          rw [← hmeq]
    _ = monomial (Finsupp.single 0 (m 0) + rankOneTorusExp vp vm r (m 3)) (A.coeff m) :=
          liftRankOne_monomial_x0x3 vp vm hm3 (A.coeff m)

/-- **Exact monomial-coefficient identity for `liftRankOne`:** for `A ∈ ℂ[X₀, X₃]` with
`deg₃ A ≤ r`, the coefficients of `liftRankOne vp vm r A` at `single 0 a + rankOneTorusExp vp vm r b`
(`b ≤ r`) are literally `A.coeff (single 0 a + single 3 b)`, and all other coefficients vanish. -/
theorem coeff_liftRankOne_eq {vp vm : Fin 3 → ℕ}
    (hdisj : ∀ j : Fin 3, vp j = 0 ∨ vm j = 0)
    (hne : ∃ j : Fin 3, 0 < vp j ∨ 0 < vm j)
    {r : ℕ} {A : MvPolynomial (Fin 4) ℂ}
    (h1 : A.degreeOf 1 = 0) (h2 : A.degreeOf 2 = 0) (h3 : A.degreeOf 3 ≤ r)
    (a : ℕ) {b : ℕ} (hb : b ≤ r) :
    (liftRankOne vp vm r A).coeff (Finsupp.single 0 a + rankOneTorusExp vp vm r b) =
      A.coeff (Finsupp.single 0 a + Finsupp.single 3 b) := by
  rw [liftRankOne_eq_sum_support vp vm h1 h2 h3, coeff_sum]
  have hkey : ∀ m ∈ A.support,
      Finsupp.single 0 (m 0) + rankOneTorusExp vp vm r (m 3) =
          Finsupp.single 0 a + rankOneTorusExp vp vm r b ↔
        m = Finsupp.single 0 a + Finsupp.single 3 b := by
    intro m hm
    have hm1 : m 1 = 0 := Nat.le_zero.mp ((monomial_le_degreeOf 1 hm).trans h1.le)
    have hm2 : m 2 = 0 := Nat.le_zero.mp ((monomial_le_degreeOf 2 hm).trans h2.le)
    have hm3 : m 3 ≤ r := (monomial_le_degreeOf 3 hm).trans h3
    constructor
    · intro h
      have h0 : m 0 = a := by
        have := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
        simpa using this
      have htor : rankOneTorusExp vp vm r (m 3) = rankOneTorusExp vp vm r b := by
        ext i
        fin_cases i
        · rfl
        · have := congrArg (fun f : Fin 4 →₀ ℕ => f 1) h; simpa using this
        · have := congrArg (fun f : Fin 4 →₀ ℕ => f 2) h; simpa using this
        · have := congrArg (fun f : Fin 4 →₀ ℕ => f 3) h; simpa using this
      have h3eq : m 3 = b := rankOneTorusExp_inj hdisj hne hm3 hb htor
      rw [eq_single_zero_add_single_three hm1 hm2, h0, h3eq]
    · rintro rfl
      simp
  by_cases hmem : Finsupp.single 0 a + Finsupp.single 3 b ∈ A.support
  · rw [Finset.sum_eq_single (Finsupp.single 0 a + Finsupp.single 3 b)]
    · simp
    · intro m hm hne'
      rw [coeff_monomial]; simp [(hkey m hm).not.mpr hne']
    · intro hnot
      exact absurd hmem hnot
  · rw [notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hne' : m ≠ Finsupp.single 0 a + Finsupp.single 3 b := fun h => hmem (h ▸ hm)
    rw [coeff_monomial]; simp [(hkey m hm).not.mpr hne']

/-- Every nonzero polynomial has a support element achieving `degreeOf i`. -/
theorem exists_mem_support_degreeOf {P : MvPolynomial (Fin 4) ℂ} (hP : P ≠ 0) (i : Fin 4) :
    ∃ m ∈ P.support, m i = P.degreeOf i := by
  rcases Nat.eq_zero_or_pos (P.degreeOf i) with h0 | hpos
  · obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hP
    have hle : m i ≤ 0 := h0 ▸ monomial_le_degreeOf i hm
    exact ⟨m, hm, by omega⟩
  · by_contra hall
    push Not at hall
    have hlt : P.degreeOf i < P.degreeOf i := by
      rw [degreeOf_lt_iff hpos]
      intro m hm
      have hle := monomial_le_degreeOf i hm
      have hne := hall m hm
      omega
    exact lt_irrefl _ hlt

theorem degreeOf_liftRankOne_le_zero (vp vm : Fin 3 → ℕ) (r : ℕ)
    {A : MvPolynomial (Fin 4) ℂ} (h1 : A.degreeOf 1 = 0) (h2 : A.degreeOf 2 = 0)
    (h3 : A.degreeOf 3 ≤ r) :
    (liftRankOne vp vm r A).degreeOf 0 ≤ A.degreeOf 0 := by
  rw [liftRankOne_eq_sum_support vp vm h1 h2 h3]
  refine (degreeOf_sum_le 0 _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (degreeOf_monomial_le' 0 _ _).trans ?_
  simpa using monomial_le_degreeOf 0 hm

/-- Exact `X₀`-degree preservation under `liftRankOne`. -/
theorem degreeOf_zero_liftRankOne_eq {vp vm : Fin 3 → ℕ}
    (hdisj : ∀ j : Fin 3, vp j = 0 ∨ vm j = 0)
    (hne : ∃ j : Fin 3, 0 < vp j ∨ 0 < vm j)
    {r : ℕ} {A : MvPolynomial (Fin 4) ℂ}
    (h1 : A.degreeOf 1 = 0) (h2 : A.degreeOf 2 = 0) (h3 : A.degreeOf 3 ≤ r) :
    (liftRankOne vp vm r A).degreeOf 0 = A.degreeOf 0 := by
  by_cases hA : A = 0
  · simp [hA]
  · refine le_antisymm (degreeOf_liftRankOne_le_zero vp vm r h1 h2 h3) ?_
    obtain ⟨m, hm, hm0⟩ := exists_mem_support_degreeOf hA 0
    have hm1 : m 1 = 0 := Nat.le_zero.mp ((monomial_le_degreeOf 1 hm).trans h1.le)
    have hm2 : m 2 = 0 := Nat.le_zero.mp ((monomial_le_degreeOf 2 hm).trans h2.le)
    have hm3 : m 3 ≤ r := (monomial_le_degreeOf 3 hm).trans h3
    have hcoeff : (liftRankOne vp vm r A).coeff
        (Finsupp.single 0 (m 0) + rankOneTorusExp vp vm r (m 3)) ≠ 0 := by
      rw [coeff_liftRankOne_eq hdisj hne h1 h2 h3 (m 0) hm3,
        ← eq_single_zero_add_single_three hm1 hm2]
      exact mem_support_iff.mp hm
    have hle := monomial_le_degreeOf 0 (mem_support_iff.mpr hcoeff)
    simpa [hm0] using hle

/-- Exact torus partial degrees of `liftRankOne vp vm (A.degreeOf 3) A`:
`(liftRankOne vp vm (A.degreeOf 3) A).degreeOf j.succ = A.degreeOf 3 * (vp j + vm j)`
whenever `A ≠ 0`, `A ∈ ℂ[X₀, X₃]`, `coeffX3 0 A ≠ 0`, and `vp, vm` are disjointly supported and
not both zero. -/
theorem degreeOf_succ_liftRankOne_eq {vp vm : Fin 3 → ℕ}
    (hdisj : ∀ j : Fin 3, vp j = 0 ∨ vm j = 0)
    (hne : ∃ j : Fin 3, 0 < vp j ∨ 0 < vm j)
    {A : MvPolynomial (Fin 4) ℂ} (hA : A ≠ 0)
    (h1 : A.degreeOf 1 = 0) (h2 : A.degreeOf 2 = 0) (hc0 : coeffX3 0 A ≠ 0) (j : Fin 3) :
    (liftRankOne vp vm (A.degreeOf 3) A).degreeOf j.succ = A.degreeOf 3 * (vp j + vm j) := by
  set d := A.degreeOf 3
  refine le_antisymm ?_ ?_
  · rw [liftRankOne_eq_sum_support vp vm h1 h2 (le_rfl : A.degreeOf 3 ≤ d)]
    refine (degreeOf_sum_le j.succ _ _).trans (Finset.sup_le fun m hm => ?_)
    have hm3 : m 3 ≤ d := monomial_le_degreeOf 3 hm
    refine (degreeOf_monomial_le' j.succ _ _).trans ?_
    have h0ne : (0 : Fin 4) ≠ j.succ := (Fin.succ_ne_zero j).symm
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne h0ne.symm,
      rankOneTorusExp_succ, zero_add]
    rcases hdisj j with hvp | hvm
    · rw [hvp]
      simp only [mul_zero, zero_add]
      exact Nat.mul_le_mul_right _ (Nat.sub_le d (m 3))
    · rw [hvm]
      simp only [mul_zero, add_zero]
      exact Nat.mul_le_mul_right _ hm3
  · rcases hdisj j with hvp | hvm
    · rw [hvp, zero_add]
      obtain ⟨n, hn⟩ := MvPolynomial.ne_zero_iff.mp hc0
      rw [coeff_coeffX3] at hn
      have hn3 : n 3 = 0 := by
        by_contra h3'
        simp [h3'] at hn
      simp only [hn3, ↓reduceIte, Finsupp.single_zero, add_zero] at hn
      have hn_mem : n ∈ A.support := mem_support_iff.mpr hn
      have hn1 : n 1 = 0 := Nat.le_zero.mp ((monomial_le_degreeOf 1 hn_mem).trans h1.le)
      have hn2 : n 2 = 0 := Nat.le_zero.mp ((monomial_le_degreeOf 2 hn_mem).trans h2.le)
      have hcoeff : (liftRankOne vp vm d A).coeff
          (Finsupp.single 0 (n 0) + rankOneTorusExp vp vm d 0) ≠ 0 := by
        rw [coeff_liftRankOne_eq hdisj hne h1 h2 le_rfl (n 0) (Nat.zero_le d)]
        have hneq : Finsupp.single 0 (n 0) + Finsupp.single 3 0 = n := by
          rw [← hn3]
          exact (eq_single_zero_add_single_three hn1 hn2).symm
        rw [hneq]
        exact hn
      have hle := monomial_le_degreeOf j.succ (mem_support_iff.mpr hcoeff)
      have h0ne : (0 : Fin 4) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simpa [Finsupp.single_eq_of_ne h0ne.symm, hvp] using hle
    · rw [hvm, add_zero]
      obtain ⟨m, hm, hm3⟩ := exists_mem_support_degreeOf hA 3
      have hm1 : m 1 = 0 := Nat.le_zero.mp ((monomial_le_degreeOf 1 hm).trans h1.le)
      have hm2 : m 2 = 0 := Nat.le_zero.mp ((monomial_le_degreeOf 2 hm).trans h2.le)
      have hcoeff : (liftRankOne vp vm d A).coeff
          (Finsupp.single 0 (m 0) + rankOneTorusExp vp vm d d) ≠ 0 := by
        rw [coeff_liftRankOne_eq hdisj hne h1 h2 le_rfl (m 0) le_rfl, ← hm3,
          ← eq_single_zero_add_single_three hm1 hm2]
        exact mem_support_iff.mp hm
      have hle := monomial_le_degreeOf j.succ (mem_support_iff.mpr hcoeff)
      have h0ne : (0 : Fin 4) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simpa [Finsupp.single_eq_of_ne h0ne.symm, hvm] using hle

/-- If `liftRankOne vp vm (A.degreeOf 3) A` is a unit (with `A ∈ ℂ[X₀, X₃]`, `coeffX3 0 A ≠ 0`,
and `vp, vm` disjointly supported and not both zero), then `A` is a unit. -/
theorem isUnit_of_isUnit_liftRankOne {vp vm : Fin 3 → ℕ}
    (hdisj : ∀ j : Fin 3, vp j = 0 ∨ vm j = 0)
    (hne : ∃ j : Fin 3, 0 < vp j ∨ 0 < vm j)
    {A : MvPolynomial (Fin 4) ℂ} (h1 : A.degreeOf 1 = 0) (h2 : A.degreeOf 2 = 0)
    (hc0 : coeffX3 0 A ≠ 0) (hu : IsUnit (liftRankOne vp vm (A.degreeOf 3) A)) :
    IsUnit A := by
  have hA : A ≠ 0 := by
    intro h0
    rw [h0, coeffX3_zero] at hc0
    exact hc0 rfl
  obtain ⟨j, hj⟩ := hne
  have hdeg := degreeOf_succ_liftRankOne_eq hdisj ⟨j, hj⟩ hA h1 h2 hc0 j
  have h0 : (liftRankOne vp vm (A.degreeOf 3) A).degreeOf j.succ = 0 :=
    degreeOf_eq_zero_of_isUnit hu j.succ
  rw [h0] at hdeg
  have hpos : 0 < vp j + vm j := by omega
  have hd3 : A.degreeOf 3 = 0 := by
    rcases Nat.mul_eq_zero.mp hdeg.symm with h | h
    · exact h
    · omega
  rw [hd3, liftRankOne_zero_deg vp vm hd3] at hu
  exact hu

/-- **Irreducibility descent for `liftRankOne`:** if `liftRankOne vp vm (Q̃.degreeOf 3) Q̃` is
irreducible, `Q̃ ∈ ℂ[X₀, X₃]`, `coeffX3 0 Q̃ ≠ 0`, and `vp, vm` are disjointly supported and not
both zero, then `Q̃` is irreducible in `ℂ[X₀, X₁, X₂, X₃]`. -/
theorem irreducible_of_irreducible_liftRankOne {vp vm : Fin 3 → ℕ}
    (hdisj : ∀ j : Fin 3, vp j = 0 ∨ vm j = 0)
    (hne : ∃ j : Fin 3, 0 < vp j ∨ 0 < vm j)
    {Qtilde : MvPolynomial (Fin 4) ℂ}
    (h1 : Qtilde.degreeOf 1 = 0) (h2 : Qtilde.degreeOf 2 = 0) (hc0 : coeffX3 0 Qtilde ≠ 0)
    (hirr : Irreducible (liftRankOne vp vm (Qtilde.degreeOf 3) Qtilde)) :
    Irreducible Qtilde := by
  have hQne : Qtilde ≠ 0 := by
    intro h0
    rw [h0, coeffX3_zero] at hc0
    exact hc0 rfl
  refine ⟨?_, ?_⟩
  · intro hu
    have hd3 : Qtilde.degreeOf 3 = 0 := degreeOf_eq_zero_of_isUnit hu 3
    rw [hd3, liftRankOne_zero_deg vp vm hd3] at hirr
    exact hirr.not_isUnit hu
  · intro A B hAB
    have hAne : A ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hAB
      exact hQne hAB
    have hBne : B ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hAB
      exact hQne hAB
    have hd1 : A.degreeOf 1 + B.degreeOf 1 = 0 := by
      rw [← degreeOf_mul_eq hAne hBne, ← hAB, h1]
    have hd2 : A.degreeOf 2 + B.degreeOf 2 = 0 := by
      rw [← degreeOf_mul_eq hAne hBne, ← hAB, h2]
    have hd3 : A.degreeOf 3 + B.degreeOf 3 = Qtilde.degreeOf 3 := by
      rw [← degreeOf_mul_eq hAne hBne, ← hAB]
    have hA1 : A.degreeOf 1 = 0 := by omega
    have hB1 : B.degreeOf 1 = 0 := by omega
    have hA2 : A.degreeOf 2 = 0 := by omega
    have hB2 : B.degreeOf 2 = 0 := by omega
    have hc0_mul : coeffX3 0 A * coeffX3 0 B ≠ 0 := by
      rw [← coeffX3_zero_mul, ← hAB]
      exact hc0
    have hcA : coeffX3 0 A ≠ 0 := left_ne_zero_of_mul hc0_mul
    have hcB : coeffX3 0 B ≠ 0 := right_ne_zero_of_mul hc0_mul
    have hlift : liftRankOne vp vm (Qtilde.degreeOf 3) Qtilde =
        liftRankOne vp vm (A.degreeOf 3) A * liftRankOne vp vm (B.degreeOf 3) B := by
      rw [← hd3, hAB, liftRankOne_mul vp vm le_rfl le_rfl]
    rcases hirr.isUnit_or_isUnit hlift with huA | huB
    · exact Or.inl (isUnit_of_isUnit_liftRankOne hdisj hne hA1 hA2 hcA huA)
    · exact Or.inr (isUnit_of_isUnit_liftRankOne hdisj hne hB1 hB2 hcB huB)

end S2_RankOneLiftAndGaugeTwist

/-! ## Section 3: Primitive `ℤ³` direction extraction and full grid multiplicity bound -/

section S3_SupportDiffExtractionAndGridBound

open MvPolynomial

/-- If `Q` is irreducible and involves `X₀`, then no torus variable `X 1, X 2, X 3` divides `Q`;
equivalently, for each `j : Fin 3`, some monomial in `Q.support` has `j.succ`-exponent `0`. -/
theorem exists_mem_support_coord_eq_zero_of_irreducible_posX0 {Q : MvPolynomial (Fin 4) ℂ}
    (hQ : Irreducible Q) (h0 : 1 ≤ Q.degreeOf 0) (j : Fin 3) :
    ∃ m ∈ Q.support, m j.succ = 0 := by
  by_contra hall
  push Not at hall
  set R : MvPolynomial (Fin 4) ℂ :=
    ∑ m ∈ Q.support, monomial (m - Finsupp.single j.succ 1) (Q.coeff m)
  have hQeq : Q = X j.succ * R := by
    conv_lhs => rw [Q.as_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hpos : 1 ≤ m j.succ := Nat.pos_of_ne_zero (hall m hm)
    rw [X, monomial_mul_monomial, one_mul]
    refine congrArg (fun e => monomial e (Q.coeff m)) ?_
    ext i
    by_cases hi : i = j.succ
    · subst hi
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same]
      omega
    · have hzero : (Finsupp.single j.succ (1 : ℕ)) i = 0 :=
        Finsupp.single_eq_of_ne hi
      simp [hzero]
  have hRne : R ≠ 0 := by
    intro hR0
    rw [hR0, mul_zero] at hQeq
    exact hQ.ne_zero hQeq
  rcases hQ.isUnit_or_isUnit hQeq with huX | huR
  · have := eval_ne_zero_of_isUnit huX (fun _ => 0)
    simp at this
  · have hR0 : R.degreeOf 0 = 0 := degreeOf_eq_zero_of_isUnit huR 0
    have hX0 : (X j.succ : MvPolynomial (Fin 4) ℂ).degreeOf 0 = 0 :=
      degreeOf_X_of_ne (Fin.succ_ne_zero j).symm
    have hd : Q.degreeOf 0 = 0 := by
      rw [hQeq, degreeOf_mul_eq (X_ne_zero _) hRne, hX0, hR0]
    omega

/-- If `Q` is irreducible with `1 ≤ deg₀ Q` and `1 ≤ deg₁ Q + deg₂ Q + deg₃ Q`, then `Q.support`
contains two monomials with nonzero torus exponent difference `supportDiff m₁ m₀ ≠ 0`. -/
theorem exists_supportDiff_ne_zero {Q : MvPolynomial (Fin 4) ℂ}
    (hQ : Irreducible Q) (h0 : 1 ≤ Q.degreeOf 0)
    (htor : 1 ≤ Q.degreeOf 1 + Q.degreeOf 2 + Q.degreeOf 3) :
    ∃ m₀ ∈ Q.support, ∃ m₁ ∈ Q.support, supportDiff m₁ m₀ ≠ 0 := by
  have hex_j : ∃ j : Fin 3, 1 ≤ Q.degreeOf j.succ := by
    by_contra h
    push Not at h
    have h1 : Q.degreeOf 1 = 0 := by have := h 0; simpa using this
    have h2 : Q.degreeOf 2 = 0 := by have := h 1; simpa using this
    have h3 : Q.degreeOf 3 = 0 := by have := h 2; simpa using this
    omega
  obtain ⟨j, hj⟩ := hex_j
  obtain ⟨m₁, hm₁, hdeg₁⟩ := exists_mem_support_degreeOf hQ.ne_zero j.succ
  obtain ⟨m₀, hm₀, hm₀0⟩ := exists_mem_support_coord_eq_zero_of_irreducible_posX0 hQ h0 j
  refine ⟨m₀, hm₀, m₁, hm₁, ?_⟩
  intro hzero
  have hval := congrFun hzero j
  simp only [supportDiff, Pi.zero_apply, hm₀0, hdeg₁, Nat.cast_zero, sub_zero] at hval
  have : Q.degreeOf j.succ = 0 := by exact_mod_cast hval
  omega

/-- Every nonzero vector `w : Fin 3 → ℤ` is a positive natural multiple of a primitive integer
vector `v : Fin 3 → ℤ` (no common divisor `d > 1` divides all three `|v j|`). -/
theorem exists_primitive_int_dir {w : Fin 3 → ℤ} (hw : w ≠ 0) :
    ∃ (g : ℕ) (v : Fin 3 → ℤ), 0 < g ∧ v ≠ 0 ∧
      w = (g : ℤ) • v ∧
      (∀ d : ℕ, d ∣ (v 0).natAbs → d ∣ (v 1).natAbs → d ∣ (v 2).natAbs → d = 1) := by
  set g : ℕ := Nat.gcd (w 0).natAbs (Nat.gcd (w 1).natAbs (w 2).natAbs)
  have hg_pos : 0 < g := by
    by_contra hg0
    have hge : g = 0 := by omega
    have h0 : (w 0).natAbs = 0 := (Nat.gcd_eq_zero_iff.mp hge).1
    have h12 : Nat.gcd (w 1).natAbs (w 2).natAbs = 0 := (Nat.gcd_eq_zero_iff.mp hge).2
    have h1 : (w 1).natAbs = 0 := (Nat.gcd_eq_zero_iff.mp h12).1
    have h2 : (w 2).natAbs = 0 := (Nat.gcd_eq_zero_iff.mp h12).2
    apply hw
    funext j
    fin_cases j
    · exact Int.natAbs_eq_zero.mp h0
    · exact Int.natAbs_eq_zero.mp h1
    · exact Int.natAbs_eq_zero.mp h2
  have hdvd : ∀ j : Fin 3, (g : ℤ) ∣ w j := by
    intro j
    have hnat : g ∣ (w j).natAbs := by
      fin_cases j
      · exact Nat.gcd_dvd_left _ _
      · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
      · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
    exact Int.natCast_dvd.mpr hnat
  set v : Fin 3 → ℤ := fun j => w j / (g : ℤ)
  have hwgv : w = (g : ℤ) • v := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, v]
    exact (Int.mul_ediv_cancel' (hdvd j)).symm
  have hv_ne : v ≠ 0 := by
    intro hv0
    rw [hv0, smul_zero] at hwgv
    exact hw hwgv
  refine ⟨g, v, hg_pos, hv_ne, hwgv, fun d hd0 hd1 hd2 => ?_⟩
  have hgd_dvd : ∀ j : Fin 3, g * d ∣ (w j).natAbs := by
    intro j
    have hwj : (w j).natAbs = g * (v j).natAbs := by
      have := congrFun hwgv j
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [this, Int.natAbs_mul, Int.natAbs_natCast]
    rw [hwj]
    fin_cases j
    · exact Nat.mul_dvd_mul_left g hd0
    · exact Nat.mul_dvd_mul_left g hd1
    · exact Nat.mul_dvd_mul_left g hd2
  have hgd_g : g * d ∣ g :=
    Nat.dvd_gcd (hgd_dvd 0) (Nat.dvd_gcd (hgd_dvd 1) (hgd_dvd 2))
  have hd_one : d ∣ 1 := by
    have h1 : g * d ∣ g * 1 := by simpa using hgd_g
    exact (Nat.mul_dvd_mul_iff_left hg_pos).mp h1
  exact Nat.dvd_one.mp hd_one

/-- If `v : Fin 3 → ℤ` is primitive and `r • u = r' • v` with `r ≠ 0`, then `u` is an integer
multiple of `v`. -/
theorem exists_int_smul_of_primitive {v u : Fin 3 → ℤ}
    (hprim : ∀ d : ℕ, d ∣ (v 0).natAbs → d ∣ (v 1).natAbs → d ∣ (v 2).natAbs → d = 1)
    {r r' : ℤ} (hr : r ≠ 0) (heq : r • u = r' • v) :
    ∃ c : ℤ, u = c • v := by
  set d₀ : ℕ := Nat.gcd r.natAbs r'.natAbs
  have hr_pos : 0 < r.natAbs := Int.natAbs_pos.mpr hr
  have hd₀_pos : 0 < d₀ := Nat.gcd_pos_of_pos_left _ hr_pos
  set a : ℕ := r.natAbs / d₀
  set b : ℕ := r'.natAbs / d₀
  have hra : d₀ * a = r.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hrb : d₀ * b = r'.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hd₀_pos
  have ha_dvd : ∀ j : Fin 3, a ∣ (v j).natAbs := by
    intro j
    have hval := congrFun heq j
    simp only [Pi.smul_apply, smul_eq_mul] at hval
    have hmul : r.natAbs * (u j).natAbs = r'.natAbs * (v j).natAbs := by
      rw [← Int.natAbs_mul, ← Int.natAbs_mul, hval]
    have hdvd1 : d₀ * a ∣ d₀ * (b * (v j).natAbs) := by
      refine ⟨(u j).natAbs, ?_⟩
      rw [hra, ← mul_assoc, hrb, hmul]
    have hdvd2 : a ∣ b * (v j).natAbs := (Nat.mul_dvd_mul_iff_left hd₀_pos).mp hdvd1
    exact hcop.dvd_of_dvd_mul_left hdvd2
  have ha1 : a = 1 := hprim a (ha_dvd 0) (ha_dvd 1) (ha_dvd 2)
  have hdvd_nat : r.natAbs ∣ r'.natAbs := by
    rw [← hra, ha1, mul_one]
    exact Nat.gcd_dvd_right _ _
  have hdvd_int : r ∣ r' := Int.natAbs_dvd_natAbs.mp hdvd_nat
  obtain ⟨c, hc⟩ := hdvd_int
  refine ⟨c, ?_⟩
  funext j
  have hval := congrFun heq j
  simp only [Pi.smul_apply, smul_eq_mul] at hval ⊢
  rw [hc, mul_assoc] at hval
  exact mul_left_cancel₀ hr hval

/-- **Rank-1 lift extraction from proportional support differences:** every irreducible `Q` with
`1 ≤ deg₀ Q`, `1 ≤ deg₁ Q + deg₂ Q + deg₃ Q`, and pairwise `ℤ`-proportional `supportDiff` is
an exact `liftRankOne vp vm r Q̃` with `Q̃ ∈ ℂ[X₀, X₃]` irreducible, `Q̃.degreeOf 0 = Q.degreeOf 0`,
and `1 ≤ r = Q̃.degreeOf 3 ≤ Q.degreeOf 1 + Q.degreeOf 2 + Q.degreeOf 3`. -/
theorem exists_liftRankOne_of_proportional_supportDiff {Q : MvPolynomial (Fin 4) ℂ}
    (hQ : Irreducible Q) (h0 : 1 ≤ Q.degreeOf 0)
    (htor : 1 ≤ Q.degreeOf 1 + Q.degreeOf 2 + Q.degreeOf 3)
    (hprop : ∀ m₁ ∈ Q.support, ∀ m₂ ∈ Q.support, ∀ m₃ ∈ Q.support, ∀ m₄ ∈ Q.support,
      ∃ r r' : ℤ, (r ≠ 0 ∨ r' ≠ 0) ∧ r • supportDiff m₁ m₂ = r' • supportDiff m₃ m₄) :
    ∃ (vp vm : Fin 3 → ℕ) (r : ℕ) (Qtilde : MvPolynomial (Fin 4) ℂ),
      (∀ j : Fin 3, vp j = 0 ∨ vm j = 0) ∧
      (∃ j : Fin 3, 0 < vp j ∨ 0 < vm j) ∧
      1 ≤ r ∧
      Irreducible Qtilde ∧
      Qtilde.degreeOf 0 = Q.degreeOf 0 ∧
      Qtilde.degreeOf 1 = 0 ∧
      Qtilde.degreeOf 2 = 0 ∧
      Qtilde.degreeOf 3 = r ∧
      r ≤ Q.degreeOf 1 + Q.degreeOf 2 + Q.degreeOf 3 ∧
      Q = liftRankOne vp vm r Qtilde := by
  classical
  obtain ⟨m₀, hm₀, m₁, hm₁, hw_ne⟩ := exists_supportDiff_ne_zero hQ h0 htor
  obtain ⟨g, v, hg_pos, hv_ne, hwgv, hprim⟩ := exists_primitive_int_dir hw_ne
  -- Express every supportDiff m m₀ as c m • v
  have hex_c : ∀ m : Fin 4 →₀ ℕ, ∃ c : ℤ, m ∈ Q.support → supportDiff m m₀ = c • v := by
    intro m
    by_cases hm : m ∈ Q.support
    · obtain ⟨s, s', hss, heq⟩ := hprop m hm m₀ hm₀ m₁ hm₁ m₀ hm₀
      rw [hwgv, smul_smul] at heq
      have hs_ne : s ≠ 0 := by
        intro hs0
        rw [hs0, zero_smul] at heq
        have hs'_ne : s' ≠ 0 := hss.resolve_left (not_not.mpr hs0)
        have hmul_ne : s' * (g : ℤ) ≠ 0 := mul_ne_zero hs'_ne (by omega)
        apply hv_ne
        funext j
        have := congrFun heq.symm j
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        exact (mul_eq_zero.mp this).resolve_left hmul_ne
      obtain ⟨c, hc⟩ := exists_int_smul_of_primitive hprim hs_ne heq
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose c hc using hex_c
  have hsupp_ne : Q.support.Nonempty := ⟨m₀, hm₀⟩
  set cMin : ℤ := Q.support.inf' hsupp_ne c
  set cMax : ℤ := Q.support.sup' hsupp_ne c
  obtain ⟨mMin, hmMin, hcMin⟩ := Finset.exists_mem_eq_inf' hsupp_ne c
  obtain ⟨mMax, hmMax, hcMax⟩ := Finset.exists_mem_eq_sup' hsupp_ne c
  have hc_ge : ∀ m ∈ Q.support, cMin ≤ c m := fun m hm => Finset.inf'_le c hm
  have hc_le : ∀ m ∈ Q.support, c m ≤ cMax := fun m hm => Finset.le_sup' c hm
  have hcm0 : c m₀ = 0 := by
    have h := hc m₀ hm₀
    have hsd : supportDiff m₀ m₀ = 0 := by funext j; simp [supportDiff]
    rw [hsd] at h
    by_contra hc0
    apply hv_ne
    funext j
    have := congrFun h.symm j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left hc0
  have hcm1 : c m₁ = (g : ℤ) := by
    have h := hc m₁ hm₁
    rw [hwgv] at h
    have hdiff : ((g : ℤ) - c m₁) • v = 0 := by
      funext j
      have := congrFun h j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      linarith
    by_contra hne
    apply hv_ne
    funext j
    have := congrFun hdiff j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
  have hcMin_lt_cMax : cMin < cMax := by
    have h1 : cMin ≤ 0 := hcm0 ▸ hc_ge m₀ hm₀
    have h2 : (g : ℤ) ≤ cMax := hcm1 ▸ hc_le m₁ hm₁
    omega
  set r : ℕ := (cMax - cMin).toNat
  have hr_int : (r : ℤ) = cMax - cMin := Int.toNat_of_nonneg (by omega)
  have hr_pos : 1 ≤ r := by omega
  let k : (Fin 4 →₀ ℕ) → ℕ := fun m => (c m - cMin).toNat
  have hk_int : ∀ m ∈ Q.support, (k m : ℤ) = c m - cMin :=
    fun m hm => Int.toNat_of_nonneg (by have := hc_ge m hm; omega)
  have hk_le : ∀ m ∈ Q.support, k m ≤ r := by
    intro m hm
    have h1 := hk_int m hm
    have h2 := hc_le m hm
    omega
  have hk_min : k mMin = 0 := by
    have := hk_int mMin hmMin
    change cMin = c mMin at hcMin
    rw [← hcMin, sub_self] at this
    omega
  have hk_max : k mMax = r := by
    have := hk_int mMax hmMax
    change cMax = c mMax at hcMax
    rw [← hcMax] at this
    omega
  let vp : Fin 3 → ℕ := fun j => (v j).toNat
  let vm : Fin 3 → ℕ := fun j => (-v j).toNat
  have hdisj : ∀ j : Fin 3, vp j = 0 ∨ vm j = 0 := by
    intro j
    rcases le_or_gt (v j) 0 with hle | hgt
    · exact Or.inl (Int.toNat_of_nonpos hle)
    · exact Or.inr (Int.toNat_of_nonpos (by omega))
  have hv_eq : ∀ j : Fin 3, (vp j : ℤ) - (vm j : ℤ) = v j := by
    intro j
    rcases le_or_gt (v j) 0 with hle | hgt
    · have h1 : vp j = 0 := Int.toNat_of_nonpos hle
      have h2 : (vm j : ℤ) = -v j := Int.toNat_of_nonneg (by omega)
      omega
    · have h1 : (vp j : ℤ) = v j := Int.toNat_of_nonneg (by omega)
      have h2 : vm j = 0 := Int.toNat_of_nonpos (by omega)
      omega
  have hne : ∃ j : Fin 3, 0 < vp j ∨ 0 < vm j := by
    by_contra hall
    push Not at hall
    apply hv_ne
    funext j
    obtain ⟨hj1, hj2⟩ := hall j
    have := hv_eq j
    simp only [Pi.zero_apply]
    omega
  -- Key coordinate formula for every m ∈ Q.support and j : Fin 3
  have hdiff_min : ∀ m ∈ Q.support, ∀ j : Fin 3,
      (m j.succ : ℤ) = (mMin j.succ : ℤ) + (k m : ℤ) * ((vp j : ℤ) - (vm j : ℤ)) := by
    intro m hm j
    have hm_j := congrFun (hc m hm) j
    have hmin_j := congrFun (hc mMin hmMin) j
    simp only [supportDiff, Pi.smul_apply, smul_eq_mul] at hm_j hmin_j
    change cMin = c mMin at hcMin
    rw [← hcMin] at hmin_j
    rw [hk_int m hm, hv_eq j]
    linarith
  have hcoord : ∀ m ∈ Q.support, ∀ j : Fin 3, m j.succ = k m * vp j + (r - k m) * vm j := by
    intro m hm j
    obtain ⟨mZ, hmZ, hmZ0⟩ := exists_mem_support_coord_eq_zero_of_irreducible_posX0 hQ h0 j
    have hZ := hdiff_min mZ hmZ j
    rw [hmZ0, Nat.cast_zero] at hZ
    have hM := hdiff_min m hm j
    rcases hdisj j with hvp | hvm
    · rw [hvp] at hZ hM ⊢
      have hMax := hdiff_min mMax hmMax j
      rw [hvp, hk_max] at hMax
      rw [Nat.cast_zero, zero_sub] at hZ hM hMax
      have hkmZ_le : k mZ ≤ r := hk_le mZ hmZ
      have hkm_le : k m ≤ r := hk_le m hm
      have hmMin_eq : (mMin j.succ : ℤ) = (r : ℤ) * (vm j : ℤ) := by
        have hmMax0 : (0 : ℤ) ≤ (mMax j.succ : ℤ) := Nat.cast_nonneg _
        have h1 : (r : ℤ) * (vm j : ℤ) ≤ (mMin j.succ : ℤ) := by linarith
        have h2 : (mMin j.succ : ℤ) = (k mZ : ℤ) * (vm j : ℤ) := by linarith
        have h3 : (k mZ : ℤ) * (vm j : ℤ) ≤ (r : ℤ) * (vm j : ℤ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hkmZ_le) (Nat.cast_nonneg _)
        omega
      have hsub : ((r - k m : ℕ) : ℤ) = (r : ℤ) - (k m : ℤ) := Nat.cast_sub hkm_le
      have hres : (m j.succ : ℤ) = ((r - k m : ℕ) : ℤ) * (vm j : ℤ) := by
        rw [hM, hmMin_eq, hsub]; ring
      have hres' : m j.succ = (r - k m) * vm j := by exact_mod_cast hres
      omega
    · rw [hvm] at hZ hM ⊢
      rw [Nat.cast_zero, sub_zero] at hZ hM
      have hmMin_eq : (mMin j.succ : ℤ) = 0 := by
        have h1 : (0 : ℤ) ≤ (mMin j.succ : ℤ) := Nat.cast_nonneg _
        have h2 : (0 : ℤ) ≤ (k mZ : ℤ) * (vp j : ℤ) := by positivity
        linarith
      have hres : (m j.succ : ℤ) = (k m : ℤ) * (vp j : ℤ) := by
        rw [hM, hmMin_eq]; ring
      have hres' : m j.succ = k m * vp j := by exact_mod_cast hres
      omega
  have hm_eq : ∀ m ∈ Q.support, m = Finsupp.single 0 (m 0) + rankOneTorusExp vp vm r (k m) := by
    intro m hm
    ext i
    fin_cases i
    · simp
    · simpa [rankOneTorusExp] using hcoord m hm 0
    · simpa [rankOneTorusExp] using hcoord m hm 1
    · simpa [rankOneTorusExp] using hcoord m hm 2
  -- Define the pulled-back two-variable polynomial Q̃ ∈ ℂ[X₀, X₃]
  set Qtilde : MvPolynomial (Fin 4) ℂ :=
    ∑ m ∈ Q.support, monomial (Finsupp.single 0 (m 0) + Finsupp.single 3 (k m)) (Q.coeff m)
  have hinj : ∀ m ∈ Q.support, ∀ m' ∈ Q.support,
      Finsupp.single (0 : Fin 4) (m 0) + Finsupp.single 3 (k m) =
        Finsupp.single 0 (m' 0) + Finsupp.single 3 (k m') → m = m' := by
    intro m hm m' hm' h
    have h0eq : m 0 = m' 0 := by
      have := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
      simpa using this
    have hkeq : k m = k m' := by
      have := congrArg (fun f : Fin 4 →₀ ℕ => f 3) h
      simpa using this
    rw [hm_eq m hm, hm_eq m' hm', h0eq, hkeq]
  have hQt_coeff : ∀ m ∈ Q.support,
      Qtilde.coeff (Finsupp.single 0 (m 0) + Finsupp.single 3 (k m)) = Q.coeff m := by
    intro m hm
    rw [coeff_sum, Finset.sum_eq_single m]
    · simp
    · intro m' hm' hne'
      rw [coeff_monomial]
      exact ite_eq_right_iff.mpr fun h => absurd (hinj m' hm' m hm h) hne'
    · intro hnot
      exact absurd hm hnot
  have hQt1 : Qtilde.degreeOf 1 = 0 := by
    apply Nat.le_zero.mp
    refine (degreeOf_sum_le 1 _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (degreeOf_monomial_le' 1 _ _).trans ?_
    simp
  have hQt2 : Qtilde.degreeOf 2 = 0 := by
    apply Nat.le_zero.mp
    refine (degreeOf_sum_le 2 _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (degreeOf_monomial_le' 2 _ _).trans ?_
    simp
  have hQt3_le : Qtilde.degreeOf 3 ≤ r := by
    refine (degreeOf_sum_le 3 _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (degreeOf_monomial_le' 3 _ _).trans ?_
    simpa using hk_le m hm
  have hQt3_ge : r ≤ Qtilde.degreeOf 3 := by
    have hc_ne : Qtilde.coeff (Finsupp.single 0 (mMax 0) + Finsupp.single 3 (k mMax)) ≠ 0 := by
      rw [hQt_coeff mMax hmMax]
      exact mem_support_iff.mp hmMax
    have hle := monomial_le_degreeOf 3 (mem_support_iff.mpr hc_ne)
    simpa [hk_max] using hle
  have hQt3 : Qtilde.degreeOf 3 = r := le_antisymm hQt3_le hQt3_ge
  have hQt_c0 : coeffX3 0 Qtilde ≠ 0 := by
    intro hzero
    have hval := congrArg (fun P => P.coeff (Finsupp.single 0 (mMin 0))) hzero
    rw [coeff_coeffX3] at hval
    simp only [Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0), ↓reduceIte,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hval
    have : Qtilde.coeff (Finsupp.single 0 (mMin 0) + Finsupp.single 3 (k mMin)) = 0 := by
      simpa [hk_min] using hval
    rw [hQt_coeff mMin hmMin] at this
    exact mem_support_iff.mp hmMin this
  have hQ_eq_lift : Q = liftRankOne vp vm r Qtilde := by
    symm
    rw [liftRankOne_sum]
    conv_rhs => rw [Q.as_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [liftRankOne_monomial_x0x3 vp vm (hk_le m hm) (Q.coeff m), ← hm_eq m hm]
  have hQt_irr : Irreducible Qtilde := by
    apply irreducible_of_irreducible_liftRankOne hdisj hne hQt1 hQt2 hQt_c0
    rw [hQt3, ← hQ_eq_lift]
    exact hQ
  have hQt0 : Qtilde.degreeOf 0 = Q.degreeOf 0 := by
    rw [hQ_eq_lift]
    exact (degreeOf_zero_liftRankOne_eq hdisj hne hQt1 hQt2 (by omega)).symm
  have hdeg_j : ∀ j : Fin 3, Q.degreeOf j.succ = r * (vp j + vm j) := by
    intro j
    rw [hQ_eq_lift, ← hQt3]
    exact degreeOf_succ_liftRankOne_eq hdisj hne hQt_irr.ne_zero hQt1 hQt2 hQt_c0 j
  have hr_le : r ≤ Q.degreeOf 1 + Q.degreeOf 2 + Q.degreeOf 3 := by
    have h1 := hdeg_j 0
    have h2 := hdeg_j 1
    have h3 := hdeg_j 2
    obtain ⟨j, hj⟩ := hne
    have hsum_pos : 1 ≤ (vp 0 + vm 0) + (vp 1 + vm 1) + (vp 2 + vm 2) := by
      fin_cases j <;> simp at hj <;> omega
    have hsum_eq : Q.degreeOf 1 + Q.degreeOf 2 + Q.degreeOf 3 =
        r * ((vp 0 + vm 0) + (vp 1 + vm 1) + (vp 2 + vm 2)) := by
      change Q.degreeOf (0 : Fin 3).succ + Q.degreeOf (1 : Fin 3).succ +
        Q.degreeOf (2 : Fin 3).succ = _
      rw [h1, h2, h3]
      ring
    rw [hsum_eq]
    exact Nat.le_mul_of_pos_right r hsum_pos
  exact ⟨vp, vm, r, Qtilde, hdisj, hne, hr_pos, hQt_irr, hQt0, hQt1, hQt2, hQt3, hr_le, hQ_eq_lift⟩

/-- **Grid jet-sum bound for any rank-1 lift `liftRankOne vp vm r Q̃` (all `γ`, including `v₃ = 0`):**
grouping the `S × S` grid by fibers of the 2D projection `(k₁, M_+/M_-)` (each fiber of size `≤ S`)
and applying `sum_sub_one_le_of_isRelPrime_dW` to `Q̃` yields
`gridJetSum a b γ τ T S (liftRankOne vp vm r Q̃) ≤ S² + S * (2 * deg₀ Q̃ * deg₃ Q̃)`. -/
theorem gridJetSum_liftRankOne_le (a b γ τ : ℂ) (T S : ℕ) (vp vm : Fin 3 → ℕ) (r : ℕ)
    {Qtilde : MvPolynomial (Fin 4) ℂ} (hQ : Irreducible Qtilde) (h0 : 1 ≤ Qtilde.degreeOf 0)
    (h1 : Qtilde.degreeOf 1 = 0) (h2 : Qtilde.degreeOf 2 = 0) (h3 : Qtilde.degreeOf 3 ≤ r) :
    gridJetSum a b γ τ T S (liftRankOne vp vm r Qtilde) ≤
      S ^ 2 + S * (2 * Qtilde.degreeOf 0 * Qtilde.degreeOf 3) := by
  classical
  set G : Finset (ℕ × ℕ) := range S ×ˢ range S
  set γ' : ℂ := γ * ((vp 2 : ℂ) - (vm 2 : ℂ))
  let proj : ℕ × ℕ → ℕ × ℂ := fun k =>
    (k.1, eval (gridPoint a b γ τ k.1 k.2) (monomTorus vp) /
      eval (gridPoint a b γ τ k.1 k.2) (monomTorus vm))
  let pts : ℕ × ℂ → Fin 4 → ℂ := fun z => ![(z.1 : ℂ), 0, 0, z.2]
  set I : Finset (ℕ × ℂ) := G.image proj
  have hgrid_hm : ∀ k : ℕ × ℕ, eval (gridPoint a b γ τ k.1 k.2) (monomTorus vm) ≠ 0 := by
    intro k
    exact eval_monomTorus_ne_zero vm
      (by simp [gridPoint, Complex.exp_ne_zero])
      (by simp [gridPoint, Complex.exp_ne_zero])
      (by simp [gridPoint, Complex.exp_ne_zero])
  have hproj_pt : ∀ k : ℕ × ℕ,
      rankOneProjPt vp vm (gridPoint a b γ τ k.1 k.2) = pts (proj k) := by
    intro k
    funext i
    fin_cases i <;> simp [rankOneProjPt, pts, proj, gridPoint]
  have hord : ∀ k : ℕ × ℕ,
      jetOrder γ (gridPoint a b γ τ k.1 k.2) T (liftRankOne vp vm r Qtilde) =
        jetOrder γ' (pts (proj k)) T Qtilde := by
    intro k
    rw [jetOrder_liftRankOne γ vp vm r T h1 h2 h3 (hgrid_hm k), hproj_pt k]
  have hsum_eq :
      gridJetSum a b γ τ T S (liftRankOne vp vm r Qtilde) =
        ∑ z ∈ I, (G.filter fun k => proj k = z).card * jetOrder γ' (pts z) T Qtilde := by
    unfold gridJetSum
    rw [← Finset.sum_product']
    calc ∑ k ∈ G, jetOrder γ (gridPoint a b γ τ k.1 k.2) T (liftRankOne vp vm r Qtilde)
        = ∑ k ∈ G, jetOrder γ' (pts (proj k)) T Qtilde :=
          Finset.sum_congr rfl fun k _ => hord k
      _ = ∑ z ∈ I, ∑ k ∈ G.filter (fun k => proj k = z), jetOrder γ' (pts (proj k)) T Qtilde :=
          (Finset.sum_fiberwise_of_maps_to (fun k hk => Finset.mem_image_of_mem proj hk) _).symm
      _ = ∑ z ∈ I, (G.filter fun k => proj k = z).card * jetOrder γ' (pts z) T Qtilde := by
          refine Finset.sum_congr rfl fun z _ => ?_
          have hconst : ∀ k ∈ G.filter (fun k => proj k = z),
              jetOrder γ' (pts (proj k)) T Qtilde = jetOrder γ' (pts z) T Qtilde := by
            intro k hk
            rw [(Finset.mem_filter.mp hk).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hfiber_card : ∀ z ∈ I, (G.filter fun k => proj k = z).card ≤ S := by
    intro z _
    have hinj : Set.InjOn Prod.snd (G.filter fun k => proj k = z : Set (ℕ × ℕ)) := by
      intro k hk k' hk' h2eq
      have hkz : proj k = z := (Finset.mem_filter.mp hk).2
      have hk'z : proj k' = z := (Finset.mem_filter.mp hk').2
      have h1eq : k.1 = k'.1 := by
        have := congrArg Prod.fst (hkz.trans hk'z.symm)
        simpa [proj] using this
      exact Prod.ext h1eq h2eq
    have hsub : (G.filter fun k => proj k = z).image Prod.snd ⊆ range S := by
      intro k₂ hk₂
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hk₂
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hk).1).2
    calc (G.filter fun k => proj k = z).card
        = ((G.filter fun k => proj k = z).image Prod.snd).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (range S).card := Finset.card_le_card hsub
      _ = S := Finset.card_range S
  have hsum_card : ∑ z ∈ I, (G.filter fun k => proj k = z).card = S ^ 2 := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := G) (t := I) (g := proj)
      (fun k hk => Finset.mem_image_of_mem proj hk) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
    rw [h1, Finset.card_product, Finset.card_range, sq]
  have hsplit :
      ∑ z ∈ I, (G.filter fun k => proj k = z).card * jetOrder γ' (pts z) T Qtilde ≤
        (∑ z ∈ I, (G.filter fun k => proj k = z).card) +
          S * ∑ z ∈ I, (jetOrder γ' (pts z) T Qtilde - 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z hz => ?_
    have hfc := hfiber_card z hz
    have hle1 : jetOrder γ' (pts z) T Qtilde ≤ 1 + (jetOrder γ' (pts z) T Qtilde - 1) := by omega
    calc (G.filter fun k => proj k = z).card * jetOrder γ' (pts z) T Qtilde
        ≤ (G.filter fun k => proj k = z).card * (1 + (jetOrder γ' (pts z) T Qtilde - 1)) :=
          Nat.mul_le_mul_left _ hle1
      _ = (G.filter fun k => proj k = z).card +
            (G.filter fun k => proj k = z).card * (jetOrder γ' (pts z) T Qtilde - 1) := by ring
      _ ≤ (G.filter fun k => proj k = z).card + S * (jetOrder γ' (pts z) T Qtilde - 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hfc) _
  have hbez : ∑ z ∈ I, (jetOrder γ' (pts z) T Qtilde - 1) ≤
      2 * Qtilde.degreeOf 0 * Qtilde.degreeOf 3 := by
    have hrel : IsRelPrime Qtilde (dW γ' Qtilde) :=
      isRelPrime_dW_of_irreducible γ' hQ (by omega)
    have h := sum_sub_one_le_of_isRelPrime_dW γ' hQ hrel h1 h2
      (fun z : {z // z ∈ I} => pts z.1)
      (fun z₁ z₂ hne => by
        by_cases h1eq : z₁.1.1 = z₂.1.1
        · refine Or.inr ?_
          intro h2eq
          apply hne
          apply Subtype.ext
          exact Prod.ext h1eq (by simpa [pts] using h2eq)
        · refine Or.inl ?_
          intro h0eq
          apply h1eq
          have : (z₁.1.1 : ℂ) = (z₂.1.1 : ℂ) := by simpa [pts] using h0eq
          exact_mod_cast this)
      (fun z : {z // z ∈ I} => jetOrder γ' (pts z.1) T Qtilde)
      (fun z => jetVanish_jetOrder γ' (pts z.1) T Qtilde)
    rwa [Finset.sum_coe_sort I (fun z => jetOrder γ' (pts z) T Qtilde - 1)] at h
  rw [hsum_eq]
  calc ∑ z ∈ I, (G.filter fun k => proj k = z).card * jetOrder γ' (pts z) T Qtilde
      ≤ (∑ z ∈ I, (G.filter fun k => proj k = z).card) +
          S * ∑ z ∈ I, (jetOrder γ' (pts z) T Qtilde - 1) := hsplit
    _ = S ^ 2 + S * ∑ z ∈ I, (jetOrder γ' (pts z) T Qtilde - 1) := by rw [hsum_card]
    _ ≤ S ^ 2 + S * (2 * Qtilde.degreeOf 0 * Qtilde.degreeOf 3) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left S hbez) _

/-- **Full grid jet-sum bound for any rank-1 torus-exponent irreducible `Q`.** -/
theorem rankOne_gridJetSum_le_of_proportional_supportDiff (a b γ τ : ℂ) (T S : ℕ)
    {Q : MvPolynomial (Fin 4) ℂ} (hQ : Irreducible Q) (h0 : 1 ≤ Q.degreeOf 0)
    (htor : 1 ≤ Q.degreeOf 1 + Q.degreeOf 2 + Q.degreeOf 3)
    (hprop : ∀ m₁ ∈ Q.support, ∀ m₂ ∈ Q.support, ∀ m₃ ∈ Q.support, ∀ m₄ ∈ Q.support,
      ∃ r r' : ℤ, (r ≠ 0 ∨ r' ≠ 0) ∧ r • supportDiff m₁ m₂ = r' • supportDiff m₃ m₄) :
    gridJetSum a b γ τ T S Q ≤
      S ^ 2 + S * (2 * Q.degreeOf 0 * (Q.degreeOf 1 + Q.degreeOf 2 + Q.degreeOf 3)) := by
  obtain ⟨vp, vm, r, Qtilde, -, -, -, hQt_irr, hQt0, hQt1, hQt2, hQt3, hr_le, hQ_eq⟩ :=
    exists_liftRankOne_of_proportional_supportDiff hQ h0 htor hprop
  have h := gridJetSum_liftRankOne_le a b γ τ T S vp vm r hQt_irr (by omega) hQt1 hQt2 (by omega)
  rw [← hQ_eq, hQt0, hQt3] at h
  refine h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left S ?_) _)
  exact Nat.mul_le_mul_left _ hr_le

/-- Scale arithmetic converting the rank-1 grid bound into the exact `polyDegWeight` inequality
for every `N ≥ 4`. -/
theorem rankOne_scale_weighted_arith {N q₀ qT s : ℕ} (hN : 4 ≤ N)
    (hqT_pos : 1 ≤ qT) (hqT_le : qT ≤ 3 * N ^ 7)
    (hs : s ≤ (N ^ 11) ^ 2 + N ^ 11 * (2 * q₀ * qT)) :
    8 * (N ^ 18 + 1) * (N ^ 7 + 1) * s ≤
      ((N ^ 7 + 1) * q₀ + (N ^ 18 + 1) * qT) * (N ^ 18 * (N ^ 11) ^ 2) := by
  have hN1 : 1 ≤ N := by omega
  have h7 : N ^ 7 + 1 ≤ 2 * N ^ 7 := by
    have : 1 ≤ N ^ 7 := Nat.one_le_pow _ _ hN1
    omega
  have h18 : N ^ 18 + 1 ≤ 2 * N ^ 18 := by
    have : 1 ≤ N ^ 18 := Nat.one_le_pow _ _ hN1
    omega
  have h4 : 192 ≤ N ^ 4 := (by norm_num : 192 ≤ 4 ^ 4).trans (Nat.pow_le_pow_left hN 4)
  have h11 : 32 ≤ N ^ 11 := (by norm_num : 32 ≤ 4 ^ 11).trans (Nat.pow_le_pow_left hN 11)
  have s1 : 8 * (N ^ 18 + 1) * (N ^ 7 + 1) * s ≤
      8 * (2 * N ^ 18) * (2 * N ^ 7) * ((N ^ 11) ^ 2 + N ^ 11 * (2 * q₀ * qT)) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h18) h7) hs
  have e1 : 8 * (2 * N ^ 18) * (2 * N ^ 7) * ((N ^ 11) ^ 2 + N ^ 11 * (2 * q₀ * qT)) =
      32 * N ^ 47 + 64 * N ^ 36 * (q₀ * qT) := by ring
  have s2 : 32 * N ^ 47 ≤ N ^ 58 * qT := by
    calc 32 * N ^ 47 ≤ 32 * N ^ 47 * qT := Nat.le_mul_of_pos_right _ hqT_pos
      _ = 32 * (N ^ 47 * qT) := by ring
      _ ≤ N ^ 11 * (N ^ 47 * qT) := Nat.mul_le_mul_right _ h11
      _ = N ^ 58 * qT := by ring
  have s3 : 64 * N ^ 36 * (q₀ * qT) ≤ N ^ 47 * q₀ := by
    calc 64 * N ^ 36 * (q₀ * qT) ≤ 64 * N ^ 36 * (q₀ * (3 * N ^ 7)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hqT_le)
      _ = 192 * (N ^ 43 * q₀) := by ring
      _ ≤ N ^ 4 * (N ^ 43 * q₀) := Nat.mul_le_mul_right _ h4
      _ = N ^ 47 * q₀ := by ring
  have e2 : ((N ^ 7 + 1) * q₀ + (N ^ 18 + 1) * qT) * (N ^ 18 * (N ^ 11) ^ 2) =
      N ^ 47 * q₀ + N ^ 58 * qT + (N ^ 40 * q₀ + N ^ 40 * qT) := by ring
  rw [e1] at s1
  rw [e2]
  omega

/-- **On-scale weighted closure for any rank-1 torus-exponent irreducible `Q` (`N ≥ 4`, any `γ`).** -/
theorem rankOne_weighted_gridJetSum_le_onScale_of_proportional_supportDiff
    (a b γ τ : ℂ) {N : ℕ} (hN : 4 ≤ N) {Q : MvPolynomial (Fin 4) ℂ}
    (hQ : Irreducible Q) (h0 : 1 ≤ Q.degreeOf 0)
    (htor : 1 ≤ Q.degreeOf 1 + Q.degreeOf 2 + Q.degreeOf 3)
    (h1 : Q.degreeOf 1 ≤ N ^ 7) (h2 : Q.degreeOf 2 ≤ N ^ 7) (h3 : Q.degreeOf 3 ≤ N ^ 7)
    (hprop : ∀ m₁ ∈ Q.support, ∀ m₂ ∈ Q.support, ∀ m₃ ∈ Q.support, ∀ m₄ ∈ Q.support,
      ∃ r r' : ℤ, (r ≠ 0 ∨ r' ≠ 0) ∧ r • supportDiff m₁ m₂ = r' • supportDiff m₃ m₄) :
    8 * (N ^ 18 + 1) * (N ^ 7 + 1) * gridJetSum a b γ τ (N ^ 18) (N ^ 11) Q ≤
      polyDegWeight (N ^ 18) (N ^ 7) Q * (N ^ 18 * (N ^ 11) ^ 2) := by
  unfold polyDegWeight
  exact rankOne_scale_weighted_arith hN htor (by omega)
    (rankOne_gridJetSum_le_of_proportional_supportDiff a b γ τ (N ^ 18) (N ^ 11) hQ h0 htor hprop)

/-- **Unconditional on-scale closure of EVERY irreducible `Q` with `1 ≤ deg₀ Q` and a nontrivial
lattice stabilizer** (`a, b, γ` `ℚ`-independent, `τ ≠ 0`, `N ≥ 4`). -/
theorem nontrivial_stabilizer_weighted_gridJetSum_le_onScale {a b γ τ : ℂ}
    (h3 : LinearIndependent ℚ ![a, b, γ]) (hτ0 : τ ≠ 0) {N : ℕ} (hN : 4 ≤ N)
    {Q : MvPolynomial (Fin 4) ℂ} (hQ : Irreducible Q) (h0 : 1 ≤ Q.degreeOf 0)
    (h1 : Q.degreeOf 1 ≤ N ^ 7) (h2 : Q.degreeOf 2 ≤ N ^ 7) (h3Q : Q.degreeOf 3 ≤ N ^ 7)
    {l₁ l₂ : ℤ} (hl : l₁ ≠ 0 ∨ l₂ ≠ 0)
    (hst : gridElem a b γ τ l₁ l₂ ∈ idealStabilizer (Ideal.span {Q})) :
    8 * (N ^ 18 + 1) * (N ^ 7 + 1) * gridJetSum a b γ τ (N ^ 18) (N ^ 11) Q ≤
      polyDegWeight (N ^ 18) (N ^ 7) Q * (N ^ 18 * (N ^ 11) ^ 2) := by
  by_cases h12 : Q.degreeOf 1 = 0 ∧ Q.degreeOf 2 = 0
  · exact x0x3_weighted_gridJetSum_le_onScale a b τ (by simpa using h3.ne_zero 2) hN hQ.ne_zero
      h12.1 h12.2 h3Q
  · have htor : 1 ≤ Q.degreeOf 1 + Q.degreeOf 2 + Q.degreeOf 3 := by omega
    have hl1 : l₁ = 0 := principal_posX0_stabilizer_l1_eq_zero h0 hst
    subst hl1
    have hl2 : l₂ ≠ 0 := hl.resolve_left (by simp)
    have hprop : ∀ m₁ ∈ Q.support, ∀ m₂ ∈ Q.support, ∀ m₃ ∈ Q.support, ∀ m₄ ∈ Q.support,
        ∃ r r' : ℤ, (r ≠ 0 ∨ r' ≠ 0) ∧ r • supportDiff m₁ m₂ = r' • supportDiff m₃ m₄ :=
      fun _ hm₁ _ hm₂ _ hm₃ _ hm₄ =>
        support_diff_proportional_of_torus_stabilizer h3 hτ0 hl2 hst hm₁ hm₂ hm₃ hm₄
    exact rankOne_weighted_gridJetSum_le_onScale_of_proportional_supportDiff a b γ τ hN
      hQ h0 htor h1 h2 h3Q hprop

end S3_SupportDiffExtractionAndGridBound

/-! ## Section 4: Master unification (`R6.5E-A + B + C`) and zero-stabilizer reduction -/

section S4_MasterZeroStabilizerReduction

open MvPolynomial

/-- **Geometric payoff of trivial lattice stabilizer:** for an irreducible `Q` with `1 ≤ deg₀ Q`
and trivial lattice stabilizer in `ℤ²`, all `S²` lattice translates of `(Q)` are pairwise distinct
prime ideals, and EVERY pair of distinct lattice translates `(k₁, k₂) ≠ (k₁', k₂')` in `ℤ²` has
relatively prime generators. -/
theorem zero_stabilizer_translates_card_and_coprime {Q : MvPolynomial (Fin 4) ℂ}
    (hQ : Irreducible Q) (h0 : 1 ≤ Q.degreeOf 0) (a b γ τ : ℂ)
    (htriv : ∀ l₁ l₂ : ℤ, (l₁ ≠ 0 ∨ l₂ ≠ 0) →
      gridElem a b γ τ l₁ l₂ ∉ idealStabilizer (Ideal.span {Q})) :
    (∀ S : ℕ, ((range S ×ˢ range S).image fun k : ℕ × ℕ =>
        (Ideal.span {Q}).map (trHom (gridElem a b γ τ k.1 k.2))).card = S ^ 2) ∧
      (∀ k₁ k₂ k₁' k₂' : ℤ, (k₁ ≠ k₁' ∨ k₂ ≠ k₂') →
        IsRelPrime (translatePoly (gridElem a b γ τ k₁ k₂) Q)
          (translatePoly (gridElem a b γ τ k₁' k₂') Q)) := by
  refine ⟨fun S => card_principal_posX0_translates_eq_sq h0 a b γ τ S
    (fun l₂ hl₂ _ => htriv 0 l₂ (Or.inr hl₂)), fun k₁ k₂ k₁' k₂' hne => ?_⟩
  have hi : ∀ g, Irreducible (translatePoly g Q) := fun g =>
    (MulEquiv.irreducible_iff (translatePoly g).toMulEquiv).mpr hQ
  rw [(hi _).isRelPrime_iff_not_dvd]
  intro hdvd
  have hass := (hi _).associated_of_dvd (hi _) hdvd
  have heq : (Ideal.span {Q}).map (trHom (gridElem a b γ τ k₁ k₂)) =
      (Ideal.span {Q}).map (trHom (gridElem a b γ τ k₁' k₂')) := by
    rw [map_span_singleton_trHom, map_span_singleton_trHom]
    exact Ideal.span_singleton_eq_span_singleton.mpr hass
  have hmem := mul_inv_mem_stabilizer_of_map_eq heq
  rw [gridElem_sub] at hmem
  exact htriv (k₁ - k₁') (k₂ - k₂')
    (hne.imp sub_ne_zero.mpr sub_ne_zero.mpr) hmem

/-- **Master explicit (C4-clean) reduction to zero-stabilizer `posX12` irreducibles:**
unifying `GaGm3IrreducibleWeightedReduction` (`108`), `GaGm3TranslationAndStabilizer` (`109`), and
`GaGm3BigradedHilbertAndDescent` (`110`), the on-scale zero estimate for ALL polynomials `P` in the
box `(N¹⁸, N⁷, N⁷, N⁷)` follows unconditionally from the weighted multiplicity estimate restricted
ONLY to irreducible `Q` with:
- `1 ≤ Q.degreeOf 0 ≤ N¹⁸`, `1 ≤ Q.degreeOf 1 + Q.degreeOf 2`, `Q.degreeOf 1, 2, 3 ≤ N⁷`,
- `IsRelPrime Q (dW γ Q)`, AND
- trivial lattice stabilizer `∀ l₁ l₂ : ℤ, (l₁ ≠ 0 ∨ l₂ ≠ 0) → gridElem a b γ τ l₁ l₂ ∉ idealStabilizer (Ideal.span {Q})`. -/
theorem eq_zero_onScale_of_zero_stabilizer_irreducible {a b γ τ : ℂ}
    (h3 : LinearIndependent ℚ ![a, b, γ]) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ))
    (hirr : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ Q : MvPolynomial (Fin 4) ℂ,
      Irreducible Q → 1 ≤ Q.degreeOf 0 → Q.degreeOf 0 ≤ N ^ 18 →
      1 ≤ Q.degreeOf 1 + Q.degreeOf 2 →
      Q.degreeOf 1 ≤ N ^ 7 → Q.degreeOf 2 ≤ N ^ 7 → Q.degreeOf 3 ≤ N ^ 7 →
      IsRelPrime Q (dW γ Q) →
      (∀ l₁ l₂ : ℤ, (l₁ ≠ 0 ∨ l₂ ≠ 0) →
        gridElem a b γ τ l₁ l₂ ∉ idealStabilizer (Ideal.span {Q})) →
      8 * (N ^ 18 + 1) * (N ^ 7 + 1) * gridJetSum a b γ τ (N ^ 18) (N ^ 11) Q ≤
        polyDegWeight (N ^ 18) (N ^ 7) Q * (N ^ 18 * (N ^ 11) ^ 2)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ P : MvPolynomial (Fin 4) ℂ,
      P.degreeOf 0 ≤ N ^ 18 → P.degreeOf 1 ≤ N ^ 7 →
      P.degreeOf 2 ≤ N ^ 7 → P.degreeOf 3 ≤ N ^ 7 →
      (∀ t < N ^ 18, ∀ k₁ < N ^ 11, ∀ k₂ < N ^ 11,
        eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] P) = 0) → P = 0 := by
  have hab : LinearIndependent ℚ ![a, b] := linearIndependent_pair_of_triple h3
  have hγ : γ ≠ 0 := by simpa using h3.ne_zero 2
  have hτ0 : τ ≠ 0 := fun h => hτ ⟨0, by simpa using h⟩
  obtain ⟨N₁, hN₁⟩ := hirr
  refine eq_zero_onScale_of_posX0_irreducible_weighted hab hγ hτ ⟨max N₁ 4, fun N hN Q hQirr hQ0 hQ0_le hQ1 hQ2 hQ3 hQrp => ?_⟩
  have hNN₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN4 : 4 ≤ N := (le_max_right _ _).trans hN
  by_cases h12 : Q.degreeOf 1 = 0 ∧ Q.degreeOf 2 = 0
  · exact x0x3_weighted_gridJetSum_le_onScale a b τ hγ hN4 hQirr.ne_zero h12.1 h12.2 hQ3
  · have hpos12 : 1 ≤ Q.degreeOf 1 + Q.degreeOf 2 := by omega
    by_cases htriv : ∀ l₁ l₂ : ℤ, (l₁ ≠ 0 ∨ l₂ ≠ 0) →
        gridElem a b γ τ l₁ l₂ ∉ idealStabilizer (Ideal.span {Q})
    · exact hN₁ N hNN₁ Q hQirr hQ0 hQ0_le hpos12 hQ1 hQ2 hQ3 hQrp htriv
    · push Not at htriv
      obtain ⟨l₁, l₂, hl, hst⟩ := htriv
      exact nontrivial_stabilizer_weighted_gridJetSum_le_onScale h3 hτ0 hN4
        hQirr hQ0 hQ1 hQ2 hQ3 hl hst

/-- **On-scale reduction (`GaGm3ZeroEstimateOnScale` form)** to zero-stabilizer `posX12`
irreducibles. -/
theorem gaGm3ZeroEstimateOnScale_of_zero_stabilizer_irreducible {a b γ τ : ℂ}
    (h3 : LinearIndependent ℚ ![a, b, γ]) (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ))
    (hirr : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ Q : MvPolynomial (Fin 4) ℂ,
      Irreducible Q → 1 ≤ Q.degreeOf 0 → Q.degreeOf 0 ≤ N ^ 18 →
      1 ≤ Q.degreeOf 1 + Q.degreeOf 2 →
      Q.degreeOf 1 ≤ N ^ 7 → Q.degreeOf 2 ≤ N ^ 7 → Q.degreeOf 3 ≤ N ^ 7 →
      IsRelPrime Q (dW γ Q) →
      (∀ l₁ l₂ : ℤ, (l₁ ≠ 0 ∨ l₂ ≠ 0) →
        gridElem a b γ τ l₁ l₂ ∉ idealStabilizer (Ideal.span {Q})) →
      8 * (N ^ 18 + 1) * (N ^ 7 + 1) * gridJetSum a b γ τ (N ^ 18) (N ^ 11) Q ≤
        polyDegWeight (N ^ 18) (N ^ 7) Q * (N ^ 18 * (N ^ 11) ^ 2)) :
    GaGm3ZeroEstimateOnScale a b γ τ := by
  obtain ⟨N₀, hN₀⟩ := eq_zero_onScale_of_zero_stabilizer_irreducible h3 hτ hirr
  exact ⟨N₀, fun N hN P h0 h1 h2 h3' hvan => hN₀ N hN P h0 h1 h2 h3' hvan⟩

/-- **Global reduction of `GaGm3ZeroEstimateOnScaleStatement`** to zero-stabilizer `posX12`
irreducibles. -/
theorem gaGm3ZeroEstimateOnScaleStatement_of_zero_stabilizer_irreducible
    (hIrr : ∀ a b γ τ : ℂ, LinearIndependent ℚ ![a, b, γ] → (¬ ∃ q : ℚ, τ = (q : ℂ)) →
      ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ Q : MvPolynomial (Fin 4) ℂ,
        Irreducible Q → 1 ≤ Q.degreeOf 0 → Q.degreeOf 0 ≤ N ^ 18 →
        1 ≤ Q.degreeOf 1 + Q.degreeOf 2 →
        Q.degreeOf 1 ≤ N ^ 7 → Q.degreeOf 2 ≤ N ^ 7 → Q.degreeOf 3 ≤ N ^ 7 →
        IsRelPrime Q (dW γ Q) →
        (∀ l₁ l₂ : ℤ, (l₁ ≠ 0 ∨ l₂ ≠ 0) →
          gridElem a b γ τ l₁ l₂ ∉ idealStabilizer (Ideal.span {Q})) →
        8 * (N ^ 18 + 1) * (N ^ 7 + 1) * gridJetSum a b γ τ (N ^ 18) (N ^ 11) Q ≤
          polyDegWeight (N ^ 18) (N ^ 7) Q * (N ^ 18 * (N ^ 11) ^ 2)) :
    GaGm3ZeroEstimateOnScaleStatement :=
  fun a b γ τ h3 hτ =>
    gaGm3ZeroEstimateOnScale_of_zero_stabilizer_irreducible h3 hτ (hIrr a b γ τ h3 hτ)

/-- **Conditional reduction of Waldschmidt's Five Exponentials Theorem (`restatement (conditional)`):**
bounding `gridJetSum` ONLY for irreducible `1 ≤ deg₀ Q`, `1 ≤ deg₁ + deg₂`, zero-stabilizer
polynomials on `(N¹⁸, N⁷, N¹⁸, N¹¹)` implies `FrozenRound5.T_R5_five_exponentials`. -/
theorem five_exponentials_of_zero_stabilizer_irreducible
    (hIrr : ∀ a b γ τ : ℂ, LinearIndependent ℚ ![a, b, γ] → (¬ ∃ q : ℚ, τ = (q : ℂ)) →
      ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ Q : MvPolynomial (Fin 4) ℂ,
        Irreducible Q → 1 ≤ Q.degreeOf 0 → Q.degreeOf 0 ≤ N ^ 18 →
        1 ≤ Q.degreeOf 1 + Q.degreeOf 2 →
        Q.degreeOf 1 ≤ N ^ 7 → Q.degreeOf 2 ≤ N ^ 7 → Q.degreeOf 3 ≤ N ^ 7 →
        IsRelPrime Q (dW γ Q) →
        (∀ l₁ l₂ : ℤ, (l₁ ≠ 0 ∨ l₂ ≠ 0) →
          gridElem a b γ τ l₁ l₂ ∉ idealStabilizer (Ideal.span {Q})) →
        8 * (N ^ 18 + 1) * (N ^ 7 + 1) * gridJetSum a b γ τ (N ^ 18) (N ^ 11) Q ≤
          polyDegWeight (N ^ 18) (N ^ 7) Q * (N ^ 18 * (N ^ 11) ^ 2)) :
    PiTower.FrozenRound5.T_R5_five_exponentials :=
  five_exponentials_of_zeroEstimateOnScale
    (gaGm3ZeroEstimateOnScaleStatement_of_zero_stabilizer_irreducible hIrr)

/-- **Pinpoint pure-`π` reduction (`restatement (conditional)`):** the weighted multiplicity
estimate for zero-stabilizer `posX12` irreducibles at `(π log π, π² log π, i, π)` implies that
one of `π^π`, `π^{π²}`, `π^{π³}` is transcendental. -/
theorem pi_three_value_of_zero_stabilizer_irreducible_at
    (hIrr : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ Q : MvPolynomial (Fin 4) ℂ,
      Irreducible Q → 1 ≤ Q.degreeOf 0 → Q.degreeOf 0 ≤ N ^ 18 →
      1 ≤ Q.degreeOf 1 + Q.degreeOf 2 →
      Q.degreeOf 1 ≤ N ^ 7 → Q.degreeOf 2 ≤ N ^ 7 → Q.degreeOf 3 ≤ N ^ 7 →
      IsRelPrime Q (dW Complex.I Q) →
      (∀ l₁ l₂ : ℤ, (l₁ ≠ 0 ∨ l₂ ≠ 0) →
        gridElem ((Real.pi * Real.log Real.pi : ℝ) : ℂ)
          ((Real.pi ^ 2 * Real.log Real.pi : ℝ) : ℂ) Complex.I (Real.pi : ℂ) l₁ l₂ ∉
            idealStabilizer (Ideal.span {Q})) →
      8 * (N ^ 18 + 1) * (N ^ 7 + 1) *
          gridJetSum ((Real.pi * Real.log Real.pi : ℝ) : ℂ)
            ((Real.pi ^ 2 * Real.log Real.pi : ℝ) : ℂ) Complex.I (Real.pi : ℂ)
            (N ^ 18) (N ^ 11) Q ≤
        polyDegWeight (N ^ 18) (N ^ 7) Q * (N ^ 18 * (N ^ 11) ^ 2)) :
    Transcendental ℚ (Real.pi ^ Real.pi) ∨ Transcendental ℚ (Real.pi ^ (Real.pi ^ 2)) ∨
      Transcendental ℚ (Real.pi ^ (Real.pi ^ 3)) :=
  pi_three_value_of_zeroEstimateOnScale_at
    (gaGm3ZeroEstimateOnScale_of_zero_stabilizer_irreducible
      pi_data_nondegenerate.1 pi_data_nondegenerate.2 hIrr)

end S4_MasterZeroStabilizerReduction

/-! ## Section 5: Mandatory O3 non-vacuity and hypothesis-necessity witnesses -/

section S5_O3Witnesses

open MvPolynomial

theorem degreeOf_X_eq_one (i : Fin 4) : (X i : MvPolynomial (Fin 4) ℂ).degreeOf i = 1 := by
  simp

/-- Irreducibility criterion for linear-in-`X₀` polynomials `A * X₀ + B` with `A, B` free of `X₀`,
`A ≠ 0`, and `IsRelPrime A B`. -/
theorem irreducible_mul_X0_add {A B : MvPolynomial (Fin 4) ℂ} (hAne : A ≠ 0)
    (hA0 : A.degreeOf 0 = 0) (hB0 : B.degreeOf 0 = 0) (hrel : IsRelPrime A B) :
    Irreducible (A * X 0 + B) := by
  have hP0 : (A * X 0 + B).degreeOf 0 = 1 := by
    refine le_antisymm ?_ ?_
    · refine (degreeOf_add_le 0 _ _).trans (max_le ?_ (by omega))
      refine (degreeOf_mul_le 0 A (X 0)).trans ?_
      rw [hA0, degreeOf_X_eq_one]
    · obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hAne
      have hm0 : m 0 = 0 := Nat.le_zero.mp ((monomial_le_degreeOf 0 hm).trans hA0.le)
      have hB_zero : B.coeff (m + Finsupp.single 0 1) = 0 :=
        coeff_eq_zero_of_degreeOf_lt (i := 0) (by simp [hB0])
      have hcoeff : (A * X 0 + B).coeff (m + Finsupp.single 0 1) ≠ 0 := by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hB_zero, add_zero, X,
          coeff_mul_monomial, mul_one]
        exact mem_support_iff.mp hm
      have hle := monomial_le_degreeOf 0 (mem_support_iff.mpr hcoeff)
      have hval : (m + Finsupp.single 0 1 : Fin 4 →₀ ℕ) 0 = 1 := by simp [hm0]
      omega
  have hPne : A * X 0 + B ≠ 0 := by
    intro h0
    rw [h0, degreeOf_zero] at hP0
    omega
  -- Helper: any `X₀`-free divisor `U` of `A * X₀ + B` divides both `A` and `B`, hence is a unit.
  have hdiv_unit : ∀ U V : MvPolynomial (Fin 4) ℂ, A * X 0 + B = U * V → U.degreeOf 0 = 0 →
      IsUnit U := by
    intro U V hUV hU0
    have hVne : V ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hUV
      exact hPne hUV
    have hUne : U ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hUV
      exact hPne hUV
    have hV0 : V.degreeOf 0 = 1 := by
      have := degreeOf_mul_eq (n := 0) hUne hVne
      rw [← hUV, hP0, hU0, zero_add] at this
      exact this.symm
    -- Split V = V₁ * X 0 + V₀ via finSuccEquiv
    set e := MvPolynomial.finSuccEquiv ℂ 3
    have hdeg_eU : (e U).natDegree = 0 := by rw [MvPolynomial.natDegree_finSuccEquiv, hU0]
    have hdeg_eA : (e A).natDegree = 0 := by rw [MvPolynomial.natDegree_finSuccEquiv, hA0]
    have hdeg_eB : (e B).natDegree = 0 := by rw [MvPolynomial.natDegree_finSuccEquiv, hB0]
    have heUV := congrArg e hUV
    rw [map_add, map_mul, map_mul, MvPolynomial.finSuccEquiv_X_zero] at heUV
    have hcoeff1 := congrArg (fun p : Polynomial (MvPolynomial (Fin 3) ℂ) => p.coeff 1) heUV
    have hcoeff0 := congrArg (fun p : Polynomial (MvPolynomial (Fin 3) ℂ) => p.coeff 0) heUV
    have heU_eq : e U = Polynomial.C ((e U).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hdeg_eU
    have heA_eq : e A = Polynomial.C ((e A).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hdeg_eA
    have heB_eq : e B = Polynomial.C ((e B).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hdeg_eB
    rw [heU_eq, heA_eq, heB_eq] at hcoeff1 hcoeff0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X,
      Polynomial.coeff_C_succ, add_zero, Polynomial.coeff_C_zero, Polynomial.coeff_X_zero,
      mul_zero, zero_add] at hcoeff1 hcoeff0
    -- Pull back divisibility through e.symm ∘ Polynomial.C
    let incl : MvPolynomial (Fin 3) ℂ →+* MvPolynomial (Fin 4) ℂ :=
      e.symm.toRingHom.comp Polynomial.C
    have hincl : ∀ F : MvPolynomial (Fin 4) ℂ, F.degreeOf 0 = 0 →
        incl ((e F).coeff 0) = F := by
      intro F hF0
      have hFdeg : (e F).natDegree = 0 := by rw [MvPolynomial.natDegree_finSuccEquiv, hF0]
      change e.symm (Polynomial.C ((e F).coeff 0)) = F
      rw [← Polynomial.eq_C_of_natDegree_eq_zero hFdeg, AlgEquiv.symm_apply_apply]
    have hdvdA : U ∣ A := by
      refine ⟨incl ((e V).coeff 1), ?_⟩
      rw [← hincl A hA0, ← hincl U hU0, hcoeff1, map_mul]
    have hdvdB : U ∣ B := by
      refine ⟨incl ((e V).coeff 0), ?_⟩
      rw [← hincl B hB0, ← hincl U hU0, hcoeff0, map_mul]
    exact hrel hdvdA hdvdB
  refine ⟨fun hu => by have := degreeOf_eq_zero_of_isUnit hu 0; omega, fun U V hUV => ?_⟩
  have hUne : U ≠ 0 := by rintro rfl; rw [zero_mul] at hUV; exact hPne hUV
  have hVne : V ≠ 0 := by rintro rfl; rw [mul_zero] at hUV; exact hPne hUV
  have hsum : U.degreeOf 0 + V.degreeOf 0 = 1 := by
    rw [← degreeOf_mul_eq hUne hVne, ← hUV, hP0]
  rcases Nat.eq_zero_or_pos (U.degreeOf 0) with hU0 | hUpos
  · exact Or.inl (hdiv_unit U V hUV hU0)
  · have hV0 : V.degreeOf 0 = 0 := by omega
    exact Or.inr (hdiv_unit V U (hUV.trans (mul_comm U V)) hV0)

theorem irreducible_X_coord (i : Fin 4) : Irreducible (X i : MvPolynomial (Fin 4) ℂ) := by
  have h := irreducible_X_sub_C i 0
  simpa using h

/-- **O3 Witness 1 (genuine rank-1 torus-stabilizer irreducible outside the `(X₀, X₃)`-slice on
non-degenerate `π`-derived data):**
with `a = π log π + π² log π + i`, `b = π log π`, `γ = π² log π`, `τ = π`
(`LinearIndependent ℚ ![a, b, γ]` and `τ ∉ ℚ`), the irreducible polynomial `Q = X₀ X₁ - X₂ X₃`
has `deg₀ = deg₁ = deg₂ = deg₃ = 1` (`1 ≤ deg₁ + deg₂`), is genuinely stabilized by the nontrivial
lattice element `(0, 2)`, equals `liftRankOne ![1, 0, 0] ![0, 1, 1] 1 (X₀ X₃ - 1)`, and
unconditionally satisfies the on-scale `polyDegWeight` bound for all `N ≥ 4`. -/
theorem o3_rankOne_stabilizer_nondegenerate_witness :
    let a₀ : ℂ := ((Real.pi * Real.log Real.pi : ℝ) : ℂ)
    let b₀ : ℂ := ((Real.pi ^ 2 * Real.log Real.pi : ℝ) : ℂ)
    let a : ℂ := a₀ + b₀ + Complex.I
    let b : ℂ := a₀
    let γ : ℂ := b₀
    let τ : ℂ := (Real.pi : ℂ)
    let Q : MvPolynomial (Fin 4) ℂ := X 0 * X 1 - X 2 * X 3
    LinearIndependent ℚ ![a, b, γ] ∧
      (¬ ∃ q : ℚ, τ = (q : ℂ)) ∧
      Irreducible Q ∧
      Q.degreeOf 0 = 1 ∧ Q.degreeOf 1 = 1 ∧ Q.degreeOf 2 = 1 ∧ Q.degreeOf 3 = 1 ∧
      gridElem a b γ τ 0 2 ∈ idealStabilizer (Ideal.span {Q}) ∧
      Q = liftRankOne ![1, 0, 0] ![0, 1, 1] 1 (X 0 * X 3 - C 1) ∧
      ∀ N : ℕ, 4 ≤ N →
        8 * (N ^ 18 + 1) * (N ^ 7 + 1) * gridJetSum a b γ τ (N ^ 18) (N ^ 11) Q ≤
          polyDegWeight (N ^ 18) (N ^ 7) Q * (N ^ 18 * (N ^ 11) ^ 2) := by
  intro a₀ b₀ a b γ τ Q
  have h3_base : LinearIndependent ℚ ![a₀, b₀, Complex.I] := pi_data_nondegenerate.1
  have hτ : ¬ ∃ q : ℚ, τ = (q : ℂ) := pi_data_nondegenerate.2
  have h3 : LinearIndependent ℚ ![a, b, γ] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : (g 0 + g 1) • a₀ + (g 0 + g 2) • b₀ + g 0 • Complex.I = 0 := by
      rw [Fin.sum_univ_three] at hg
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, a, b, γ,
        Rat.smul_def] at hg ⊢
      push_cast
      linear_combination hg
    have hzero := Fintype.linearIndependent_iff.mp h3_base ![g 0 + g 1, g 0 + g 2, g 0] (by
      rw [Fin.sum_univ_three]
      simpa [add_assoc] using hsum)
    have h0 : g 0 = 0 := by simpa using hzero 2
    have h1 : g 0 + g 1 = 0 := by simpa using hzero 0
    have h2 : g 0 + g 2 = 0 := by simpa using hzero 1
    fin_cases i
    · exact h0
    · change g 1 = 0; linarith
    · change g 2 = 0; linarith
  have hQ_eq : Q = X 1 * X 0 + (-(X 2 * X 3)) := by
    dsimp only [Q]; ring
  have hQ_irr : Irreducible Q := by
    rw [hQ_eq]
    refine irreducible_mul_X0_add (X_ne_zero 1) (degreeOf_X_of_ne (by decide)) ?_ ?_
    · rw [degreeOf_neg]
      refine Nat.le_zero.mp ((degreeOf_mul_le 0 _ _).trans ?_)
      rw [degreeOf_X_of_ne (by decide), degreeOf_X_of_ne (by decide)]
    · rw [(irreducible_X_coord 1).isRelPrime_iff_not_dvd]
      rintro ⟨R, hR⟩
      have hev := congrArg (eval ![0, 0, 1, 1]) hR
      simp at hev
  have hQ_lift : Q = liftRankOne ![1, 0, 0] ![0, 1, 1] 1 (X 0 * X 3 - C 1) := by
    have hsub : (X 0 * X 3 - C 1 : MvPolynomial (Fin 4) ℂ) =
        X 0 * (X 3 : MvPolynomial (Fin 4) ℂ) ^ 1 + (-C 1) * (X 3 : MvPolynomial (Fin 4) ℂ) ^ 0 := by
      simp [sub_eq_add_neg]
    rw [hsub, liftRankOne_add,
      liftRankOne_mul_X3_pow ![1, 0, 0] ![0, 1, 1] le_rfl (degreeOf_X_of_ne (by decide)),
      liftRankOne_mul_X3_pow ![1, 0, 0] ![0, 1, 1] (Nat.zero_le 1) (by rw [degreeOf_neg, degreeOf_C])]
    simp only [monomTorus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      pow_zero, pow_one, Nat.sub_self, Nat.sub_zero, one_mul, mul_one, map_one, Q]
    ring
  have hQt1 : (X 0 * X 3 - C 1 : MvPolynomial (Fin 4) ℂ).degreeOf 1 = 0 := by
    refine Nat.le_zero.mp ((degreeOf_sub_le 1 _ _).trans (max_le ?_ (by simp)))
    refine (degreeOf_mul_le 1 _ _).trans ?_
    rw [degreeOf_X_of_ne (by decide), degreeOf_X_of_ne (by decide)]
  have hQt2 : (X 0 * X 3 - C 1 : MvPolynomial (Fin 4) ℂ).degreeOf 2 = 0 := by
    refine Nat.le_zero.mp ((degreeOf_sub_le 2 _ _).trans (max_le ?_ (by simp)))
    refine (degreeOf_mul_le 2 _ _).trans ?_
    rw [degreeOf_X_of_ne (by decide), degreeOf_X_of_ne (by decide)]
  have hQt_mem : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 3 1 ∈
      (X 0 * X 3 - C 1 : MvPolynomial (Fin 4) ℂ).support := by
    rw [mem_support_iff, coeff_sub, X, X, monomial_mul_monomial, coeff_monomial, coeff_C]
    have hne0 : (0 : Fin 4 →₀ ℕ) ≠ Finsupp.single 0 1 + Finsupp.single 3 1 := by
      intro h
      have := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
      simp at this
    simp [hne0]
  have hQt3 : (X 0 * X 3 - C 1 : MvPolynomial (Fin 4) ℂ).degreeOf 3 = 1 := by
    refine le_antisymm ?_ (by simpa using monomial_le_degreeOf 3 hQt_mem)
    refine (degreeOf_sub_le 3 _ _).trans (max_le ?_ (by simp))
    refine (degreeOf_mul_le 3 _ _).trans ?_
    rw [degreeOf_X_of_ne (by decide), degreeOf_X_eq_one]
  have hQ0 : Q.degreeOf 0 = 1 := by
    rw [hQ_lift, degreeOf_zero_liftRankOne_eq (fun j => by fin_cases j <;> simp)
      ⟨0, Or.inl (by decide)⟩ hQt1 hQt2 hQt3.le]
    refine le_antisymm ?_ (by simpa using monomial_le_degreeOf 0 hQt_mem)
    refine (degreeOf_sub_le 0 _ _).trans (max_le ?_ (by simp))
    refine (degreeOf_mul_le 0 _ _).trans ?_
    rw [degreeOf_X_eq_one, degreeOf_X_of_ne (by decide)]
  have hQ_deg_j : ∀ j : Fin 3, Q.degreeOf j.succ = 1 := by
    have hQt_ne : (X 0 * X 3 - C 1 : MvPolynomial (Fin 4) ℂ) ≠ 0 := by
      intro h; rw [h, degreeOf_zero] at hQt3; omega
    have hQt_c0 : coeffX3 0 (X 0 * X 3 - C 1 : MvPolynomial (Fin 4) ℂ) ≠ 0 := by
      intro h
      have h0' := congrArg (fun P => P.coeff 0) h
      rw [coeff_coeffX3] at h0'
      simp only [↓reduceIte, Finsupp.single_zero, add_zero,
        coeff_sub, coeff_zero_C, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0'
      have hx0 : (X 0 * X 3 : MvPolynomial (Fin 4) ℂ).coeff 0 = 0 := by
        rw [X, X, monomial_mul_monomial, coeff_monomial]
        have hne0 : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 3 1 ≠ 0 := by
          intro h'
          have := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h'
          simp at this
        simp [hne0]
      rw [hx0, zero_sub] at h0'
      norm_num at h0'
    intro j
    have h := degreeOf_succ_liftRankOne_eq (vp := ![1, 0, 0]) (vm := ![0, 1, 1])
      (fun j' => by fin_cases j' <;> simp) ⟨0, Or.inl (by decide)⟩ hQt_ne hQt1 hQt2 hQt_c0 j
    rw [hQt3, ← hQ_lift] at h
    fin_cases j <;> simpa using h
  have hQ1 : Q.degreeOf 1 = 1 := hQ_deg_j 0
  have hQ2 : Q.degreeOf 2 = 1 := hQ_deg_j 1
  have hQ3 : Q.degreeOf 3 = 1 := hQ_deg_j 2
  have hst : gridElem a b γ τ 0 2 ∈ idealStabilizer (Ideal.span {Q}) := by
    refine mem_stabilizer_span_of_eq_C_mul (Complex.exp_ne_zero (a * ((2 : ℂ) * τ))) ?_
    dsimp only [Q]
    rw [map_sub, map_mul, map_mul, translatePoly_X, translatePoly_X, translatePoly_X,
      translatePoly_X]
    show (X 0 + C ((0 : ℤ) : ℂ)) * (C (Complex.exp (a * (((0 : ℤ) : ℂ) + ((2 : ℤ) : ℂ) * τ))) * X 1) -
        (C (Complex.exp (b * (((0 : ℤ) : ℂ) + ((2 : ℤ) : ℂ) * τ))) * X 2) *
          (C (Complex.exp (γ * (((2 : ℤ) : ℂ) * τ))) * X 3) =
      C (Complex.exp (a * ((2 : ℂ) * τ))) * (X 0 * X 1 - X 2 * X 3)
    have hexp : Complex.exp (b * (((0 : ℤ) : ℂ) + ((2 : ℤ) : ℂ) * τ)) *
        Complex.exp (γ * (((2 : ℤ) : ℂ) * τ)) = Complex.exp (a * ((2 : ℂ) * τ)) := by
      have harg : a * ((2 : ℂ) * τ) =
          (b * (((0 : ℤ) : ℂ) + ((2 : ℤ) : ℂ) * τ) + γ * (((2 : ℤ) : ℂ) * τ)) +
            (2 * Real.pi * Complex.I) := by
        simp only [a, b, γ, τ]
        push_cast
        ring
      rw [← Complex.exp_add]
      conv_rhs => rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hexp1 : Complex.exp (a * (((0 : ℤ) : ℂ) + ((2 : ℤ) : ℂ) * τ)) =
        Complex.exp (a * ((2 : ℂ) * τ)) := by
      congr 1; push_cast; ring
    calc ((X 0 : MvPolynomial (Fin 4) ℂ) + C ((0 : ℤ) : ℂ)) *
            (C (Complex.exp (a * (((0 : ℤ) : ℂ) + ((2 : ℤ) : ℂ) * τ))) * X 1) -
          (C (Complex.exp (b * (((0 : ℤ) : ℂ) + ((2 : ℤ) : ℂ) * τ))) * X 2) *
            (C (Complex.exp (γ * (((2 : ℤ) : ℂ) * τ))) * X 3)
        = C (Complex.exp (a * (((0 : ℤ) : ℂ) + ((2 : ℤ) : ℂ) * τ))) * (X 0 * X 1) -
            C (Complex.exp (b * (((0 : ℤ) : ℂ) + ((2 : ℤ) : ℂ) * τ)) *
              Complex.exp (γ * (((2 : ℤ) : ℂ) * τ))) * (X 2 * X 3) := by
            simp only [Int.cast_zero, map_zero, add_zero, map_mul]
            ring
      _ = C (Complex.exp (a * ((2 : ℂ) * τ))) * (X 0 * X 1 - X 2 * X 3) := by
            rw [hexp1, hexp]
            ring
  refine ⟨h3, hτ, hQ_irr, hQ0, hQ1, hQ2, hQ3, hst, hQ_lift, fun N hN => ?_⟩
  have h1le : 1 ≤ N ^ 7 := Nat.one_le_pow 7 N (by omega)
  exact nontrivial_stabilizer_weighted_gridJetSum_le_onScale h3
    (fun h => hτ ⟨0, by simpa using h⟩) hN hQ_irr (by omega) (by omega) (by omega) (by omega)
    (Or.inr (by decide)) hst

/-- **O3 Witness 2 (`v₃ = 0` / `γ' = 0` branch on non-degenerate data):**
with `a = π log π + i`, `b = π log π`, `γ = π² log π`, `τ = π` (`LinearIndependent ℚ ![a, b, γ]`,
`τ ∉ ℚ`), the irreducible polynomial `Q = X₀ X₁ - X₂` has `v = (1, -1, 0)` (hence `v₃ = 0` and
pulled-back parameter `γ' = γ · 0 = 0`), is stabilized by `(0, 2)`, satisfies
`dW γ Q = X₁` (`liftRankOne ![1, 0, 0] ![0, 1, 0] 1 (dW 0 (X₀ X₃ - 1))`), and unconditionally
satisfies the on-scale `polyDegWeight` bound for all `N ≥ 4`. -/
theorem o3_v3_zero_rankOne_witness :
    let a₀ : ℂ := ((Real.pi * Real.log Real.pi : ℝ) : ℂ)
    let b₀ : ℂ := ((Real.pi ^ 2 * Real.log Real.pi : ℝ) : ℂ)
    let a : ℂ := a₀ + Complex.I
    let b : ℂ := a₀
    let γ : ℂ := b₀
    let τ : ℂ := (Real.pi : ℂ)
    let Q : MvPolynomial (Fin 4) ℂ := X 0 * X 1 - X 2
    LinearIndependent ℚ ![a, b, γ] ∧
      (¬ ∃ q : ℚ, τ = (q : ℂ)) ∧
      Irreducible Q ∧
      Q.degreeOf 0 = 1 ∧ Q.degreeOf 1 = 1 ∧ Q.degreeOf 2 = 1 ∧ Q.degreeOf 3 = 0 ∧
      gridElem a b γ τ 0 2 ∈ idealStabilizer (Ideal.span {Q}) ∧
      dW γ Q = X 1 ∧
      ∀ N : ℕ, 4 ≤ N →
        8 * (N ^ 18 + 1) * (N ^ 7 + 1) * gridJetSum a b γ τ (N ^ 18) (N ^ 11) Q ≤
          polyDegWeight (N ^ 18) (N ^ 7) Q * (N ^ 18 * (N ^ 11) ^ 2) := by
  intro a₀ b₀ a b γ τ Q
  have h3_base : LinearIndependent ℚ ![a₀, b₀, Complex.I] := pi_data_nondegenerate.1
  have hτ : ¬ ∃ q : ℚ, τ = (q : ℂ) := pi_data_nondegenerate.2
  have h3 : LinearIndependent ℚ ![a, b, γ] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : (g 0 + g 1) • a₀ + g 2 • b₀ + g 0 • Complex.I = 0 := by
      rw [Fin.sum_univ_three] at hg
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, a, b, γ,
        Rat.smul_def] at hg ⊢
      push_cast
      linear_combination hg
    have hzero := Fintype.linearIndependent_iff.mp h3_base ![g 0 + g 1, g 2, g 0] (by
      rw [Fin.sum_univ_three]
      simpa [add_assoc] using hsum)
    have h0 : g 0 = 0 := by simpa using hzero 2
    have h1 : g 0 + g 1 = 0 := by simpa using hzero 0
    have h2 : g 2 = 0 := by simpa using hzero 1
    fin_cases i
    · exact h0
    · change g 1 = 0; linarith
    · exact h2
  have hQ_eq : Q = X 1 * X 0 + (-X 2) := by dsimp only [Q]; ring
  have hQ_irr : Irreducible Q := by
    rw [hQ_eq]
    refine irreducible_mul_X0_add (X_ne_zero 1) (degreeOf_X_of_ne (by decide))
      (by rw [degreeOf_neg, degreeOf_X_of_ne (by decide)]) ?_
    rw [(irreducible_X_coord 1).isRelPrime_iff_not_dvd]
    rintro ⟨R, hR⟩
    have hev := congrArg (eval ![0, 0, 1, 0]) hR
    simp at hev
  have hQ0 : Q.degreeOf 0 = 1 := by
    refine le_antisymm ?_ ?_
    · refine (degreeOf_sub_le 0 _ _).trans (max_le ?_ (by rw [degreeOf_X_of_ne (by decide)]; omega))
      refine (degreeOf_mul_le 0 _ _).trans ?_
      rw [degreeOf_X_eq_one, degreeOf_X_of_ne (by decide)]
    · have hm : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 1 ∈ Q.support := by
        rw [mem_support_iff]
        dsimp only [Q]
        rw [coeff_sub, X, X, monomial_mul_monomial, coeff_monomial, coeff_X]
        have hne : Finsupp.single (2 : Fin 4) 1 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
          intro h
          have := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
          simp at this
        simp [hne]
      simpa using monomial_le_degreeOf 0 hm
  have hQ1 : Q.degreeOf 1 = 1 := by
    refine le_antisymm ?_ ?_
    · refine (degreeOf_sub_le 1 _ _).trans (max_le ?_ (by rw [degreeOf_X_of_ne (by decide)]; omega))
      refine (degreeOf_mul_le 1 _ _).trans ?_
      rw [degreeOf_X_of_ne (by decide), degreeOf_X_eq_one]
    · have hm : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 1 ∈ Q.support := by
        rw [mem_support_iff]
        dsimp only [Q]
        rw [coeff_sub, X, X, monomial_mul_monomial, coeff_monomial, coeff_X]
        have hne : Finsupp.single (2 : Fin 4) 1 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
          intro h
          have := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
          simp at this
        simp [hne]
      simpa using monomial_le_degreeOf 1 hm
  have hQ2 : Q.degreeOf 2 = 1 := by
    refine le_antisymm ?_ ?_
    · refine (degreeOf_sub_le 2 _ _).trans (max_le ?_ (by rw [degreeOf_X_eq_one]))
      refine (degreeOf_mul_le 2 _ _).trans ?_
      rw [degreeOf_X_of_ne (by decide), degreeOf_X_of_ne (by decide)]
      omega
    · have hm : Finsupp.single (2 : Fin 4) 1 ∈ Q.support := by
        rw [mem_support_iff]
        dsimp only [Q]
        rw [coeff_sub, X, X, monomial_mul_monomial, coeff_monomial, coeff_X]
        have hne : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 1 ≠ Finsupp.single 2 1 := by
          intro h
          have := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
          simp at this
        simp [hne]
      simpa using monomial_le_degreeOf 2 hm
  have hQ3 : Q.degreeOf 3 = 0 := by
    refine Nat.le_zero.mp ((degreeOf_sub_le 3 _ _).trans
      (max_le ?_ (by rw [degreeOf_X_of_ne (by decide)])))
    refine (degreeOf_mul_le 3 _ _).trans ?_
    rw [degreeOf_X_of_ne (by decide), degreeOf_X_of_ne (by decide)]
  have hst : gridElem a b γ τ 0 2 ∈ idealStabilizer (Ideal.span {Q}) := by
    refine mem_stabilizer_span_of_eq_C_mul (Complex.exp_ne_zero (a * ((2 : ℂ) * τ))) ?_
    dsimp only [Q]
    rw [map_sub, map_mul, translatePoly_X, translatePoly_X, translatePoly_X]
    show (X 0 + C ((0 : ℤ) : ℂ)) * (C (Complex.exp (a * (((0 : ℤ) : ℂ) + ((2 : ℤ) : ℂ) * τ))) * X 1) -
        C (Complex.exp (b * (((0 : ℤ) : ℂ) + ((2 : ℤ) : ℂ) * τ))) * X 2 =
      C (Complex.exp (a * ((2 : ℂ) * τ))) * (X 0 * X 1 - X 2)
    have hexp1 : Complex.exp (a * (((0 : ℤ) : ℂ) + ((2 : ℤ) : ℂ) * τ)) =
        Complex.exp (a * ((2 : ℂ) * τ)) := by
      congr 1; push_cast; ring
    have hexp2 : Complex.exp (b * (((0 : ℤ) : ℂ) + ((2 : ℤ) : ℂ) * τ)) =
        Complex.exp (a * ((2 : ℂ) * τ)) := by
      have harg : a * ((2 : ℂ) * τ) =
          b * (((0 : ℤ) : ℂ) + ((2 : ℤ) : ℂ) * τ) + (2 * Real.pi * Complex.I) := by
        simp only [a, b, τ]
        push_cast
        ring
      conv_rhs => rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp1, hexp2]
    simp only [Int.cast_zero, map_zero, add_zero]
    ring
  have hdW_Q : dW γ Q = X 1 := by
    dsimp only [Q]
    rw [map_sub, Derivation.leibniz, dW_X0, dW_X1, dW_X2]
    simp
  refine ⟨h3, hτ, hQ_irr, hQ0, hQ1, hQ2, hQ3, hst, hdW_Q, fun N hN => ?_⟩
  have h1le : 1 ≤ N ^ 7 := Nat.one_le_pow 7 N (by omega)
  exact nontrivial_stabilizer_weighted_gridJetSum_le_onScale h3
    (fun h => hτ ⟨0, by simpa using h⟩) hN hQ_irr (by omega) (by omega) (by omega) (by omega)
    (Or.inr (by decide)) hst

/-- **O3 Witness 3 (nonzero gauge shift `c = i ≠ 0` preserving exact higher jet order `= 2`):**
for `vp = ![1, 0, 0]`, `vm = ![0, 1, 1]`, `r = 1`, `γ = i`, `F = (X₀ - 1) X₃ + i (X₃ - 1)`,
and `p = ![1, 1, 1, 1]`, the gauge shift is `c = i ≠ 0`, yet `liftRankOne vp vm 1 F` and `F` both
have exact jet order `2` (for every `T ≥ 2`) along `dW i` and `dW (-i)` respectively. -/
theorem o3_gauge_twist_nonzero_c_witness :
    let vp : Fin 3 → ℕ := ![1, 0, 0]
    let vm : Fin 3 → ℕ := ![0, 1, 1]
    let F : MvPolynomial (Fin 4) ℂ := (X 0 - C 1) * X 3 + C Complex.I * (X 3 - C 1)
    let p : Fin 4 → ℂ := ![1, 1, 1, 1]
    (Complex.I * (1 : ℂ) * (vm 2 : ℂ) ≠ 0) ∧
      ∀ T : ℕ, 2 ≤ T →
        jetOrder Complex.I p T (liftRankOne vp vm 1 F) = 2 ∧
          jetOrder (-Complex.I) (rankOneProjPt vp vm p) T F = 2 := by
  intro vp vm F p
  have hc_ne : Complex.I * (1 : ℂ) * (vm 2 : ℂ) ≠ 0 := by
    simp [vm]
  have hF1 : F.degreeOf 1 = 0 := by
    have hA : (X 0 - C 1 : MvPolynomial (Fin 4) ℂ).degreeOf 1 = 0 :=
      Nat.le_zero.mp ((degreeOf_X_sub_C_le 0 1 1).trans (by decide))
    have hB : (X 3 - C 1 : MvPolynomial (Fin 4) ℂ).degreeOf 1 = 0 :=
      Nat.le_zero.mp ((degreeOf_X_sub_C_le 3 1 1).trans (by decide))
    refine Nat.le_zero.mp ((degreeOf_add_le 1 _ _).trans (max_le ?_ ?_))
    · refine (degreeOf_mul_le 1 _ _).trans ?_
      rw [hA, degreeOf_X_of_ne (by decide)]
    · exact (degreeOf_C_mul_le (X 3 - C 1) 1 Complex.I).trans hB.le
  have hF2 : F.degreeOf 2 = 0 := by
    have hA : (X 0 - C 1 : MvPolynomial (Fin 4) ℂ).degreeOf 2 = 0 :=
      Nat.le_zero.mp ((degreeOf_X_sub_C_le 0 2 1).trans (by decide))
    have hB : (X 3 - C 1 : MvPolynomial (Fin 4) ℂ).degreeOf 2 = 0 :=
      Nat.le_zero.mp ((degreeOf_X_sub_C_le 3 2 1).trans (by decide))
    refine Nat.le_zero.mp ((degreeOf_add_le 2 _ _).trans (max_le ?_ ?_))
    · refine (degreeOf_mul_le 2 _ _).trans ?_
      rw [hA, degreeOf_X_of_ne (by decide)]
    · exact (degreeOf_C_mul_le (X 3 - C 1) 2 Complex.I).trans hB.le
  have hF3 : F.degreeOf 3 ≤ 1 := by
    have hA : (X 0 - C 1 : MvPolynomial (Fin 4) ℂ).degreeOf 3 = 0 :=
      Nat.le_zero.mp ((degreeOf_X_sub_C_le 0 3 1).trans (by decide))
    have hB : (X 3 - C 1 : MvPolynomial (Fin 4) ℂ).degreeOf 3 ≤ 1 :=
      (degreeOf_X_sub_C_le 3 3 1).trans (by decide)
    refine (degreeOf_add_le 3 _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_mul_le 3 _ _).trans ?_
      rw [hA, degreeOf_X_eq_one]
    · exact (degreeOf_C_mul_le (X 3 - C 1) 3 Complex.I).trans hB
  have hproj : rankOneProjPt vp vm p = ![1, 0, 0, 1] := by
    funext i
    fin_cases i <;> simp [rankOneProjPt, monomTorus, vp, vm, p]
  have hd1 : dW (-Complex.I) F = C Complex.I * (X 0 - C 1) * X 3 := by
    dsimp only [F]
    rw [map_add, Derivation.leibniz, Derivation.leibniz, dW_C, map_sub, dW_X0, dW_C, dW_X3,
      map_sub, dW_X3, dW_C]
    simp only [smul_eq_mul, map_neg, mul_zero, sub_zero, add_zero]
    have hI2 : (C Complex.I : MvPolynomial (Fin 4) ℂ) * C Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    linear_combination hI2 * X 3
  have hd2 : dW (-Complex.I) (dW (-Complex.I) F) =
      C Complex.I * X 3 - (X 0 - C 1) * X 3 := by
    rw [hd1]
    rw [Derivation.leibniz, Derivation.leibniz, dW_C, map_sub, dW_X0, dW_C, dW_X3]
    simp only [smul_eq_mul, map_neg]
    have hI2 : (C Complex.I : MvPolynomial (Fin 4) ℂ) * C Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    linear_combination hI2 * (X 0 - C 1) * X 3
  have hordF : ∀ T : ℕ, 2 ≤ T → jetOrder (-Complex.I) (rankOneProjPt vp vm p) T F = 2 := by
    intro T hT
    rw [jetOrder_eq_iff, hproj]
    refine ⟨hT, ?_, ?_⟩
    · intro t ht
      interval_cases t
      · simp [F]
      · rw [Function.iterate_one, hd1]
        simp
    · intro _
      rw [Function.iterate_succ_apply', Function.iterate_one, hd2]
      simp [Complex.I_ne_zero]
  refine ⟨hc_ne, fun T hT => ?_⟩
  have hlift_eq := jetOrder_liftRankOne Complex.I vp vm 1 T (p := p) hF1 hF2 hF3
    (by simp [monomTorus, vm, p])
  have hgam : Complex.I * ((vp 2 : ℂ) - (vm 2 : ℂ)) = -Complex.I := by
    simp [vp, vm]
  rw [hgam] at hlift_eq
  exact ⟨hlift_eq.trans (hordF T hT), hordF T hT⟩

/-- **O3 Witness 4 (hypothesis necessity of `coeffX3 0 Q̃ ≠ 0` in
`irreducible_of_irreducible_liftRankOne`):**
for `vp = ![0, 0, 0]`, `vm = ![1, 0, 0]`, and `Q̃ = X₃ * (X₀ - X₃)`, the polynomial `Q̃` is
REDUCIBLE (because `coeffX3 0 Q̃ = 0`, i.e., `X₃ ∣ Q̃`), yet its lift
`liftRankOne vp vm (Q̃.degreeOf 3) Q̃ = X₀ * X₁ - 1` is IRREDUCIBLE! -/
theorem o3_coeffX3_zero_ne_zero_necessary :
    let vp : Fin 3 → ℕ := ![0, 0, 0]
    let vm : Fin 3 → ℕ := ![1, 0, 0]
    let Qtilde : MvPolynomial (Fin 4) ℂ := X 3 * (X 0 - X 3)
    (¬ Irreducible Qtilde) ∧
      coeffX3 0 Qtilde = 0 ∧
      Qtilde.degreeOf 3 = 2 ∧
      liftRankOne vp vm (Qtilde.degreeOf 3) Qtilde = X 0 * X 1 - C 1 ∧
      Irreducible (liftRankOne vp vm (Qtilde.degreeOf 3) Qtilde) := by
  intro vp vm Qtilde
  have hnot_irr : ¬ Irreducible Qtilde := by
    intro h
    rcases h.isUnit_or_isUnit (rfl : Qtilde = X 3 * (X 0 - X 3)) with hu1 | hu2
    · exact not_isUnit_X3 hu1
    · have := eval_ne_zero_of_isUnit hu2 (fun _ => 0)
      simp at this
  have hc0 : coeffX3 0 Qtilde = 0 := by
    dsimp only [Qtilde]
    rw [coeffX3_zero_mul]
    have hX3 : coeffX3 0 (X 3 : MvPolynomial (Fin 4) ℂ) = 0 := by
      have h1 : (X 3 : MvPolynomial (Fin 4) ℂ) = (1 : MvPolynomial (Fin 4) ℂ) * X 3 ^ 1 := by simp
      rw [h1, coeffX3_mul_X3_pow (by simp) 1 0]
      simp
    rw [hX3, zero_mul]
  have hd3 : Qtilde.degreeOf 3 = 2 := by
    have hsub : Qtilde = X 0 * X 3 - X 3 ^ 2 := by dsimp only [Qtilde]; ring
    rw [hsub]
    refine le_antisymm ?_ ?_
    · refine (degreeOf_sub_le 3 _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_mul_le 3 _ _).trans ?_
        rw [degreeOf_X_of_ne (by decide), degreeOf_X_eq_one]
        omega
      · refine (degreeOf_pow_le 3 _ _).trans ?_
        rw [degreeOf_X_eq_one]
    · have hm : Finsupp.single (3 : Fin 4) 2 ∈ (X 0 * X 3 - X 3 ^ 2 : MvPolynomial (Fin 4) ℂ).support := by
        rw [mem_support_iff, coeff_sub, X_pow_eq_monomial, X, X, monomial_mul_monomial,
          coeff_monomial, coeff_monomial]
        have hne : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 3 1 ≠ Finsupp.single 3 2 := by
          intro h
          have := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
          simp at this
        simp [hne]
      simpa using monomial_le_degreeOf 3 hm
  have hlift : liftRankOne vp vm (Qtilde.degreeOf 3) Qtilde = X 0 * X 1 - C 1 := by
    rw [hd3]
    have hsub : Qtilde = X 0 * (X 3 : MvPolynomial (Fin 4) ℂ) ^ 1 +
        (-C 1) * (X 3 : MvPolynomial (Fin 4) ℂ) ^ 2 := by
      dsimp only [Qtilde]; simp only [pow_one, map_one]; ring
    rw [hsub, liftRankOne_add,
      liftRankOne_mul_X3_pow vp vm (by omega) (degreeOf_X_of_ne (by decide)),
      liftRankOne_mul_X3_pow vp vm le_rfl (by rw [degreeOf_neg, degreeOf_C])]
    simp only [monomTorus, vp, vm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      pow_zero, pow_one, Nat.sub_self, one_mul, mul_one]
    ring
  have hirr_lift : Irreducible (X 0 * X 1 - C 1 : MvPolynomial (Fin 4) ℂ) := by
    have hrew : (X 0 * X 1 - C 1 : MvPolynomial (Fin 4) ℂ) = X 1 * X 0 + (-C 1) := by ring
    rw [hrew]
    refine irreducible_mul_X0_add (X_ne_zero 1) (degreeOf_X_of_ne (by decide))
      (by rw [degreeOf_neg, degreeOf_C]) ?_
    have hu : IsUnit (-C 1 : MvPolynomial (Fin 4) ℂ) := by
      rw [map_one]
      exact isUnit_one.neg
    exact hu.isRelPrime_right
  refine ⟨hnot_irr, hc0, hd3, hlift, ?_⟩
  rw [hlift]
  exact hirr_lift

end S5_O3Witnesses

end PiTower.GaGm3RankOneStabilizerClosure
