import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.SuccPred.ENat
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8EllipticValenceAndComplexMultiplication
import PiTower.Verified.Round8SchneiderEllipticFoundation
import PiTower.Verified.Round8SchneiderQuasiPeriodsAndZeta
import PiTower.Verified.Round8SchneiderTauJetArithmetic
import PiTower.Verified.Round8WeierstrassDifferentialRing
import PiTower.Verified.Round8WeierstrassZetaAndLegendre

/-
# Chudnovsky strike, Nodes 3a, 4a and 4b: the summed multiplicity estimate

Conventions. A bivariate polynomial is `P : ℂ[X][Y]`. The inner variable `u` carries a function
`y` with `y' = -(x + κ)`, the outer variable `v` carries a function `x` with `x' = w` and
`w ^ 2 = 4 x ^ 3 - g₂ x - g₃`. So `P` along the curve is `P.evalEval (y z) (x z)`.

Node 4a (abstract form), `summed_multiplicity_estimate_of_injOn` and
`summed_multiplicity_estimate`: if `y` is algebraically independent of `x`, `x z₀ + κ ≠ 0`, and
`x - e` has order at most `m₀` at `z₀` for every `e`, then for `P ≠ 0` and pairwise distinct
shifts `c k`, the orders at `z₀` of `z ↦ P(y z + c k, x z)` sum to at most
`4 d₁ d₂ + 2 d₂ + m₀ d₁ |S|`, with `d₁ = P.natDegree` (degree in `x`) and `d₂ = degU P` (degree in
`y`).

Proof. (1) Chain rule along the curve. (2) `normDeriv P = (v + κ)² (∂_u P)² - g(v) (∂_v P)²` is
minus the product of `dP/dz` and its conjugate. (3) An irreducible `P` of positive degree in `u`
does not divide `normDeriv P`: at a point of the curve over a generic value of `x`, with a simple
root in `u`, local uniqueness for `Φ' = a Φ` would make `P` vanish along a curve
`z ↦ (± y z + c, x z)`. (4) The resultant of `P` and `normDeriv P` in `v` is a nonzero polynomial
`R` in `u` of degree at most `4 d₁ d₂ + 2 d₂`, and `ord P ≤ 1 + ord R(y)`. Distinct shifts give
distinct roots of `R`. (5) Induction over the prime factors of `P`.

Node 3a, `chudnovsky_zetaTwist_periodicity`: `zetaTwist L z = ζ z - κ z` with `κ = η₁ / ω₁` has
period `ω₁` and moves by `rowStep L ≠ 0` under `z ↦ z + ω₂`.

Node 4b, `chudnovsky_row_summed_multiplicity`: the estimate with `m₀ = 2` at the rows
`rowPt L k = ω₂ / 2 + k ω₂` of a period pair. The hypothesis `℘(ω₂ / 2) + κ ≠ 0` holds whenever
`g₂` and `g₃` are algebraic (`weierstrassP_half_omega2_add_kappa_ne_zero_of_isAlgebraic`).

Interfaces for the assembly. `exists_row_iteratedDeriv_ne_zero` is Node 4b in contrapositive
form. `auxPoly a = ∑ a (i, j) v ^ i u ^ j` with its value, its two degree bounds, its nonvanishing,
and `iteratedDeriv_auxPoly_rowPt`: its jets at the rows are the combinations of the jets of the
monomials `℘ ^ i * zetaTwist ^ j`.

O3. `o3_row_multiplicity_sharp`: the bound is attained by `(v - ℘(ω₂ / 2)) ^ d` for every `d` and
every set of rows. `o3_row_multiplicity_needs_ne_zero`: the hypothesis `P ≠ 0` cannot be dropped.
-/

namespace PiTower.Round8ChudnovskySummedMultiplicity

open Polynomial Filter Topology
open scoped Polynomial.Bivariate
open PiTower.Round8EllipticValenceAndComplexMultiplication (derivWeierstrassP_half discriminant_ne_zero)
open PiTower.Round8SchneiderEllipticFoundation (omega1_ne_zero int_comb_mem_lattice)
open PiTower.Round8SchneiderQuasiPeriodsAndZeta
  (weierstrassP_zeta_linear_alg_indep transcendental_weierstrassEta1_div_omega1)
open PiTower.Round8SchneiderTauJetArithmetic (isAlgebraic_weierstrassP_half_omega2)
open PiTower.Round8WeierstrassDifferentialRing
  (isPreconnected_compl_lattice hasDerivAt_weierstrassP hasDerivAt_derivWeierstrassP)
open PiTower.Round8WeierstrassZetaAndLegendre
  (weierstrassZeta weierstrassEta1 weierstrassEta2 hasDerivAt_weierstrassZeta
   weierstrassZeta_add_omega1 weierstrassZeta_add_omega2 legendre_det_ne_zero legendre_relation)

noncomputable section

variable {U : Set ℂ} {g₂ g₃ κ : ℂ} {x w y : ℂ → ℂ} {z₀ z₁ : ℂ}

/- ## Part A: bivariate calculus along a curve and the local uniqueness lemma -/

/-- Derivative of `P : ℂ[X][Y]` in the inner variable. -/
def innerDeriv (P : ℂ[X][Y]) : ℂ[X][Y] :=
  Bivariate.swap (derivative (Bivariate.swap P))

private lemma innerDeriv_add (P Q : ℂ[X][Y]) : innerDeriv (P + Q) = innerDeriv P + innerDeriv Q := by
  simp [innerDeriv]

private lemma innerDeriv_monomial_monomial (n m : ℕ) (r : ℂ) :
    innerDeriv (monomial n (monomial m r)) = monomial n (monomial (m - 1) (r * m)) := by
  have h : (monomial n r : ℂ[X]) * (m : ℂ[X]) = monomial n (r * m) := by
    rw [← C_eq_natCast, monomial_mul_C]
  simp [innerDeriv, Bivariate.swap_monomial_monomial, derivative_monomial, h]

private lemma evalEval_monomial_monomial (a b : ℂ) (n m : ℕ) (r : ℂ) :
    (monomial n (monomial m r) : ℂ[X][Y]).evalEval a b = r * a ^ m * b ^ n := by
  simp [evalEval, eval_monomial]

/-- Chain rule for a bivariate polynomial along a differentiable curve. -/
theorem hasDerivAt_evalEval {a b : ℂ → ℂ} {a' b' z : ℂ} (ha : HasDerivAt a a' z)
    (hb : HasDerivAt b b' z) (P : ℂ[X][Y]) :
    HasDerivAt (fun t => P.evalEval (a t) (b t))
      ((innerDeriv P).evalEval (a z) (b z) * a' + (derivative P).evalEval (a z) (b z) * b') z := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have := hp.add hq
    simp only [evalEval_add, innerDeriv_add, derivative_add]
    convert this using 1
    ring
  | monomial n q =>
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      have := hp.add hq
      simp only [map_add, evalEval_add, innerDeriv_add]
      convert this using 1
      ring
    | monomial m r =>
      have h1 : HasDerivAt (fun t => r * a t ^ m * b t ^ n)
          (r * ((m : ℂ) * a z ^ (m - 1) * a') * b z ^ n +
            r * a z ^ m * ((n : ℂ) * b z ^ (n - 1) * b')) z :=
        ((ha.pow m).const_mul r).mul (hb.pow n)
      have h2 : (derivative (monomial n (monomial m r) : ℂ[X][Y])).evalEval (a z) (b z) =
          r * a z ^ m * (n : ℂ) * b z ^ (n - 1) := by
        have h : (monomial m r : ℂ[X]) * (n : ℂ[X]) = monomial m (r * n) := by
          rw [← C_eq_natCast, monomial_mul_C]
        rw [derivative_monomial, h, evalEval_monomial_monomial]
        ring
      simp only [evalEval_monomial_monomial, innerDeriv_monomial_monomial, h2]
      convert h1 using 1
      ring

/-- Affine change of the inner variable: `(affU α β P)(u, v) = P(α u + β, v)`. -/
def affU (α β : ℂ) (P : ℂ[X][Y]) : ℂ[X][Y] :=
  P.map (compRingHom (C α * X + C β))

private lemma evalEval_affU (α β a b : ℂ) (P : ℂ[X][Y]) :
    (affU α β P).evalEval a b = P.evalEval (α * a + β) b := by
  simp only [affU, evalEval]
  rw [show (C b : ℂ[X]) = (compRingHom (C α * X + C β)) (C b) by simp]
  rw [eval_map_apply]
  simp [eval_comp]

private lemma affU_ne_zero {α : ℂ} (hα : α ≠ 0) (β : ℂ) {P : ℂ[X][Y]} (hP : P ≠ 0) : affU α β P ≠ 0 := by
  have hinj : Function.Injective (compRingHom (C α * X + C β : ℂ[X])) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    rw [coe_compRingHom_apply, comp_eq_zero_iff] at hp
    rcases hp with hp | ⟨_, hq⟩
    · exact hp
    · exfalso
      have h1 := congrArg (fun q : ℂ[X] => q.coeff 1) hq
      simp at h1
      exact hα h1
  exact (Polynomial.map_ne_zero_iff hinj).mpr hP

/-- **Local uniqueness for `Φ' = a Φ`.** An analytic solution vanishing at the base point vanishes
near it. -/
theorem eventually_eq_zero_of_deriv_eq_mul {Φ a : ℂ → ℂ} {z₁ : ℂ} (hΦ : AnalyticAt ℂ Φ z₁)
    (ha : AnalyticAt ℂ a z₁) (h0 : Φ z₁ = 0) (hode : ∀ᶠ z in 𝓝 z₁, deriv Φ z = a z * Φ z) :
    ∀ᶠ z in 𝓝 z₁, Φ z = 0 := by
  rw [← analyticOrderAt_eq_top]
  by_contra htop
  have h1 : analyticOrderAt (deriv Φ) z₁ + 1 = analyticOrderAt Φ z₁ := by
    have := hΦ.analyticOrderAt_deriv_add_one
    simpa [h0] using this
  have h2 : analyticOrderAt (deriv Φ) z₁ = analyticOrderAt a z₁ + analyticOrderAt Φ z₁ := by
    rw [analyticOrderAt_congr hode]
    exact analyticOrderAt_mul ha hΦ
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  rw [h2, ← hn] at h1
  by_cases hatop : analyticOrderAt a z₁ = ⊤
  · rw [hatop] at h1
    simp at h1
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hatop
    rw [← hk] at h1
    have h3 : (k + n + 1 : ℕ) = n := by exact_mod_cast h1
    omega


/- ## Part B: the norm of the derived polynomial and non-divisibility -/

/-- Norm of the derived polynomial: `(v + κ)² (∂_u P)² - (4 v³ - g₂ v - g₃) (∂_v P)²`. Along the
curve it equals `-(dP/dz) * (conjugate of dP/dz)`. -/
def normDeriv (g₂ g₃ κ : ℂ) (P : ℂ[X][Y]) : ℂ[X][Y] :=
  (X + C (C κ)) ^ 2 * innerDeriv P ^ 2 -
    (C (C 4) * X ^ 3 - C (C g₂) * X - C (C g₃)) * derivative P ^ 2

/-- Value of `normDeriv g₂ g₃ κ P` at a point `(a, b)`. -/
lemma evalEval_normDeriv (g₂ g₃ κ a b : ℂ) (P : ℂ[X][Y]) :
    (normDeriv g₂ g₃ κ P).evalEval a b =
      (b + κ) ^ 2 * (innerDeriv P).evalEval a b ^ 2 -
        (4 * b ^ 3 - g₂ * b - g₃) * (derivative P).evalEval a b ^ 2 := by
  simp only [normDeriv, evalEval_sub, evalEval_mul, evalEval_pow, evalEval_add, evalEval_X,
    evalEval_CC]

/-- Local form of the differential system at a point. -/
structure LocalODE (g₂ g₃ κ : ℂ) (x w y : ℂ → ℂ) (z₁ : ℂ) : Prop where
  hx : ∀ᶠ z in 𝓝 z₁, HasDerivAt x (w z) z
  hy : ∀ᶠ z in 𝓝 z₁, HasDerivAt y (-(x z + κ)) z
  curve : ∀ᶠ z in 𝓝 z₁, w z ^ 2 = 4 * x z ^ 3 - g₂ * x z - g₃

namespace LocalODE

/-- `x` is analytic at the base point. -/
lemma analyticAt_x (h : LocalODE g₂ g₃ κ x w y z₁) : AnalyticAt ℂ x z₁ :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (h.hx.mono fun _ hz => hz.differentiableAt)

/-- `y` is analytic at the base point. -/
lemma analyticAt_y (h : LocalODE g₂ g₃ κ x w y z₁) : AnalyticAt ℂ y z₁ :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (h.hy.mono fun _ hz => hz.differentiableAt)

/-- `w` is analytic at the base point. -/
lemma analyticAt_w (h : LocalODE g₂ g₃ κ x w y z₁) : AnalyticAt ℂ w z₁ :=
  h.analyticAt_x.deriv.congr (h.hx.mono fun _ hz => hz.deriv)

/-- Derivative of `P` along the curve `z ↦ (y z, x z)` near the base point. -/
lemma hasDerivAt_evalEval (h : LocalODE g₂ g₃ κ x w y z₁) (P : ℂ[X][Y]) :
    ∀ᶠ z in 𝓝 z₁, HasDerivAt (fun t => P.evalEval (y t) (x t))
      ((innerDeriv P).evalEval (y z) (x z) * (-(x z + κ)) +
        (derivative P).evalEval (y z) (x z) * w z) z := by
  filter_upwards [h.hx, h.hy] with z hxz hyz
  exact Round8ChudnovskySummedMultiplicity.hasDerivAt_evalEval hyz hxz P

/-- `P` along the curve `z ↦ (y z, x z)` is analytic at the base point. -/
lemma analyticAt_evalEval (h : LocalODE g₂ g₃ κ x w y z₁) (P : ℂ[X][Y]) :
    AnalyticAt ℂ (fun t => P.evalEval (y t) (x t)) z₁ :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr
    ((h.hasDerivAt_evalEval P).mono fun _ hz => hz.differentiableAt)

/-- Adding a constant to `y`. -/
lemma add_const (h : LocalODE g₂ g₃ κ x w y z₁) (c : ℂ) :
    LocalODE g₂ g₃ κ x w (fun z => y z + c) z₁ :=
  ⟨h.hx, h.hy.mono fun _ hz => hz.add_const c, h.curve⟩

/-- Reflection through the base point: `(x, w, y) ↦ (x ∘ ρ, -w ∘ ρ, -y ∘ ρ + β)`, `ρ z = 2 z₁ - z`. -/
lemma reflect (h : LocalODE g₂ g₃ κ x w y z₁) (β : ℂ) :
    LocalODE g₂ g₃ κ (fun z => x (2 * z₁ - z)) (fun z => -w (2 * z₁ - z))
      (fun z => -y (2 * z₁ - z) + β) z₁ := by
  have hρ : Tendsto (fun z : ℂ => 2 * z₁ - z) (𝓝 z₁) (𝓝 z₁) := by
    have : ContinuousAt (fun z : ℂ => 2 * z₁ - z) z₁ :=
      (continuous_const.sub continuous_id).continuousAt
    have h2 : (2 * z₁ - z₁ : ℂ) = z₁ := by ring
    simpa [ContinuousAt, h2] using this
  have hρd : ∀ z : ℂ, HasDerivAt (fun z : ℂ => 2 * z₁ - z) (-1) z := fun z =>
    (hasDerivAt_id z).const_sub (2 * z₁)
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hρ.eventually h.hx] with z hz
    have hc : HasDerivAt (fun t => x (2 * z₁ - t)) (w (2 * z₁ - z) * (-1)) z :=
      HasDerivAt.comp z hz (hρd z)
    simpa using hc
  · filter_upwards [hρ.eventually h.hy] with z hz
    have hc : HasDerivAt (fun t => y (2 * z₁ - t)) (-(x (2 * z₁ - z) + κ) * (-1)) z :=
      HasDerivAt.comp z hz (hρd z)
    have hc2 : HasDerivAt (fun t => -y (2 * z₁ - t) + β) (-(-(x (2 * z₁ - z) + κ) * (-1))) z :=
      hc.neg.add_const β
    simpa using hc2
  · filter_upwards [hρ.eventually h.curve] with z hz
    rw [neg_sq]
    exact hz

end LocalODE

/-- **Invariant curve lemma (local form).** If `P` divides the norm of its derived polynomial,
`P` vanishes at the point of the curve over `z₁`, and the conjugate factor
`(∂_v P) w + (x + κ) (∂_u P)` does not vanish there, then `P` vanishes along the curve near `z₁`. -/
theorem eventually_eq_zero_of_normDeriv_eq (h : LocalODE g₂ g₃ κ x w y z₁) {P Q : ℂ[X][Y]}
    (hPQ : normDeriv g₂ g₃ κ P = Q * P) (h0 : P.evalEval (y z₁) (x z₁) = 0)
    (hΨ : (derivative P).evalEval (y z₁) (x z₁) * w z₁ +
      (x z₁ + κ) * (innerDeriv P).evalEval (y z₁) (x z₁) ≠ 0) :
    ∀ᶠ z in 𝓝 z₁, P.evalEval (y z) (x z) = 0 := by
  set Φ : ℂ → ℂ := fun z => P.evalEval (y z) (x z)
  set Ψ : ℂ → ℂ := fun z => (derivative P).evalEval (y z) (x z) * w z +
    (x z + κ) * (innerDeriv P).evalEval (y z) (x z)
  have hΦan : AnalyticAt ℂ Φ z₁ := h.analyticAt_evalEval P
  have hΨan : AnalyticAt ℂ Ψ z₁ :=
    ((h.analyticAt_evalEval (derivative P)).mul h.analyticAt_w).add
      ((h.analyticAt_x.add analyticAt_const).mul (h.analyticAt_evalEval (innerDeriv P)))
  have hQan : AnalyticAt ℂ (fun z => Q.evalEval (y z) (x z)) z₁ := h.analyticAt_evalEval Q
  have hΨne : ∀ᶠ z in 𝓝 z₁, Ψ z ≠ 0 := hΨan.continuousAt.eventually_ne hΨ
  have han : AnalyticAt ℂ (fun z => -(Q.evalEval (y z) (x z)) / Ψ z) z₁ := hQan.neg.div hΨan hΨ
  refine eventually_eq_zero_of_deriv_eq_mul hΦan han h0 ?_
  filter_upwards [h.hasDerivAt_evalEval P, h.curve, hΨne] with z hz hcurve hne
  rw [hz.deriv]
  have hN := congrArg (fun R : ℂ[X][Y] => R.evalEval (y z) (x z)) hPQ
  simp only [evalEval_normDeriv, evalEval_mul] at hN
  have hne' : (derivative P).evalEval (y z) (x z) * w z +
      (x z + κ) * (innerDeriv P).evalEval (y z) (x z) ≠ 0 := hne
  change _ = -(Q.evalEval (y z) (x z)) / ((derivative P).evalEval (y z) (x z) * w z +
      (x z + κ) * (innerDeriv P).evalEval (y z) (x z)) * P.evalEval (y z) (x z)
  rw [div_mul_eq_mul_div, eq_div_iff hne']
  linear_combination (-1 : ℂ) * hN + (derivative P).evalEval (y z) (x z) ^ 2 * hcurve


/- ## Part C: a simple root over a generic base value, and non-divisibility -/

private lemma evalEval_swap (a b : ℂ) (P : ℂ[X][Y]) :
    (Bivariate.swap P).evalEval a b = P.evalEval b a := by
  have h := Bivariate.aevalAeval_swap (R := ℂ) (A := ℂ) a b P
  rwa [coe_aevalAeval_eq_evalEval, coe_aevalAeval_eq_evalEval] at h

private lemma swap_innerDeriv (P : ℂ[X][Y]) :
    Bivariate.swap (innerDeriv P) = derivative (Bivariate.swap P) := by
  simp [innerDeriv, Bivariate.swap_swap_apply]

/-- For an irreducible `S : ℂ[X][Y]` of positive outer degree there is a nonzero `r : ℂ[X]` such
that over every `v₀` with `r(v₀) ≠ 0` the polynomial `S(v₀, ·)` has a root at which the outer
derivative does not vanish. -/
theorem exists_simple_root_of_irreducible {S : ℂ[X][Y]} (hS : Irreducible S)
    (hdeg : 1 ≤ S.natDegree) :
    ∃ r : ℂ[X], r ≠ 0 ∧ ∀ v₀ : ℂ, r.eval v₀ ≠ 0 →
      ∃ u₀ : ℂ, S.evalEval v₀ u₀ = 0 ∧ (derivative S).evalEval v₀ u₀ ≠ 0 := by
  classical
  have hS0 : S ≠ 0 := hS.ne_zero
  have hdS : (derivative S).natDegree = S.natDegree - 1 := natDegree_derivative S
  have hS'0 : derivative S ≠ 0 := by
    intro h0
    have h1 : S.natDegree = 0 := Polynomial.derivative_eq_zero.mp h0
    omega
  let φ : ℂ[X] →+* RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ)
  have hφ : Function.Injective φ := IsFractionRing.injective ℂ[X] (RatFunc ℂ)
  have hprim : S.IsPrimitive := hS.isPrimitive (by omega)
  have hirr : Irreducible (S.map φ) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℂ)).mp hS
  have hnd : ¬ S.map φ ∣ (derivative S).map φ := by
    intro hdvd
    have hne : (derivative S).map φ ≠ 0 := (Polynomial.map_ne_zero_iff hφ).mpr hS'0
    have hle := natDegree_le_of_dvd hdvd hne
    rw [natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ, hdS] at hle
    omega
  have hcop : IsCoprime (S.map φ) ((derivative S).map φ) :=
    (EuclideanDomain.dvd_or_coprime _ _ hirr).resolve_left hnd
  have hres : resultant S (derivative S) ≠ 0 := by
    intro h0
    have h1 : resultant (S.map φ) ((derivative S).map φ) = 0 := by
      have := resultant_map_map S (derivative S) S.natDegree (derivative S).natDegree φ
      rw [h0, map_zero] at this
      rw [← this, natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ]
    exact (resultant_eq_zero_iff.mp h1).2 hcop
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant S (derivative S)
    (m := S.natDegree) (n := (derivative S).natDegree) le_rfl le_rfl (Or.inl (by omega))
  refine ⟨resultant S (derivative S) * S.leadingCoeff,
    mul_ne_zero hres (leadingCoeff_ne_zero.mpr hS0), fun v₀ hv₀ => ?_⟩
  rw [eval_mul] at hv₀
  have hres0 : (resultant S (derivative S)).eval v₀ ≠ 0 := left_ne_zero_of_mul hv₀
  have hlc0 : (evalRingHom v₀) S.leadingCoeff ≠ 0 := right_ne_zero_of_mul hv₀
  have hdeg0 : (S.map (evalRingHom v₀)).natDegree = S.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero _ hlc0
  have hdegree : (S.map (evalRingHom v₀)).degree ≠ 0 := by
    intro h0
    have h1 : (S.map (evalRingHom v₀)).natDegree = 0 :=
      natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_root (S.map (evalRingHom v₀)) hdegree
  have hroot : S.evalEval v₀ u₀ = 0 := by
    rw [← map_evalRingHom_eval]
    exact hu₀
  refine ⟨u₀, hroot, fun hder => ?_⟩
  have hE := congrArg (fun R : ℂ[X][Y] => R.evalEval v₀ u₀) hpq
  simp only [evalEval_add, evalEval_mul, evalEval_C, hroot, hder, zero_mul, add_zero] at hE
  exact hres0 hE.symm

/-- Global data: the differential system on an open set, with algebraic independence of
`(y, x)` over `ℂ` at every point of the set. -/
structure EllipticODE (U : Set ℂ) (g₂ g₃ κ : ℂ) (x w y : ℂ → ℂ) : Prop where
  isOpen : IsOpen U
  hx : ∀ z ∈ U, HasDerivAt x (w z) z
  hy : ∀ z ∈ U, HasDerivAt y (-(x z + κ)) z
  curve : ∀ z ∈ U, w z ^ 2 = 4 * x z ^ 3 - g₂ * x z - g₃
  indep : ∀ z₁ ∈ U, ∀ P : ℂ[X][Y], P ≠ 0 → ∃ᶠ z in 𝓝 z₁, P.evalEval (y z) (x z) ≠ 0

/-- The differential system on an open set gives the local system at each of its points. -/
lemma EllipticODE.localODE {U : Set ℂ} (h : EllipticODE U g₂ g₃ κ x w y) {z₁ : ℂ} (hz₁ : z₁ ∈ U) :
    LocalODE g₂ g₃ κ x w y z₁ :=
  ⟨(h.isOpen.eventually_mem hz₁).mono fun z hz => h.hx z hz,
    (h.isOpen.eventually_mem hz₁).mono fun z hz => h.hy z hz,
    (h.isOpen.eventually_mem hz₁).mono fun z hz => h.curve z hz⟩

/-- **Non-divisibility.** On a system `(x, w, y)` with `y` algebraically independent of `x`, an
irreducible `P` of positive degree in the inner variable does not divide the norm of its derived
polynomial. (The positive inner-degree hypothesis `1 ≤ degU P` is essential; for inner-degree-0 factors
such as `v - e`, `normDeriv` can vanish along the curve.) -/
theorem not_dvd_normDeriv {U : Set ℂ} (h : EllipticODE U g₂ g₃ κ x w y) (hU : U.Nonempty)
    {P : ℂ[X][Y]} (hP : Irreducible P) (hdeg : 1 ≤ (Bivariate.swap P).natDegree) :
    ¬ P ∣ normDeriv g₂ g₃ κ P := by
  rintro ⟨Q, hQ⟩
  have hPQ : normDeriv g₂ g₃ κ P = Q * P := by rw [hQ, mul_comm]
  obtain ⟨zs, hzs⟩ := hU
  have hSirr : Irreducible (Bivariate.swap P) :=
    (MulEquiv.irreducible_iff (Bivariate.swap (R := ℂ)).toMulEquiv).mpr hP
  obtain ⟨r, hr0, hr⟩ := exists_simple_root_of_irreducible hSirr hdeg
  -- a point of `U` whose `x`-value avoids the roots of `r * (X + κ)`
  have hbad : ((r * (X + C κ)).map C : ℂ[X][Y]) ≠ 0 :=
    (Polynomial.map_ne_zero_iff C_injective).mpr (mul_ne_zero hr0 (X_add_C_ne_zero κ))
  obtain ⟨z₁, hz₁, hz₁U⟩ := ((h.indep zs hzs _ hbad).and_eventually
    (h.isOpen.eventually_mem hzs)).exists
  rw [evalEval_map_C, eval_mul, eval_add, eval_X, eval_C] at hz₁
  have hr₁ : r.eval (x z₁) ≠ 0 := left_ne_zero_of_mul hz₁
  have hκ₁ : x z₁ + κ ≠ 0 := right_ne_zero_of_mul hz₁
  obtain ⟨u₀, hu₀, hdu₀⟩ := hr (x z₁) hr₁
  rw [evalEval_swap] at hu₀
  rw [← swap_innerDeriv, evalEval_swap] at hdu₀
  have hloc := h.localODE hz₁U
  -- the two candidate curves through `(u₀, x z₁)`
  set c : ℂ := u₀ - y z₁ with hc
  have hy₁ : y z₁ + c = u₀ := by rw [hc]; ring
  by_cases hΨ : (derivative P).evalEval u₀ (x z₁) * w z₁ +
      (x z₁ + κ) * (innerDeriv P).evalEval u₀ (x z₁) = 0
  · -- reflected system
    have hloc' := (hloc.add_const c).reflect (2 * u₀)
    have hbase : (2 * z₁ - z₁ : ℂ) = z₁ := by ring
    have hval : -(y z₁ + c) + 2 * u₀ = u₀ := by rw [hy₁]; ring
    have h0' : P.evalEval ((fun z => -(y (2 * z₁ - z) + c) + 2 * u₀) z₁)
        ((fun z => x (2 * z₁ - z)) z₁) = 0 := by
      simp only [hbase, hval]
      exact hu₀
    have hΨ' : (derivative P).evalEval ((fun z => -(y (2 * z₁ - z) + c) + 2 * u₀) z₁)
          ((fun z => x (2 * z₁ - z)) z₁) * (fun z => -w (2 * z₁ - z)) z₁ +
        ((fun z => x (2 * z₁ - z)) z₁ + κ) *
          (innerDeriv P).evalEval ((fun z => -(y (2 * z₁ - z) + c) + 2 * u₀) z₁)
            ((fun z => x (2 * z₁ - z)) z₁) ≠ 0 := by
      simp only [hbase, hval]
      intro h2
      have h3 : (x z₁ + κ) * (innerDeriv P).evalEval u₀ (x z₁) = 0 := by
        linear_combination (1 / 2 : ℂ) * hΨ + (1 / 2 : ℂ) * h2
      exact (mul_ne_zero hκ₁ hdu₀) h3
    have hzero := eventually_eq_zero_of_normDeriv_eq hloc' hPQ h0' hΨ'
    -- pull back along the reflection
    have hρ : Tendsto (fun z : ℂ => 2 * z₁ - z) (𝓝 z₁) (𝓝 (2 * z₁ - z₁)) :=
      (continuous_const.sub continuous_id : Continuous fun z : ℂ => 2 * z₁ - z).continuousAt.tendsto
    rw [hbase] at hρ
    have hzero' : ∀ᶠ z in 𝓝 z₁, (affU (-1) (2 * u₀ - c) P).evalEval (y z) (x z) = 0 := by
      filter_upwards [hρ.eventually hzero] with z hz
      rw [evalEval_affU]
      have h4 : (2 * z₁ - (2 * z₁ - z) : ℂ) = z := by ring
      simp only [h4] at hz
      have h5 : -1 * y z + (2 * u₀ - c) = -(y z + c) + 2 * u₀ := by ring
      rw [h5]
      exact hz
    exact (h.indep z₁ hz₁U _ (affU_ne_zero (by norm_num) _ hP.ne_zero))
      (hzero'.mono fun _ hz hne => hne hz)
  · have hzero := eventually_eq_zero_of_normDeriv_eq (hloc.add_const c) hPQ
      (by simp only [hy₁]; exact hu₀) (by simp only [hy₁]; exact hΨ)
    have hzero' : ∀ᶠ z in 𝓝 z₁, (affU 1 c P).evalEval (y z) (x z) = 0 := by
      filter_upwards [hzero] with z hz
      rw [evalEval_affU, one_mul]
      exact hz
    exact (h.indep z₁ hz₁U _ (affU_ne_zero one_ne_zero _ hP.ne_zero))
      (hzero'.mono fun _ hz hne => hne hz)

/- ### D1: coefficients and degrees -/

private lemma coeff_coeff_swap (P : ℂ[X][Y]) (m n : ℕ) :
    ((Bivariate.swap P).coeff m).coeff n = (P.coeff n).coeff m := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial k q =>
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
    | monomial j r =>
      rw [Bivariate.swap_monomial_monomial, coeff_monomial, coeff_monomial]
      by_cases hj : j = m <;> by_cases hk : k = n <;> simp [hj, hk, coeff_monomial]

/-- Degree in the inner variable. -/
def degU (P : ℂ[X][Y]) : ℕ := (Bivariate.swap P).natDegree

/-- Every coefficient has inner degree at most `d`. -/
def InnerDegLE (d : ℕ) (P : ℂ[X][Y]) : Prop := ∀ n, (P.coeff n).natDegree ≤ d

private lemma innerDegLE_degU (P : ℂ[X][Y]) : InnerDegLE (degU P) P := by
  intro n
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [← coeff_coeff_swap, coeff_eq_zero_of_natDegree_lt hm, coeff_zero]

private lemma InnerDegLE.mono {d d' : ℕ} {P : ℂ[X][Y]} (h : InnerDegLE d P) (hd : d ≤ d') :
    InnerDegLE d' P := fun n => (h n).trans hd

private lemma InnerDegLE.sub {d : ℕ} {P Q : ℂ[X][Y]} (hP : InnerDegLE d P) (hQ : InnerDegLE d Q) :
    InnerDegLE d (P - Q) := fun n => by
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (hP n) (hQ n))

private lemma InnerDegLE.mul {d d' : ℕ} {P Q : ℂ[X][Y]} (hP : InnerDegLE d P) (hQ : InnerDegLE d' Q) :
    InnerDegLE (d + d') (P * Q) := fun n => by
  rw [coeff_mul]
  refine natDegree_sum_le_of_forall_le _ _ fun ij _ => ?_
  exact natDegree_mul_le.trans (add_le_add (hP _) (hQ _))

private lemma InnerDegLE.sq {d : ℕ} {P : ℂ[X][Y]} (hP : InnerDegLE d P) : InnerDegLE (2 * d) (P ^ 2) := by
  rw [pow_two, two_mul]
  exact hP.mul hP

private lemma innerDegLE_C_C (a : ℂ) : InnerDegLE 0 (C (C a) : ℂ[X][Y]) := fun n => by
  rw [coeff_C]
  split_ifs <;> simp

private lemma innerDegLE_X : InnerDegLE 0 (X : ℂ[X][Y]) := fun n => by
  rw [coeff_X]
  split_ifs <;> simp

private lemma coeff_innerDeriv (P : ℂ[X][Y]) (n : ℕ) :
    (innerDeriv P).coeff n = derivative (P.coeff n) := by
  ext m
  have h1 : ((innerDeriv P).coeff n).coeff m =
      ((Bivariate.swap (innerDeriv P)).coeff m).coeff n := (coeff_coeff_swap _ _ _).symm
  rw [h1, swap_innerDeriv, coeff_derivative, coeff_derivative]
  have h2 : ((Bivariate.swap P).coeff (m + 1) * ((m : ℂ[X]) + 1)).coeff n =
      ((Bivariate.swap P).coeff (m + 1)).coeff n * ((m : ℂ) + 1) := by
    have : ((m : ℂ[X]) + 1) = C ((m : ℂ) + 1) := by simp
    rw [this, coeff_mul_C]
  rw [h2, coeff_coeff_swap]

private lemma InnerDegLE.innerDeriv {d : ℕ} {P : ℂ[X][Y]} (hP : InnerDegLE d P) :
    InnerDegLE d (innerDeriv P) := fun n => by
  rw [coeff_innerDeriv]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hP n))

private lemma InnerDegLE.derivative {d : ℕ} {P : ℂ[X][Y]} (hP : InnerDegLE d P) :
    InnerDegLE d (derivative P) := fun n => by
  rw [coeff_derivative]
  have : ((n : ℂ[X][Y]) + 1) = C (C ((n : ℂ) + 1)) := by simp
  have h2 : (n : ℂ[X]) + 1 = C ((n : ℂ) + 1) := by simp
  rw [h2]
  exact (natDegree_mul_C_le _ _).trans (hP _)

private lemma natDegree_innerDeriv_le (P : ℂ[X][Y]) : (innerDeriv P).natDegree ≤ P.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_innerDeriv, coeff_eq_zero_of_natDegree_lt hn, derivative_zero]

private lemma innerDegLE_normDeriv (g₂ g₃ κ : ℂ) (P : ℂ[X][Y]) :
    InnerDegLE (2 * degU P) (normDeriv g₂ g₃ κ P) := by
  have hP := innerDegLE_degU P
  have h1 : InnerDegLE (0 + 2 * degU P) ((X + C (C κ)) ^ 2 * innerDeriv P ^ 2) := by
    refine InnerDegLE.mul ?_ hP.innerDeriv.sq
    have h : (X + C (C κ) : ℂ[X][Y]) = X - C (C (-κ)) := by simp
    have h0 : InnerDegLE 0 (X + C (C κ) : ℂ[X][Y]) := by
      rw [h]
      exact innerDegLE_X.sub (innerDegLE_C_C _)
    simpa using h0.sq
  have h2 : InnerDegLE (0 + 2 * degU P)
      ((C (C 4) * X ^ 3 - C (C g₂) * X - C (C g₃)) * derivative P ^ 2) := by
    refine InnerDegLE.mul ?_ hP.derivative.sq
    have hX3 : InnerDegLE 0 (X ^ 3 : ℂ[X][Y]) := by
      have := (innerDegLE_X.mul innerDegLE_X).mul innerDegLE_X
      simpa [pow_succ] using this
    have ha : InnerDegLE 0 (C (C 4) * X ^ 3 : ℂ[X][Y]) := by
      simpa using (innerDegLE_C_C 4).mul hX3
    have hb : InnerDegLE 0 (C (C g₂) * X : ℂ[X][Y]) := by
      simpa using (innerDegLE_C_C g₂).mul innerDegLE_X
    exact (ha.sub hb).sub (innerDegLE_C_C g₃)
  rw [zero_add] at h1 h2
  exact h1.sub h2

private lemma natDegree_normDeriv_le (g₂ g₃ κ : ℂ) {P : ℂ[X][Y]} (hP : 1 ≤ P.natDegree) :
    (normDeriv g₂ g₃ κ P).natDegree ≤ 2 * P.natDegree + 2 := by
  unfold normDeriv
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_mul_le.trans ?_
    have h1 : ((X + C (C κ) : ℂ[X][Y]) ^ 2).natDegree ≤ 2 := by
      refine (natDegree_pow_le).trans ?_
      have : (X + C (C κ) : ℂ[X][Y]).natDegree ≤ 1 := natDegree_X_add_C (C κ) |>.le
      omega
    have h2 : (innerDeriv P ^ 2).natDegree ≤ 2 * P.natDegree :=
      (natDegree_pow_le).trans (Nat.mul_le_mul_left 2 (natDegree_innerDeriv_le P))
    omega
  · refine natDegree_mul_le.trans ?_
    have h1 : (C (C 4) * X ^ 3 - C (C g₂) * X - C (C g₃) : ℂ[X][Y]).natDegree ≤ 3 := by
      compute_degree
    have h2 : (derivative P ^ 2).natDegree ≤ 2 * (P.natDegree - 1) :=
      (natDegree_pow_le).trans (Nat.mul_le_mul_left 2 (natDegree_derivative_le P))
    omega

/- ### D2: degree of a determinant and of the resultant -/

private theorem natDegree_det_le_sum_col_complex {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ[X]) (c : Fin k → ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ c j) : M.det.natDegree ≤ ∑ j, c j := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_smul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  exact Finset.sum_le_sum fun j _ => h (σ j) j

private theorem natDegree_resultant_le_of_innerDegLE (f g : ℂ[X][Y]) (m n df dg : ℕ) (hf : InnerDegLE df f)
    (hg : InnerDegLE dg g) : (resultant f g m n).natDegree ≤ m * dg + n * df := by
  unfold resultant
  refine (natDegree_det_le_sum_col_complex _
    (fun j : Fin (m + n) => j.addCases (fun _ => dg) (fun _ => df)) ?_).trans ?_
  · intro i j
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact hg _
      · simp
    | right j₁ =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact hf _
      · simp
  · rw [Fin.sum_univ_add]
    simp

/- ### D3: orders along the curve -/

/-- Order of vanishing at `z₀` of `P` along the curve `z ↦ (y z + c, x z)`. -/
def rowOrder (x y : ℂ → ℂ) (z₀ c : ℂ) (P : ℂ[X][Y]) : ℕ∞ :=
  analyticOrderAt (fun z => P.evalEval (y z + c) (x z)) z₀

private lemma rowOrder_mul (h : LocalODE g₂ g₃ κ x w y z₀) (c : ℂ) (P Q : ℂ[X][Y]) :
    rowOrder x y z₀ c (P * Q) = rowOrder x y z₀ c P + rowOrder x y z₀ c Q := by
  have hc := h.add_const c
  unfold rowOrder
  have : (fun z => (P * Q).evalEval (y z + c) (x z)) =
      (fun z => P.evalEval (y z + c) (x z)) * (fun z => Q.evalEval (y z + c) (x z)) := by
    funext z
    simp [evalEval_mul]
  rw [this]
  exact analyticOrderAt_mul (hc.analyticAt_evalEval P) (hc.analyticAt_evalEval Q)

private lemma analyticOrderAt_eval_eq_rootMultiplicity {R : ℂ[X]} (hR : R ≠ 0) (a : ℂ) :
    analyticOrderAt (fun u => R.eval u) a = (R.rootMultiplicity a : ℕ∞) := by
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd R hR a
  have hqa : q.eval a ≠ 0 := fun h0 => hnd (dvd_iff_isRoot.mpr h0)
  have han : AnalyticAt ℂ (fun u => R.eval u) a := R.differentiable.analyticAt a
  rw [han.analyticOrderAt_eq_natCast]
  refine ⟨fun u => q.eval u, q.differentiable.analyticAt a, hqa, Filter.Eventually.of_forall fun u => ?_⟩
  conv_lhs => rw [hq]
  simp [eval_mul, eval_pow]

/-- Along the curve the order of `P` is at most one more than the order of the norm of its
derived polynomial. -/
lemma analyticOrderAt_le_normDeriv_add_one (h : LocalODE g₂ g₃ κ x w y z₀) (P : ℂ[X][Y]) :
    analyticOrderAt (fun z => P.evalEval (y z) (x z)) z₀ ≤
      analyticOrderAt (fun z => (normDeriv g₂ g₃ κ P).evalEval (y z) (x z)) z₀ + 1 := by
  set Φ : ℂ → ℂ := fun z => P.evalEval (y z) (x z)
  have hΦan : AnalyticAt ℂ Φ z₀ := h.analyticAt_evalEval P
  by_cases h0 : Φ z₀ = 0
  · have h1 : analyticOrderAt (deriv Φ) z₀ + 1 = analyticOrderAt Φ z₀ := by
      have := hΦan.analyticOrderAt_deriv_add_one
      simpa [h0] using this
    set Ψ : ℂ → ℂ := fun z => -((derivative P).evalEval (y z) (x z) * w z +
      (x z + κ) * (innerDeriv P).evalEval (y z) (x z)) with hΨdef
    have hΨan : AnalyticAt ℂ Ψ z₀ :=
      (((h.analyticAt_evalEval (derivative P)).mul h.analyticAt_w).add
        ((h.analyticAt_x.add analyticAt_const).mul (h.analyticAt_evalEval (innerDeriv P)))).neg
    have heq : (fun z => (normDeriv g₂ g₃ κ P).evalEval (y z) (x z)) =ᶠ[𝓝 z₀] deriv Φ * Ψ := by
      filter_upwards [h.hasDerivAt_evalEval P, h.curve] with z hz hcurve
      simp only [Pi.mul_apply, hΨdef]
      rw [hz.deriv, evalEval_normDeriv]
      linear_combination ((derivative P).evalEval (y z) (x z) ^ 2) * hcurve
    rw [analyticOrderAt_congr heq, analyticOrderAt_mul hΦan.deriv hΨan, ← h1]
    exact add_le_add_left le_self_add 1
  · have : analyticOrderAt Φ z₀ = 0 := hΦan.analyticOrderAt_eq_zero.mpr h0
    rw [this]
    exact zero_le

/-- Along the curve the order of `P` is at most one more than the order of any eliminant
`R = P A + N(DP) B` in the inner variable alone, evaluated on `y`. -/
lemma analyticOrderAt_le_eliminant_add_one (h : LocalODE g₂ g₃ κ x w y z₀) {P A B : ℂ[X][Y]}
    {R : ℂ[X]} (hR : P * A + normDeriv g₂ g₃ κ P * B = C R) :
    analyticOrderAt (fun z => P.evalEval (y z) (x z)) z₀ ≤
      analyticOrderAt (fun z => R.eval (y z)) z₀ + 1 := by
  set a := analyticOrderAt (fun z => P.evalEval (y z) (x z)) z₀
  set n := analyticOrderAt (fun z => (normDeriv g₂ g₃ κ P).evalEval (y z) (x z)) z₀
  have han : a ≤ n + 1 := analyticOrderAt_le_normDeriv_add_one h P
  have hfun : (fun z => R.eval (y z)) =
      (fun z => P.evalEval (y z) (x z)) * (fun z => A.evalEval (y z) (x z)) +
        (fun z => (normDeriv g₂ g₃ κ P).evalEval (y z) (x z)) *
          (fun z => B.evalEval (y z) (x z)) := by
    funext z
    have := congrArg (fun T : ℂ[X][Y] => T.evalEval (y z) (x z)) hR
    simp only [evalEval_add, evalEval_mul, evalEval_C] at this
    simp only [Pi.add_apply, Pi.mul_apply]
    exact this.symm
  have hmin : min a n ≤ analyticOrderAt (fun z => R.eval (y z)) z₀ := by
    rw [hfun]
    refine le_trans ?_ le_analyticOrderAt_add
    refine min_le_min ?_ ?_
    · rw [analyticOrderAt_mul (h.analyticAt_evalEval P) (h.analyticAt_evalEval A)]
      exact le_self_add
    · rw [analyticOrderAt_mul (h.analyticAt_evalEval _) (h.analyticAt_evalEval B)]
      exact le_self_add
  rcases le_total a n with hle | hle
  · rw [min_eq_left hle] at hmin
    exact hmin.trans le_self_add
  · rw [min_eq_right hle] at hmin
    exact han.trans (by gcongr)

/-- Order of a polynomial in the inner variable alone along the curve, when `y` is a local
coordinate at `z₀`. -/
lemma analyticOrderAt_eval_comp (h : LocalODE g₂ g₃ κ x w y z₀) (hκ : x z₀ + κ ≠ 0) {R : ℂ[X]}
    (hR : R ≠ 0) :
    analyticOrderAt (fun z => R.eval (y z)) z₀ = (R.rootMultiplicity (y z₀) : ℕ∞) := by
  have hd : deriv y z₀ ≠ 0 := by
    rw [h.hy.self_of_nhds.deriv]
    exact neg_ne_zero.mpr hκ
  have := analyticOrderAt_comp_of_deriv_ne_zero (f := fun u => R.eval u) h.analyticAt_y hd
  rw [← analyticOrderAt_eval_eq_rootMultiplicity hR, ← this]
  rfl

/-- Root multiplicities over a finite set of points sum to at most the degree. -/
lemma sum_rootMultiplicity_le_natDegree (R : ℂ[X]) (s : Finset ℂ) :
    ∑ a ∈ s, R.rootMultiplicity a ≤ R.natDegree := by
  classical
  calc ∑ a ∈ s, R.rootMultiplicity a
      = ∑ a ∈ s, R.roots.count a := by simp [count_roots]
    _ = ∑ a ∈ s.filter (· ∈ R.roots.toFinset), R.roots.count a := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs with hmem
        · rfl
        · exact Multiset.count_eq_zero.mpr (fun hin => hmem (Multiset.mem_toFinset.mpr hin))
    _ ≤ ∑ a ∈ R.roots.toFinset, R.roots.count a :=
        Finset.sum_le_sum_of_subset (fun a ha => (Finset.mem_filter.mp ha).2)
    _ = Multiset.card R.roots := Multiset.toFinset_sum_count_eq _
    _ ≤ R.natDegree := card_roots' R

/-- The eliminant of an irreducible `P` of positive degree in both variables. -/
theorem exists_eliminant (h : EllipticODE U g₂ g₃ κ x w y) (hU : U.Nonempty) {P : ℂ[X][Y]}
    (hP : Irreducible P) (hdU : 1 ≤ degU P) (hdV : 1 ≤ P.natDegree) :
    ∃ (R : ℂ[X]) (A B : ℂ[X][Y]), R ≠ 0 ∧
      R.natDegree ≤ 4 * P.natDegree * degU P + 2 * degU P ∧
      P * A + normDeriv g₂ g₃ κ P * B = C R := by
  classical
  have hnd : ¬ P ∣ normDeriv g₂ g₃ κ P := not_dvd_normDeriv h hU hP hdU
  let φ : ℂ[X] →+* RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ)
  have hφ : Function.Injective φ := IsFractionRing.injective ℂ[X] (RatFunc ℂ)
  have hprim : P.IsPrimitive := hP.isPrimitive (by omega)
  have hirr : Irreducible (P.map φ) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℂ)).mp hP
  have hnd' : ¬ P.map φ ∣ (normDeriv g₂ g₃ κ P).map φ := fun hdvd =>
    hnd (hprim.dvd_of_fraction_map_dvd_fraction_map hdvd)
  have hcop : IsCoprime (P.map φ) ((normDeriv g₂ g₃ κ P).map φ) :=
    (EuclideanDomain.dvd_or_coprime _ _ hirr).resolve_left hnd'
  have hres : resultant P (normDeriv g₂ g₃ κ P) ≠ 0 := by
    intro h0
    have h1 : resultant (P.map φ) ((normDeriv g₂ g₃ κ P).map φ) = 0 := by
      have := resultant_map_map P (normDeriv g₂ g₃ κ P) P.natDegree
        (normDeriv g₂ g₃ κ P).natDegree φ
      rw [h0, map_zero] at this
      rw [← this, natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ]
    exact (resultant_eq_zero_iff.mp h1).2 hcop
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant P (normDeriv g₂ g₃ κ P)
    (m := P.natDegree) (n := (normDeriv g₂ g₃ κ P).natDegree) le_rfl le_rfl (Or.inl (by omega))
  refine ⟨resultant P (normDeriv g₂ g₃ κ P), p, q, hres, ?_, hpq⟩
  have hdeg := natDegree_resultant_le_of_innerDegLE P (normDeriv g₂ g₃ κ P) P.natDegree
    (normDeriv g₂ g₃ κ P).natDegree (degU P) (2 * degU P) (innerDegLE_degU P)
    (innerDegLE_normDeriv g₂ g₃ κ P)
  have hN := natDegree_normDeriv_le g₂ g₃ κ hdV
  calc (resultant P (normDeriv g₂ g₃ κ P)).natDegree
      ≤ P.natDegree * (2 * degU P) + (normDeriv g₂ g₃ κ P).natDegree * degU P := hdeg
    _ ≤ P.natDegree * (2 * degU P) + (2 * P.natDegree + 2) * degU P := by gcongr
    _ = 4 * P.natDegree * degU P + 2 * degU P := by ring

/-- Rows of an irreducible `P` of positive degree in both variables. -/
theorem sum_rowOrder_le_of_irreducible (h : EllipticODE U g₂ g₃ κ x w y) (hz₀ : z₀ ∈ U)
    (hκ : x z₀ + κ ≠ 0) {P : ℂ[X][Y]} (hP : Irreducible P) (hdU : 1 ≤ degU P)
    (hdV : 1 ≤ P.natDegree) (S : Finset ℂ) :
    ∑ c ∈ S, rowOrder x y z₀ c P ≤
      ((4 * P.natDegree * degU P + 2 * degU P + S.card : ℕ) : ℕ∞) := by
  obtain ⟨R, A, B, hR0, hRdeg, hRAB⟩ := exists_eliminant h ⟨z₀, hz₀⟩ hP hdU hdV
  have hrow : ∀ c ∈ S, rowOrder x y z₀ c P ≤ ((R.rootMultiplicity (y z₀ + c) + 1 : ℕ) : ℕ∞) := by
    intro c _
    have hloc := (h.localODE hz₀).add_const c
    have h1 := analyticOrderAt_le_eliminant_add_one hloc hRAB
    have h2 := analyticOrderAt_eval_comp hloc hκ hR0
    rw [h2] at h1
    push_cast
    exact h1
  have h3 : ∑ c ∈ S, R.rootMultiplicity (y z₀ + c) ≤ R.natDegree := by
    have := sum_rootMultiplicity_le_natDegree R (S.image (fun c => y z₀ + c))
    rwa [Finset.sum_image (fun a _ b _ hab => add_left_cancel hab)] at this
  calc ∑ c ∈ S, rowOrder x y z₀ c P
      ≤ ∑ c ∈ S, ((R.rootMultiplicity (y z₀ + c) + 1 : ℕ) : ℕ∞) := Finset.sum_le_sum hrow
    _ = ((∑ c ∈ S, (R.rootMultiplicity (y z₀ + c) + 1) : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ ((4 * P.natDegree * degU P + 2 * degU P + S.card : ℕ) : ℕ∞) := by
        rw [Nat.cast_le, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        omega

/-- Rows of a polynomial in the inner variable alone. -/
theorem sum_rowOrder_le_of_natDegree_eq_zero (h : EllipticODE U g₂ g₃ κ x w y) (hz₀ : z₀ ∈ U)
    (hκ : x z₀ + κ ≠ 0) {P : ℂ[X][Y]} (hP0 : P ≠ 0) (hdV : P.natDegree = 0) (S : Finset ℂ) :
    ∑ c ∈ S, rowOrder x y z₀ c P ≤ ((degU P : ℕ) : ℕ∞) := by
  have hPC : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hdV
  have hp0 : P.coeff 0 ≠ 0 := fun h0 => hP0 (by rw [hPC, h0, C_0])
  have hrow : ∀ c ∈ S, rowOrder x y z₀ c P = (((P.coeff 0).rootMultiplicity (y z₀ + c) : ℕ) : ℕ∞) := by
    intro c _
    have hloc := (h.localODE hz₀).add_const c
    have h2 := analyticOrderAt_eval_comp hloc hκ hp0
    unfold rowOrder
    rw [← h2]
    congr 1
    funext z
    rw [hPC, evalEval_C, coeff_C_zero]
  have h3 : ∑ c ∈ S, (P.coeff 0).rootMultiplicity (y z₀ + c) ≤ (P.coeff 0).natDegree := by
    have := sum_rootMultiplicity_le_natDegree (P.coeff 0) (S.image (fun c => y z₀ + c))
    rwa [Finset.sum_image (fun a _ b _ hab => add_left_cancel hab)] at this
  rw [Finset.sum_congr rfl hrow, ← Nat.cast_sum, Nat.cast_le]
  exact h3.trans (innerDegLE_degU P 0)

/-- A polynomial in the outer variable alone: each row has order at most `m₀ * deg`. -/
theorem rowOrder_le_of_degU_eq_zero (h : LocalODE g₂ g₃ κ x w y z₀) {m₀ : ℕ}
    (hm₀ : ∀ e : ℂ, analyticOrderAt (fun z => x z - e) z₀ ≤ m₀) {P : ℂ[X][Y]} (hP0 : P ≠ 0)
    (hdU : degU P = 0) (c : ℂ) : rowOrder x y z₀ c P ≤ ((m₀ * P.natDegree : ℕ) : ℕ∞) := by
  classical
  set q : ℂ[X] := (Bivariate.swap P).coeff 0
  have hswap : Bivariate.swap P = C q := eq_C_of_natDegree_eq_zero hdU
  have hPq : P = q.map C := by
    have := congrArg Bivariate.swap hswap
    rwa [Bivariate.swap_swap_apply, Bivariate.swap_C] at this
  have hq0 : q ≠ 0 := fun h0 => hP0 (by rw [hPq, h0, Polynomial.map_zero])
  have hdeg : P.natDegree = q.natDegree := by
    rw [hPq, natDegree_map_eq_of_injective C_injective]
  have hfun : (fun z => P.evalEval (y z + c) (x z)) = fun z => q.eval (x z) := by
    funext z
    rw [hPq, evalEval_map_C]
  obtain ⟨q₁, hq₁, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq0 (x z₀)
  have hq₁a : q₁.eval (x z₀) ≠ 0 := fun h0 => hnd (dvd_iff_isRoot.mpr h0)
  set m := q.rootMultiplicity (x z₀)
  have hmle : m ≤ q.natDegree := by
    have := sum_rootMultiplicity_le_natDegree q {x z₀}
    simpa using this
  have hfun2 : (fun z => q.eval (x z)) =
      (fun z => x z - x z₀) ^ m * (fun z => q₁.eval (x z)) := by
    funext z
    conv_lhs => rw [hq₁]
    simp [eval_mul, eval_pow]
  have hxan : AnalyticAt ℂ (fun z => x z - x z₀) z₀ := h.analyticAt_x.sub analyticAt_const
  have hq₁an : AnalyticAt ℂ (fun z => q₁.eval (x z)) z₀ :=
    (q₁.differentiable.analyticAt (x z₀)).comp h.analyticAt_x
  have hq₁ord : analyticOrderAt (fun z => q₁.eval (x z)) z₀ = 0 :=
    hq₁an.analyticOrderAt_eq_zero.mpr hq₁a
  unfold rowOrder
  rw [hfun, hfun2, analyticOrderAt_mul (hxan.pow m) hq₁an, analyticOrderAt_pow hxan, hq₁ord,
    add_zero, nsmul_eq_mul, hdeg]
  calc (m : ℕ∞) * analyticOrderAt (fun z => x z - x z₀) z₀
      ≤ (m : ℕ∞) * (m₀ : ℕ∞) := by gcongr; exact hm₀ _
    _ ≤ ((m₀ * q.natDegree : ℕ) : ℕ∞) := by
        rw [← Nat.cast_mul, Nat.cast_le, mul_comm]
        exact Nat.mul_le_mul_left _ hmle

private lemma degU_mul {P Q : ℂ[X][Y]} (hP : P ≠ 0) (hQ : Q ≠ 0) : degU (P * Q) = degU P + degU Q := by
  unfold degU
  rw [map_mul]
  exact natDegree_mul ((map_ne_zero_iff _ (Bivariate.swap (R := ℂ)).injective).mpr hP)
    ((map_ne_zero_iff _ (Bivariate.swap (R := ℂ)).injective).mpr hQ)

private lemma degU_eq_zero_of_isUnit {P : ℂ[X][Y]} (hP : IsUnit P) : degU P = 0 :=
  natDegree_eq_zero_of_isUnit (hP.map (Bivariate.swap (R := ℂ)))

/-- **Summed multiplicity estimate, order form.** -/
theorem sum_rowOrder_le (h : EllipticODE U g₂ g₃ κ x w y) (hz₀ : z₀ ∈ U) (hκ : x z₀ + κ ≠ 0)
    {m₀ : ℕ} (hm₀1 : 1 ≤ m₀) (hm₀ : ∀ e : ℂ, analyticOrderAt (fun z => x z - e) z₀ ≤ m₀)
    (S : Finset ℂ) (P : ℂ[X][Y]) (hP : P ≠ 0) :
    ∑ c ∈ S, rowOrder x y z₀ c P ≤
      ((4 * P.natDegree * degU P + 2 * degU P + m₀ * P.natDegree * S.card : ℕ) : ℕ∞) := by
  have hloc := h.localODE hz₀
  -- the bound for a prime factor
  have hprime : ∀ p : ℂ[X][Y], Prime p → ∑ c ∈ S, rowOrder x y z₀ c p ≤
      ((4 * p.natDegree * degU p + 2 * degU p + m₀ * p.natDegree * S.card : ℕ) : ℕ∞) := by
    intro p hp
    have hp0 : p ≠ 0 := hp.ne_zero
    by_cases hdU : degU p = 0
    · calc ∑ c ∈ S, rowOrder x y z₀ c p
          ≤ ∑ _c ∈ S, ((m₀ * p.natDegree : ℕ) : ℕ∞) :=
            Finset.sum_le_sum fun c _ => rowOrder_le_of_degU_eq_zero hloc hm₀ hp0 hdU c
        _ = ((S.card * (m₀ * p.natDegree) : ℕ) : ℕ∞) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            push_cast
            rfl
        _ ≤ _ := by
            rw [Nat.cast_le, hdU]
            nlinarith
    · by_cases hdV : p.natDegree = 0
      · refine (sum_rowOrder_le_of_natDegree_eq_zero h hz₀ hκ hp0 hdV S).trans ?_
        rw [Nat.cast_le]
        omega
      · refine (sum_rowOrder_le_of_irreducible h hz₀ hκ hp.irreducible (by omega) (by omega)
          S).trans ?_
        rw [Nat.cast_le]
        have h1 : 1 ≤ m₀ * p.natDegree := Nat.mul_pos hm₀1 (by omega)
        nlinarith [Nat.mul_le_mul_right S.card h1]
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hP
  | h₂ u hu =>
    have hdU : degU u = 0 := degU_eq_zero_of_isUnit hu
    have hdV : u.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    calc ∑ c ∈ S, rowOrder x y z₀ c u
        ≤ ∑ _c ∈ S, ((m₀ * u.natDegree : ℕ) : ℕ∞) :=
          Finset.sum_le_sum fun c _ => rowOrder_le_of_degU_eq_zero hloc hm₀ hP hdU c
      _ = 0 := by simp [hdV]
      _ ≤ _ := zero_le
  | h₃ a p ha hp ih =>
    have hp0 : p ≠ 0 := hp.ne_zero
    have ih' := ih ha
    have hsum : ∑ c ∈ S, rowOrder x y z₀ c (p * a) =
        ∑ c ∈ S, rowOrder x y z₀ c p + ∑ c ∈ S, rowOrder x y z₀ c a := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => rowOrder_mul hloc c p a
    rw [hsum, natDegree_mul hp0 ha, degU_mul hp0 ha]
    refine (add_le_add (hprime p hp) ih').trans ?_
    rw [← Nat.cast_add, Nat.cast_le]
    nlinarith [Nat.zero_le (p.natDegree * degU a), Nat.zero_le (a.natDegree * degU p)]

/- ## Part F: the estimate over an index set -/

/-- **Summed multiplicity estimate, indexed form (Node 4a).** Let `c : ι → ℂ` be injective on
`S`. If `P ≠ 0` and, for each `k ∈ S`, the function `z ↦ P(y z + c k, x z)` has its first `T k`
derivatives at `z₀` equal to zero, then `∑_{k ∈ S} T k ≤ 4 d₁ d₂ + 2 d₂ + m₀ d₁ |S|`. -/
theorem summed_multiplicity_estimate_of_injOn {ι : Type*} (h : EllipticODE U g₂ g₃ κ x w y)
    (hz₀ : z₀ ∈ U) (hκ : x z₀ + κ ≠ 0) {m₀ : ℕ} (hm₀1 : 1 ≤ m₀)
    (hm₀ : ∀ e : ℂ, analyticOrderAt (fun z => x z - e) z₀ ≤ m₀) (S : Finset ι) (c : ι → ℂ)
    (hc : Set.InjOn c S) (T : ι → ℕ) {P : ℂ[X][Y]} (hP : P ≠ 0)
    (hvan : ∀ k ∈ S, ∀ t < T k,
      iteratedDeriv t (fun z => P.evalEval (y z + c k) (x z)) z₀ = 0) :
    ∑ k ∈ S, T k ≤ 4 * P.natDegree * degU P + 2 * degU P + m₀ * P.natDegree * S.card := by
  classical
  have hloc := h.localODE hz₀
  have hrow : ∀ k ∈ S, ((T k : ℕ) : ℕ∞) ≤ rowOrder x y z₀ (c k) P := fun k hk =>
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
      ((hloc.add_const (c k)).analyticAt_evalEval P)).mpr (hvan k hk)
  have hsum : ∑ a ∈ S.image c, rowOrder x y z₀ a P = ∑ k ∈ S, rowOrder x y z₀ (c k) P :=
    Finset.sum_image hc
  have hcard : (S.image c).card = S.card := Finset.card_image_of_injOn hc
  have hle := sum_rowOrder_le h hz₀ hκ hm₀1 hm₀ (S.image c) P hP
  rw [hsum, hcard] at hle
  have hfin := (Finset.sum_le_sum hrow).trans hle
  rw [← Nat.cast_sum, Nat.cast_le] at hfin
  exact hfin

/-- **Summed multiplicity estimate (Node 4a).** If `P ≠ 0` and, for each shift `c ∈ S`, the
function `z ↦ P(y z + c, x z)` has its first `T c` derivatives at `z₀` equal to zero, then
`∑_{c ∈ S} T c ≤ 4 d₁ d₂ + 2 d₂ + m₀ d₁ |S|`. -/
theorem summed_multiplicity_estimate (h : EllipticODE U g₂ g₃ κ x w y) (hz₀ : z₀ ∈ U)
    (hκ : x z₀ + κ ≠ 0) {m₀ : ℕ} (hm₀1 : 1 ≤ m₀)
    (hm₀ : ∀ e : ℂ, analyticOrderAt (fun z => x z - e) z₀ ≤ m₀) (S : Finset ℂ) (T : ℂ → ℕ)
    {P : ℂ[X][Y]} (hP : P ≠ 0)
    (hvan : ∀ c ∈ S, ∀ t < T c, iteratedDeriv t (fun z => P.evalEval (y z + c) (x z)) z₀ = 0) :
    ∑ c ∈ S, T c ≤ 4 * P.natDegree * degU P + 2 * degU P + m₀ * P.natDegree * S.card :=
  summed_multiplicity_estimate_of_injOn h hz₀ hκ hm₀1 hm₀ S (fun c => c)
    (fun _ _ _ _ hab => hab) T hP hvan

/- ## Part G: the twisted zeta function of a period pair (Node 3a) -/

/-- `κ = η₁ / ω₁`. -/
def kappa (L : PeriodPair) : ℂ := weierstrassEta1 L / L.ω₁

/-- `f z = ζ z - κ z`: period `ω₁`, and `f (z + ω₂) = f z + rowStep L`. -/
def zetaTwist (L : PeriodPair) (z : ℂ) : ℂ := weierstrassZeta L z - kappa L * z

/-- `c₀ = η₂ - κ ω₂ = ∓ 2 π i / ω₁`. -/
def rowStep (L : PeriodPair) : ℂ := weierstrassEta2 L - kappa L * L.ω₂

/-- Row point `u_k = ω₂ / 2 + k ω₂`. -/
def rowPt (L : PeriodPair) (k : ℕ) : ℂ := L.ω₂ / 2 + (k : ℂ) * L.ω₂

/-- **Node 3a.** The row step is nonzero and equals minus Legendre's determinant divided by `ω₁`;
`zetaTwist L` has period `ω₁` and moves by `rowStep L` under translation by `ω₂`. -/
theorem chudnovsky_zetaTwist_periodicity :
    ∀ L : PeriodPair, rowStep L ≠ 0 ∧
      rowStep L * L.ω₁ = -(weierstrassEta1 L * L.ω₂ - weierstrassEta2 L * L.ω₁) ∧
      ∀ z : ℂ, z ∉ L.lattice →
        zetaTwist L (z + L.ω₁) = zetaTwist L z ∧
          zetaTwist L (z + L.ω₂) = zetaTwist L z + rowStep L := by
  intro L
  have hω : L.ω₁ ≠ 0 := omega1_ne_zero L
  have hmul : rowStep L * L.ω₁ = -(weierstrassEta1 L * L.ω₂ - weierstrassEta2 L * L.ω₁) := by
    unfold rowStep kappa
    field_simp
    ring
  refine ⟨fun h0 => ?_, hmul, fun z hz => ⟨?_, ?_⟩⟩
  · rw [h0, zero_mul] at hmul
    exact legendre_det_ne_zero L (neg_eq_zero.mp hmul.symm)
  · unfold zetaTwist kappa
    rw [weierstrassZeta_add_omega1 L z hz]
    field_simp
    ring
  · unfold zetaTwist rowStep
    rw [weierstrassZeta_add_omega2 L z hz]
    ring

private lemma add_nat_mul_omega2_notMem (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) (k : ℕ) :
    z + (k : ℂ) * L.ω₂ ∉ L.lattice := by
  intro hmem
  have hk : (k : ℂ) * L.ω₂ ∈ L.lattice := by
    simpa using int_comb_mem_lattice L 0 (k : ℤ)
  have hsub := L.lattice.sub_mem hmem hk
  rw [add_sub_cancel_right] at hsub
  exact hz hsub

private lemma weierstrassP_add_nat_mul_omega2 (L : PeriodPair) (z : ℂ) (k : ℕ) :
    PeriodPair.weierstrassP L (z + (k : ℂ) * L.ω₂) = PeriodPair.weierstrassP L z := by
  have hk : (k : ℂ) * L.ω₂ ∈ L.lattice := by
    simpa using int_comb_mem_lattice L 0 (k : ℤ)
  exact L.weierstrassP_add_coe z ⟨_, hk⟩

private lemma zetaTwist_add_nat_mul_omega2 (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    ∀ k : ℕ, zetaTwist L (z + (k : ℂ) * L.ω₂) = zetaTwist L z + (k : ℂ) * rowStep L
  | 0 => by simp
  | k + 1 => by
    have hstep := ((chudnovsky_zetaTwist_periodicity L).2.2 _
      (add_nat_mul_omega2_notMem L hz k)).2
    have harg : z + ((k + 1 : ℕ) : ℂ) * L.ω₂ = z + (k : ℂ) * L.ω₂ + L.ω₂ := by
      push_cast
      ring
    rw [harg, hstep, zetaTwist_add_nat_mul_omega2 L hz k]
    push_cast
    ring

/- ## Part H: the differential system of a period pair -/

private lemma hasDerivAt_zetaTwist (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (zetaTwist L) (-(PeriodPair.weierstrassP L z + kappa L)) z := by
  have h1 := (hasDerivAt_weierstrassZeta L z hz).sub ((hasDerivAt_id z).const_mul (kappa L))
  have h2 : -PeriodPair.weierstrassP L z - kappa L * 1 =
      -(PeriodPair.weierstrassP L z + kappa L) := by ring
  rw [h2] at h1
  exact h1

private lemma eq_zero_of_forall_evalEval_eq_zero {P : ℂ[X][Y]}
    (h : ∀ a b : ℂ, P.evalEval a b = 0) : P = 0 := by
  have h1 : ∀ a : ℂ, P.map (evalRingHom a) = 0 := fun a =>
    Polynomial.funext fun b => by
      rw [map_evalRingHom_eval, eval_zero]
      exact h a b
  by_contra hP
  refine (leadingCoeff_ne_zero.mpr hP) (Polynomial.funext fun a => ?_)
  have h2 := congrArg (fun q : ℂ[X] => q.coeff P.natDegree) (h1 a)
  simpa [coeff_map] using h2

private lemma eval_eval₂_bridge (v : Fin 2 → ℂ) (P : ℂ[X][Y]) :
    MvPolynomial.eval v
        (P.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)) (MvPolynomial.X 0)) =
      P.evalEval (v 1) (v 0) := by
  have hcomp : (MvPolynomial.eval v).comp
      (Polynomial.eval₂RingHom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ)
        (MvPolynomial.X 1)) = Polynomial.evalRingHom (v 1) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp
    · simp
  rw [Polynomial.hom_eval₂, hcomp, eval₂_evalRingHom]
  simp

private lemma differentiableOn_curve (L : PeriodPair) (P : ℂ[X][Y]) :
    DifferentiableOn ℂ
      (fun z => P.evalEval (zetaTwist L z) (PeriodPair.weierstrassP L z)) (L.lattice : Set ℂ)ᶜ :=
  fun _ hz =>
    (hasDerivAt_evalEval (hasDerivAt_zetaTwist L hz) (hasDerivAt_weierstrassP L hz)
      P).differentiableAt.differentiableWithinAt

private lemma exists_curve_ne_zero (L : PeriodPair) {P : ℂ[X][Y]} (hP : P ≠ 0) :
    ∃ z : ℂ, z ∉ L.lattice ∧
      P.evalEval (zetaTwist L z) (PeriodPair.weierstrassP L z) ≠ 0 := by
  set Q : MvPolynomial (Fin 2) ℂ :=
    P.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)) (MvPolynomial.X 0) with hQdef
  have hQ : Q ≠ 0 := by
    intro hQ0
    refine hP (eq_zero_of_forall_evalEval_eq_zero fun a b => ?_)
    have h1 := eval_eval₂_bridge (fun j : Fin 2 => if j = 0 then b else a) P
    rw [← hQdef, hQ0, map_zero] at h1
    simpa using h1.symm
  obtain ⟨z, hz, hne⟩ :=
    weierstrassP_zeta_linear_alg_indep L (-kappa L) 1 (Or.inr one_ne_zero) Q hQ
  refine ⟨z, hz, ?_⟩
  rw [hQdef, eval_eval₂_bridge] at hne
  have harg : zetaTwist L z = -kappa L * z + 1 * weierstrassZeta L z := by
    unfold zetaTwist
    ring
  rw [harg]
  exact hne

/-- **The differential system of a period pair.** On the complement of the lattice,
`x = ℘`, `w = ℘'`, `y = zetaTwist L` satisfy `x' = w`, `w ^ 2 = 4 x ^ 3 - g₂ x - g₃`,
`y' = -(x + κ)`, and `y` is algebraically independent of `x` at every point. -/
theorem ellipticODE_weierstrassP_zetaTwist (L : PeriodPair) :
    EllipticODE (L.lattice : Set ℂ)ᶜ L.g₂ L.g₃ (kappa L) (PeriodPair.weierstrassP L)
      (PeriodPair.derivWeierstrassP L) (zetaTwist L) where
  isOpen := L.isClosed_lattice.isOpen_compl
  hx := fun _ hz => hasDerivAt_weierstrassP L hz
  hy := fun _ hz => hasDerivAt_zetaTwist L hz
  curve := fun z hz => L.derivWeierstrassP_sq z hz
  indep := by
    intro z₁ hz₁ P hP
    obtain ⟨zs, hzs, hne⟩ := exists_curve_ne_zero L hP
    by_contra hnot
    rw [not_frequently] at hnot
    have hev : (fun z => P.evalEval (zetaTwist L z) (PeriodPair.weierstrassP L z)) =ᶠ[𝓝 z₁] 0 :=
      hnot.mono fun _ hz => not_not.mp hz
    have han := (differentiableOn_curve L P).analyticOnNhd L.isClosed_lattice.isOpen_compl
    have hzero := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (isPreconnected_compl_lattice L) hz₁ hev
    exact hne (hzero hzs)

/-- At a point off the lattice, `℘ - e` has order at most two, for every constant `e`. -/
theorem analyticOrderAt_weierstrassP_sub_const_le_two (L : PeriodPair) {z₀ : ℂ}
    (hz₀ : z₀ ∉ L.lattice) (e : ℂ) :
    analyticOrderAt (fun z => PeriodPair.weierstrassP L z - e) z₀ ≤ 2 := by
  by_contra hlt
  rw [not_le] at hlt
  have h3 : ((2 + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z => PeriodPair.weierstrassP L z - e) z₀ := by
    push_cast
    exact ENat.natCast_add_one_le_iff.mpr (by exact_mod_cast hlt)
  have hopen := L.isClosed_lattice.isOpen_compl.eventually_mem hz₀
  have han : AnalyticAt ℂ (fun z => PeriodPair.weierstrassP L z - e) z₀ :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (hopen.mono fun z hz => ((hasDerivAt_weierstrassP L hz).sub_const e).differentiableAt)
  have hvan := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han).mp h3
  have hd1 : deriv (fun z => PeriodPair.weierstrassP L z - e) =ᶠ[𝓝 z₀]
      PeriodPair.derivWeierstrassP L :=
    hopen.mono fun z hz => ((hasDerivAt_weierstrassP L hz).sub_const e).deriv
  have h1 : PeriodPair.derivWeierstrassP L z₀ = 0 := by
    have := hvan 1 (by norm_num)
    rwa [iteratedDeriv_one, hd1.self_of_nhds] at this
  have h2 : 6 * PeriodPair.weierstrassP L z₀ ^ 2 - L.g₂ / 2 = 0 := by
    have := hvan 2 (by norm_num)
    rwa [iteratedDeriv_succ, iteratedDeriv_one, hd1.deriv_eq,
      (hasDerivAt_derivWeierstrassP L z₀ hz₀).deriv] at this
  have hcurve := L.derivWeierstrassP_sq z₀ hz₀
  rw [h1] at hcurve
  have hg2 : L.g₂ = 12 * PeriodPair.weierstrassP L z₀ ^ 2 := by linear_combination (-2 : ℂ) * h2
  have hg3 : L.g₃ = -8 * PeriodPair.weierstrassP L z₀ ^ 3 := by
    rw [hg2] at hcurve
    linear_combination hcurve
  refine discriminant_ne_zero L ?_
  rw [hg2, hg3]
  ring

/- ## Part I: the estimate at the rows of a period pair (Node 4b) -/

/-- **Node 4b.** If `℘(ω₂ / 2) + κ ≠ 0`, `P ≠ 0`, and `P(zetaTwist, ℘)` vanishes to order `T k`
at the row point `rowPt L k` for each `k ∈ S`, then
`∑_{k ∈ S} T k ≤ 4 d₁ d₂ + 2 d₂ + 2 d₁ |S|`. -/
theorem chudnovsky_row_summed_multiplicity :
    ∀ L : PeriodPair, PeriodPair.weierstrassP L (L.ω₂ / 2) + kappa L ≠ 0 →
      ∀ P : ℂ[X][Y], P ≠ 0 → ∀ (S : Finset ℕ) (T : ℕ → ℕ),
        (∀ k ∈ S, ∀ t < T k, iteratedDeriv t
          (fun z => P.evalEval (zetaTwist L z) (PeriodPair.weierstrassP L z)) (rowPt L k) = 0) →
        ∑ k ∈ S, T k ≤ 4 * P.natDegree * degU P + 2 * degU P + 2 * P.natDegree * S.card := by
  intro L hκ P hP S T hvan
  have hz₀ : L.ω₂ / 2 ∈ (L.lattice : Set ℂ)ᶜ := L.ω₂_div_two_notMem_lattice
  have hstep : rowStep L ≠ 0 := (chudnovsky_zetaTwist_periodicity L).1
  refine summed_multiplicity_estimate_of_injOn (ellipticODE_weierstrassP_zetaTwist L) hz₀ hκ
    (m₀ := 2) (by norm_num)
    (fun e => by
      exact_mod_cast analyticOrderAt_weierstrassP_sub_const_le_two L L.ω₂_div_two_notMem_lattice e)
    S (fun k : ℕ => (k : ℂ) * rowStep L) ?_ T hP ?_
  · intro a _ b _ hab
    exact Nat.cast_injective (mul_right_cancel₀ hstep hab)
  · intro k hk t ht
    have hshift : (fun z => (fun u => P.evalEval (zetaTwist L u) (PeriodPair.weierstrassP L u))
        (z + (k : ℂ) * L.ω₂)) =ᶠ[𝓝 (L.ω₂ / 2)]
        fun z => P.evalEval (zetaTwist L z + (k : ℂ) * rowStep L) (PeriodPair.weierstrassP L z) := by
      filter_upwards [L.isClosed_lattice.isOpen_compl.eventually_mem hz₀] with z hz
      simp only [zetaTwist_add_nat_mul_omega2 L hz k, weierstrassP_add_nat_mul_omega2]
    have hcomp := congrFun (iteratedDeriv_comp_add_const t
      (fun u => P.evalEval (zetaTwist L u) (PeriodPair.weierstrassP L u)) ((k : ℂ) * L.ω₂)) (L.ω₂ / 2)
    rw [← hshift.iteratedDeriv_eq t, hcomp]
    exact hvan k hk t ht

/-- For algebraic invariants the hypothesis of Node 4b holds: `℘(ω₂ / 2)` is algebraic and
`κ = η₁ / ω₁` is transcendental. -/
theorem weierstrassP_half_omega2_add_kappa_ne_zero_of_isAlgebraic (L : PeriodPair)
    (hg₂ : IsAlgebraic ℚ L.g₂) (hg₃ : IsAlgebraic ℚ L.g₃) :
    PeriodPair.weierstrassP L (L.ω₂ / 2) + kappa L ≠ 0 := by
  intro h0
  have he : IsAlgebraic ℚ (PeriodPair.weierstrassP L (L.ω₂ / 2)) :=
    isAlgebraic_weierstrassP_half_omega2 L hg₂ hg₃
  have hκ : weierstrassEta1 L / L.ω₁ = -PeriodPair.weierstrassP L (L.ω₂ / 2) := by
    have h1 : kappa L = -PeriodPair.weierstrassP L (L.ω₂ / 2) := by linear_combination h0
    exact h1
  exact transcendental_weierstrassEta1_div_omega1 L hg₂ hg₃ (hκ ▸ he.neg)

/-- **Node 4b for algebraic invariants.** The estimate at the rows with no side hypothesis. -/
theorem chudnovsky_row_summed_multiplicity_of_isAlgebraic (L : PeriodPair)
    (hg₂ : IsAlgebraic ℚ L.g₂) (hg₃ : IsAlgebraic ℚ L.g₃) {P : ℂ[X][Y]} (hP : P ≠ 0)
    (S : Finset ℕ) (T : ℕ → ℕ)
    (hvan : ∀ k ∈ S, ∀ t < T k, iteratedDeriv t
      (fun z => P.evalEval (zetaTwist L z) (PeriodPair.weierstrassP L z)) (rowPt L k) = 0) :
    ∑ k ∈ S, T k ≤ 4 * P.natDegree * degU P + 2 * degU P + 2 * P.natDegree * S.card :=
  chudnovsky_row_summed_multiplicity L
    (weierstrassP_half_omega2_add_kappa_ne_zero_of_isAlgebraic L hg₂ hg₃) P hP S T hvan

/- ## Part J: interfaces for the assembly (Node 5b) -/

private lemma rowPt_notMem_lattice (L : PeriodPair) (k : ℕ) : rowPt L k ∉ L.lattice :=
  add_nat_mul_omega2_notMem L L.ω₂_div_two_notMem_lattice k

private lemma weierstrassP_rowPt (L : PeriodPair) (k : ℕ) :
    PeriodPair.weierstrassP L (rowPt L k) = PeriodPair.weierstrassP L (L.ω₂ / 2) :=
  weierstrassP_add_nat_mul_omega2 L _ k

private lemma derivWeierstrassP_rowPt (L : PeriodPair) (k : ℕ) :
    PeriodPair.derivWeierstrassP L (rowPt L k) = 0 := by
  have hl : ((2 * k + 1 : ℕ) : ℂ) * L.ω₂ ∈ L.lattice := by
    simpa using int_comb_mem_lattice L 0 ((2 * k + 1 : ℕ) : ℤ)
  have := derivWeierstrassP_half L hl
  have harg : ((2 * k + 1 : ℕ) : ℂ) * L.ω₂ / 2 = rowPt L k := by
    unfold rowPt
    push_cast
    ring
  rwa [harg] at this

/-- **Node 4b, contrapositive form.** If `K T` exceeds the bound for `K` rows, some jet of order
below `T` at one of the rows `k < K` is nonzero. -/
theorem exists_row_iteratedDeriv_ne_zero (L : PeriodPair)
    (hκ : PeriodPair.weierstrassP L (L.ω₂ / 2) + kappa L ≠ 0) {P : ℂ[X][Y]} (hP : P ≠ 0)
    {K T : ℕ} (hKT : 4 * P.natDegree * degU P + 2 * degU P + 2 * P.natDegree * K < K * T) :
    ∃ k < K, ∃ t < T, iteratedDeriv t
      (fun z => P.evalEval (zetaTwist L z) (PeriodPair.weierstrassP L z)) (rowPt L k) ≠ 0 := by
  by_contra hnot
  have hle := chudnovsky_row_summed_multiplicity L hκ P hP (Finset.range K) (fun _ => T)
    (fun k hk t ht => by
      by_contra hne
      exact hnot ⟨k, Finset.mem_range.mp hk, t, ht, hne⟩)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
  exact absurd hle (not_le.mpr hKT)

/-- The auxiliary polynomial `∑_{i < L₁, j < L₂} a (i, j) v ^ i u ^ j`. -/
def auxPoly {L₁ L₂ : ℕ} (a : Fin L₁ × Fin L₂ → ℂ) : ℂ[X][Y] :=
  ∑ lam : Fin L₁ × Fin L₂, monomial (lam.1 : ℕ) (monomial (lam.2 : ℕ) (a lam))

/-- Value of the auxiliary polynomial at `(u, v)`. -/
theorem evalEval_auxPoly {L₁ L₂ : ℕ} (a : Fin L₁ × Fin L₂ → ℂ) (u v : ℂ) :
    (auxPoly a).evalEval u v =
      ∑ lam : Fin L₁ × Fin L₂, a lam * u ^ (lam.2 : ℕ) * v ^ (lam.1 : ℕ) := by
  unfold auxPoly
  rw [evalEval_finsetSum]
  exact Finset.sum_congr rfl fun lam _ => evalEval_monomial_monomial u v _ _ _

/-- The degree of the auxiliary polynomial in the outer variable is at most `L₁`. -/
theorem natDegree_auxPoly_le {L₁ L₂ : ℕ} (a : Fin L₁ × Fin L₂ → ℂ) :
    (auxPoly a).natDegree ≤ L₁ := by
  unfold auxPoly
  refine natDegree_sum_le_of_forall_le _ _ fun lam _ => ?_
  exact (natDegree_monomial_le _).trans lam.1.isLt.le

/-- The degree of the auxiliary polynomial in the inner variable is at most `L₂`. -/
theorem degU_auxPoly_le {L₁ L₂ : ℕ} (a : Fin L₁ × Fin L₂ → ℂ) : degU (auxPoly a) ≤ L₂ := by
  unfold degU auxPoly
  rw [map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun lam _ => ?_
  rw [Bivariate.swap_monomial_monomial]
  exact (natDegree_monomial_le _).trans lam.2.isLt.le

/-- The auxiliary polynomial is nonzero as soon as one coefficient is. -/
theorem auxPoly_ne_zero {L₁ L₂ : ℕ} {a : Fin L₁ × Fin L₂ → ℂ} (h : ∃ lam, a lam ≠ 0) :
    auxPoly a ≠ 0 := by
  obtain ⟨lam₀, hlam₀⟩ := h
  intro h0
  have hcoeff : ((auxPoly a).coeff (lam₀.1 : ℕ)).coeff (lam₀.2 : ℕ) = a lam₀ := by
    unfold auxPoly
    rw [finsetSum_coeff, finsetSum_coeff, Finset.sum_eq_single lam₀]
    · simp [coeff_monomial]
    · intro lam _ hne
      by_cases h1 : (lam.1 : ℕ) = (lam₀.1 : ℕ)
      · by_cases h2 : (lam.2 : ℕ) = (lam₀.2 : ℕ)
        · exact absurd (Prod.ext (Fin.ext h1) (Fin.ext h2)) hne
        · simp [coeff_monomial, h1, h2]
      · simp [coeff_monomial, h1]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [h0] at hcoeff
  simp only [coeff_zero] at hcoeff
  exact hlam₀ hcoeff.symm

/-- Jets of the auxiliary polynomial at the rows are the combinations, with the same
coefficients, of the jets of the monomials `℘ ^ i * zetaTwist ^ j`. -/
theorem iteratedDeriv_auxPoly_rowPt (L : PeriodPair) {L₁ L₂ : ℕ} (a : Fin L₁ × Fin L₂ → ℂ)
    (t k : ℕ) :
    iteratedDeriv t
        (fun z => (auxPoly a).evalEval (zetaTwist L z) (PeriodPair.weierstrassP L z)) (rowPt L k) =
      ∑ lam : Fin L₁ × Fin L₂, a lam * iteratedDeriv t
        (fun z => PeriodPair.weierstrassP L z ^ (lam.1 : ℕ) * zetaTwist L z ^ (lam.2 : ℕ))
          (rowPt L k) := by
  have hfun : (fun z => (auxPoly a).evalEval (zetaTwist L z) (PeriodPair.weierstrassP L z)) =
      fun z => ∑ lam : Fin L₁ × Fin L₂, a lam *
        (PeriodPair.weierstrassP L z ^ (lam.1 : ℕ) * zetaTwist L z ^ (lam.2 : ℕ)) := by
    funext z
    rw [evalEval_auxPoly]
    exact Finset.sum_congr rfl fun lam _ => by ring
  have hloc := (ellipticODE_weierstrassP_zetaTwist L).localODE
    (show rowPt L k ∈ (L.lattice : Set ℂ)ᶜ from rowPt_notMem_lattice L k)
  have hmono : ∀ lam : Fin L₁ × Fin L₂, AnalyticAt ℂ
      (fun z => PeriodPair.weierstrassP L z ^ (lam.1 : ℕ) * zetaTwist L z ^ (lam.2 : ℕ))
      (rowPt L k) := fun lam => (hloc.analyticAt_x.pow _).mul (hloc.analyticAt_y.pow _)
  have hcd : ∀ lam ∈ (Finset.univ : Finset (Fin L₁ × Fin L₂)), ContDiffAt ℂ t
      (fun z => a lam *
        (PeriodPair.weierstrassP L z ^ (lam.1 : ℕ) * zetaTwist L z ^ (lam.2 : ℕ))) (rowPt L k) :=
    fun lam _ => (analyticAt_const.mul (hmono lam)).contDiffAt
  rw [hfun, iteratedDeriv_fun_sum hcd]
  exact Finset.sum_congr rfl fun lam _ => iteratedDeriv_const_mul_field (a lam) _


/-- Explicit formula for `rowStep L / 2` in terms of `Real.pi * Complex.I / L.ω₁` from
Legendre's relation. -/
theorem rowStep_div_two_eq (L : PeriodPair) :
    rowStep L / 2 = -((Real.pi : ℂ) * Complex.I / L.ω₁) ∨
    rowStep L / 2 = (Real.pi : ℂ) * Complex.I / L.ω₁ := by
  have hω : L.ω₁ ≠ 0 := omega1_ne_zero L
  have hmul := (chudnovsky_zetaTwist_periodicity L).2.1
  have hleg := legendre_relation L
  by_cases him : 0 < (L.ω₂ / L.ω₁).im
  · left
    simp only [him, ↓reduceIte] at hleg
    rw [hleg] at hmul
    apply mul_right_cancel₀ hω
    calc
      (rowStep L / 2) * L.ω₁ = (rowStep L * L.ω₁) / 2 := by ring
      _ = -(2 * (Real.pi : ℂ) * Complex.I) / 2 := by rw [hmul]
      _ = -((Real.pi : ℂ) * Complex.I / L.ω₁) * L.ω₁ := by field_simp [hω]
  · right
    simp only [him, ↓reduceIte] at hleg
    rw [hleg] at hmul
    apply mul_right_cancel₀ hω
    calc
      (rowStep L / 2) * L.ω₁ = (rowStep L * L.ω₁) / 2 := by ring
      _ = -(-2 * (Real.pi : ℂ) * Complex.I) / 2 := by rw [hmul]
      _ = ((Real.pi : ℂ) * Complex.I / L.ω₁) * L.ω₁ := by field_simp [hω]

/-- Coefficient-norm sum of `auxPoly a` over its bivariate degree box is bounded by the
`L¹` sum of `a`. -/
theorem coeffNormSum_auxPoly_le {L₁ L₂ : ℕ} (a : Fin L₁ × Fin L₂ → ℂ) :
    ∑ i ∈ Finset.range ((auxPoly a).natDegree + 1),
      ∑ j ∈ Finset.range (degU (auxPoly a) + 1),
        ‖((auxPoly a).coeff i).coeff j‖ ≤
    ∑ lam : Fin L₁ × Fin L₂, ‖a lam‖ := by
  have hcoeff : ∀ i j : ℕ, ((auxPoly a).coeff i).coeff j =
      if hi : i < L₁ then if hj : j < L₂ then a (⟨i, hi⟩, ⟨j, hj⟩) else 0 else 0 := by
    intro i j
    unfold auxPoly
    rw [finsetSum_coeff, finsetSum_coeff]
    by_cases hi : i < L₁
    · by_cases hj : j < L₂
      · simp only [hi, hj, ↓reduceDIte]
        rw [Finset.sum_eq_single ((⟨i, hi⟩, ⟨j, hj⟩) : Fin L₁ × Fin L₂)]
        · simp [coeff_monomial]
        · intro lam _ hne
          by_cases h1 : (lam.1 : ℕ) = i
          · by_cases h2 : (lam.2 : ℕ) = j
            · exact absurd (Prod.ext (Fin.ext h1) (Fin.ext h2)) hne
            · simp [coeff_monomial, h1, h2]
          · simp [coeff_monomial, h1]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · simp only [hi, hj, ↓reduceDIte]
        refine Finset.sum_eq_zero fun lam _ => ?_
        have h2 : (lam.2 : ℕ) ≠ j := fun h => hj (h ▸ lam.2.isLt)
        by_cases h1 : (lam.1 : ℕ) = i <;> simp [coeff_monomial, h1, h2]
    · simp only [hi, ↓reduceDIte]
      refine Finset.sum_eq_zero fun lam _ => ?_
      have h1 : (lam.1 : ℕ) ≠ i := fun h => hi (h ▸ lam.1.isLt)
      simp [coeff_monomial, h1]
  let f : ℕ × ℕ → ℝ := fun p => ‖((auxPoly a).coeff p.1).coeff p.2‖
  let B : Finset (ℕ × ℕ) := Finset.range ((auxPoly a).natDegree + 1) ×ˢ Finset.range (degU (auxPoly a) + 1)
  let A : Finset (ℕ × ℕ) := Finset.range L₁ ×ˢ Finset.range L₂
  have hbox : ∑ i ∈ Finset.range ((auxPoly a).natDegree + 1),
      ∑ j ∈ Finset.range (degU (auxPoly a) + 1), f (i, j) = ∑ p ∈ B, f p := by
    rw [Finset.sum_product]
  change ∑ i ∈ Finset.range ((auxPoly a).natDegree + 1),
      ∑ j ∈ Finset.range (degU (auxPoly a) + 1), f (i, j) ≤ _
  rw [hbox]
  have hleU : ∑ p ∈ B, f p ≤ ∑ p ∈ B ∪ A, f p :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => norm_nonneg _)
  have hUeq : ∑ p ∈ B ∪ A, f p = ∑ p ∈ A, f p := by
    refine (Finset.sum_subset Finset.subset_union_right ?_).symm
    intro p _ hpA
    dsimp [f]
    rw [hcoeff p.1 p.2]
    by_cases hi : p.1 < L₁
    · have hj : ¬ p.2 < L₂ := fun hj =>
        hpA (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩)
      simp [hi, hj]
    · simp [hi]
  refine (hleU.trans_eq hUeq).trans ?_
  dsimp [A]
  rw [Finset.sum_product]
  have heq : ∑ i ∈ Finset.range L₁, ∑ j ∈ Finset.range L₂, f (i, j) =
      ∑ lam : Fin L₁ × Fin L₂, ‖a lam‖ := by
    calc
      ∑ i ∈ Finset.range L₁, ∑ j ∈ Finset.range L₂, f (i, j)
          = ∑ i : Fin L₁, ∑ j : Fin L₂, f ((i : ℕ), (j : ℕ)) := by
              rw [← Fin.sum_univ_eq_sum_range]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Fin.sum_univ_eq_sum_range]
      _ = ∑ lam : Fin L₁ × Fin L₂, f ((lam.1 : ℕ), (lam.2 : ℕ)) := by
              rw [Fintype.sum_prod_type]
      _ = ∑ lam : Fin L₁ × Fin L₂, ‖a lam‖ := by
              refine Finset.sum_congr rfl fun lam _ => ?_
              dsimp [f]
              rw [hcoeff (lam.1 : ℕ) (lam.2 : ℕ)]
              simp [lam.1.isLt, lam.2.isLt]
  exact heq.le

/-- Minimal-order contrapositive of Node 4b: if `K T` exceeds the summed multiplicity bound for
`K` rows, there exist a row `k < K` and a minimal jet order `t₀ < T` whose derivative is nonzero
while all lower-order derivatives at row `k` vanish. -/
theorem exists_min_row_iteratedDeriv_ne_zero (L : PeriodPair)
    (hκ : PeriodPair.weierstrassP L (L.ω₂ / 2) + kappa L ≠ 0) {P : ℂ[X][Y]} (hP : P ≠ 0)
    {K T : ℕ} (hKT : 4 * P.natDegree * degU P + 2 * degU P + 2 * P.natDegree * K < K * T) :
    ∃ k < K, ∃ t₀ < T,
      (∀ t < t₀, iteratedDeriv t
        (fun z => P.evalEval (zetaTwist L z) (PeriodPair.weierstrassP L z)) (rowPt L k) = 0) ∧
      iteratedDeriv t₀
        (fun z => P.evalEval (zetaTwist L z) (PeriodPair.weierstrassP L z)) (rowPt L k) ≠ 0 := by
  classical
  obtain ⟨k, hk, t, ht, hne⟩ := exists_row_iteratedDeriv_ne_zero L hκ hP hKT
  have hex : ∃ n : ℕ, iteratedDeriv n
      (fun z => P.evalEval (zetaTwist L z) (PeriodPair.weierstrassP L z)) (rowPt L k) ≠ 0 :=
    ⟨t, hne⟩
  refine ⟨k, hk, Nat.find hex, lt_of_le_of_lt (Nat.find_min' hex hne) ht, ?_, Nat.find_spec hex⟩
  intro m hm
  by_contra hm_ne
  exact Nat.find_min hex hm hm_ne

/- ## Part K: O3 controls -/

/-- **O3 (sharpness of the row term).** For every `d` and every set of rows `S`, the polynomial
`(v - ℘(ω₂ / 2)) ^ d` is nonzero, has degrees `(d₁, d₂) = (d, 0)`, vanishes to order `2 d` at
every row, and `∑_{k ∈ S} 2 d` equals the bound `4 d₁ d₂ + 2 d₂ + 2 d₁ |S|`. -/
theorem o3_row_multiplicity_sharp (L : PeriodPair) (d : ℕ) (S : Finset ℕ) :
    ∃ P : ℂ[X][Y], P ≠ 0 ∧ P.natDegree = d ∧ degU P = 0 ∧
      (∀ k ∈ S, ∀ t < 2 * d, iteratedDeriv t
        (fun z => P.evalEval (zetaTwist L z) (PeriodPair.weierstrassP L z)) (rowPt L k) = 0) ∧
      ∑ _k ∈ S, 2 * d = 4 * P.natDegree * degU P + 2 * degU P + 2 * P.natDegree * S.card := by
  set e : ℂ := PeriodPair.weierstrassP L (L.ω₂ / 2) with he
  have hne : (X - C (C e) : ℂ[X][Y]) ≠ 0 := X_sub_C_ne_zero (C e)
  have hdeg : ((X - C (C e) : ℂ[X][Y]) ^ d).natDegree = d := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hdegU : degU ((X - C (C e) : ℂ[X][Y]) ^ d) = 0 := by
    unfold degU
    rw [map_pow, map_sub, Bivariate.swap_Y, Bivariate.swap_C_C, ← C_sub, ← C_pow, natDegree_C]
  refine ⟨(X - C (C e)) ^ d, pow_ne_zero d hne, hdeg, hdegU, fun k _ t ht => ?_, ?_⟩
  · have hfun : (fun z => ((X - C (C e) : ℂ[X][Y]) ^ d).evalEval (zetaTwist L z)
        (PeriodPair.weierstrassP L z)) = (fun z => PeriodPair.weierstrassP L z - e) ^ d := by
      funext z
      simp [evalEval_pow, evalEval_sub, evalEval_X, evalEval_CC]
    have hopen := L.isClosed_lattice.isOpen_compl.eventually_mem (rowPt_notMem_lattice L k)
    have han : AnalyticAt ℂ (fun z => PeriodPair.weierstrassP L z - e) (rowPt L k) :=
      Complex.analyticAt_iff_eventually_differentiableAt.mpr
        (hopen.mono fun z hz => ((hasDerivAt_weierstrassP L hz).sub_const e).differentiableAt)
    have h2 : ((2 : ℕ) : ℕ∞) ≤
        analyticOrderAt (fun z => PeriodPair.weierstrassP L z - e) (rowPt L k) := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han]
      intro i hi
      interval_cases i
      · rw [iteratedDeriv_zero, weierstrassP_rowPt, he, sub_self]
      · rw [iteratedDeriv_one,
          ((hasDerivAt_weierstrassP L (rowPt_notMem_lattice L k)).sub_const e).deriv,
          derivWeierstrassP_rowPt]
    have hord : ((2 * d : ℕ) : ℕ∞) ≤
        analyticOrderAt ((fun z => PeriodPair.weierstrassP L z - e) ^ d) (rowPt L k) := by
      rw [analyticOrderAt_pow han, nsmul_eq_mul]
      calc ((2 * d : ℕ) : ℕ∞) = (d : ℕ∞) * ((2 : ℕ) : ℕ∞) := by
            push_cast
            ring
        _ ≤ (d : ℕ∞) * analyticOrderAt (fun z => PeriodPair.weierstrassP L z - e) (rowPt L k) := by
            gcongr
    rw [hfun]
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (han.pow d)).mp hord t ht
  · rw [hdeg, hdegU, Finset.sum_const, smul_eq_mul]
    ring

/-- **O3 (`P ≠ 0` cannot be dropped).** For `P = 0` the vanishing hypothesis holds at the row
`k = 0` to order one, and the bound, which is zero, fails. -/
theorem o3_row_multiplicity_needs_ne_zero (L : PeriodPair) :
    ∃ (S : Finset ℕ) (T : ℕ → ℕ),
      (∀ k ∈ S, ∀ t < T k, iteratedDeriv t
        (fun z => (0 : ℂ[X][Y]).evalEval (zetaTwist L z) (PeriodPair.weierstrassP L z))
          (rowPt L k) = 0) ∧
      ¬ ∑ k ∈ S, T k ≤ 4 * (0 : ℂ[X][Y]).natDegree * degU 0 + 2 * degU 0 +
        2 * (0 : ℂ[X][Y]).natDegree * S.card := by
  refine ⟨{0}, fun _ => 1, fun k _ t ht => ?_, ?_⟩
  · have ht0 : t = 0 := Nat.lt_one_iff.mp ht
    subst ht0
    simp
  · simp [degU]

end

end PiTower.Round8ChudnovskySummedMultiplicity
