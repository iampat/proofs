import Mathlib.NumberTheory.NumberField.House
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import PiTower.Verified.FiveExponentialsTheorem
import PiTower.Verified.HermiteLindemann
import PiTower.Verified.SchneiderEngine
import PiTower.Verified.FrozenRound5

/-!
# Five Exponentials, Stage 1: the two-variable `𝔾_a × 𝔾_m³` transcendence engine
(`PiTower.Verified.ZeroEstimateGaGm3TwoVar`)

## Scope (read first)

**Waldschmidt's Five Exponentials Theorem (`FrozenRound5.T_R5_five_exponentials`) is NOT proved
unconditionally here.** This module proves the complete analytic and arithmetic part of its
proof and reduces the theorem to one purely algebraic statement over `ℂ`, a multiplicity (zero)
estimate on `𝔾_a × 𝔾_m³`, which is stated but not proved:

* `five_exponentials_of_zeroEstimateOnScale :
    GaGm3ZeroEstimateOnScaleStatement → FrozenRound5.T_R5_five_exponentials`
  (`restatement (conditional)`), its consequence `five_exponentials_of_zeroEstimate` for the
  general form `GaGm3ZeroEstimateStatement`, and the sharper pointwise forms
  `not_forall_isAlgebraic_gens_of_zeroEstimateOnScale`,
  `five_exponentials_of_zeroEstimateOnScale_at`, `pi_three_value_of_zeroEstimateOnScale_at`
  (the estimate for the single quadruple `(π log π, π² log π, i, π)` already gives "one of
  `π^π, π^{π²}, π^{π³}` is transcendental").

`GaGm3ZeroEstimateAt a b γ τ D₀ D₁ T S` says: a polynomial `P ∈ ℂ[X₀, X₁, X₂, X₃]` of degree
`≤ D₀` in `X₀` and `≤ D₁` in `X₁, X₂, X₃` with `(D_W^t P)(φ(k₁, k₂ τ)) = 0` for `t < T`,
`0 ≤ k₁, k₂ < S` is zero. Here `D_W = ∂/∂X₀ - γ X₃ ∂/∂X₃` and
`φ(z₁, z₂) = (z₁, e^{a(z₁+z₂)}, e^{b(z₁+z₂)}, e^{γ z₂})`. No algebraicity or transcendence
hypothesis occurs in it.

* Minimal form `GaGm3ZeroEstimateOnScale`: the instances
  `(D₀, D₁, T, S) = (N¹⁸, N⁷, N¹⁸, N¹¹)` for all large `N` (all that the engine uses).
* General form `GaGm3ZeroEstimate`: all `(D₀, D₁, T, S)` with `C (D₁+1) ≤ S`, `C (D₁+1) ≤ T`,
  `C (D₀+1)(D₁+1) ≤ T S`, `C (D₀+1)(D₁+1)³ ≤ T S²` (one condition per family of obstruction
  subgroups); it implies the minimal form (`GaGm3ZeroEstimate.onScale`).

For `(a, b, γ)` `ℚ`-linearly independent and `τ ∉ ℚ` the general form is expected to follow
from the multiplicity estimate of Philippon in D. Roy's form: M. Waldschmidt, *Diophantine
Approximation on Linear Algebraic Groups* (Grundlehren 326, 2000), Chap. 8, Thm 8.1 with
`G⁻ = {e}`, `G⁺ = G`, and `ℋ(G; D₀, D) = (d!/d₀!) 2^{d₁} D₀^{d₀} D₁ ⋯ D_{d₁}` (Chap. 5, (5.8)).
The statement of Thm 8.1 was read on 2026-11-29 in the author's PDF of the book; the deduction
of the four conditions from it (a case analysis over the subgroups `G* = G₀* × G₁*`, recorded in
the contract notes) is a pen-and-paper argument and is NOT formalized. Both hypotheses on the
data are necessary: see `not_gaGm3ZeroEstimateOnScale_tau_zero` and
`o3_hermite_lindemann_input_necessary`.

## Why two variables, and why no Siegel lemma

Each line in the direction `W = (1, -1)` contains exactly one lattice point `(k₁, k₂ τ)`
(`lattice_sum_ne_zero`), so a one-variable Schwarz lemma along `W` cannot relate different
points, and a product-set Schwarz lemma only gains `S` against a growth `D₁ S`. The engine used
here is Laurent's interpolation determinant, in a linear-algebra form that needs no auxiliary
function, no Siegel lemma and no several-variable complex analysis: in the coordinates
`(u, ζ) = (z₁, z₁ + z₂)` every monomial is a product `uⁱ e^{-γ j u} · e^{ω ζ}`,
`ω = a l + b m + γ j` (`algEntry_gens_eq`), so each `L × L` minor is
`(rank ≤ (D₀ + A) A) + (entries ≤ 4 T! S^{D₀} e^{-7A/8})` and `norm_det_add_le` gives
`|Δ| ≤ 2^L L! (4 T! S^{D₀} e^{-5A/16})^L` (`norm_det_entry_le`). Liouville's inequality in
`K = ℚ(γ, e^a, e^b, e^{aτ}, e^{bτ}, e^{γτ})` (`exists_liouville_package`) contradicts this for
`D₁ = N⁷`, `D₀ = T = N¹⁸`, `S = N¹¹`, `A = N¹⁹`, `N` large (`param_contradiction`).

## Contents

1. `dcoef`, `iteratedDeriv_pow_mul_exp`: `∂ᵗ(uⁱ e^{θu}) = dcoef θ u t i · e^{θu}`.
2. `trE`, `norm_exp_sub_trE_le`: factorial tail of the exponential.
3. `norm_iteratedDeriv_le_of_sphere`: Cauchy estimate.
4. `norm_det_le_factorial_mul_prod`, `norm_det_add_le` (low rank + small),
   `exists_minor_det_ne_zero` (full row rank gives a non-zero minor).
5. `algEntry`, `gens`, `gridPoint`, `algEntry_gens_eq`: the matrix entries; every entry is an
   integer polynomial in `γ` and the five exponentials (no `x₂/x₁`, no `e^γ`).
6. `dW`, `dW_monom4`, `eval_dWpow_monom4`: the derivation and its values on monomials.
7. `hasDerivAt_eval_curve`, `iteratedDeriv_eval_curve_gridPoint`: `D_W` is the directional
   derivative along `W`, to every order.
8. `GaGm3ZeroEstimateAt`, `GaGm3ZeroEstimate`, `GaGm3ZeroEstimateOnScale` and the two
   `…Statement`s; `rows_independent_of_zeroEstimate`.
9–12. Analytic bound, houses and denominators (`IntBdd`), Liouville for determinants.
13–15. Parameters and the engine `not_forall_isAlgebraic_gens_of_zeroEstimateOnScale`.
16–17. Non-degeneracy: `linearIndependent_triple_of_isAlgebraic_exp` (Hermite–Lindemann removes
   the degenerate subgroup), `gridPoint_injective`, `lattice_rank_two_mod_subtorus`,
   `dW_character_eq_zero_iff`.
18. `five_exponentials_of_zeroEstimateOnScale` and the pure-`π` corollaries.
19–20. O3 witnesses: `not_gaGm3ZeroEstimateOnScale_zero_zero`,
   `not_gaGm3ZeroEstimateOnScale_tau_zero`, `o3_hermite_lindemann_input_necessary` (both
   hypotheses of the Stage-2 statements are needed; obstruction subgroups are real:
   `not_zeroEstimateAt_of_collapse`), `o3_five_exp_x_independence_necessary`,
   `o3_five_exp_y_independence_necessary`.

O5: every theorem whose hypotheses contain `GaGm3ZeroEstimate…` (the reduction theorems of
items 13–15 and 18) is `restatement (conditional)` on that explicit hypothesis; everything else
is unconditional. Evidence class: Lean kernel.
-/

namespace PiTower.ZeroEstimateGaGm3TwoVar

open Complex Finset

/-! ## Section 1: derivative coefficients -/

/-- Two-term recursion for the coefficients of `∂ᵗ (uⁱ e^{θ u}) = dcoef θ u t i · e^{θ u}`. -/
def dcoef {R : Type*} [CommRing R] (θ k : R) : ℕ → ℕ → R
  | 0, i => k ^ i
  | t + 1, i => θ * dcoef θ k t i + (i : R) * dcoef θ k t (i - 1)

@[simp] theorem dcoef_zero {R : Type*} [CommRing R] (θ k : R) (i : ℕ) :
    dcoef θ k 0 i = k ^ i := rfl

theorem dcoef_succ {R : Type*} [CommRing R] (θ k : R) (t i : ℕ) :
    dcoef θ k (t + 1) i = θ * dcoef θ k t i + (i : R) * dcoef θ k t (i - 1) := rfl

theorem map_dcoef {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (θ k : R) :
    ∀ t i : ℕ, f (dcoef θ k t i) = dcoef (f θ) (f k) t i
  | 0, i => by simp
  | t + 1, i => by
    rw [dcoef_succ, dcoef_succ, map_add, map_mul, map_mul, map_natCast, map_dcoef f θ k t i,
      map_dcoef f θ k t (i - 1)]

theorem hasDerivAt_dcoef (θ : ℂ) : ∀ (t i : ℕ) (u : ℂ),
    HasDerivAt (fun z : ℂ => dcoef θ z t i) ((i : ℂ) * dcoef θ u t (i - 1)) u
  | 0, i, u => by
    simpa using hasDerivAt_pow i u
  | t + 1, i, u => by
    have h1 := (hasDerivAt_dcoef θ t i u).const_mul θ
    have h2 := (hasDerivAt_dcoef θ t (i - 1) u).const_mul (i : ℂ)
    have h3 := h1.add h2
    refine h3.congr_deriv ?_
    rw [dcoef_succ]
    ring

theorem iteratedDeriv_pow_mul_exp (θ : ℂ) (i : ℕ) : ∀ t : ℕ,
    iteratedDeriv t (fun z : ℂ => z ^ i * Complex.exp (θ * z)) =
      fun u => dcoef θ u t i * Complex.exp (θ * u)
  | 0 => by
    funext u
    simp
  | t + 1 => by
    funext u
    rw [iteratedDeriv_succ, iteratedDeriv_pow_mul_exp θ i t]
    have h1 := hasDerivAt_dcoef θ t i u
    have h2 : HasDerivAt (fun z : ℂ => Complex.exp (θ * z)) (Complex.exp (θ * u) * θ) u := by
      simpa using ((hasDerivAt_id u).const_mul θ).cexp
    have h3 : HasDerivAt (fun z : ℂ => dcoef θ z t i * Complex.exp (θ * z))
        ((i : ℂ) * dcoef θ u t (i - 1) * Complex.exp (θ * u) +
          dcoef θ u t i * (Complex.exp (θ * u) * θ)) u := h1.mul h2
    rw [h3.deriv, dcoef_succ]
    ring

/-! ## Section 2: exponential truncations and tails -/

/-- Taylor truncation of the exponential. -/
noncomputable def trE (A : ℕ) (x : ℂ) : ℂ := ∑ m ∈ range A, x ^ m / (m.factorial : ℂ)

theorem norm_trE_le (A : ℕ) (x : ℂ) : ‖trE A x‖ ≤ Real.exp ‖x‖ := by
  unfold trE
  refine (norm_sum_le _ _).trans ?_
  have h := Real.sum_le_exp_of_nonneg (norm_nonneg x) A
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [norm_div, norm_pow, Complex.norm_natCast]

theorem exp_two_le_eight : Real.exp 2 ≤ 8 := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h2]
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith

/-- Factorial tail of the exponential in the range `8 ‖x‖ ≤ A`. -/
theorem norm_exp_sub_trE_le {A : ℕ} {x : ℂ} (hx : 8 * ‖x‖ ≤ A) :
    ‖Complex.exp x - trE A x‖ ≤ 2 * Real.exp (-(A : ℝ)) := by
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  have hhalf : ‖x‖ / (A.succ : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith
  have h1 := Complex.exp_bound' (x := x) (n := A) hhalf
  have h2 : ‖x‖ ^ A / (A.factorial : ℝ) ≤ Real.exp (-(A : ℝ)) := by
    have hfac : (0 : ℝ) < A.factorial := by exact_mod_cast A.factorial_pos
    have h3 : (A : ℝ) ^ A / (A.factorial : ℝ) ≤ Real.exp A := Real.pow_div_factorial_le_exp (A : ℝ) hA0 A
    have h4 : ‖x‖ ^ A ≤ ((A : ℝ) / 8) ^ A := by
      apply pow_le_pow_left₀ hx0
      linarith
    have h5 : ((A : ℝ) / 8) ^ A / (A.factorial : ℝ) ≤ Real.exp (-(A : ℝ)) := by
      have h6 : ((A : ℝ) / 8) ^ A / (A.factorial : ℝ) =
          ((A : ℝ) ^ A / (A.factorial : ℝ)) / 8 ^ A := by
        rw [div_pow]; ring
      rw [h6]
      have h7 : Real.exp (A : ℝ) / 8 ^ A ≤ Real.exp (-(A : ℝ)) := by
        rw [div_le_iff₀ (by positivity)]
        have h8 : Real.exp (A : ℝ) * Real.exp (A : ℝ) ≤ 8 ^ A := by
          rw [← Real.exp_add]
          have : (A : ℝ) + A = (A : ℕ) * (2 : ℝ) := by ring
          rw [this, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (Real.exp_pos 2).le exp_two_le_eight A
        have h9 : Real.exp (-(A : ℝ)) * 8 ^ A ≥ Real.exp (-(A : ℝ)) *
            (Real.exp (A : ℝ) * Real.exp (A : ℝ)) :=
          mul_le_mul_of_nonneg_left h8 (Real.exp_pos _).le
        have h10 : Real.exp (-(A : ℝ)) * (Real.exp (A : ℝ) * Real.exp (A : ℝ)) =
            Real.exp (A : ℝ) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
        linarith
      refine le_trans ?_ h7
      exact div_le_div_of_nonneg_right h3 (by positivity)
    refine le_trans ?_ h5
    exact div_le_div_of_nonneg_right h4 hfac.le
  have h3 : ‖Complex.exp x - trE A x‖ ≤ ‖x‖ ^ A / (A.factorial : ℝ) * 2 := h1
  linarith

theorem norm_cexp_le_of_le {x : ℂ} {r : ℝ} (hx : ‖x‖ ≤ r) : ‖Complex.exp x‖ ≤ Real.exp r :=
  (Complex.norm_exp_le_exp_norm x).trans (Real.exp_le_exp.mpr hx)

/-! ## Section 3: Cauchy estimate on the unit circle -/

theorem norm_iteratedDeriv_le_of_sphere {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℂ) (t : ℕ)
    {C : ℝ} (h : ∀ z : ℂ, ‖z - c‖ = 1 → ‖f z‖ ≤ C) :
    ‖iteratedDeriv t f c‖ ≤ (t.factorial : ℝ) * C := by
  have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := c) (R := 1)
    (C := C) (f := f) t one_pos hf.diffContOnCl (fun z hz => h z (by simpa [dist_eq_norm] using hz))
  simpa using h1

/-! ## Section 4: determinant estimates (Laurent's interpolation determinant, linear-algebra form) -/

section Det

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Leibniz bound with row-wise entry bounds. -/
theorem norm_det_le_factorial_mul_prod (M : Matrix n n ℂ) (r : n → ℝ)
    (hr : ∀ i j, ‖M i j‖ ≤ r i) :
    ‖M.det‖ ≤ ((Fintype.card n).factorial : ℝ) * ∏ i, r i := by
  have hr0 : ∀ i, 0 ≤ r i := by
    intro i
    by_cases hn : Nonempty n
    · obtain ⟨j⟩ := hn
      exact (norm_nonneg _).trans (hr i j)
    · exact absurd ⟨i⟩ hn
  rw [Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm n, ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ ≤ ∏ i, r i := by
    intro σ
    have h1 : ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ = ‖∏ i, M (σ i) i‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [h1, norm_prod]
    calc ∏ i, ‖M (σ i) i‖ ≤ ∏ i, r (σ i) := by
          gcongr with i _
          exact hr (σ i) i
      _ = ∏ i, r i := Equiv.prod_comp σ r
  calc ‖∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, M (σ i) i‖
      ≤ ∑ σ : Equiv.Perm n, ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm n, ∏ i, r i := Finset.sum_le_sum fun σ _ => hterm σ
    _ = ((Fintype.card n).factorial : ℝ) * ∏ i, r i := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- Rows lying in the span of fewer vectors than rows are linearly dependent, so the
determinant vanishes. -/
theorem det_eq_zero_of_rows_mem_span {κ : Type*} [Fintype κ] (M : Matrix n n ℂ) (v : κ → n → ℂ)
    (s : Finset n) (hs : Fintype.card κ < s.card)
    (hspan : ∀ i ∈ s, M i ∈ Submodule.span ℂ (Set.range v)) : M.det = 0 := by
  apply Matrix.det_eq_zero_of_not_linearIndependent_rows
  intro hli
  have hsub : LinearIndependent ℂ (fun i : s => M.row i) :=
    hli.comp (fun i : s => (i : n)) Subtype.val_injective
  let U : Submodule ℂ (n → ℂ) := Submodule.span ℂ (Set.range v)
  have hli' : LinearIndependent ℂ (fun i : s => (⟨M i, hspan i i.2⟩ : U)) := by
    apply LinearIndependent.of_comp U.subtype
    exact hsub
  have h1 : Fintype.card s ≤ Module.finrank ℂ U := hli'.fintype_card_le_finrank
  have h2 : Module.finrank ℂ U ≤ Fintype.card κ := finrank_range_le_card v
  rw [Fintype.card_coe] at h1
  omega

/-- **Low rank plus small perturbation.** If the rows of `P` lie in the span of `card κ`
vectors, `‖P i j‖ ≤ B` and `‖E i j‖ ≤ ε ≤ B`, then
`‖det (P + E)‖ ≤ 2ⁿ n! B^{card κ} ε^{n - card κ}`. -/
theorem norm_det_add_le {κ : Type*} [Fintype κ] (P E : Matrix n n ℂ) (v : κ → n → ℂ)
    {B ε : ℝ} (hε : 0 ≤ ε) (hεB : ε ≤ B)
    (hspan : ∀ i, P i ∈ Submodule.span ℂ (Set.range v))
    (hP : ∀ i j, ‖P i j‖ ≤ B) (hE : ∀ i j, ‖E i j‖ ≤ ε)
    (hκ : Fintype.card κ ≤ Fintype.card n) :
    ‖(P + E).det‖ ≤ (2 : ℝ) ^ Fintype.card n * ((Fintype.card n).factorial : ℝ) *
      (B ^ Fintype.card κ * ε ^ (Fintype.card n - Fintype.card κ)) := by
  have hB : 0 ≤ B := hε.trans hεB
  have hexp : (P + E).det = ∑ s : Finset n, Matrix.det (s.piecewise P E : Matrix n n ℂ) := by
    have h := MultilinearMap.map_add_univ
      (Matrix.detRowAlternating (n := n) (R := ℂ)).toMultilinearMap P E
    exact h
  rw [hexp]
  have hterm : ∀ s : Finset n, ‖Matrix.det (s.piecewise P E : Matrix n n ℂ)‖ ≤
      ((Fintype.card n).factorial : ℝ) *
        (B ^ Fintype.card κ * ε ^ (Fintype.card n - Fintype.card κ)) := by
    intro s
    by_cases hs : Fintype.card κ < s.card
    · rw [det_eq_zero_of_rows_mem_span (s.piecewise P E : Matrix n n ℂ) v s hs
        (fun i hi => by
          have : (s.piecewise P E : n → n → ℂ) i = P i := Finset.piecewise_eq_of_mem _ _ _ hi
          rw [this]; exact hspan i)]
      rw [norm_zero]
      positivity
    · have hs' : s.card ≤ Fintype.card κ := not_lt.mp hs
      have hbd := norm_det_le_factorial_mul_prod (s.piecewise P E : Matrix n n ℂ)
        (fun i => if i ∈ s then B else ε) (fun i j => by
          by_cases hi : i ∈ s
          · have : (s.piecewise P E : n → n → ℂ) i = P i := Finset.piecewise_eq_of_mem _ _ _ hi
            simp only [hi, ↓reduceIte, this]; exact hP i j
          · have : (s.piecewise P E : n → n → ℂ) i = E i :=
              Finset.piecewise_eq_of_notMem _ _ _ hi
            simp only [hi, ↓reduceIte, this]; exact hE i j)
      refine hbd.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hprod : ∏ i : n, (if i ∈ s then B else ε) = B ^ s.card * ε ^ (Fintype.card n - s.card) := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
        congr 2
        · congr 1
          ext i; simp
        · rw [← Finset.card_compl]
          congr 1
          ext i; simp
      rw [hprod]
      have hcard_le : s.card ≤ Fintype.card n := by
        simpa using Finset.card_le_univ s
      have hsplit : Fintype.card n - s.card =
          (Fintype.card κ - s.card) + (Fintype.card n - Fintype.card κ) := by omega
      have hsplit2 : B ^ Fintype.card κ = B ^ s.card * B ^ (Fintype.card κ - s.card) := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit, pow_add, hsplit2]
      have h1 : ε ^ (Fintype.card κ - s.card) ≤ B ^ (Fintype.card κ - s.card) :=
        pow_le_pow_left₀ hε hεB _
      calc B ^ s.card * (ε ^ (Fintype.card κ - s.card) * ε ^ (Fintype.card n - Fintype.card κ))
          ≤ B ^ s.card * (B ^ (Fintype.card κ - s.card) * ε ^ (Fintype.card n - Fintype.card κ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = B ^ s.card * B ^ (Fintype.card κ - s.card) * ε ^ (Fintype.card n - Fintype.card κ) := by
            ring
  calc ‖∑ s : Finset n, Matrix.det (s.piecewise P E : Matrix n n ℂ)‖
      ≤ ∑ s : Finset n, ‖Matrix.det (s.piecewise P E : Matrix n n ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _s : Finset n, ((Fintype.card n).factorial : ℝ) *
          (B ^ Fintype.card κ * ε ^ (Fintype.card n - Fintype.card κ)) :=
        Finset.sum_le_sum fun s _ => hterm s
    _ = (2 : ℝ) ^ Fintype.card n * ((Fintype.card n).factorial : ℝ) *
          (B ^ Fintype.card κ * ε ^ (Fintype.card n - Fintype.card κ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul]
        push_cast
        ring

end Det

section Minor

variable {m n : Type*} [Fintype m] [DecidableEq m]

/-- If the rows of a rectangular matrix are linearly independent (stated as injectivity of
`p ↦ p ᵥ* M`), some square minor using all rows has non-zero determinant. -/
theorem exists_minor_det_ne_zero (M : Matrix m n ℂ)
    (hM : ∀ p : m → ℂ, (∀ μ, ∑ x, p x * M x μ = 0) → p = 0) :
    ∃ e : m → n, (Matrix.of fun x y => M x (e y)).det ≠ 0 := by
  classical
  let cols : n → (m → ℂ) := fun μ x => M x μ
  let U : Submodule ℂ (m → ℂ) := Submodule.span ℂ (Set.range cols)
  have hU : U = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hfU⟩ := Submodule.exists_le_ker_of_lt_top U (lt_top_iff_ne_top.mpr hne)
    apply hf0
    have hp : (fun x => f (Pi.single x 1)) = 0 := by
      apply hM
      intro μ
      have h1 : f (cols μ) = 0 := by
        have : cols μ ∈ U := Submodule.subset_span ⟨μ, rfl⟩
        exact hfU this
      rw [LinearMap.pi_apply_eq_sum_univ f (cols μ)] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [smul_eq_mul, mul_comm]
      congr 2
      funext y
      simp [Pi.single_apply, eq_comm]
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.pi_apply_eq_sum_univ f v]
    simp only [LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    have h2 := congrFun hp x
    simp only [Pi.zero_apply] at h2
    have h3 : (fun j => if x = j then (1 : ℂ) else 0) = Pi.single x 1 := by
      funext y; simp [Pi.single_apply, eq_comm]
    rw [h3, h2, smul_zero]
  obtain ⟨f', hf'mem, -, hf'li⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range cols)
  have hN : Module.finrank ℂ ↥(Submodule.span ℂ (Set.range cols)) = Fintype.card m := by
    change Module.finrank ℂ ↥U = Fintype.card m
    rw [hU, finrank_top, Module.finrank_fintype_fun_eq_card]
  let eqv : m ≃ Fin (Module.finrank ℂ ↥(Submodule.span ℂ (Set.range cols))) :=
    Fintype.equivFinOfCardEq hN.symm
  choose c hc using hf'mem
  refine ⟨fun y => c (eqv y), ?_⟩
  intro hdet
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hli : LinearIndependent ℂ (fun y : m => f' (eqv y)) :=
    hf'li.comp eqv eqv.injective
  rw [Fintype.linearIndependent_iff] at hli
  apply hw0
  funext y
  apply hli w
  funext x
  have h4 := congrFun hw x
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h4
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [← h4]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← hc (eqv y)]
  ring

end Minor

/-! ## Section 5: the interpolation matrix entries -/

/-- The six numbers generating the field of values: `γ` and the five exponentials. -/
noncomputable def gens (a b γ τ : ℂ) : Fin 6 → ℂ :=
  ![γ, Complex.exp a, Complex.exp b, Complex.exp (a * τ), Complex.exp (b * τ),
    Complex.exp (γ * τ)]

/-- Entry of the interpolation matrix, as a polynomial expression with integer coefficients in
six generators `g 0 = γ`, `g 1 = e^a`, `g 2 = e^b`, `g 3 = e^{aτ}`, `g 4 = e^{bτ}`,
`g 5 = e^{γτ}`: the value at the lattice point `(k₁, k₂ τ)` of the `t`-th derivative along
`W = (1, -1)` of the monomial `X₀ⁱ X₁ˡ X₂ᵐ X₃ʲ`. -/
def algEntry {R : Type*} [CommRing R] (g : Fin 6 → R) (i l m j t k₁ k₂ : ℕ) : R :=
  dcoef (-(g 0 * (j : R))) (k₁ : R) t i *
    (g 1 ^ (l * k₁) * g 2 ^ (m * k₁) * g 3 ^ (l * k₂) * g 4 ^ (m * k₂) * g 5 ^ (j * k₂))

theorem map_algEntry {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (g : Fin 6 → R)
    (i l m j t k₁ k₂ : ℕ) :
    f (algEntry g i l m j t k₁ k₂) = algEntry (fun r => f (g r)) i l m j t k₁ k₂ := by
  simp only [algEntry, map_mul, map_pow, map_dcoef, map_neg, map_natCast]

theorem algEntry_succ {R : Type*} [CommRing R] (g : Fin 6 → R) (i l m j t k₁ k₂ : ℕ) :
    algEntry g i l m j (t + 1) k₁ k₂ =
      (i : R) * algEntry g (i - 1) l m j t k₁ k₂ - g 0 * (j : R) * algEntry g i l m j t k₁ k₂ := by
  simp only [algEntry, dcoef_succ]
  ring

/-- The lattice point `φ(k₁, k₂ τ) ∈ 𝔾_a × 𝔾_m³`. -/
noncomputable def gridPoint (a b γ τ : ℂ) (k₁ k₂ : ℕ) : Fin 4 → ℂ :=
  ![(k₁ : ℂ), Complex.exp (a * ((k₁ : ℂ) + (k₂ : ℂ) * τ)),
    Complex.exp (b * ((k₁ : ℂ) + (k₂ : ℂ) * τ)), Complex.exp (γ * ((k₂ : ℂ) * τ))]

theorem exp_prod_eq (a b γ τ : ℂ) (l m j k₁ k₂ : ℕ) :
    Complex.exp a ^ (l * k₁) * Complex.exp b ^ (m * k₁) * Complex.exp (a * τ) ^ (l * k₂) *
        Complex.exp (b * τ) ^ (m * k₂) * Complex.exp (γ * τ) ^ (j * k₂) =
      Complex.exp (a * ((k₁ : ℂ) + (k₂ : ℂ) * τ)) ^ l *
        Complex.exp (b * ((k₁ : ℂ) + (k₂ : ℂ) * τ)) ^ m *
        Complex.exp (γ * ((k₂ : ℂ) * τ)) ^ j := by
  simp only [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Closed form of the entry over `ℂ`: a derivative in the `u`-variable times an exponential in
the decoupled variable `ζ = z₁ + z₂`. -/
theorem algEntry_gens_eq (a b γ τ : ℂ) (i l m j t k₁ k₂ : ℕ) :
    algEntry (gens a b γ τ) i l m j t k₁ k₂ =
      iteratedDeriv t (fun z : ℂ => z ^ i * Complex.exp (-(γ * (j : ℂ)) * z)) (k₁ : ℂ) *
        Complex.exp (((a * (l : ℂ) + b * (m : ℂ)) + γ * (j : ℂ)) * ((k₁ : ℂ) + (k₂ : ℂ) * τ)) := by
  rw [iteratedDeriv_pow_mul_exp]
  have h : Complex.exp a ^ (l * k₁) * Complex.exp b ^ (m * k₁) * Complex.exp (a * τ) ^ (l * k₂) *
        Complex.exp (b * τ) ^ (m * k₂) * Complex.exp (γ * τ) ^ (j * k₂) =
      Complex.exp (-(γ * (j : ℂ)) * (k₁ : ℂ)) *
        Complex.exp (((a * (l : ℂ) + b * (m : ℂ)) + γ * (j : ℂ)) * ((k₁ : ℂ) + (k₂ : ℂ) * τ)) := by
    simp only [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [algEntry, gens, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [h]
  ring

/-! ## Section 6: the derivation `D_W = ∂/∂X₀ - γ X₃ ∂/∂X₃` on `ℂ[X₀, X₁, X₂, X₃]` -/

open MvPolynomial in
/-- The algebraic derivation induced on `ℂ[𝔾_a × 𝔾_m³]` by the direction `W = (1, -1)`:
`D_W = ∂/∂X₀ - γ X₃ ∂/∂X₃` (it kills `X₁` and `X₂`). -/
noncomputable def dW (γ : ℂ) :
    Derivation ℂ (MvPolynomial (Fin 4) ℂ) (MvPolynomial (Fin 4) ℂ) :=
  (pderiv 0 : Derivation ℂ (MvPolynomial (Fin 4) ℂ) (MvPolynomial (Fin 4) ℂ)) -
    (C γ * X 3 : MvPolynomial (Fin 4) ℂ) •
      (pderiv 3 : Derivation ℂ (MvPolynomial (Fin 4) ℂ) (MvPolynomial (Fin 4) ℂ))

open MvPolynomial in
theorem dW_X0 (γ : ℂ) : dW γ (X 0) = 1 := by
  simp [dW, pderiv_X]

open MvPolynomial in
theorem dW_X1 (γ : ℂ) : dW γ (X 1) = 0 := by
  simp [dW, pderiv_X]

open MvPolynomial in
theorem dW_X2 (γ : ℂ) : dW γ (X 2) = 0 := by
  simp [dW, pderiv_X]

open MvPolynomial in
theorem dW_X3 (γ : ℂ) : dW γ (X 3) = -(C γ * X 3) := by
  simp [dW, pderiv_X]

open MvPolynomial in
/-- The monomial `X₀ⁱ X₁ˡ X₂ᵐ X₃ʲ`. -/
noncomputable def monom4 (i l m j : ℕ) : MvPolynomial (Fin 4) ℂ :=
  X 0 ^ i * X 1 ^ l * X 2 ^ m * X 3 ^ j

open MvPolynomial in
theorem dW_monom4 (γ : ℂ) (i l m j : ℕ) :
    dW γ (monom4 i l m j) =
      (i : ℂ) • monom4 (i - 1) l m j - (γ * (j : ℂ)) • monom4 i l m j := by
  have h0 : dW γ (X 0 ^ i) = (i : ℂ) • (X 0 ^ (i - 1) : MvPolynomial (Fin 4) ℂ) := by
    rw [Derivation.leibniz_pow, dW_X0]
    simp [MvPolynomial.smul_eq_C_mul, nsmul_eq_mul]
  have h1 : dW γ (X 1 ^ l) = 0 := by rw [Derivation.leibniz_pow, dW_X1]; simp
  have h2 : dW γ (X 2 ^ m) = 0 := by rw [Derivation.leibniz_pow, dW_X2]; simp
  have h3 : dW γ (X 3 ^ j) = -((γ * (j : ℂ)) • (X 3 ^ j : MvPolynomial (Fin 4) ℂ)) := by
    rw [Derivation.leibniz_pow, dW_X3]
    rcases j with _ | j
    · simp
    · simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, MvPolynomial.smul_eq_C_mul,
        map_mul, map_add, map_one, map_natCast, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
  simp only [monom4, Derivation.leibniz, h0, h1, h2, h3, smul_eq_mul,
    MvPolynomial.smul_eq_C_mul]
  ring

/-- Iterates of `D_W` as a `ℂ`-linear map. -/
noncomputable def dWpow (γ : ℂ) (t : ℕ) :
    MvPolynomial (Fin 4) ℂ →ₗ[ℂ] MvPolynomial (Fin 4) ℂ :=
  ((dW γ : MvPolynomial (Fin 4) ℂ →ₗ[ℂ] MvPolynomial (Fin 4) ℂ)) ^ t

theorem dWpow_apply (γ : ℂ) (t : ℕ) (P : MvPolynomial (Fin 4) ℂ) :
    dWpow γ t P = (⇑(dW γ))^[t] P := by
  simp [dWpow, pow_apply_eq_iterate]

theorem dWpow_succ_apply (γ : ℂ) (t : ℕ) (P : MvPolynomial (Fin 4) ℂ) :
    dWpow γ (t + 1) P = dWpow γ t (dW γ P) := by
  rw [dWpow_apply, dWpow_apply, Function.iterate_succ_apply]

open MvPolynomial in
/-- **Algebraic value formula.** `D_W^t (X₀ⁱ X₁ˡ X₂ᵐ X₃ʲ)` at the lattice point `φ(k₁, k₂ τ)` is
the matrix entry `algEntry`, an integer-coefficient polynomial in `γ` and the five exponentials:
no `x₂/x₁`, no `e^γ`, no transcendental multiplier appears. -/
theorem eval_dWpow_monom4 (a b γ τ : ℂ) (l m j k₁ k₂ : ℕ) : ∀ (t i : ℕ),
    eval (gridPoint a b γ τ k₁ k₂) (dWpow γ t (monom4 i l m j)) =
      algEntry (gens a b γ τ) i l m j t k₁ k₂
  | 0, i => by
    have h := exp_prod_eq a b γ τ l m j k₁ k₂
    simp only [dWpow, pow_zero, one_apply_eq_self, monom4, map_mul, map_pow, eval_X,
      gridPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, algEntry, gens,
      dcoef_zero]
    rw [h]
    ring
  | t + 1, i => by
    rw [dWpow_succ_apply, dW_monom4, map_sub, map_smul, map_smul, map_sub, smul_eval, smul_eval,
      eval_dWpow_monom4 a b γ τ l m j k₁ k₂ t (i - 1),
      eval_dWpow_monom4 a b γ τ l m j k₁ k₂ t i, algEntry_succ]
    simp only [gens, Matrix.cons_val_zero]

/-! ## Section 7: `D_W` is the analytic directional derivative along `W = (1, -1)` -/

/-- The one-parameter curve `s ↦ φ(z₁ + s, z₂ - s)` through `φ(z₁, z₂)`, where
`φ(z₁, z₂) = (z₁, e^{a(z₁+z₂)}, e^{b(z₁+z₂)}, e^{γ z₂})`. The two middle coordinates do not
depend on `s`. -/
noncomputable def curve (a b γ z₁ z₂ : ℂ) (s : ℂ) : Fin 4 → ℂ :=
  ![z₁ + s, Complex.exp (a * (z₁ + z₂)), Complex.exp (b * (z₁ + z₂)),
    Complex.exp (γ * (z₂ - s))]

theorem curve_zero_eq_gridPoint (a b γ τ : ℂ) (k₁ k₂ : ℕ) :
    curve a b γ (k₁ : ℂ) ((k₂ : ℂ) * τ) 0 = gridPoint a b γ τ k₁ k₂ := by
  simp [curve, gridPoint]

open MvPolynomial in
/-- **Chain rule.** Differentiating `P ∘ φ` along `W = (1, -1)` is the algebraic derivation
`D_W = ∂/∂X₀ - γ X₃ ∂/∂X₃`. -/
theorem hasDerivAt_eval_curve (a b γ z₁ z₂ : ℂ) (P : MvPolynomial (Fin 4) ℂ) (s : ℂ) :
    HasDerivAt (fun s : ℂ => eval (curve a b γ z₁ z₂ s) P)
      (eval (curve a b γ z₁ z₂ s) (dW γ P)) s := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h0 : dW γ (C c) = 0 := by
      rw [← MvPolynomial.algebraMap_eq]; exact Derivation.map_algebraMap _ _
    simp only [eval_C, h0, map_zero]
    exact hasDerivAt_const s c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have hX : HasDerivAt (fun s : ℂ => curve a b γ z₁ z₂ s i)
        (eval (curve a b γ z₁ z₂ s) (dW γ (X i))) s := by
      fin_cases i
      · simp only [Fin.zero_eta, dW_X0, map_one, curve, Matrix.cons_val_zero]
        simpa using (hasDerivAt_id s).const_add z₁
      · simp only [Fin.mk_one, dW_X1, map_zero, curve, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact hasDerivAt_const s _
      · have h2 : dW γ (X (2 : Fin 4)) = 0 := dW_X2 γ
        have hc : (fun s : ℂ => curve a b γ z₁ z₂ s (2 : Fin 4)) =
            fun _ => Complex.exp (b * (z₁ + z₂)) := by
          funext s; simp [curve]
        change HasDerivAt (fun s : ℂ => curve a b γ z₁ z₂ s (2 : Fin 4))
          (eval (curve a b γ z₁ z₂ s) (dW γ (X (2 : Fin 4)))) s
        rw [h2, hc, map_zero]
        exact hasDerivAt_const s _
      · have h3 : dW γ (X (3 : Fin 4)) = -(C γ * X 3) := dW_X3 γ
        have hc : (fun s : ℂ => curve a b γ z₁ z₂ s (3 : Fin 4)) =
            fun s => Complex.exp (γ * (z₂ - s)) := by
          funext s; simp [curve]
        change HasDerivAt (fun s : ℂ => curve a b γ z₁ z₂ s (3 : Fin 4))
          (eval (curve a b γ z₁ z₂ s) (dW γ (X (3 : Fin 4)))) s
        rw [h3, hc]
        have hlin : HasDerivAt (fun s : ℂ => γ * (z₂ - s)) (γ * (0 - 1)) s :=
          ((hasDerivAt_const s z₂).sub (hasDerivAt_id s)).const_mul γ
        have hexp := hlin.cexp
        refine hexp.congr_deriv ?_
        simp [curve]
        ring
    have hmul := hp.mul hX
    have hl : dW γ (p * X i) = p • dW γ (X i) + X i • dW γ p := Derivation.leibniz _ _ _
    have hfun : (fun s : ℂ => eval (curve a b γ z₁ z₂ s) (p * X i)) =
        fun s => eval (curve a b γ z₁ z₂ s) p * curve a b γ z₁ z₂ s i := by
      funext s; simp
    rw [hfun, hl]
    refine hmul.congr_deriv ?_
    simp only [map_add, smul_eq_mul, map_mul, eval_X]
    ring

open MvPolynomial in
/-- **Arbitrary order.** The `t`-th derivative of `s ↦ P(φ(z₁ + s, z₂ - s))` is
`(D_W^t P)(φ(z₁ + s, z₂ - s))`. -/
theorem iteratedDeriv_eval_curve (a b γ z₁ z₂ : ℂ) (P : MvPolynomial (Fin 4) ℂ) : ∀ t : ℕ,
    iteratedDeriv t (fun s : ℂ => eval (curve a b γ z₁ z₂ s) P) =
      fun s => eval (curve a b γ z₁ z₂ s) (dWpow γ t P)
  | 0 => by
    funext s
    simp [dWpow]
  | t + 1 => by
    funext s
    rw [iteratedDeriv_succ', dWpow_succ_apply]
    have h1 : deriv (fun s : ℂ => eval (curve a b γ z₁ z₂ s) P) =
        fun s => eval (curve a b γ z₁ z₂ s) (dW γ P) := by
      funext s; exact (hasDerivAt_eval_curve a b γ z₁ z₂ P s).deriv
    rw [h1, iteratedDeriv_eval_curve a b γ z₁ z₂ (dW γ P) t]

open MvPolynomial in
/-- At a lattice point: the `t`-th derivative along `W` of `P ∘ φ` at `(k₁, k₂ τ)` is
`(D_W^t P)(φ(k₁, k₂ τ))`. -/
theorem iteratedDeriv_eval_curve_gridPoint (a b γ τ : ℂ) (P : MvPolynomial (Fin 4) ℂ)
    (t k₁ k₂ : ℕ) :
    iteratedDeriv t (fun s : ℂ => eval (curve a b γ (k₁ : ℂ) ((k₂ : ℂ) * τ) s) P) 0 =
      eval (gridPoint a b γ τ k₁ k₂) (dWpow γ t P) := by
  rw [iteratedDeriv_eval_curve]
  simp only [curve_zero_eq_gridPoint]

/-! ## Section 8: the Stage-2 target (multiplicity estimate on `𝔾_a × 𝔾_m³`) -/

/-- The instance of the multiplicity (zero) estimate on `𝔾_a × 𝔾_m³` along `W = (1, -1)` at the
parameters `(D₀, D₁, T, S)`: a polynomial `P ∈ ℂ[X₀, X₁, X₂, X₃]` of degree `≤ D₀` in `X₀` and
`≤ D₁` in each of `X₁, X₂, X₃`, vanishing to order `≥ T` along `D_W = ∂/∂X₀ - γ X₃ ∂/∂X₃` at
the `S²` lattice points `φ(k₁, k₂ τ) = (k₁, e^{a(k₁+k₂τ)}, e^{b(k₁+k₂τ)}, e^{γ k₂ τ})`,
`0 ≤ k₁, k₂ < S`, is zero. -/
def GaGm3ZeroEstimateAt (a b γ τ : ℂ) (D₀ D₁ T S : ℕ) : Prop :=
  ∀ P : MvPolynomial (Fin 4) ℂ,
    P.degreeOf 0 ≤ D₀ → P.degreeOf 1 ≤ D₁ → P.degreeOf 2 ≤ D₁ → P.degreeOf 3 ≤ D₁ →
    (∀ t < T, ∀ k₁ < S, ∀ k₂ < S,
      MvPolynomial.eval (gridPoint a b γ τ k₁ k₂) ((⇑(dW γ))^[t] P) = 0) →
    P = 0

/-- **Stage-2 target, general form: the multiplicity (zero) estimate on `𝔾_a × 𝔾_m³`.**
`GaGm3ZeroEstimateAt a b γ τ D₀ D₁ T S` holds as soon as four numerical conditions (one per
family of obstruction subgroups) hold with a constant `C` depending only on the data.

This is a pure statement of commutative algebra over `ℂ` (no algebraicity or transcendence
hypothesis occurs). For `(a, b, γ)` linearly independent over `ℚ` and `τ ∉ ℚ` it is expected to
be a special case of Philippon's zero estimate on commutative algebraic groups (see the module
docstring for the status of this claim). It is NOT proved in this module. -/
def GaGm3ZeroEstimate (a b γ τ : ℂ) : Prop :=
  ∃ C : ℕ, ∀ D₀ D₁ T S : ℕ,
    C * (D₁ + 1) ≤ S → C * (D₁ + 1) ≤ T → C * ((D₀ + 1) * (D₁ + 1)) ≤ T * S →
    C * ((D₀ + 1) * (D₁ + 1) ^ 3) ≤ T * S ^ 2 →
    GaGm3ZeroEstimateAt a b γ τ D₀ D₁ T S

/-- **Stage-2 target, minimal form.** The only instances of the multiplicity estimate used by
the transcendence engine: the one-parameter scale `(D₀, D₁, T, S) = (N¹⁸, N⁷, N¹⁸, N¹¹)` for all
large `N`. It follows from `GaGm3ZeroEstimate` (`GaGm3ZeroEstimate.onScale`), so the reduction
theorems do not depend on the exact shape of the four conditions of the general form. -/
def GaGm3ZeroEstimateOnScale (a b γ τ : ℂ) : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    GaGm3ZeroEstimateAt a b γ τ (N ^ 18) (N ^ 7) (N ^ 18) (N ^ 11)

/-- The Stage-2 target (general form) for all non-degenerate data: `(a, b, γ)` linearly
independent over `ℚ` (for the data of the Five Exponentials Theorem this follows from
Hermite–Lindemann, see `linearIndependent_triple_of_isAlgebraic_exp`) and `τ ∉ ℚ`. -/
def GaGm3ZeroEstimateStatement : Prop :=
  ∀ a b γ τ : ℂ, LinearIndependent ℚ ![a, b, γ] → (¬ ∃ q : ℚ, τ = (q : ℂ)) →
    GaGm3ZeroEstimate a b γ τ

/-- The Stage-2 target (minimal form) for all non-degenerate data. -/
def GaGm3ZeroEstimateOnScaleStatement : Prop :=
  ∀ a b γ τ : ℂ, LinearIndependent ℚ ![a, b, γ] → (¬ ∃ q : ℚ, τ = (q : ℂ)) →
    GaGm3ZeroEstimateOnScale a b γ τ

/-- Index set of the monomials `X₀ⁱ X₁ˡ X₂ᵐ X₃ʲ`, `i ≤ D₀`, `l, m, j ≤ D₁`. -/
abbrev Idx (D₀ D₁ : ℕ) : Type := Fin (D₀ + 1) × Fin (D₁ + 1) × Fin (D₁ + 1) × Fin (D₁ + 1)

theorem card_Idx (D₀ D₁ : ℕ) : Fintype.card (Idx D₀ D₁) = (D₀ + 1) * (D₁ + 1) ^ 3 := by
  simp only [Idx, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Exponent vector of `X₀ⁱ X₁ˡ X₂ᵐ X₃ʲ`. -/
noncomputable def expo (i l m j : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 l + Finsupp.single 2 m + Finsupp.single 3 j

theorem expo_apply_zero (i l m j : ℕ) : expo i l m j 0 = i := by
  simp [expo]

theorem expo_apply_one (i l m j : ℕ) : expo i l m j 1 = l := by
  simp [expo]

theorem expo_apply_two (i l m j : ℕ) : expo i l m j 2 = m := by
  simp [expo]

theorem expo_apply_three (i l m j : ℕ) : expo i l m j 3 = j := by
  simp [expo]

theorem monom4_eq_monomial (i l m j : ℕ) :
    monom4 i l m j = MvPolynomial.monomial (expo i l m j) (1 : ℂ) := by
  simp [monom4, expo, MvPolynomial.X_pow_eq_monomial]

/-- The polynomial with coefficient family `p`. -/
noncomputable def polyOf {D₀ D₁ : ℕ} (p : Idx D₀ D₁ → ℂ) : MvPolynomial (Fin 4) ℂ :=
  ∑ x : Idx D₀ D₁, p x • monom4 x.1 x.2.1 x.2.2.1 x.2.2.2

theorem polyOf_eq {D₀ D₁ : ℕ} (p : Idx D₀ D₁ → ℂ) :
    polyOf p = ∑ x : Idx D₀ D₁,
      MvPolynomial.monomial (expo x.1 x.2.1 x.2.2.1 x.2.2.2) (p x) := by
  unfold polyOf
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [monom4_eq_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

theorem expo_injective {D₀ D₁ : ℕ} (x y : Idx D₀ D₁)
    (h : expo x.1 x.2.1 x.2.2.1 x.2.2.2 = expo y.1 y.2.1 y.2.2.1 y.2.2.2) : x = y := by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  have h2 := DFunLike.congr_fun h 2
  have h3 := DFunLike.congr_fun h 3
  rw [expo_apply_zero, expo_apply_zero] at h0
  rw [expo_apply_one, expo_apply_one] at h1
  rw [expo_apply_two, expo_apply_two] at h2
  rw [expo_apply_three, expo_apply_three] at h3
  obtain ⟨x0, x1, x2, x3⟩ := x
  obtain ⟨y0, y1, y2, y3⟩ := y
  simp only [Prod.mk.injEq]
  exact ⟨Fin.ext h0, Fin.ext h1, Fin.ext h2, Fin.ext h3⟩

theorem coeff_polyOf {D₀ D₁ : ℕ} (p : Idx D₀ D₁ → ℂ) (x : Idx D₀ D₁) :
    (polyOf p).coeff (expo x.1 x.2.1 x.2.2.1 x.2.2.2) = p x := by
  classical
  rw [polyOf_eq, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    have hne : ¬ expo y.1 y.2.1 y.2.2.1 y.2.2.2 = expo x.1 x.2.1 x.2.2.1 x.2.2.2 :=
      fun h => hy (expo_injective y x h)
    simp only [hne, ↓reduceIte]
  · intro h
    exact absurd (Finset.mem_univ x) h

theorem degreeOf_polyOf_le {D₀ D₁ : ℕ} (p : Idx D₀ D₁ → ℂ) (n : Fin 4) (d : ℕ)
    (hd : ∀ x : Idx D₀ D₁, expo x.1 x.2.1 x.2.2.1 x.2.2.2 n ≤ d) :
    (polyOf p).degreeOf n ≤ d := by
  classical
  rw [MvPolynomial.degreeOf_le_iff]
  intro s hs
  rw [polyOf_eq] at hs
  have h1 := MvPolynomial.support_sum hs
  rw [Finset.mem_biUnion] at h1
  obtain ⟨x, -, hx⟩ := h1
  have h2 := MvPolynomial.support_monomial_subset hx
  rw [Finset.mem_singleton] at h2
  rw [h2]
  exact hd x

open MvPolynomial in
theorem eval_dWpow_polyOf (a b γ τ : ℂ) {D₀ D₁ : ℕ} (p : Idx D₀ D₁ → ℂ) (t k₁ k₂ : ℕ) :
    eval (gridPoint a b γ τ k₁ k₂) (dWpow γ t (polyOf p)) =
      ∑ x : Idx D₀ D₁, p x * algEntry (gens a b γ τ) x.1 x.2.1 x.2.2.1 x.2.2.2 t k₁ k₂ := by
  unfold polyOf
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, smul_eval, eval_dWpow_monom4]

/-- **Zero estimate ⟹ full row rank.** If the vanishing conditions of orders `< T` on the
`S × S` grid force a polynomial of multidegree `≤ (D₀, D₁, D₁, D₁)` to vanish, then the rows of
the interpolation matrix are linearly independent. -/
theorem rows_independent_of_zeroEstimate (a b γ τ : ℂ) {D₀ D₁ T S : ℕ}
    (hZ : GaGm3ZeroEstimateAt a b γ τ D₀ D₁ T S)
    (p : Idx D₀ D₁ → ℂ)
    (hp : ∀ μ : Fin T × Fin S × Fin S, ∑ x : Idx D₀ D₁,
      p x * algEntry (gens a b γ τ) x.1 x.2.1 x.2.2.1 x.2.2.2 μ.1 μ.2.1 μ.2.2 = 0) :
    p = 0 := by
  have hP : polyOf p = 0 := by
    apply hZ
    · exact degreeOf_polyOf_le p 0 D₀ fun x => by
        rw [expo_apply_zero]; exact Nat.lt_succ_iff.mp x.1.2
    · exact degreeOf_polyOf_le p 1 D₁ fun x => by
        rw [expo_apply_one]; exact Nat.lt_succ_iff.mp x.2.1.2
    · exact degreeOf_polyOf_le p 2 D₁ fun x => by
        rw [expo_apply_two]; exact Nat.lt_succ_iff.mp x.2.2.1.2
    · exact degreeOf_polyOf_le p 3 D₁ fun x => by
        rw [expo_apply_three]; exact Nat.lt_succ_iff.mp x.2.2.2.2
    · intro t ht k₁ hk₁ k₂ hk₂
      rw [← dWpow_apply, eval_dWpow_polyOf]
      exact hp (⟨t, ht⟩, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩)
  funext x
  rw [← coeff_polyOf p x, hP]
  rfl

/-! ## Section 9: Taylor truncation in the `u`-variable -/

open Polynomial in
/-- The polynomial `uⁱ · (Taylor truncation of e^{θu} to order < A)`. -/
noncomputable def trPoly (A : ℕ) (θ : ℂ) (i : ℕ) : ℂ[X] :=
  ∑ n ∈ range A, Polynomial.C (θ ^ n / (n.factorial : ℂ)) * Polynomial.X ^ (i + n)

open Polynomial in
theorem eval_trPoly (A : ℕ) (θ : ℂ) (i : ℕ) (u : ℂ) :
    (trPoly A θ i).eval u = u ^ i * trE A (θ * u) := by
  simp only [trPoly, trE, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_pow, pow_add]
  ring

open Polynomial in
theorem iteratedDeriv_polynomial_eval (p : ℂ[X]) : ∀ t : ℕ,
    iteratedDeriv t (fun u : ℂ => p.eval u) = fun u => ((⇑Polynomial.derivative)^[t] p).eval u := by
  intro t
  induction t generalizing p with
  | zero => simp
  | succ t ih =>
    rw [iteratedDeriv_succ']
    have h1 : deriv (fun u : ℂ => p.eval u) = fun u => (Polynomial.derivative p).eval u := by
      funext u; exact p.deriv
    rw [h1, ih (Polynomial.derivative p), Function.iterate_succ_apply]

open Polynomial in
theorem eval_iterate_derivative_trPoly (A : ℕ) (θ : ℂ) (i t : ℕ) (u : ℂ) :
    ((⇑Polynomial.derivative)^[t] (trPoly A θ i)).eval u =
      ∑ n ∈ range A, θ ^ n / (n.factorial : ℂ) *
        ((⇑Polynomial.derivative)^[t] (Polynomial.X ^ (i + n) : ℂ[X])).eval u := by
  unfold trPoly
  rw [Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]

theorem norm_le_of_sphere {S : ℕ} {k₁ : ℕ} (hk : k₁ < S) {z : ℂ} (hz : ‖z - (k₁ : ℂ)‖ = 1) :
    ‖z‖ ≤ (S : ℝ) := by
  have h1 : ‖z‖ ≤ ‖z - (k₁ : ℂ)‖ + ‖(k₁ : ℂ)‖ := by
    simpa using norm_add_le (z - (k₁ : ℂ)) (k₁ : ℂ)
  rw [hz, Complex.norm_natCast] at h1
  have h2 : (k₁ : ℝ) + 1 ≤ (S : ℝ) := by exact_mod_cast hk
  linarith

/-- Cauchy bound for the derivatives of the truncated function. -/
theorem norm_eval_derivative_trPoly_le {D₀ S A : ℕ} (hS : 1 ≤ S) {θ : ℂ}
    (hθ : 8 * (‖θ‖ * (S : ℝ)) ≤ A) {i k₁ : ℕ} (hi : i ≤ D₀) (hk : k₁ < S) (t : ℕ) :
    ‖((⇑Polynomial.derivative)^[t] (trPoly A θ i)).eval (k₁ : ℂ)‖ ≤
      (t.factorial : ℝ) * ((S : ℝ) ^ D₀ * Real.exp ((A : ℝ) / 8)) := by
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hfun := congrFun (iteratedDeriv_polynomial_eval (trPoly A θ i) t) (k₁ : ℂ)
  rw [← hfun]
  apply norm_iteratedDeriv_le_of_sphere (Polynomial.differentiable _)
  intro z hz
  have hzS := norm_le_of_sphere hk hz
  rw [eval_trPoly, norm_mul, norm_pow]
  have h1 : ‖z‖ ^ i ≤ (S : ℝ) ^ D₀ :=
    (pow_le_pow_left₀ (norm_nonneg z) hzS i).trans (pow_le_pow_right₀ hS1 hi)
  have h2 : ‖trE A (θ * z)‖ ≤ Real.exp ((A : ℝ) / 8) := by
    refine (norm_trE_le A _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul]
    have : ‖θ‖ * ‖z‖ ≤ ‖θ‖ * (S : ℝ) := mul_le_mul_of_nonneg_left hzS (norm_nonneg θ)
    linarith
  exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)

/-- Cauchy bound for the derivatives of the Taylor remainder. -/
theorem norm_iteratedDeriv_sub_trPoly_le {D₀ S A : ℕ} (hS : 1 ≤ S) {θ : ℂ}
    (hθ : 8 * (‖θ‖ * (S : ℝ)) ≤ A) {i k₁ : ℕ} (hi : i ≤ D₀) (hk : k₁ < S) (t : ℕ) :
    ‖iteratedDeriv t (fun z : ℂ => z ^ i * Complex.exp (θ * z)) (k₁ : ℂ) -
        ((⇑Polynomial.derivative)^[t] (trPoly A θ i)).eval (k₁ : ℂ)‖ ≤
      (t.factorial : ℝ) * ((S : ℝ) ^ D₀ * (2 * Real.exp (-(A : ℝ)))) := by
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hG : Differentiable ℂ (fun z : ℂ => z ^ i * Complex.exp (θ * z)) := by fun_prop
  have hp : Differentiable ℂ (fun z : ℂ => (trPoly A θ i).eval z) := Polynomial.differentiable _
  have hfun := congrFun (iteratedDeriv_polynomial_eval (trPoly A θ i) t) (k₁ : ℂ)
  have hsub : iteratedDeriv t ((fun z : ℂ => z ^ i * Complex.exp (θ * z)) -
      fun z : ℂ => (trPoly A θ i).eval z) (k₁ : ℂ) =
      iteratedDeriv t (fun z : ℂ => z ^ i * Complex.exp (θ * z)) (k₁ : ℂ) -
        iteratedDeriv t (fun z : ℂ => (trPoly A θ i).eval z) (k₁ : ℂ) :=
    iteratedDeriv_sub hG.contDiff.contDiffAt hp.contDiff.contDiffAt
  rw [← hfun, ← hsub]
  apply norm_iteratedDeriv_le_of_sphere (hG.sub hp)
  intro z hz
  have hzS := norm_le_of_sphere hk hz
  have heq : ((fun z : ℂ => z ^ i * Complex.exp (θ * z)) -
      fun z : ℂ => (trPoly A θ i).eval z) z =
      z ^ i * (Complex.exp (θ * z) - trE A (θ * z)) := by
    simp only [Pi.sub_apply, eval_trPoly]
    ring
  rw [heq, norm_mul, norm_pow]
  have h1 : ‖z‖ ^ i ≤ (S : ℝ) ^ D₀ :=
    (pow_le_pow_left₀ (norm_nonneg z) hzS i).trans (pow_le_pow_right₀ hS1 hi)
  have h2 : ‖Complex.exp (θ * z) - trE A (θ * z)‖ ≤ 2 * Real.exp (-(A : ℝ)) := by
    apply norm_exp_sub_trE_le
    rw [norm_mul]
    have : ‖θ‖ * ‖z‖ ≤ ‖θ‖ * (S : ℝ) := mul_le_mul_of_nonneg_left hzS (norm_nonneg θ)
    linarith
  exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)

/-! ## Section 10: analytic upper bound for every minor of the interpolation matrix -/

section Analytic

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem pow_mul_pow_le_pow_of_two_mul_le {B ε δ : ℝ} (hε : 0 ≤ ε) (hεδ : ε ≤ δ)
    (hBε : B * ε = δ ^ 2) {J N : ℕ} (hJ : 2 * J ≤ N) :
    B ^ J * ε ^ (N - J) ≤ δ ^ N := by
  have hδ : 0 ≤ δ := hε.trans hεδ
  have h1 : N - J = J + (N - 2 * J) := by omega
  have h2 : N = 2 * J + (N - 2 * J) := by omega
  rw [h1, pow_add, ← mul_assoc, ← mul_pow, hBε, ← pow_mul]
  conv_rhs => rw [h2, pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε hεδ _) (by positivity)

/-- **Analytic estimate (Laurent's interpolation determinant, decoupled form).**
Every square minor of the interpolation matrix with at least `2 (D₀ + A) A` rows is bounded by
`2ⁿ n! (4 T! S^{D₀} e^{-5A/16})ⁿ`, as soon as `A ≥ 8 (|a|+|b|+|γ|) D₁ S (1+|τ|)`.

The matrix is `(rank ≤ (D₀+A)·A) + (entries ≤ 4 T! S^{D₀} e^{-7A/8})`: in the coordinates
`(u, ζ) = (z₁, z₁ + z₂)` each monomial is `uⁱ e^{-γ j u} · e^{ω ζ}`, and both factors are
replaced by Taylor polynomials of degree `< A`. -/
theorem norm_det_entry_le (a b γ τ : ℂ) {D₀ D₁ T S A : ℕ} (hS : 1 ≤ S)
    (hA : 8 * ((‖a‖ + ‖b‖ + ‖γ‖) * (D₁ : ℝ) * ((S : ℝ) * (1 + ‖τ‖))) ≤ A)
    (ri rl rm rj ct ck₁ ck₂ : n → ℕ)
    (hri : ∀ x, ri x ≤ D₀) (hrl : ∀ x, rl x ≤ D₁) (hrm : ∀ x, rm x ≤ D₁)
    (hrj : ∀ x, rj x ≤ D₁) (hct : ∀ y, ct y < T) (hck₁ : ∀ y, ck₁ y < S)
    (hck₂ : ∀ y, ck₂ y < S) (hJ : 2 * ((D₀ + A) * A) ≤ Fintype.card n) :
    ‖(Matrix.of fun x y =>
        algEntry (gens a b γ τ) (ri x) (rl x) (rm x) (rj x) (ct y) (ck₁ y) (ck₂ y)).det‖ ≤
      (2 : ℝ) ^ Fintype.card n * ((Fintype.card n).factorial : ℝ) *
        (4 * ((T.factorial : ℝ) * (S : ℝ) ^ D₀) * Real.exp (-(5 * (A : ℝ) / 16))) ^
          Fintype.card n := by
  classical
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hD1 : (0 : ℝ) ≤ (D₁ : ℝ) := Nat.cast_nonneg _
  have hτ0 : 0 ≤ ‖τ‖ := norm_nonneg τ
  set F : ℝ := (T.factorial : ℝ) * (S : ℝ) ^ D₀ with hF
  have hF0 : 0 < F := by
    have : (0 : ℝ) < (T.factorial : ℝ) := by exact_mod_cast T.factorial_pos
    positivity
  let θ : n → ℂ := fun x => -(γ * (rj x : ℂ))
  let ω : n → ℂ := fun x => a * (rl x : ℂ) + b * (rm x : ℂ) + γ * (rj x : ℂ)
  let ζ : n → ℂ := fun y => (ck₁ y : ℂ) + (ck₂ y : ℂ) * τ
  let d₂ : n → n → ℂ := fun x y =>
    ((⇑Polynomial.derivative)^[ct y] (trPoly A (θ x) (ri x))).eval (ck₁ y : ℂ)
  let dG : n → n → ℂ := fun x y =>
    iteratedDeriv (ct y) (fun z : ℂ => z ^ ri x * Complex.exp (θ x * z)) (ck₁ y : ℂ)
  let Pm : Matrix n n ℂ := Matrix.of fun x y => d₂ x y * trE A (ω x * ζ y)
  let Em : Matrix n n ℂ := Matrix.of fun x y =>
    (dG x y - d₂ x y) * Complex.exp (ω x * ζ y) +
      d₂ x y * (Complex.exp (ω x * ζ y) - trE A (ω x * ζ y))
  have hW : (Matrix.of fun x y =>
      algEntry (gens a b γ τ) (ri x) (rl x) (rm x) (rj x) (ct y) (ck₁ y) (ck₂ y)) = Pm + Em := by
    ext x y
    simp only [Matrix.of_apply, Matrix.add_apply, Pm, Em, algEntry_gens_eq, dG, θ, ω, ζ]
    ring
  -- size of the arguments
  have hrjD : ∀ x, (rj x : ℝ) ≤ (D₁ : ℝ) := fun x => by exact_mod_cast hrj x
  have hrlD : ∀ x, (rl x : ℝ) ≤ (D₁ : ℝ) := fun x => by exact_mod_cast hrl x
  have hrmD : ∀ x, (rm x : ℝ) ≤ (D₁ : ℝ) := fun x => by exact_mod_cast hrm x
  have hθ : ∀ x, ‖θ x‖ ≤ ‖γ‖ * (D₁ : ℝ) := by
    intro x
    simp only [θ, norm_neg, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hrjD x) (norm_nonneg γ)
  have hω : ∀ x, ‖ω x‖ ≤ (‖a‖ + ‖b‖ + ‖γ‖) * (D₁ : ℝ) := by
    intro x
    have h1 : ‖ω x‖ ≤ ‖a‖ * (rl x : ℝ) + ‖b‖ * (rm x : ℝ) + ‖γ‖ * (rj x : ℝ) := by
      simp only [ω]
      refine (norm_add_le _ _).trans ?_
      refine add_le_add ((norm_add_le _ _).trans ?_) ?_
      · simp only [norm_mul, Complex.norm_natCast]; exact le_rfl
      · simp only [norm_mul, Complex.norm_natCast]; exact le_rfl
    have h2 := mul_le_mul_of_nonneg_left (hrlD x) (norm_nonneg a)
    have h3 := mul_le_mul_of_nonneg_left (hrmD x) (norm_nonneg b)
    have h4 := mul_le_mul_of_nonneg_left (hrjD x) (norm_nonneg γ)
    linarith
  have hζ : ∀ y, ‖ζ y‖ ≤ (S : ℝ) * (1 + ‖τ‖) := by
    intro y
    have h1 : ‖ζ y‖ ≤ (ck₁ y : ℝ) + (ck₂ y : ℝ) * ‖τ‖ := by
      simp only [ζ]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_natCast]; exact le_rfl
    have h2 : (ck₁ y : ℝ) ≤ (S : ℝ) := by exact_mod_cast (hck₁ y).le
    have h3 : (ck₂ y : ℝ) ≤ (S : ℝ) := by exact_mod_cast (hck₂ y).le
    have h4 := mul_le_mul_of_nonneg_right h3 hτ0
    linarith
  have hθS : ∀ x, 8 * (‖θ x‖ * (S : ℝ)) ≤ A := by
    intro x
    refine le_trans ?_ hA
    have h1 : ‖θ x‖ * (S : ℝ) ≤ (‖γ‖ * (D₁ : ℝ)) * ((S : ℝ) * (1 + ‖τ‖)) := by
      apply mul_le_mul (hθ x) _ (by positivity) (by positivity)
      nlinarith
    have h2 : (‖γ‖ * (D₁ : ℝ)) * ((S : ℝ) * (1 + ‖τ‖)) ≤
        (‖a‖ + ‖b‖ + ‖γ‖) * (D₁ : ℝ) * ((S : ℝ) * (1 + ‖τ‖)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hD1
      linarith [norm_nonneg a, norm_nonneg b]
    linarith
  have hωζ : ∀ x y, 8 * ‖ω x * ζ y‖ ≤ A := by
    intro x y
    refine le_trans ?_ hA
    rw [norm_mul]
    have := mul_le_mul (hω x) (hζ y) (norm_nonneg _) (by positivity)
    linarith
  -- entry bounds
  have hfac : ∀ y, ((ct y).factorial : ℝ) ≤ (T.factorial : ℝ) := fun y => by
    exact_mod_cast Nat.factorial_le (hct y).le
  have hd₂ : ∀ x y, ‖d₂ x y‖ ≤ F * Real.exp ((A : ℝ) / 8) := by
    intro x y
    have h1 := norm_eval_derivative_trPoly_le (D₀ := D₀) hS (hθS x) (hri x) (hck₁ y) (ct y)
    refine h1.trans ?_
    rw [hF, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hfac y) (by positivity)
  have hd₁ : ∀ x y, ‖dG x y - d₂ x y‖ ≤ F * (2 * Real.exp (-(A : ℝ))) := by
    intro x y
    have h1 := norm_iteratedDeriv_sub_trPoly_le (D₀ := D₀) hS (hθS x) (hri x) (hck₁ y) (ct y)
    refine h1.trans ?_
    rw [hF, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hfac y) (by positivity)
  have hEω : ∀ x y, ‖Complex.exp (ω x * ζ y)‖ ≤ Real.exp ((A : ℝ) / 8) := fun x y =>
    norm_cexp_le_of_le (by linarith [hωζ x y])
  have htr : ∀ x y, ‖trE A (ω x * ζ y)‖ ≤ Real.exp ((A : ℝ) / 8) := fun x y =>
    (norm_trE_le A _).trans (Real.exp_le_exp.mpr (by linarith [hωζ x y]))
  have htail : ∀ x y, ‖Complex.exp (ω x * ζ y) - trE A (ω x * ζ y)‖ ≤
      2 * Real.exp (-(A : ℝ)) := fun x y => norm_exp_sub_trE_le (hωζ x y)
  set ε : ℝ := 4 * F * Real.exp (-(7 * (A : ℝ) / 8)) with hεdef
  set B : ℝ := 4 * F * Real.exp ((A : ℝ) / 4) with hBdef
  set δ : ℝ := 4 * F * Real.exp (-(5 * (A : ℝ) / 16)) with hδdef
  have hε0 : 0 ≤ ε := by positivity
  have hεB : ε ≤ B := by
    rw [hεdef, hBdef]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg _
    linarith
  have hεδ : ε ≤ δ := by
    rw [hεdef, hδdef]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg _
    linarith
  have hBε : B * ε = δ ^ 2 := by
    rw [hεdef, hBdef, hδdef]
    have h1 : Real.exp ((A : ℝ) / 4) * Real.exp (-(7 * (A : ℝ) / 8)) =
        Real.exp (-(5 * (A : ℝ) / 16)) ^ 2 := by
      rw [← Real.exp_add, sq, ← Real.exp_add]
      congr 1
      ring
    calc 4 * F * Real.exp ((A : ℝ) / 4) * (4 * F * Real.exp (-(7 * (A : ℝ) / 8)))
        = (4 * F) ^ 2 * (Real.exp ((A : ℝ) / 4) * Real.exp (-(7 * (A : ℝ) / 8))) := by ring
      _ = (4 * F * Real.exp (-(5 * (A : ℝ) / 16))) ^ 2 := by rw [h1]; ring
  have hE : ∀ x y, ‖Em x y‖ ≤ ε := by
    intro x y
    simp only [Em, Matrix.of_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul (hd₁ x y) (hEω x y) (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul (hd₂ x y) (htail x y) (norm_nonneg _) (by positivity)
    have h3 : Real.exp (-(A : ℝ)) * Real.exp ((A : ℝ) / 8) = Real.exp (-(7 * (A : ℝ) / 8)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 : F * (2 * Real.exp (-(A : ℝ))) * Real.exp ((A : ℝ) / 8) +
        F * Real.exp ((A : ℝ) / 8) * (2 * Real.exp (-(A : ℝ))) = ε := by
      rw [hεdef, ← h3]; ring
    linarith
  have hP : ∀ x y, ‖Pm x y‖ ≤ B := by
    intro x y
    simp only [Pm, Matrix.of_apply]
    rw [norm_mul]
    have h1 := mul_le_mul (hd₂ x y) (htr x y) (norm_nonneg _) (by positivity)
    have h3 : Real.exp ((A : ℝ) / 8) * Real.exp ((A : ℝ) / 8) = Real.exp ((A : ℝ) / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 : F * Real.exp ((A : ℝ) / 8) * Real.exp ((A : ℝ) / 8) ≤ B := by
      rw [hBdef, mul_assoc, h3]
      have : 0 ≤ F * Real.exp ((A : ℝ) / 4) := by positivity
      linarith
    linarith
  -- the low-rank part
  let v : Fin (D₀ + A) × Fin A → n → ℂ := fun q y =>
    ((⇑Polynomial.derivative)^[ct y] (Polynomial.X ^ (q.1 : ℕ) : Polynomial ℂ)).eval (ck₁ y : ℂ) *
      ζ y ^ (q.2 : ℕ)
  have hspan : ∀ x, Pm x ∈ Submodule.span ℂ (Set.range v) := by
    intro x
    have hrow : Pm x = ∑ n₁ : Fin A, ∑ n₂ : Fin A,
        (θ x ^ (n₁ : ℕ) / ((n₁ : ℕ).factorial : ℂ) * (ω x ^ (n₂ : ℕ) / ((n₂ : ℕ).factorial : ℂ))) •
          v (⟨ri x + n₁, by have := hri x; omega⟩, n₂) := by
      funext y
      simp only [Pm, Matrix.of_apply, d₂, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v]
      rw [eval_iterate_derivative_trPoly, trE, Finset.sum_range, Finset.sum_range,
        Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
      rw [mul_pow]
      ring
    rw [hrow]
    exact Submodule.sum_mem _ fun n₁ _ => Submodule.sum_mem _ fun n₂ _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hκ : Fintype.card (Fin (D₀ + A) × Fin A) = (D₀ + A) * A := by
    simp [Fintype.card_prod]
  have hκle : Fintype.card (Fin (D₀ + A) × Fin A) ≤ Fintype.card n := by
    rw [hκ]; omega
  have hmain := norm_det_add_le Pm Em v hε0 hεB hspan hP hE hκle
  rw [hW]
  refine hmain.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [hκ]
  exact pow_mul_pow_le_pow_of_two_mul_le hε0 hεδ hBε hJ

end Analytic

/-! ## Section 11: arithmetic of the entries (denominators and houses) -/

section Arith

open NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem house_natCast (k : ℕ) : house (k : K) = (k : ℝ) := by
  have h := house_intCast (K := K) (k : ℤ)
  simpa using h

theorem house_neg (x : K) : house (-x) = house x := by
  simp [house]

theorem house_le_of_forall_embedding {x : K} {C : ℝ} (h : ∀ φ : K →+* ℂ, ‖φ x‖ ≤ C) :
    house x ≤ C := by
  rw [house_eq_sup']
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := K →+* ℂ))
    (fun φ : K →+* ℂ => ‖φ x‖₊)
  rw [hφ]
  exact h φ

/-- House of a determinant. -/
theorem house_det_le {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n K) {H : ℝ}
    (hM : ∀ x y, house (M x y) ≤ H) :
    house M.det ≤ ((Fintype.card n).factorial : ℝ) * H ^ Fintype.card n := by
  apply house_le_of_forall_embedding
  intro φ
  have h1 : φ M.det = (φ.mapMatrix M).det := RingHom.map_det φ M
  rw [h1]
  have h2 := norm_det_le_factorial_mul_prod (φ.mapMatrix M) (fun _ => H) (fun x y => by
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
    exact (norm_embedding_le_house _ φ).trans (hM x y))
  simpa using h2

/-- `x` has a denominator dividing `q ^ e` and house at most `H`. -/
def IntBdd (q : ℕ) (x : K) (e : ℕ) (H : ℝ) : Prop :=
  IsIntegral ℤ ((q : K) ^ e * x) ∧ house x ≤ H

theorem IntBdd.mul {q : ℕ} {x y : K} {e e' : ℕ} {H H' : ℝ} (hx : IntBdd q x e H)
    (hy : IntBdd q y e' H') : IntBdd q (x * y) (e + e') (H * H') := by
  refine ⟨?_, ?_⟩
  · have h : (q : K) ^ (e + e') * (x * y) = ((q : K) ^ e * x) * ((q : K) ^ e' * y) := by
      rw [pow_add]; ring
    rw [h]
    exact hx.1.mul hy.1
  · exact (house_mul_le x y).trans
      (mul_le_mul hx.2 hy.2 (house_nonneg y) ((house_nonneg x).trans hx.2))

theorem IntBdd.pow {q : ℕ} {x : K} {e : ℕ} {H : ℝ} (hx : IntBdd q x e H) (r : ℕ) :
    IntBdd q (x ^ r) (e * r) (H ^ r) := by
  refine ⟨?_, ?_⟩
  · have h : (q : K) ^ (e * r) * x ^ r = ((q : K) ^ e * x) ^ r := by
      rw [mul_pow, ← pow_mul]
    rw [h]
    exact hx.1.pow r
  · rw [house_pow]
    exact pow_le_pow_left₀ (house_nonneg x) hx.2 r

theorem IntBdd.mono {q : ℕ} {x : K} {e e' : ℕ} {H H' : ℝ} (hx : IntBdd q x e H) (he : e ≤ e')
    (hH : H ≤ H') : IntBdd q x e' H' := by
  refine ⟨?_, hx.2.trans hH⟩
  have h : (q : K) ^ e' * x = (q : K) ^ (e' - e) * ((q : K) ^ e * x) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel he]
  rw [h]
  exact ((isIntegral_natCast q : IsIntegral ℤ (q : K)).pow _).mul hx.1

/-- Denominator and house of the derivative coefficients `dcoef θ k t i`. -/
theorem intBdd_dcoef {q : ℕ} {θ : K} {hθ : ℝ} (hθint : IsIntegral ℤ ((q : K) * θ))
    (hθh : house θ ≤ hθ) {k S : ℕ} (hk : k ≤ S) (hS : 1 ≤ S) : ∀ t i : ℕ,
    IntBdd q (dcoef θ (k : K) t i) t ((hθ + (i : ℝ)) ^ t * (S : ℝ) ^ i)
  | 0, i => by
    refine ⟨?_, ?_⟩
    · simp only [pow_zero, one_mul, dcoef_zero]
      exact (isIntegral_natCast k : IsIntegral ℤ (k : K)).pow i
    · simp only [dcoef_zero, pow_zero, one_mul]
      rw [house_pow, house_natCast]
      exact pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast hk) i
  | t + 1, i => by
    have h0 : 0 ≤ hθ := (house_nonneg θ).trans hθh
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    obtain ⟨hi1, hh1⟩ := intBdd_dcoef hθint hθh hk hS t i
    obtain ⟨hi2, hh2⟩ := intBdd_dcoef hθint hθh hk hS t (i - 1)
    refine ⟨?_, ?_⟩
    · have h : (q : K) ^ (t + 1) * dcoef θ (k : K) (t + 1) i =
          ((q : K) * θ) * ((q : K) ^ t * dcoef θ (k : K) t i) +
            ((q : K) * (i : K)) * ((q : K) ^ t * dcoef θ (k : K) t (i - 1)) := by
        rw [dcoef_succ, pow_succ]; ring
      rw [h]
      exact (hθint.mul hi1).add
        (((isIntegral_natCast q : IsIntegral ℤ (q : K)).mul
          (isIntegral_natCast i : IsIntegral ℤ (i : K))).mul hi2)
    · rw [dcoef_succ]
      have hsub : ((i - 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.sub_le i 1
      have e1 : house (θ * dcoef θ (k : K) t i) ≤ hθ * ((hθ + (i : ℝ)) ^ t * (S : ℝ) ^ i) :=
        (house_mul_le _ _).trans (mul_le_mul hθh hh1 (house_nonneg _) h0)
      have e2 : house ((i : K) * dcoef θ (k : K) t (i - 1)) ≤
          (i : ℝ) * ((hθ + (i : ℝ)) ^ t * (S : ℝ) ^ i) := by
        rw [house_nat_mul]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg i)
        refine hh2.trans ?_
        apply mul_le_mul _ (pow_le_pow_right₀ hS1 (Nat.sub_le i 1)) (by positivity)
          (by positivity)
        exact pow_le_pow_left₀ (by positivity) (by linarith) t
      calc house (θ * dcoef θ (k : K) t i + (i : K) * dcoef θ (k : K) t (i - 1))
          ≤ house (θ * dcoef θ (k : K) t i) + house ((i : K) * dcoef θ (k : K) t (i - 1)) :=
            house_add_le _ _
        _ ≤ hθ * ((hθ + (i : ℝ)) ^ t * (S : ℝ) ^ i) +
              (i : ℝ) * ((hθ + (i : ℝ)) ^ t * (S : ℝ) ^ i) := add_le_add e1 e2
        _ = (hθ + (i : ℝ)) ^ (t + 1) * (S : ℝ) ^ i := by rw [pow_succ]; ring

/-- Denominator and house of an entry of the interpolation matrix. -/
theorem intBdd_algEntry {q : ℕ} {h : ℝ} (hh : 1 ≤ h) (g : Fin 6 → K)
    (hgint : ∀ r, IsIntegral ℤ ((q : K) * g r)) (hgh : ∀ r, house (g r) ≤ h)
    {D₀ D₁ T S : ℕ} (hS : 1 ≤ S) {i l m j t k₁ k₂ : ℕ} (hi : i ≤ D₀) (hl : l ≤ D₁)
    (hm : m ≤ D₁) (hj : j ≤ D₁) (ht : t ≤ T) (hk₁ : k₁ ≤ S) (hk₂ : k₂ ≤ S) :
    IntBdd q (algEntry g i l m j t k₁ k₂) (T + 5 * (D₁ * S))
      ((h * (D₁ : ℝ) + (D₀ : ℝ) + 1) ^ T * (S : ℝ) ^ D₀ * h ^ (5 * (D₁ * S))) := by
  have hh0 : (0 : ℝ) ≤ h := by linarith
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hjD : (j : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hj
  have hiD : (i : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hi
  -- the derivative coefficient
  have hθint : IsIntegral ℤ ((q : K) * (-(g 0 * (j : K)))) := by
    have e : (q : K) * (-(g 0 * (j : K))) = -(((q : K) * g 0) * (j : K)) := by ring
    rw [e]
    exact ((hgint 0).mul (isIntegral_natCast j : IsIntegral ℤ (j : K))).neg
  have hθh : house (-(g 0 * (j : K))) ≤ h * (D₁ : ℝ) := by
    rw [house_neg, mul_comm, house_nat_mul, mul_comm]
    exact mul_le_mul (hgh 0) hjD (Nat.cast_nonneg j) hh0
  have hbase : (1 : ℝ) ≤ h * (D₁ : ℝ) + (D₀ : ℝ) + 1 := by
    have : (0 : ℝ) ≤ h * (D₁ : ℝ) := by positivity
    have : (0 : ℝ) ≤ (D₀ : ℝ) := Nat.cast_nonneg _
    linarith
  have hd : IntBdd q (dcoef (-(g 0 * (j : K))) (k₁ : K) t i) T
      ((h * (D₁ : ℝ) + (D₀ : ℝ) + 1) ^ T * (S : ℝ) ^ D₀) := by
    refine (intBdd_dcoef hθint hθh hk₁ hS t i).mono ht ?_
    have h1 : (h * (D₁ : ℝ) + (i : ℝ)) ^ t ≤ (h * (D₁ : ℝ) + (D₀ : ℝ) + 1) ^ t :=
      pow_le_pow_left₀ (by positivity) (by linarith) t
    have h2 : (h * (D₁ : ℝ) + (D₀ : ℝ) + 1) ^ t ≤ (h * (D₁ : ℝ) + (D₀ : ℝ) + 1) ^ T :=
      pow_le_pow_right₀ hbase ht
    exact mul_le_mul (h1.trans h2) (pow_le_pow_right₀ hS1 hi) (by positivity) (by positivity)
  -- the five powers
  have hpow : ∀ (r : Fin 6) {u k : ℕ}, u ≤ D₁ → k ≤ S →
      IntBdd q (g r ^ (u * k)) (D₁ * S) (h ^ (D₁ * S)) := by
    intro r u k hu hk
    have hbase' : IntBdd q (g r) 1 h := ⟨by simpa using hgint r, hgh r⟩
    have hle : u * k ≤ D₁ * S := Nat.mul_le_mul hu hk
    refine (hbase'.pow (u * k)).mono (by simpa using hle) (pow_le_pow_right₀ hh hle)
  have h5 := ((((hpow 1 hl hk₁).mul (hpow 2 hm hk₁)).mul (hpow 3 hl hk₂)).mul
    (hpow 4 hm hk₂)).mul (hpow 5 hj hk₂)
  have hall := hd.mul h5
  unfold algEntry
  refine hall.mono (by omega) (le_of_eq ?_)
  have e5 : h ^ (5 * (D₁ * S)) =
      h ^ (D₁ * S) * h ^ (D₁ * S) * h ^ (D₁ * S) * h ^ (D₁ * S) * h ^ (D₁ * S) := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
  rw [e5]

/-- **Liouville inequality for a non-zero determinant.** -/
theorem one_le_norm_det_mul_house_pow (σ : K →+* ℂ) {n : Type*} [Fintype n] [DecidableEq n]
    (N : Matrix n n K) {q : ℕ} (hq : 1 ≤ q) {e : ℕ} {H : ℝ}
    (hN : ∀ x y, IntBdd q (N x y) e H) (hdet : N.det ≠ 0) :
    1 ≤ (q : ℝ) ^ (e * Fintype.card n) * ‖σ N.det‖ *
      (((Fintype.card n).factorial : ℝ) * ((q : ℝ) ^ e * H) ^ Fintype.card n) ^
        (Module.finrank ℚ K - 1) := by
  have hq0 : (q : K) ≠ 0 := by
    have : (q : ℕ) ≠ 0 := by omega
    exact_mod_cast this
  let N' : Matrix n n K := (q : K) ^ e • N
  have hint : ∀ x y, IsIntegral ℤ (N' x y) := fun x y => by
    simpa [N', Matrix.smul_apply] using (hN x y).1
  have hdet' : N'.det = (q : K) ^ (e * Fintype.card n) * N.det := by
    simp only [N', Matrix.det_smul, ← pow_mul]
  have hne : N'.det ≠ 0 := by
    rw [hdet']
    exact mul_ne_zero (pow_ne_zero _ hq0) hdet
  let η : 𝓞 K := ⟨N'.det, IsIntegral.det hint⟩
  have h1 : (1 : ℝ) ≤ ‖Algebra.norm ℚ (η : K)‖ :=
    PiTower.SchneiderEngine.one_le_norm_algebraNorm_of_ne_zero η hne
  have h2 := norm_norm_le_norm_mul_house_pow (η : K) σ
  have hηval : (η : K) = N'.det := rfl
  rw [hηval] at h1 h2
  have hhouse : house N'.det ≤
      ((Fintype.card n).factorial : ℝ) * ((q : ℝ) ^ e * H) ^ Fintype.card n := by
    apply house_det_le
    intro x y
    have h3 : N' x y = (q : K) ^ e * N x y := by simp [N', Matrix.smul_apply]
    rw [h3]
    refine (house_mul_le _ _).trans ?_
    rw [house_pow, house_natCast]
    exact mul_le_mul_of_nonneg_left (hN x y).2 (by positivity)
  have hσ : ‖σ N'.det‖ = (q : ℝ) ^ (e * Fintype.card n) * ‖σ N.det‖ := by
    rw [hdet', map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
  have h4 : house N'.det ^ (Module.finrank ℚ K - 1) ≤
      (((Fintype.card n).factorial : ℝ) * ((q : ℝ) ^ e * H) ^ Fintype.card n) ^
        (Module.finrank ℚ K - 1) := pow_le_pow_left₀ (house_nonneg _) hhouse _
  calc (1 : ℝ) ≤ ‖Algebra.norm ℚ N'.det‖ := h1
    _ ≤ ‖σ N'.det‖ * house N'.det ^ (Module.finrank ℚ K - 1) := h2
    _ ≤ ‖σ N'.det‖ * (((Fintype.card n).factorial : ℝ) * ((q : ℝ) ^ e * H) ^ Fintype.card n) ^
          (Module.finrank ℚ K - 1) := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
    _ = _ := by rw [hσ]

end Arith

/-! ## Section 12: Liouville lower bound for non-zero minors -/

open NumberField in
/-- **Arithmetic estimate.** If the six generators are algebraic there are constants `q`, `h`, `d`
(a common denominator, a bound for the houses, and `[K : ℚ] - 1`) such that every non-zero minor
`Δ` of the interpolation matrix with parameters `(D₀, D₁, T, S)` satisfies Liouville's inequality
`1 ≤ q^{E n} |Δ| (n! (q^E H)^n)^d`, `E = T + 5 D₁ S`,
`H = (h D₁ + D₀ + 1)^T S^{D₀} h^{5 D₁ S}`. -/
theorem exists_liouville_package (g : Fin 6 → ℂ) (hg : ∀ r, IsAlgebraic ℚ (g r)) :
    ∃ (q : ℕ) (h : ℝ) (d : ℕ), 1 ≤ q ∧ 1 ≤ h ∧
      ∀ {n : Type} [Fintype n] [DecidableEq n] {D₀ D₁ T S : ℕ}, 1 ≤ S →
        ∀ (ri rl rm rj ct ck₁ ck₂ : n → ℕ),
        (∀ x, ri x ≤ D₀) → (∀ x, rl x ≤ D₁) → (∀ x, rm x ≤ D₁) → (∀ x, rj x ≤ D₁) →
        (∀ y, ct y < T) → (∀ y, ck₁ y < S) → (∀ y, ck₂ y < S) →
        (Matrix.of fun x y =>
          algEntry g (ri x) (rl x) (rm x) (rj x) (ct y) (ck₁ y) (ck₂ y)).det ≠ 0 →
        1 ≤ (q : ℝ) ^ ((T + 5 * (D₁ * S)) * Fintype.card n) *
            ‖(Matrix.of fun x y =>
              algEntry g (ri x) (rl x) (rm x) (rj x) (ct y) (ck₁ y) (ck₂ y)).det‖ *
            (((Fintype.card n).factorial : ℝ) *
              ((q : ℝ) ^ (T + 5 * (D₁ * S)) *
                ((h * (D₁ : ℝ) + (D₀ : ℝ) + 1) ^ T * (S : ℝ) ^ D₀ * h ^ (5 * (D₁ * S)))) ^
                Fintype.card n) ^ d := by
  classical
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range g)
  have hfin : FiniteDimensional ℚ K := by
    refine IntermediateField.finiteDimensional_adjoin (S := Set.range g) ?_
    rintro z ⟨r, rfl⟩
    exact (hg r).isIntegral
  have : FiniteDimensional ℚ K := hfin
  have : NumberField K := NumberField.mk
  let gK : Fin 6 → K := fun r => ⟨g r, IntermediateField.subset_adjoin ℚ (Set.range g) ⟨r, rfl⟩⟩
  have hden : ∀ r, ∃ qr : ℕ, 1 ≤ qr ∧ IsIntegral ℤ ((qr : K) * gK r) := fun r =>
    PiTower.SchneiderEngine.exists_pos_nat_mul_isIntegral (gK r) (hg r)
  choose qr hqr1 hqrint using hden
  let q : ℕ := ∏ r, qr r
  have hq1 : 1 ≤ q := Nat.succ_le_of_lt (Finset.prod_pos fun r _ => hqr1 r)
  have hqint : ∀ r, IsIntegral ℤ ((q : K) * gK r) := by
    intro r
    have hq : q = (∏ r' ∈ Finset.univ.erase r, qr r') * qr r :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ r)).symm
    have e : (q : K) * gK r =
        ((∏ r' ∈ Finset.univ.erase r, qr r' : ℕ) : K) * ((qr r : K) * gK r) := by
      rw [hq]; push_cast; ring
    rw [e]
    exact (isIntegral_natCast _).mul (hqrint r)
  let h : ℝ := 1 + ∑ r, house (gK r)
  have hh1 : 1 ≤ h := by
    have : 0 ≤ ∑ r, house (gK r) := Finset.sum_nonneg fun r _ => house_nonneg _
    simp only [h]; linarith
  have hgh : ∀ r, house (gK r) ≤ h := by
    intro r
    have := Finset.single_le_sum (f := fun r => house (gK r)) (fun r _ => house_nonneg _)
      (Finset.mem_univ r)
    simp only [h]; linarith
  refine ⟨q, h, Module.finrank ℚ K - 1, hq1, hh1, ?_⟩
  intro n _ _ D₀ D₁ T S hS ri rl rm rj ct ck₁ ck₂ hri hrl hrm hrj hct hck₁ hck₂ hdet
  let σ : K →+* ℂ := K.val.toRingHom
  let N : Matrix n n K := Matrix.of fun x y =>
    algEntry gK (ri x) (rl x) (rm x) (rj x) (ct y) (ck₁ y) (ck₂ y)
  have hσg : (fun r => σ (gK r)) = g := by funext r; rfl
  have hσN : σ.mapMatrix N = Matrix.of fun x y =>
      algEntry g (ri x) (rl x) (rm x) (rj x) (ct y) (ck₁ y) (ck₂ y) := by
    ext x y
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, N, Matrix.of_apply, map_algEntry, hσg]
  have hdetN : σ N.det = (Matrix.of fun x y =>
      algEntry g (ri x) (rl x) (rm x) (rj x) (ct y) (ck₁ y) (ck₂ y)).det := by
    rw [RingHom.map_det, hσN]
  have hdetK : N.det ≠ 0 := by
    intro h0
    apply hdet
    rw [← hdetN, h0, map_zero]
  have hN : ∀ x y, IntBdd q (N x y) (T + 5 * (D₁ * S))
      ((h * (D₁ : ℝ) + (D₀ : ℝ) + 1) ^ T * (S : ℝ) ^ D₀ * h ^ (5 * (D₁ * S))) := fun x y =>
    intBdd_algEntry hh1 gK hqint hgh hS (hri x) (hrl x) (hrm x) (hrj x) (hct y).le
      (hck₁ y).le (hck₂ y).le
  have hmain := one_le_norm_det_mul_house_pow σ N hq1 hN hdetK
  rw [hdetN] at hmain
  exact hmain

/-! ## Section 13: parameter bookkeeping -/

/-- Combining the Liouville lower bound and the analytic upper bound for one non-zero minor:
after taking `n`-th roots, `1 ≤ 8 n^{d+1} Q^{d+1} F H^d ε`. -/
theorem one_le_of_liouville_of_analytic {Qe Fa Hh ex Δ : ℝ} {n d : ℕ} (hn : 1 ≤ n)
    (hQe : 0 ≤ Qe) (hFa : 0 ≤ Fa) (hHh : 0 ≤ Hh) (hex : 0 ≤ ex)
    (hliou : 1 ≤ Qe ^ n * Δ * ((n.factorial : ℝ) * (Qe * Hh) ^ n) ^ d)
    (hana : Δ ≤ (2 : ℝ) ^ n * (n.factorial : ℝ) * (4 * Fa * ex) ^ n) :
    1 ≤ 8 * (n : ℝ) ^ (d + 1) * Qe ^ (d + 1) * Fa * Hh ^ d * ex := by
  have hfac : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  have hfac0 : (0 : ℝ) ≤ (n.factorial : ℝ) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  set x : ℝ := Qe * (2 * (n : ℝ) * (4 * Fa * ex)) * ((n : ℝ) * (Qe * Hh)) ^ d with hx
  have hx0 : 0 ≤ x := by positivity
  have h1 : Qe ^ n * Δ * ((n.factorial : ℝ) * (Qe * Hh) ^ n) ^ d ≤ x ^ n := by
    have e1 : x ^ n = Qe ^ n * ((2 : ℝ) ^ n * (n : ℝ) ^ n * (4 * Fa * ex) ^ n) *
        ((n : ℝ) ^ n * (Qe * Hh) ^ n) ^ d := by
      rw [hx]
      have e : (((n : ℝ) * (Qe * Hh)) ^ d) ^ n = ((n : ℝ) ^ n * (Qe * Hh) ^ n) ^ d := by
        rw [← pow_mul, mul_comm d n, pow_mul, mul_pow]
      have e0 : (Qe * (2 * (n : ℝ) * (4 * Fa * ex)) * ((n : ℝ) * (Qe * Hh)) ^ d) ^ n =
          Qe ^ n * ((2 : ℝ) ^ n * (n : ℝ) ^ n * (4 * Fa * ex) ^ n) *
            (((n : ℝ) * (Qe * Hh)) ^ d) ^ n := by
        rw [mul_pow (Qe * _) _ n, mul_pow Qe _ n, mul_pow (2 * (n : ℝ)) _ n,
          mul_pow (2 : ℝ) _ n]
      rw [e0, e]
    rw [e1]
    have h2 : Δ ≤ (2 : ℝ) ^ n * (n : ℝ) ^ n * (4 * Fa * ex) ^ n :=
      hana.trans (by gcongr)
    have h3 : ((n.factorial : ℝ) * (Qe * Hh) ^ n) ^ d ≤ ((n : ℝ) ^ n * (Qe * Hh) ^ n) ^ d := by
      gcongr
    calc Qe ^ n * Δ * ((n.factorial : ℝ) * (Qe * Hh) ^ n) ^ d
        ≤ Qe ^ n * ((2 : ℝ) ^ n * (n : ℝ) ^ n * (4 * Fa * ex) ^ n) *
            ((n.factorial : ℝ) * (Qe * Hh) ^ n) ^ d := by gcongr
      _ ≤ Qe ^ n * ((2 : ℝ) ^ n * (n : ℝ) ^ n * (4 * Fa * ex) ^ n) *
            ((n : ℝ) ^ n * (Qe * Hh) ^ n) ^ d := by gcongr
  have h4 : 1 ≤ x ^ n := hliou.trans h1
  have h5 : 1 ≤ x := by
    by_contra hlt
    push Not at hlt
    have : x ^ n < 1 := pow_lt_one₀ hx0 hlt (by omega)
    linarith
  have e2 : x = 8 * (n : ℝ) ^ (d + 1) * Qe ^ (d + 1) * Fa * Hh ^ d * ex := by
    rw [hx, mul_pow, mul_pow, pow_succ, pow_succ]
    ring
  rw [← e2]
  exact h5

/-- Exponential growth eventually beats any polynomial: a natural number `N` beyond any
prescribed bound with `(c N)^w < e^{5N/16}`. -/
theorem exists_nat_pow_lt_exp (c : ℝ) (w N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ (c * (N : ℝ)) ^ w < Real.exp (5 * (N : ℝ) / 16) := by
  have hlo := isLittleO_pow_exp_pos_mul_atTop w (b := (5 : ℝ) / 16) (by norm_num)
  have hc : (0 : ℝ) < 1 / (2 * (|c| ^ w + 1)) := by positivity
  have hev := hlo.def hc
  have hev' : ∀ᶠ N : ℕ in Filter.atTop,
      ‖((N : ℝ)) ^ w‖ ≤ 1 / (2 * (|c| ^ w + 1)) * ‖Real.exp ((5 : ℝ) / 16 * (N : ℝ))‖ :=
    tendsto_natCast_atTop_atTop.eventually hev
  obtain ⟨N, hN, hN₀⟩ := (hev'.and (Filter.eventually_ge_atTop N₀)).exists
  refine ⟨N, hN₀, ?_⟩
  have hexp : (5 : ℝ) / 16 * (N : ℝ) = 5 * (N : ℝ) / 16 := by ring
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le, hexp] at hN
  have h1 : (c * (N : ℝ)) ^ w ≤ |c| ^ w * (N : ℝ) ^ w := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc c ^ w ≤ |c ^ w| := le_abs_self _
      _ = |c| ^ w := abs_pow c w
  have h2 : |c| ^ w * (N : ℝ) ^ w ≤
      |c| ^ w * (1 / (2 * (|c| ^ w + 1)) * Real.exp (5 * (N : ℝ) / 16)) :=
    mul_le_mul_of_nonneg_left hN (by positivity)
  have h3 : |c| ^ w * (1 / (2 * (|c| ^ w + 1)) * Real.exp (5 * (N : ℝ) / 16)) <
      Real.exp (5 * (N : ℝ) / 16) := by
    have hpos : (0 : ℝ) < Real.exp (5 * (N : ℝ) / 16) := Real.exp_pos _
    have hcw : (0 : ℝ) ≤ |c| ^ w := by positivity
    have h4 : |c| ^ w * (1 / (2 * (|c| ^ w + 1))) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith
    calc |c| ^ w * (1 / (2 * (|c| ^ w + 1)) * Real.exp (5 * (N : ℝ) / 16))
        = (|c| ^ w * (1 / (2 * (|c| ^ w + 1)))) * Real.exp (5 * (N : ℝ) / 16) := by ring
      _ < 1 * Real.exp (5 * (N : ℝ) / 16) := mul_lt_mul_of_pos_right h4 hpos
      _ = Real.exp (5 * (N : ℝ) / 16) := one_mul _
  linarith

/-! ## Section 14: the parameter choice `D₁ = N⁷, D₀ = T = N¹⁸, S = N¹¹, A = N¹⁹` -/

theorem params_zeroEstimate_conditions {C N : ℕ} (hN : 4 ≤ N) (hC : 16 * C ≤ N) :
    C * (N ^ 7 + 1) ≤ N ^ 11 ∧ C * (N ^ 7 + 1) ≤ N ^ 18 ∧
      C * ((N ^ 18 + 1) * (N ^ 7 + 1)) ≤ N ^ 18 * N ^ 11 ∧
      C * ((N ^ 18 + 1) * (N ^ 7 + 1) ^ 3) ≤ N ^ 18 * (N ^ 11) ^ 2 := by
  have hN1 : 1 ≤ N := by omega
  have h7 : N ^ 7 + 1 ≤ 2 * N ^ 7 := by
    have : 1 ≤ N ^ 7 := Nat.one_le_pow _ _ hN1
    omega
  have h18 : N ^ 18 + 1 ≤ 2 * N ^ 18 := by
    have : 1 ≤ N ^ 18 := Nat.one_le_pow _ _ hN1
    omega
  have hA : C * (N ^ 7 + 1) ≤ N ^ 8 := by
    calc C * (N ^ 7 + 1) ≤ C * (2 * N ^ 7) := Nat.mul_le_mul_left _ h7
      _ = (2 * C) * N ^ 7 := by ring
      _ ≤ N * N ^ 7 := Nat.mul_le_mul_right _ (by omega)
      _ = N ^ 8 := by ring
  refine ⟨hA.trans (Nat.pow_le_pow_right hN1 (by norm_num)),
    hA.trans (Nat.pow_le_pow_right hN1 (by norm_num)), ?_, ?_⟩
  · calc C * ((N ^ 18 + 1) * (N ^ 7 + 1)) ≤ C * ((2 * N ^ 18) * (2 * N ^ 7)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h18 h7)
      _ = (4 * C) * N ^ 25 := by ring
      _ ≤ N * N ^ 25 := Nat.mul_le_mul_right _ (by omega)
      _ = N ^ 26 := by ring
      _ ≤ N ^ 29 := Nat.pow_le_pow_right hN1 (by norm_num)
      _ = N ^ 18 * N ^ 11 := by ring
  · calc C * ((N ^ 18 + 1) * (N ^ 7 + 1) ^ 3) ≤ C * ((2 * N ^ 18) * (2 * N ^ 7) ^ 3) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h18 (Nat.pow_le_pow_left h7 3))
      _ = (16 * C) * N ^ 39 := by ring
      _ ≤ N * N ^ 39 := Nat.mul_le_mul_right _ hC
      _ = N ^ 18 * (N ^ 11) ^ 2 := by ring

/-- The general form of the multiplicity estimate implies its minimal form: for `N ≥ max 4 (16 C)`
the scale `(N¹⁸, N⁷, N¹⁸, N¹¹)` satisfies the four numerical conditions. -/
theorem GaGm3ZeroEstimate.onScale {a b γ τ : ℂ} (h : GaGm3ZeroEstimate a b γ τ) :
    GaGm3ZeroEstimateOnScale a b γ τ := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max 4 (16 * C), fun N hN => ?_⟩
  obtain ⟨z1, z2, z3, z4⟩ := params_zeroEstimate_conditions
    ((le_max_left _ _).trans hN) ((le_max_right _ _).trans hN)
  exact hC _ _ _ _ z1 z2 z3 z4

theorem GaGm3ZeroEstimateStatement.toOnScaleStatement (h : GaGm3ZeroEstimateStatement) :
    GaGm3ZeroEstimateOnScaleStatement :=
  fun a b γ τ h3 hτ => (h a b γ τ h3 hτ).onScale

theorem params_card_bounds {N : ℕ} (hN : 4 ≤ N) :
    2 * ((N ^ 18 + N ^ 19) * N ^ 19) ≤ (N ^ 18 + 1) * (N ^ 7 + 1) ^ 3 ∧
      (N ^ 18 + 1) * (N ^ 7 + 1) ^ 3 ≤ 16 * N ^ 39 ∧ 1 ≤ (N ^ 18 + 1) * (N ^ 7 + 1) ^ 3 := by
  have hN1 : 1 ≤ N := by omega
  have h7 : N ^ 7 + 1 ≤ 2 * N ^ 7 := by
    have : 1 ≤ N ^ 7 := Nat.one_le_pow _ _ hN1
    omega
  have h18 : N ^ 18 + 1 ≤ 2 * N ^ 18 := by
    have : 1 ≤ N ^ 18 := Nat.one_le_pow _ _ hN1
    omega
  refine ⟨?_, ?_, ?_⟩
  · have h37 : N ^ 37 ≤ N ^ 38 := Nat.pow_le_pow_right hN1 (by norm_num)
    calc 2 * ((N ^ 18 + N ^ 19) * N ^ 19) = 2 * N ^ 37 + 2 * N ^ 38 := by ring
      _ ≤ 4 * N ^ 38 := by omega
      _ ≤ N * N ^ 38 := Nat.mul_le_mul_right _ hN
      _ = N ^ 18 * (N ^ 7) ^ 3 := by ring
      _ ≤ (N ^ 18 + 1) * (N ^ 7 + 1) ^ 3 :=
          Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left (Nat.le_succ _) 3)
  · calc (N ^ 18 + 1) * (N ^ 7 + 1) ^ 3 ≤ (2 * N ^ 18) * (2 * N ^ 7) ^ 3 :=
          Nat.mul_le_mul h18 (Nat.pow_le_pow_left h7 3)
      _ = 16 * N ^ 39 := by ring
  · exact Nat.one_le_iff_ne_zero.mpr (by positivity)

/-- The contradiction: with all parameters powers of `N`, the combined inequality reads
`1 ≤ (Q^{83d+78} e^{-5N/16})^{N¹⁸}` with `Q = q h N`, impossible once `Q^{83d+78} < e^{5N/16}`. -/
theorem param_contradiction {q : ℕ} {h : ℝ} {d N w : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h) (hN : 4 ≤ N)
    (hw : w = 83 * d + 78)
    (hbig : ((q : ℝ) * h * (N : ℝ)) ^ w < Real.exp (5 * (N : ℝ) / 16))
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 16 * N ^ 39)
    (hmain : 1 ≤ 8 * (n : ℝ) ^ (d + 1) *
        ((q : ℝ) ^ (N ^ 18 + 5 * (N ^ 7 * N ^ 11))) ^ (d + 1) *
        (((N ^ 18).factorial : ℝ) * ((N ^ 11 : ℕ) : ℝ) ^ (N ^ 18)) *
        ((h * ((N ^ 7 : ℕ) : ℝ) + ((N ^ 18 : ℕ) : ℝ) + 1) ^ (N ^ 18) *
          ((N ^ 11 : ℕ) : ℝ) ^ (N ^ 18) * h ^ (5 * (N ^ 7 * N ^ 11))) ^ d *
        Real.exp (-(5 * ((N ^ 19 : ℕ) : ℝ) / 16))) : False := by
  have hNr : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hqr : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hh0 : (0 : ℝ) ≤ h := by linarith
  set Nr : ℝ := (N : ℝ) with hNrdef
  set qr : ℝ := (q : ℝ) with hqrdef
  set U : ℕ := N ^ 18 with hU
  have hU1 : 1 ≤ U := Nat.one_le_pow _ _ (by omega)
  set Q : ℝ := qr * h * Nr with hQ
  have hQN : Nr ≤ Q := by
    have : 1 ≤ qr * h := one_le_mul_of_one_le_of_one_le hqr hh
    nlinarith
  have hQq : qr ≤ Q := by
    have : 1 ≤ h * Nr := one_le_mul_of_one_le_of_one_le hh (by linarith)
    nlinarith
  have hQh : h ≤ Q := by
    have h1 : h ≤ qr * h := le_mul_of_one_le_left hh0 hqr
    have h2 : qr * h ≤ qr * h * Nr := le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  have hQ4 : (4 : ℝ) ≤ Q := hNr.trans hQN
  have hQ1 : (1 : ℝ) ≤ Q := by linarith
  have hQ0 : (0 : ℝ) ≤ Q := by linarith
  set ε₀ : ℝ := Real.exp (-(5 * Nr / 16)) with hε₀
  have hε₀pos : 0 < ε₀ := Real.exp_pos _
  -- rewrite every factor as a `U`-th power
  have e78 : N ^ 7 * N ^ 11 = U := by rw [hU]; ring
  have ea : (qr ^ (U + 5 * (N ^ 7 * N ^ 11))) ^ (d + 1) = (qr ^ (6 * (d + 1))) ^ U := by
    rw [e78, ← pow_mul, ← pow_mul]; congr 1; ring
  have eS : ((N ^ 11 : ℕ) : ℝ) = Nr ^ 11 := by push_cast; rfl
  have e7 : ((N ^ 7 : ℕ) : ℝ) = Nr ^ 7 := by push_cast; rfl
  have e18 : ((U : ℕ) : ℝ) = Nr ^ 18 := by rw [hU]; push_cast; rfl
  have e19 : ((N ^ 19 : ℕ) : ℝ) = (U : ℝ) * Nr := by rw [hU]; push_cast; ring
  have eb : ((U.factorial : ℕ) : ℝ) * (Nr ^ 11) ^ U ≤ (Nr ^ 18 * Nr ^ 11) ^ U := by
    have h1 : ((U.factorial : ℕ) : ℝ) ≤ ((U : ℕ) : ℝ) ^ U := by
      exact_mod_cast Nat.factorial_le_pow U
    rw [e18] at h1
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have ec : ((h * Nr ^ 7 + Nr ^ 18 + 1) ^ U * (Nr ^ 11) ^ U * h ^ (5 * (N ^ 7 * N ^ 11))) ^ d =
      (((h * Nr ^ 7 + Nr ^ 18 + 1) * Nr ^ 11 * h ^ 5) ^ d) ^ U := by
    rw [e78]
    have h5 : h ^ (5 * U) = (h ^ 5) ^ U := by rw [← pow_mul]
    calc ((h * Nr ^ 7 + Nr ^ 18 + 1) ^ U * (Nr ^ 11) ^ U * h ^ (5 * U)) ^ d
        = ((((h * Nr ^ 7 + Nr ^ 18 + 1) * Nr ^ 11 * h ^ 5)) ^ U) ^ d := by
          rw [h5, ← mul_pow, ← mul_pow]
      _ = (((h * Nr ^ 7 + Nr ^ 18 + 1) * Nr ^ 11 * h ^ 5) ^ d) ^ U := by
          rw [← pow_mul, ← pow_mul, mul_comm U d]
  have ed : Real.exp (-(5 * ((N ^ 19 : ℕ) : ℝ) / 16)) = ε₀ ^ U := by
    rw [e19, hε₀, ← Real.exp_nat_mul]; congr 1; ring
  have ee : 8 * (n : ℝ) ^ (d + 1) ≤ (8 * (n : ℝ) ^ (d + 1)) ^ U := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have h2 : (1 : ℝ) ≤ 8 * (n : ℝ) ^ (d + 1) := by
      have : (1 : ℝ) ≤ (n : ℝ) ^ (d + 1) := one_le_pow₀ h1
      linarith
    exact le_self_pow₀ h2 (by omega)
  rw [eS, e7, e18, ea, ec, ed] at hmain
  set Y : ℝ := 8 * (n : ℝ) ^ (d + 1) * qr ^ (6 * (d + 1)) * (Nr ^ 18 * Nr ^ 11) *
    ((h * Nr ^ 7 + Nr ^ 18 + 1) * Nr ^ 11 * h ^ 5) ^ d * ε₀ with hY
  have hY0 : 0 ≤ Y := by positivity
  have hYU : 1 ≤ Y ^ U := by
    have hstep : 8 * (n : ℝ) ^ (d + 1) * (qr ^ (6 * (d + 1))) ^ U *
          ((U.factorial : ℝ) * (Nr ^ 11) ^ U) *
          (((h * Nr ^ 7 + Nr ^ 18 + 1) * Nr ^ 11 * h ^ 5) ^ d) ^ U * ε₀ ^ U ≤
        (8 * (n : ℝ) ^ (d + 1)) ^ U * (qr ^ (6 * (d + 1))) ^ U * (Nr ^ 18 * Nr ^ 11) ^ U *
          (((h * Nr ^ 7 + Nr ^ 18 + 1) * Nr ^ 11 * h ^ 5) ^ d) ^ U * ε₀ ^ U := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_right ee (by positivity)) eb (by positivity)
        (by positivity)
    have hYpow : Y ^ U =
        (8 * (n : ℝ) ^ (d + 1)) ^ U * (qr ^ (6 * (d + 1))) ^ U * (Nr ^ 18 * Nr ^ 11) ^ U *
          (((h * Nr ^ 7 + Nr ^ 18 + 1) * Nr ^ 11 * h ^ 5) ^ d) ^ U * ε₀ ^ U := by
      rw [hY, mul_pow, mul_pow, mul_pow, mul_pow]
    rw [hYpow]
    exact hmain.trans hstep
  have hY1 : 1 ≤ Y := by
    by_contra hlt
    push Not at hlt
    have : Y ^ U < 1 := pow_lt_one₀ hY0 hlt (by omega)
    linarith
  -- bound `Y` by a power of `Q`
  have b8 : (8 : ℝ) ≤ Q ^ 2 := by nlinarith
  have bn : (n : ℝ) ≤ Q ^ 41 := by
    have h1 : (n : ℝ) ≤ 16 * Nr ^ 39 := by
      rw [hNrdef]; exact_mod_cast hn
    have h2 : (16 : ℝ) * Nr ^ 39 ≤ Nr ^ 41 := by
      have : (16 : ℝ) ≤ Nr ^ 2 := by nlinarith
      calc (16 : ℝ) * Nr ^ 39 ≤ Nr ^ 2 * Nr ^ 39 :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = Nr ^ 41 := by ring
    exact (h1.trans h2).trans (pow_le_pow_left₀ (by linarith) hQN 41)
  have bn' : (n : ℝ) ^ (d + 1) ≤ Q ^ (41 * (d + 1)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg n) bn _
  have bq : qr ^ (6 * (d + 1)) ≤ Q ^ (6 * (d + 1)) := pow_le_pow_left₀ (by linarith) hQq _
  have bU : Nr ^ 18 * Nr ^ 11 ≤ Q ^ 29 := by
    rw [← pow_add]
    exact pow_le_pow_left₀ (by linarith) hQN 29
  have bB : (h * Nr ^ 7 + Nr ^ 18 + 1) * Nr ^ 11 * h ^ 5 ≤ Q ^ 36 := by
    have h1 : h * Nr ^ 7 + Nr ^ 18 + 1 ≤ h * Nr ^ 19 := by
      have p7 : Nr ^ 7 ≤ Nr ^ 18 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have p18 : (1 : ℝ) ≤ Nr ^ 18 := one_le_pow₀ (by linarith)
      have a1 : h * Nr ^ 7 ≤ h * Nr ^ 18 := mul_le_mul_of_nonneg_left p7 hh0
      have a2 : Nr ^ 18 ≤ h * Nr ^ 18 := le_mul_of_one_le_left (by positivity) hh
      have a3 : (1 : ℝ) ≤ h * Nr ^ 18 := one_le_mul_of_one_le_of_one_le hh p18
      have a4 : 3 * (h * Nr ^ 18) ≤ h * Nr ^ 19 := by
        have : 3 * Nr ^ 18 ≤ Nr * Nr ^ 18 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h5 : h * (3 * Nr ^ 18) ≤ h * (Nr * Nr ^ 18) := mul_le_mul_of_nonneg_left this hh0
        calc 3 * (h * Nr ^ 18) = h * (3 * Nr ^ 18) := by ring
          _ ≤ h * (Nr * Nr ^ 18) := h5
          _ = h * Nr ^ 19 := by ring
      linarith
    have h2 : h * Nr ^ 19 ≤ Q ^ 20 := by
      calc h * Nr ^ 19 ≤ Q * Q ^ 19 :=
            mul_le_mul hQh (pow_le_pow_left₀ (by linarith) hQN 19) (by positivity) hQ0
        _ = Q ^ 20 := by ring
    have h3 : Nr ^ 11 ≤ Q ^ 11 := pow_le_pow_left₀ (by linarith) hQN 11
    have h4 : h ^ 5 ≤ Q ^ 5 := pow_le_pow_left₀ hh0 hQh 5
    calc (h * Nr ^ 7 + Nr ^ 18 + 1) * Nr ^ 11 * h ^ 5 ≤ Q ^ 20 * Q ^ 11 * Q ^ 5 := by
          have hB0 : 0 ≤ h * Nr ^ 7 + Nr ^ 18 + 1 := by positivity
          exact mul_le_mul (mul_le_mul (h1.trans h2) h3 (by positivity) (by positivity)) h4
            (by positivity) (by positivity)
      _ = Q ^ 36 := by ring
  have bB' : ((h * Nr ^ 7 + Nr ^ 18 + 1) * Nr ^ 11 * h ^ 5) ^ d ≤ Q ^ (36 * d) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) bB _
  have hYle : Y ≤ Q ^ w * ε₀ := by
    have e : Q ^ w =
        Q ^ 2 * Q ^ (41 * (d + 1)) * Q ^ (6 * (d + 1)) * Q ^ 29 * Q ^ (36 * d) := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, hw]; congr 1; ring
    rw [hY, e]
    apply mul_le_mul_of_nonneg_right _ hε₀pos.le
    have hB0 : 0 ≤ (h * Nr ^ 7 + Nr ^ 18 + 1) * Nr ^ 11 * h ^ 5 := by positivity
    exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul b8 bn' (by positivity) (by positivity))
      bq (by positivity) (by positivity)) bU (by positivity) (by positivity)) bB'
      (by positivity) (by positivity)
  have hlt : Q ^ w * ε₀ < 1 := by
    have h1 : Real.exp (5 * Nr / 16) * ε₀ = 1 := by
      rw [hε₀, ← Real.exp_add]; simp
    calc Q ^ w * ε₀ < Real.exp (5 * Nr / 16) * ε₀ :=
          mul_lt_mul_of_pos_right hbig hε₀pos
      _ = 1 := h1
  linarith

/-! ## Section 15: the transcendence engine -/

/-- **Stage-1 engine (unconditional reduction).** If the multiplicity estimate holds on the scale
`(N¹⁸, N⁷, N¹⁸, N¹¹)` for the data `(a, b, γ, τ)`, then the six numbers
`γ, e^a, e^b, e^{aτ}, e^{bτ}, e^{γτ}` are not all algebraic.

Proof: choose `D₁ = N⁷`, `D₀ = T = N¹⁸`, `S = N¹¹`, `A = N¹⁹`. The zero estimate gives a non-zero
`L × L` minor `Δ` of the interpolation matrix (`L = (D₀+1)(D₁+1)³`); Liouville's inequality
bounds `|Δ|` from below, Laurent's interpolation-determinant estimate (in the decoupled
coordinates `(u, ζ)`) bounds it from above, and the two are incompatible for large `N`. -/
theorem not_forall_isAlgebraic_gens_of_zeroEstimateOnScale (a b γ τ : ℂ)
    (hZE : GaGm3ZeroEstimateOnScale a b γ τ) : ¬ ∀ r, IsAlgebraic ℚ (gens a b γ τ r) := by
  classical
  intro hg
  obtain ⟨q, h, d, hq1, hh1, hL⟩ := exists_liouville_package (gens a b γ τ) hg
  obtain ⟨N₁, hN₁⟩ := hZE
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = 83 * d + 78 := ⟨_, rfl⟩
  obtain ⟨N, hN₀, hbig⟩ := exists_nat_pow_lt_exp ((q : ℝ) * h) w
    (max 4 (max N₁ (Nat.ceil (8 * ((‖a‖ + ‖b‖ + ‖γ‖) * (1 + ‖τ‖))))))
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN₀
  have hNN₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN₀
  have hNc : 8 * ((‖a‖ + ‖b‖ + ‖γ‖) * (1 + ‖τ‖)) ≤ (N : ℝ) := by
    have h1 : Nat.ceil (8 * ((‖a‖ + ‖b‖ + ‖γ‖) * (1 + ‖τ‖))) ≤ N :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hN₀
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  obtain ⟨c1, c2, c3⟩ := params_card_bounds hN4
  have hS : 1 ≤ N ^ 11 := Nat.one_le_pow _ _ (by omega)
  -- the zero estimate gives a non-zero minor
  have hM := rows_independent_of_zeroEstimate a b γ τ (hN₁ N hNN₁)
  obtain ⟨e, he⟩ := exists_minor_det_ne_zero
    (Matrix.of fun (x : Idx (N ^ 18) (N ^ 7)) (μ : Fin (N ^ 18) × Fin (N ^ 11) × Fin (N ^ 11)) =>
      algEntry (gens a b γ τ) x.1 x.2.1 x.2.2.1 x.2.2.2 μ.1 μ.2.1 μ.2.2) hM
  have he' : (Matrix.of fun (x y : Idx (N ^ 18) (N ^ 7)) =>
      algEntry (gens a b γ τ) (x.1 : ℕ) (x.2.1 : ℕ) (x.2.2.1 : ℕ) (x.2.2.2 : ℕ)
        ((e y).1 : ℕ) ((e y).2.1 : ℕ) ((e y).2.2 : ℕ)).det ≠ 0 := he
  have hri : ∀ x : Idx (N ^ 18) (N ^ 7), (x.1 : ℕ) ≤ N ^ 18 := fun x => Nat.lt_succ_iff.mp x.1.2
  have hrl : ∀ x : Idx (N ^ 18) (N ^ 7), (x.2.1 : ℕ) ≤ N ^ 7 := fun x =>
    Nat.lt_succ_iff.mp x.2.1.2
  have hrm : ∀ x : Idx (N ^ 18) (N ^ 7), (x.2.2.1 : ℕ) ≤ N ^ 7 := fun x =>
    Nat.lt_succ_iff.mp x.2.2.1.2
  have hrj : ∀ x : Idx (N ^ 18) (N ^ 7), (x.2.2.2 : ℕ) ≤ N ^ 7 := fun x =>
    Nat.lt_succ_iff.mp x.2.2.2.2
  have hct : ∀ y : Idx (N ^ 18) (N ^ 7), ((e y).1 : ℕ) < N ^ 18 := fun y => (e y).1.2
  have hck₁ : ∀ y : Idx (N ^ 18) (N ^ 7), ((e y).2.1 : ℕ) < N ^ 11 := fun y => (e y).2.1.2
  have hck₂ : ∀ y : Idx (N ^ 18) (N ^ 7), ((e y).2.2 : ℕ) < N ^ 11 := fun y => (e y).2.2.2
  -- Liouville
  have hliou := hL (n := Idx (N ^ 18) (N ^ 7)) (D₀ := N ^ 18) (D₁ := N ^ 7) (T := N ^ 18)
    (S := N ^ 11) hS _ _ _ _ _ _ _ hri hrl hrm hrj hct hck₁ hck₂ he'
  -- analytic
  have hA : 8 * ((‖a‖ + ‖b‖ + ‖γ‖) * ((N ^ 7 : ℕ) : ℝ) * (((N ^ 11 : ℕ) : ℝ) * (1 + ‖τ‖))) ≤
      ((N ^ 19 : ℕ) : ℝ) := by
    push_cast
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    calc 8 * ((‖a‖ + ‖b‖ + ‖γ‖) * (N : ℝ) ^ 7 * ((N : ℝ) ^ 11 * (1 + ‖τ‖)))
        = 8 * ((‖a‖ + ‖b‖ + ‖γ‖) * (1 + ‖τ‖)) * (N : ℝ) ^ 18 := by ring
      _ ≤ (N : ℝ) * (N : ℝ) ^ 18 := mul_le_mul_of_nonneg_right hNc (by positivity)
      _ = (N : ℝ) ^ 19 := by ring
  have hJ : 2 * ((N ^ 18 + N ^ 19) * N ^ 19) ≤ Fintype.card (Idx (N ^ 18) (N ^ 7)) := by
    rw [card_Idx]; exact c1
  have hana := norm_det_entry_le a b γ τ (D₀ := N ^ 18) (D₁ := N ^ 7) (T := N ^ 18)
    (S := N ^ 11) (A := N ^ 19) hS hA
    (fun x : Idx (N ^ 18) (N ^ 7) => (x.1 : ℕ)) (fun x => (x.2.1 : ℕ)) (fun x => (x.2.2.1 : ℕ))
    (fun x => (x.2.2.2 : ℕ)) (fun y => ((e y).1 : ℕ)) (fun y => ((e y).2.1 : ℕ))
    (fun y => ((e y).2.2 : ℕ)) hri hrl hrm hrj hct hck₁ hck₂ hJ
  have hn1 : 1 ≤ Fintype.card (Idx (N ^ 18) (N ^ 7)) := by rw [card_Idx]; exact c3
  have hn : Fintype.card (Idx (N ^ 18) (N ^ 7)) ≤ 16 * N ^ 39 := by rw [card_Idx]; exact c2
  have hh0 : (0 : ℝ) ≤ h := by linarith
  rw [pow_mul] at hliou
  have hcomb := one_le_of_liouville_of_analytic (d := d) hn1 (by positivity) (by positivity)
    (by positivity) (Real.exp_pos _).le hliou hana
  exact param_contradiction hq1 hh1 hN4 hw hbig hn1 hn hcomb

/-- The engine from the general form of the multiplicity estimate. -/
theorem not_forall_isAlgebraic_gens_of_zeroEstimate (a b γ τ : ℂ)
    (hZE : GaGm3ZeroEstimate a b γ τ) : ¬ ∀ r, IsAlgebraic ℚ (gens a b γ τ r) :=
  not_forall_isAlgebraic_gens_of_zeroEstimateOnScale a b γ τ hZE.onScale

/-! ## Section 16: non-degeneracy of the data (lattice rank and subgroup obstructions) -/

theorem isAlgebraic_exp_zpow {z : ℂ} (hz : IsAlgebraic ℚ (Complex.exp z)) (n : ℤ) :
    IsAlgebraic ℚ (Complex.exp z ^ n) := by
  cases n with
  | ofNat k => simpa using hz.pow k
  | negSucc k =>
    rw [zpow_negSucc]
    exact (hz.pow (k + 1)).inv

/-- `{z | e^z is algebraic}` is a `ℚ`-subspace of `ℂ`. -/
def algExpSubmodule : Submodule ℚ ℂ where
  carrier := {z | IsAlgebraic ℚ (Complex.exp z)}
  add_mem' := by
    intro z w hz hw
    change IsAlgebraic ℚ (Complex.exp (z + w))
    rw [Complex.exp_add]
    exact IsAlgebraic.mul hz hw
  zero_mem' := by
    change IsAlgebraic ℚ (Complex.exp 0)
    rw [Complex.exp_zero]
    exact isAlgebraic_one
  smul_mem' := by
    intro c z hz
    change IsAlgebraic ℚ (Complex.exp (c • z))
    apply IsAlgebraic.of_pow c.den_pos
    have h1 : Complex.exp (c • z) ^ c.den = Complex.exp z ^ c.num := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul]
      congr 1
      rw [Rat.smul_def, ← mul_assoc]
      congr 1
      have h2 : ((c.den : ℚ) : ℂ) * ((c : ℚ) : ℂ) = ((c.num : ℚ) : ℂ) := by
        rw [← Rat.cast_mul, mul_comm, Rat.mul_den_eq_num]
      simpa using h2
    rw [h1]
    exact isAlgebraic_exp_zpow hz _

theorem mem_algExpSubmodule {z : ℂ} : z ∈ algExpSubmodule ↔ IsAlgebraic ℚ (Complex.exp z) :=
  Iff.rfl

/-- **Catch 2 (Hermite–Lindemann eliminates the degenerate subgroup).** If `a, b` are
`ℚ`-linearly independent with `e^a, e^b` algebraic and `γ ≠ 0` is algebraic, then `a, b, γ`
are `ℚ`-linearly independent: a relation `n₁ a + n₂ b + n₃ γ = 0` with `n₃ ≠ 0` would make
`e^{n₃ γ}` algebraic. -/
theorem linearIndependent_triple_of_isAlgebraic_exp {a b γ : ℂ}
    (hab : LinearIndependent ℚ ![a, b]) (ha : IsAlgebraic ℚ (Complex.exp a))
    (hb : IsAlgebraic ℚ (Complex.exp b)) (hγ : IsAlgebraic ℚ γ) (hγ0 : γ ≠ 0) :
    LinearIndependent ℚ ![a, b, γ] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hc
  have hc2 : c 2 = 0 := by
    by_contra hne
    have hmem : c 2 • γ ∈ algExpSubmodule := by
      have h1 : c 2 • γ = -(c 0 • a + c 1 • b) := eq_neg_of_add_eq_zero_right hc
      rw [h1]
      exact algExpSubmodule.neg_mem (algExpSubmodule.add_mem
        (algExpSubmodule.smul_mem _ ha) (algExpSubmodule.smul_mem _ hb))
    have halg : IsAlgebraic ℚ (c 2 • γ) := by
      rw [Rat.smul_def]
      exact (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (c 2)).mul hγ
    exact PiTower.transcendental_exp_of_isAlgebraic_ne_zero halg (smul_ne_zero hne hγ0) hmem
  have h01 : c 0 • a + c 1 • b = 0 := by simpa [hc2] using hc
  have h := (LinearIndependent.pair_iff.mp hab) (c 0) (c 1) h01
  intro i
  fin_cases i
  · exact h.1
  · exact h.2
  · exact hc2

/-- No integer character relation: `n₁ a + n₂ b + n₃ γ ≠ 0` for `(n₁, n₂, n₃) ≠ 0`. -/
theorem int_combination_ne_zero {a b γ : ℂ} (h3 : LinearIndependent ℚ ![a, b, γ])
    {n₁ n₂ n₃ : ℤ} (hn : n₁ ≠ 0 ∨ n₂ ≠ 0 ∨ n₃ ≠ 0) :
    (n₁ : ℂ) * a + (n₂ : ℂ) * b + (n₃ : ℂ) * γ ≠ 0 := by
  intro h
  rw [Fintype.linearIndependent_iff] at h3
  have h0 := h3 ![(n₁ : ℚ), (n₂ : ℚ), (n₃ : ℚ)] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Rat.smul_def]
    push_cast
    exact h)
  have e0 := h0 0
  have e1 := h0 1
  have e2 := h0 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2
  rcases hn with hn | hn | hn
  · exact hn (by exact_mod_cast e0)
  · exact hn (by exact_mod_cast e1)
  · exact hn (by exact_mod_cast e2)

/-- The `(D₁+1)³` frequencies `a l + b m + γ j` are pairwise distinct. -/
theorem omega_injective {a b γ : ℂ} (h3 : LinearIndependent ℚ ![a, b, γ]) {l m j l' m' j' : ℤ}
    (h : a * (l : ℂ) + b * (m : ℂ) + γ * (j : ℂ) = a * (l' : ℂ) + b * (m' : ℂ) + γ * (j' : ℂ)) :
    l = l' ∧ m = m' ∧ j = j' := by
  by_contra hne
  have hn : l - l' ≠ 0 ∨ m - m' ≠ 0 ∨ j - j' ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne ⟨by omega, by omega, by omega⟩
  refine int_combination_ne_zero h3 hn ?_
  push_cast
  linear_combination h

/-- The lattice `Γ = ℤ (1, 0) + ℤ (0, τ)` has rank `2` and meets the line `ℂ · W`, `W = (1, -1)`,
only in `0`: `k₁ + k₂ τ ≠ 0` for `(k₁, k₂) ≠ 0`. -/
theorem lattice_sum_ne_zero {τ : ℂ} (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ)) {k₁ k₂ : ℤ}
    (hk : k₁ ≠ 0 ∨ k₂ ≠ 0) : (k₁ : ℂ) + (k₂ : ℂ) * τ ≠ 0 := by
  intro h
  by_cases h2 : k₂ = 0
  · subst h2
    rcases hk with hk | hk
    · apply hk
      have : (k₁ : ℂ) = 0 := by simpa using h
      exact_mod_cast this
    · exact hk rfl
  · apply hτ
    refine ⟨-(k₁ : ℚ) / (k₂ : ℚ), ?_⟩
    have hk2 : (k₂ : ℂ) ≠ 0 := by exact_mod_cast h2
    push_cast
    field_simp
    linear_combination h

/-- The lattice points `φ(k₁, k₂ τ)` are pairwise distinct: `Γ → 𝔾_a × 𝔾_m³` is injective. -/
theorem gridPoint_injective {a b γ τ : ℂ} (hab : LinearIndependent ℚ ![a, b]) (hτ0 : τ ≠ 0)
    {k₁ k₂ k₁' k₂' : ℕ} (h : gridPoint a b γ τ k₁ k₂ = gridPoint a b γ τ k₁' k₂') :
    k₁ = k₁' ∧ k₂ = k₂' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [gridPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  have hk1 : k₁ = k₁' := by exact_mod_cast h0
  refine ⟨hk1, ?_⟩
  subst hk1
  by_contra hk2
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1
  obtain ⟨n', hn'⟩ := Complex.exp_eq_exp_iff_exists_int.mp h2
  have hκ : ((k₂ : ℂ) - (k₂' : ℂ)) * τ ≠ 0 := by
    refine mul_ne_zero ?_ hτ0
    intro h3
    apply hk2
    have : (k₂ : ℂ) = (k₂' : ℂ) := sub_eq_zero.mp h3
    exact_mod_cast this
  have ea : a * (((k₂ : ℂ) - (k₂' : ℂ)) * τ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    linear_combination hn
  have eb : b * (((k₂ : ℂ) - (k₂' : ℂ)) * τ) = (n' : ℂ) * (2 * Real.pi * Complex.I) := by
    linear_combination hn'
  have hrel : ((n' : ℂ) * a - (n : ℂ) * b) * (((k₂ : ℂ) - (k₂' : ℂ)) * τ) = 0 := by
    linear_combination (n' : ℂ) * ea - (n : ℂ) * eb
  have hrel' : (n' : ℂ) * a - (n : ℂ) * b = 0 := (mul_eq_zero.mp hrel).resolve_right hκ
  have hpair := (LinearIndependent.pair_iff.mp hab) (n' : ℚ) (-(n : ℚ)) (by
    simp only [Rat.smul_def]
    push_cast
    linear_combination hrel')
  have hn0 : n = 0 := by
    have : (n : ℚ) = 0 := by linarith [hpair.2]
    exact_mod_cast this
  rw [hn0] at ea
  have ha0 : a = 0 := by
    have : a * (((k₂ : ℂ) - (k₂' : ℂ)) * τ) = 0 := by simpa using ea
    exact (mul_eq_zero.mp this).resolve_right hκ
  exact (by simpa using hab.ne_zero 0 : a ≠ 0) ha0

/-- **No rank drop modulo a one-dimensional subtorus.** Let `n, n'` be two non-proportional
characters of `𝔾_m³` (they cut out a one-dimensional subtorus `H`). For `k₂ ≠ 0` the point
`φ(0, k₂ τ)` is not in `{0} × H`: the two characters do not both take the value `1` on it.
Together with the `𝔾_a`-coordinate `k₁` this says that `Γ` still has rank `2` modulo
`{0} × H`, which is the sole potentially degenerate case of the zero estimate. -/
theorem lattice_rank_two_mod_subtorus {a b γ τ : ℂ} (h3 : LinearIndependent ℚ ![a, b, γ])
    (hτ0 : τ ≠ 0) {n n' : Fin 3 → ℤ} (hnn' : ∀ r r' : ℤ, r • n = r' • n' → r = 0 ∧ r' = 0)
    {k₂ : ℤ} (hk₂ : k₂ ≠ 0) :
    ¬ (Complex.exp ((k₂ : ℂ) * τ * ((n 0 : ℂ) * a + (n 1 : ℂ) * b + (n 2 : ℂ) * γ)) = 1 ∧
      Complex.exp ((k₂ : ℂ) * τ * ((n' 0 : ℂ) * a + (n' 1 : ℂ) * b + (n' 2 : ℂ) * γ)) = 1) := by
  rintro ⟨h1, h2⟩
  obtain ⟨r, hr⟩ := Complex.exp_eq_one_iff.mp h1
  obtain ⟨r', hr'⟩ := Complex.exp_eq_one_iff.mp h2
  have hkτ : (k₂ : ℂ) * τ ≠ 0 := mul_ne_zero (by exact_mod_cast hk₂) hτ0
  have hrel : (k₂ : ℂ) * τ * ((((r' * n 0 - r * n' 0 : ℤ) : ℂ)) * a +
      ((r' * n 1 - r * n' 1 : ℤ) : ℂ) * b + ((r' * n 2 - r * n' 2 : ℤ) : ℂ) * γ) = 0 := by
    push_cast
    linear_combination (r' : ℂ) * hr - (r : ℂ) * hr'
  have hrel' := (mul_eq_zero.mp hrel).resolve_left hkτ
  have hzero : r' * n 0 - r * n' 0 = 0 ∧ r' * n 1 - r * n' 1 = 0 ∧ r' * n 2 - r * n' 2 = 0 := by
    by_contra hne
    refine int_combination_ne_zero h3 ?_ hrel'
    by_contra hall
    push Not at hall
    exact hne hall
  have hprop : r' • n = r • n' := by
    have key : ∀ i : Fin 3, r' * n i - r * n' i = 0 := by
      intro i
      fin_cases i
      · exact hzero.1
      · exact hzero.2.1
      · exact hzero.2.2
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith [key i]
  obtain ⟨hr'0, hr0⟩ := hnn' r' r hprop
  rw [hr0] at hr
  have hν : (n 0 : ℂ) * a + (n 1 : ℂ) * b + (n 2 : ℂ) * γ = 0 := by
    have : (k₂ : ℂ) * τ * ((n 0 : ℂ) * a + (n 1 : ℂ) * b + (n 2 : ℂ) * γ) = 0 := by
      simpa using hr
    exact (mul_eq_zero.mp this).resolve_left hkτ
  have hn0 : n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0 := by
    by_contra hne
    refine int_combination_ne_zero h3 ?_ hν
    by_contra hall
    push Not at hall
    exact hne hall
  have hn : n = 0 := by
    funext i
    fin_cases i
    · exact hn0.1
    · exact hn0.2.1
    · exact hn0.2.2
  have := hnn' 1 0 (by rw [hn]; simp)
  exact one_ne_zero this.1

/-! ## Section 17: `D_W` on characters (Lie-algebra avoidance) -/

theorem monom4_ne_zero (i l m j : ℕ) : monom4 i l m j ≠ 0 := by
  rw [monom4_eq_monomial]
  intro h
  exact one_ne_zero (MvPolynomial.monomial_eq_zero.mp h)

/-- Characters `X₁ˡ X₂ᵐ X₃ʲ` of `𝔾_m³` are eigenvectors of `D_W` with eigenvalue `-γ j`. -/
theorem dW_character (γ : ℂ) (l m j : ℕ) :
    dW γ (monom4 0 l m j) = -(γ * (j : ℂ)) • monom4 0 l m j := by
  rw [dW_monom4]
  simp

/-- `W` lies in the Lie algebra of the kernel of the character `X₁ˡ X₂ᵐ X₃ʲ` exactly when
`j = 0` (as `γ ≠ 0`). -/
theorem dW_character_eq_zero_iff {γ : ℂ} (hγ0 : γ ≠ 0) (l m j : ℕ) :
    dW γ (monom4 0 l m j) = 0 ↔ j = 0 := by
  rw [dW_character, smul_eq_zero]
  constructor
  · rintro (h | h)
    · have h1 : γ * (j : ℂ) = 0 := neg_eq_zero.mp h
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hγ0
      · exact_mod_cast h2
    · exact absurd h (monom4_ne_zero _ _ _ _)
  · intro h
    left
    simp [h]

/-! ## Section 18: Five Exponentials from the zero estimate -/

/-- **Pointwise reduction.** For given data, the Five Exponentials disjunction follows from the
multiplicity estimate (minimal form) for the single quadruple `(x₁ y₁, x₁ y₂, γ, x₂/x₁)`. -/
theorem five_exponentials_of_zeroEstimateOnScale_at {x₁ x₂ y₁ y₂ γ : ℂ} (hx₁ : x₁ ≠ 0)
    (hγ : IsAlgebraic ℚ γ) (hZE : GaGm3ZeroEstimateOnScale (x₁ * y₁) (x₁ * y₂) γ (x₂ / x₁)) :
    Transcendental ℚ (Complex.exp (x₁ * y₁)) ∨ Transcendental ℚ (Complex.exp (x₁ * y₂)) ∨
      Transcendental ℚ (Complex.exp (x₂ * y₁)) ∨ Transcendental ℚ (Complex.exp (x₂ * y₂)) ∨
      Transcendental ℚ (Complex.exp (γ * x₂ / x₁)) := by
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨h11, h12, h21, h22, h5⟩ := hcon
  refine not_forall_isAlgebraic_gens_of_zeroEstimateOnScale _ _ _ _ hZE ?_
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

/-- Pointwise reduction from the general form of the multiplicity estimate. -/
theorem five_exponentials_of_zeroEstimate_at {x₁ x₂ y₁ y₂ γ : ℂ} (hx₁ : x₁ ≠ 0)
    (hγ : IsAlgebraic ℚ γ) (hZE : GaGm3ZeroEstimate (x₁ * y₁) (x₁ * y₂) γ (x₂ / x₁)) :
    Transcendental ℚ (Complex.exp (x₁ * y₁)) ∨ Transcendental ℚ (Complex.exp (x₁ * y₂)) ∨
      Transcendental ℚ (Complex.exp (x₂ * y₁)) ∨ Transcendental ℚ (Complex.exp (x₂ * y₂)) ∨
      Transcendental ℚ (Complex.exp (γ * x₂ / x₁)) :=
  five_exponentials_of_zeroEstimateOnScale_at hx₁ hγ hZE.onScale

theorem linearIndependent_mul_left {x y₁ y₂ : ℂ} (hx : x ≠ 0)
    (hy : LinearIndependent ℚ ![y₁, y₂]) : LinearIndependent ℚ ![x * y₁, x * y₂] := by
  rw [LinearIndependent.pair_iff] at hy ⊢
  intro s t h
  apply hy s t
  have h1 : x * (s • y₁ + t • y₂) = 0 := by
    rw [mul_add, mul_smul_comm, mul_smul_comm]; exact h
  exact (mul_eq_zero.mp h1).resolve_left hx

/-- **Main theorem of Stage 1 (`restatement (conditional)`).** The pre-registered target
`T_R5_five_exponentials` (Waldschmidt's Five Exponentials Theorem) follows from the Stage-2
multiplicity estimate on `𝔾_a × 𝔾_m³`, in its minimal form (the scale
`(N¹⁸, N⁷, N¹⁸, N¹¹)`). The non-degeneracy hypotheses of the estimate are discharged here:
`τ = x₂/x₁ ∉ ℚ` by independence of `x`, and `(x₁y₁, x₁y₂, γ)` independent by
Hermite–Lindemann. -/
theorem five_exponentials_of_zeroEstimateOnScale (hZ : GaGm3ZeroEstimateOnScaleStatement) :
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
  exact hcon (five_exponentials_of_zeroEstimateOnScale_at hx₁ hγ (hZ _ _ _ _ h3 hτ))

/-- `T_R5_five_exponentials` from the general form of the Stage-2 multiplicity estimate
(`restatement (conditional)`). -/
theorem five_exponentials_of_zeroEstimate (hZ : GaGm3ZeroEstimateStatement) :
    PiTower.FrozenRound5.T_R5_five_exponentials :=
  five_exponentials_of_zeroEstimateOnScale hZ.toOnScaleStatement

/-- **Pinpoint pure-`π` payoff (`restatement (conditional)`).** One instance of the multiplicity
estimate (minimal form), for the explicit quadruple `(π log π, π² log π, i, π)`, already implies
that one of
`π^π`, `π^{π²}`, `π^{π³}` is transcendental. -/
theorem pi_three_value_of_zeroEstimateOnScale_at
    (hZE : GaGm3ZeroEstimateOnScale ((Real.pi * Real.log Real.pi : ℝ) : ℂ)
      ((Real.pi ^ 2 * Real.log Real.pi : ℝ) : ℂ) Complex.I (Real.pi : ℂ)) :
    Transcendental ℚ (Real.pi ^ Real.pi) ∨ Transcendental ℚ (Real.pi ^ (Real.pi ^ 2)) ∨
      Transcendental ℚ (Real.pi ^ (Real.pi ^ 3)) := by
  have hI : IsAlgebraic ℚ Complex.I := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · exact Polynomial.X_pow_add_C_ne_zero (by norm_num) 1
    · simp
  have hZE' : GaGm3ZeroEstimateOnScale ((1 : ℂ) * ((Real.pi * Real.log Real.pi : ℝ) : ℂ))
      ((1 : ℂ) * ((Real.pi ^ 2 * Real.log Real.pi : ℝ) : ℂ)) Complex.I
      ((Real.pi : ℂ) / 1) := by
    rw [one_mul, one_mul, div_one]; exact hZE
  have h5 := five_exponentials_of_zeroEstimateOnScale_at (x₁ := 1) (x₂ := (Real.pi : ℂ))
    (y₁ := ((Real.pi * Real.log Real.pi : ℝ) : ℂ))
    (y₂ := ((Real.pi ^ 2 * Real.log Real.pi : ℝ) : ℂ)) one_ne_zero hI hZE'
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

/-- The pinpoint pure-`π` payoff from the general form of the estimate at
`(π log π, π² log π, i, π)`. -/
theorem pi_three_value_of_zeroEstimate_at
    (hZE : GaGm3ZeroEstimate ((Real.pi * Real.log Real.pi : ℝ) : ℂ)
      ((Real.pi ^ 2 * Real.log Real.pi : ℝ) : ℂ) Complex.I (Real.pi : ℂ)) :
    Transcendental ℚ (Real.pi ^ Real.pi) ∨ Transcendental ℚ (Real.pi ^ (Real.pi ^ 2)) ∨
      Transcendental ℚ (Real.pi ^ (Real.pi ^ 3)) :=
  pi_three_value_of_zeroEstimateOnScale_at hZE.onScale

/-- The explicit quadruple `(π log π, π² log π, i, π)` is non-degenerate. Only the
Hermite–Lindemann transcendence of `π` (`PiTower.transcendental_pi_of_hermite_lindemann`) is
used, not Mathlib's `irrational_pi`. -/
theorem pi_data_nondegenerate :
    LinearIndependent ℚ ![((Real.pi * Real.log Real.pi : ℝ) : ℂ),
        ((Real.pi ^ 2 * Real.log Real.pi : ℝ) : ℂ), Complex.I] ∧
      ¬ ∃ q : ℚ, (Real.pi : ℂ) = (q : ℂ) := by
  have hπirr : ∀ q : ℚ, Real.pi ≠ (q : ℝ) := by
    intro q hq
    apply PiTower.transcendental_pi_of_hermite_lindemann
    rw [hq]
    exact isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q
  have hL : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Rat.smul_def] at hc
    have hc' : (((c 0 : ℝ) * (Real.pi * Real.log Real.pi) +
        (c 1 : ℝ) * (Real.pi ^ 2 * Real.log Real.pi) : ℝ) : ℂ) +
        (((c 2 : ℚ) : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast
      push_cast at hc
      linear_combination hc
    have hre := congrArg Complex.re hc'
    have him := congrArg Complex.im hc'
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      add_zero, zero_add, Complex.zero_re, Complex.zero_im] at hre him
    have hc2 : c 2 = 0 := by exact_mod_cast him
    have h1 : (c 0 : ℝ) + (c 1 : ℝ) * Real.pi = 0 := by
      have hne : Real.pi * Real.log Real.pi ≠ 0 := (mul_pos Real.pi_pos hL).ne'
      have h2 : ((c 0 : ℝ) + (c 1 : ℝ) * Real.pi) * (Real.pi * Real.log Real.pi) = 0 := by
        linear_combination hre
      exact (mul_eq_zero.mp h2).resolve_right hne
    have hc1 : c 1 = 0 := by
      by_contra hne
      have hne' : (c 1 : ℝ) ≠ 0 := by exact_mod_cast hne
      refine hπirr (-(c 0) / c 1) ?_
      push_cast
      field_simp
      linarith
    have hc0 : c 0 = 0 := by
      have : (c 0 : ℝ) = 0 := by rw [hc1] at h1; simpa using h1
      exact_mod_cast this
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  · rintro ⟨q, hq⟩
    exact hπirr q (by exact_mod_cast hq)

/-- The pure-`π` three-value disjunction from the minimal Stage-2 statement
(`restatement (conditional)`). -/
theorem pi_three_value_of_zeroEstimateOnScale (hZ : GaGm3ZeroEstimateOnScaleStatement) :
    Transcendental ℚ (Real.pi ^ Real.pi) ∨ Transcendental ℚ (Real.pi ^ (Real.pi ^ 2)) ∨
      Transcendental ℚ (Real.pi ^ (Real.pi ^ 3)) :=
  pi_three_value_of_zeroEstimateOnScale_at
    (hZ _ _ _ _ pi_data_nondegenerate.1 pi_data_nondegenerate.2)

/-- The pure-`π` three-value disjunction from the general Stage-2 statement. -/
theorem pi_three_value_of_zeroEstimate (hZ : GaGm3ZeroEstimateStatement) :
    Transcendental ℚ (Real.pi ^ Real.pi) ∨ Transcendental ℚ (Real.pi ^ (Real.pi ^ 2)) ∨
      Transcendental ℚ (Real.pi ^ (Real.pi ^ 3)) :=
  pi_three_value_of_zeroEstimateOnScale hZ.toOnScaleStatement

/-! ## Section 19: O3 hypothesis-necessity witnesses -/

/-- **O3 (the zero estimate needs non-degenerate data).** For `a = b = 0` the polynomial
`X₁ - 1` is non-zero, is killed by `D_W`, and vanishes at every lattice point, so the
multiplicity estimate fails (already in its minimal form) for every `γ, τ`: the hypothesis
`LinearIndependent ℚ ![a, b, γ]` of the Stage-2 statements cannot be dropped. -/
theorem not_gaGm3ZeroEstimateOnScale_zero_zero (γ τ : ℂ) :
    ¬ GaGm3ZeroEstimateOnScale 0 0 γ τ := by
  rintro ⟨N₀, hN₀⟩
  have hP0 : (MvPolynomial.X 1 + MvPolynomial.C (-1) : MvPolynomial (Fin 4) ℂ) ≠ 0 := by
    intro h
    have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 4 => (2 : ℂ))) h
    simp only [map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, map_zero] at h1
    norm_num at h1
  have hd : dW γ (MvPolynomial.X 1 + MvPolynomial.C (-1) : MvPolynomial (Fin 4) ℂ) = 0 := by
    have h0 : dW γ (MvPolynomial.C (-1) : MvPolynomial (Fin 4) ℂ) = 0 := by
      rw [← MvPolynomial.algebraMap_eq]; exact Derivation.map_algebraMap _ _
    rw [map_add, dW_X1, h0, add_zero]
  have h1 : 1 ≤ (max N₀ 1) ^ 7 := Nat.one_le_pow _ _ (lt_of_lt_of_le one_pos (le_max_right _ _))
  refine hP0 (hN₀ (max N₀ 1) (le_max_left _ _) _ ?_ ?_ ?_ ?_ ?_)
  · refine (MvPolynomial.degreeOf_add_le _ _ _).trans ?_
    simp [MvPolynomial.degreeOf_X]
  · refine (MvPolynomial.degreeOf_add_le _ _ _).trans ?_
    simpa using h1
  · refine (MvPolynomial.degreeOf_add_le _ _ _).trans ?_
    simp [MvPolynomial.degreeOf_X]
  · refine (MvPolynomial.degreeOf_add_le _ _ _).trans ?_
    simp [MvPolynomial.degreeOf_X]
  · intro t _ k₁ _ k₂ _
    rcases t with _ | t
    · simp [gridPoint]
    · rw [Function.iterate_succ_apply, hd, ← dWpow_apply, map_zero, map_zero]

/-- The general form of the multiplicity estimate also fails for `a = b = 0`. -/
theorem not_gaGm3ZeroEstimate_zero_zero (γ τ : ℂ) : ¬ GaGm3ZeroEstimate 0 0 γ τ :=
  fun h => not_gaGm3ZeroEstimateOnScale_zero_zero γ τ h.onScale

/-- **O3: `ℚ`-independence of `x` is necessary** for the Five Exponentials statement. For the
dependent pair `x = (1, 0)`, the independent pair `y = (log 2, 2πi)` and `γ = 1`, all five
numbers `e^{x₁y₁} = 2`, `e^{x₁y₂} = 1`, `e^{x₂y₁} = 1`, `e^{x₂y₂} = 1`, `e^{γx₂/x₁} = 1` are
algebraic. -/
theorem o3_five_exp_x_independence_necessary :
    ¬ LinearIndependent ℚ ![(1 : ℂ), 0] ∧
      LinearIndependent ℚ ![((Real.log 2 : ℝ) : ℂ), 2 * Real.pi * Complex.I] ∧
      IsAlgebraic ℚ (1 : ℂ) ∧ (1 : ℂ) ≠ 0 ∧
      IsAlgebraic ℚ (Complex.exp (1 * ((Real.log 2 : ℝ) : ℂ))) ∧
      IsAlgebraic ℚ (Complex.exp (1 * (2 * Real.pi * Complex.I))) ∧
      IsAlgebraic ℚ (Complex.exp (0 * ((Real.log 2 : ℝ) : ℂ))) ∧
      IsAlgebraic ℚ (Complex.exp (0 * (2 * Real.pi * Complex.I))) ∧
      IsAlgebraic ℚ (Complex.exp ((1 : ℂ) * 0 / 1)) := by
  have h := PiTower.FiveExponentialsTheorem.o3_x_independence_necessary
  refine ⟨fun hli => ?_, h.2.1, isAlgebraic_one, one_ne_zero, h.2.2.2.1, h.2.2.2.2.1, ?_, ?_, ?_⟩
  · simpa using hli.ne_zero 1
  · simpa using (isAlgebraic_one : IsAlgebraic ℚ (1 : ℂ))
  · simpa using (isAlgebraic_one : IsAlgebraic ℚ (1 : ℂ))
  · simpa using (isAlgebraic_one : IsAlgebraic ℚ (1 : ℂ))

/-- **O3: `ℚ`-independence of `y` is necessary** for the Five Exponentials statement. For the
independent pair `x = (1, 2πi)`, the dependent pair `y = (0, 0)` and `γ = 1`, all five numbers
equal `1`. (Whether `γ ≠ 0` or the algebraicity of `γ` can be dropped is open: a witness would
refute the four exponentials conjecture.) -/
theorem o3_five_exp_y_independence_necessary :
    LinearIndependent ℚ ![(1 : ℂ), 2 * Real.pi * Complex.I] ∧
      ¬ LinearIndependent ℚ ![(0 : ℂ), 0] ∧
      IsAlgebraic ℚ (1 : ℂ) ∧ (1 : ℂ) ≠ 0 ∧
      IsAlgebraic ℚ (Complex.exp ((1 : ℂ) * 0)) ∧
      IsAlgebraic ℚ (Complex.exp (2 * Real.pi * Complex.I * 0)) ∧
      IsAlgebraic ℚ (Complex.exp ((1 : ℂ) * (2 * Real.pi * Complex.I) / 1)) := by
  refine ⟨PiTower.FiveExponentialsTheorem.linIndep_one_of_not_rat ?_, fun hli => ?_,
    isAlgebraic_one, one_ne_zero, ?_, ?_, ?_⟩
  · rintro ⟨q, hq⟩
    have him := congrArg Complex.im hq
    simp [Real.pi_ne_zero] at him
  · simpa using hli.ne_zero 0
  · simpa using (isAlgebraic_one : IsAlgebraic ℚ (1 : ℂ))
  · simpa using (isAlgebraic_one : IsAlgebraic ℚ (1 : ℂ))
  · rw [one_mul, div_one, Complex.exp_two_pi_mul_I]
    exact isAlgebraic_one

/-! ## Section 20: obstruction subgroups are real (O3 for the Stage-2 statement) -/

/-- **Dimension-count obstruction.** If on a set `F` of monomials the matrix entries do not
depend on `k₂` (the lattice has dropped rank modulo the subgroup cut out by `F`) and
`T · S < #F`, then a non-zero polynomial supported on `F` satisfies all vanishing conditions:
the multiplicity estimate fails at `(D₀, D₁, T, S)`. -/
theorem not_zeroEstimateAt_of_collapse (a b γ τ : ℂ) {D₀ D₁ T S : ℕ} (F : Finset (Idx D₀ D₁))
    (hcol : ∀ x ∈ F, ∀ t k₁ k₂ : ℕ,
      algEntry (gens a b γ τ) x.1 x.2.1 x.2.2.1 x.2.2.2 t k₁ k₂ =
        algEntry (gens a b γ τ) x.1 x.2.1 x.2.2.1 x.2.2.2 t k₁ 0)
    (hcard : T * S < F.card) : ¬ GaGm3ZeroEstimateAt a b γ τ D₀ D₁ T S := by
  classical
  intro hZ
  let E : Idx D₀ D₁ → Fin T × Fin S → ℂ := fun x μ =>
    algEntry (gens a b γ τ) x.1 x.2.1 x.2.2.1 x.2.2.2 μ.1 μ.2 0
  let Φ : (Idx D₀ D₁ → ℂ) →ₗ[ℂ] (((Fin T × Fin S) ⊕ {y : Idx D₀ D₁ // y ∉ F}) → ℂ) :=
    LinearMap.pi (Sum.elim
      (fun μ => ∑ x : Idx D₀ D₁, E x μ • (LinearMap.proj x : (Idx D₀ D₁ → ℂ) →ₗ[ℂ] ℂ))
      (fun y => (LinearMap.proj y.1 : (Idx D₀ D₁ → ℂ) →ₗ[ℂ] ℂ)))
  have hΦl : ∀ (p : Idx D₀ D₁ → ℂ) (μ : Fin T × Fin S),
      Φ p (Sum.inl μ) = ∑ x : Idx D₀ D₁, E x μ * p x := by
    intro p μ
    simp [Φ, LinearMap.sum_apply]
  have hΦr : ∀ (p : Idx D₀ D₁ → ℂ) (y : {y : Idx D₀ D₁ // y ∉ F}),
      Φ p (Sum.inr y) = p y.1 := by
    intro p y
    simp [Φ]
  have hninj : ¬ Function.Injective Φ := by
    intro hinj
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    have hdom : Module.finrank ℂ (Idx D₀ D₁ → ℂ) = Fintype.card (Idx D₀ D₁) :=
      Module.finrank_fintype_fun_eq_card ℂ
    have hcod : Module.finrank ℂ (((Fin T × Fin S) ⊕ {y : Idx D₀ D₁ // y ∉ F}) → ℂ) =
        T * S + (Fintype.card (Idx D₀ D₁) - F.card) := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_subtype_compl,
        Fintype.card_coe]
      simp
    rw [hdom, hcod] at h1
    have h2 : F.card ≤ Fintype.card (Idx D₀ D₁) := Finset.card_le_univ F
    omega
  rw [injective_iff_map_eq_zero] at hninj
  push Not at hninj
  obtain ⟨p, hp0, hpne⟩ := hninj
  have hoff : ∀ y : Idx D₀ D₁, y ∉ F → p y = 0 := by
    intro y hy
    have := congrFun hp0 (Sum.inr ⟨y, hy⟩)
    rw [hΦr] at this
    simpa using this
  apply hpne
  apply rows_independent_of_zeroEstimate a b γ τ hZ
  intro μ
  have h1 := congrFun hp0 (Sum.inl (μ.1, μ.2.1))
  rw [hΦl] at h1
  simp only [Pi.zero_apply] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ F
  · rw [hcol x hx, mul_comm]
  · rw [hoff x hx, zero_mul, mul_zero]

/-- **O3: `τ ∉ ℚ` is necessary for the multiplicity estimate.** For `τ = 0` every matrix entry is
independent of `k₂`, so the estimate fails on the whole scale `(N¹⁸, N⁷, N¹⁸, N¹¹)`, for all
`a, b, γ`. -/
theorem not_gaGm3ZeroEstimateOnScale_tau_zero (a b γ : ℂ) :
    ¬ GaGm3ZeroEstimateOnScale a b γ 0 := by
  rintro ⟨N₀, hN₀⟩
  set N : ℕ := max N₀ 1 with hN
  have hN1 : 1 ≤ N := le_max_right _ _
  refine not_zeroEstimateAt_of_collapse a b γ 0 (D₀ := N ^ 18) (D₁ := N ^ 7) (T := N ^ 18)
    (S := N ^ 11) Finset.univ ?_ ?_ (hN₀ N (le_max_left _ _))
  · intro x _ t k₁ k₂
    simp [algEntry, gens]
  · rw [Finset.card_univ, card_Idx]
    have hpos : 0 < (N ^ 7 + 1) ^ 3 := by positivity
    calc N ^ 18 * N ^ 11 = N ^ 29 := by ring
      _ ≤ N ^ 39 := Nat.pow_le_pow_right hN1 (by norm_num)
      _ = N ^ 18 * (N ^ 7) ^ 3 := by ring
      _ ≤ N ^ 18 * (N ^ 7 + 1) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) 3)
      _ < (N ^ 18 + 1) * (N ^ 7 + 1) ^ 3 := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hpos

/-- **The degenerate subgroup of Catch 2 is a real obstruction.** If `γ = a + b` and
`e^{γτ} = 1`, the monomials `X₀ⁱ (X₁X₂)ˡ X₃ʲ` see only the first lattice coordinate `k₁`: the
lattice has rank `1` modulo the subgroup `{0} × H`, `H = {u₁ u₂ = 1, u₃ = 1}`. The multiplicity
estimate then fails as soon as `T S < (D₀+1)(D₁+1)²`. -/
theorem not_zeroEstimateAt_of_dependent_triple {a b γ τ : ℂ} (hsum : a + b = γ)
    (hβ : Complex.exp (γ * τ) = 1) {D₀ D₁ T S : ℕ} (hcard : T * S < (D₀ + 1) * (D₁ + 1) ^ 2) :
    ¬ GaGm3ZeroEstimateAt a b γ τ D₀ D₁ T S := by
  classical
  let f : Fin (D₀ + 1) × Fin (D₁ + 1) × Fin (D₁ + 1) → Idx D₀ D₁ :=
    fun y => (y.1, y.2.1, y.2.1, y.2.2)
  have hf : Function.Injective f := by
    intro y y' h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨h1, h2, -, h4⟩ := h
    exact Prod.ext h1 (Prod.ext h2 h4)
  refine not_zeroEstimateAt_of_collapse a b γ τ (Finset.univ.image f) ?_ ?_
  · intro x hx t k₁ k₂
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
    have h34 : Complex.exp (a * τ) * Complex.exp (b * τ) = 1 := by
      rw [← Complex.exp_add, ← add_mul, hsum, hβ]
    have h1 : Complex.exp (a * τ) ^ ((y.2.1 : ℕ) * k₂) * Complex.exp (b * τ) ^ ((y.2.1 : ℕ) * k₂) =
        1 := by
      rw [← mul_pow, h34, one_pow]
    simp only [algEntry, gens, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, f,
      hβ, one_pow, mul_one, mul_zero, pow_zero]
    rw [mul_assoc (Complex.exp a ^ _ * Complex.exp b ^ _), h1, mul_one]
  · rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc T * S < (D₀ + 1) * (D₁ + 1) ^ 2 := hcard
      _ = (D₀ + 1) * ((D₁ + 1) * (D₁ + 1)) := by ring

/-- On the scale `(N¹⁸, N⁷, N¹⁸, N¹¹)` the estimate fails whenever `γ = a + b`, `e^{γτ} = 1`. -/
theorem not_gaGm3ZeroEstimateOnScale_of_dependent_triple {a b γ τ : ℂ} (hsum : a + b = γ)
    (hβ : Complex.exp (γ * τ) = 1) : ¬ GaGm3ZeroEstimateOnScale a b γ τ := by
  rintro ⟨N₀, hN₀⟩
  have hN1 : 1 ≤ max N₀ 1 := le_max_right _ _
  refine not_zeroEstimateAt_of_dependent_triple hsum hβ ?_ (hN₀ (max N₀ 1) (le_max_left _ _))
  have hpos : 0 < ((max N₀ 1) ^ 7 + 1) ^ 2 := by positivity
  calc (max N₀ 1) ^ 18 * (max N₀ 1) ^ 11 = (max N₀ 1) ^ 29 := by ring
    _ ≤ (max N₀ 1) ^ 32 := Nat.pow_le_pow_right hN1 (by norm_num)
    _ = (max N₀ 1) ^ 18 * ((max N₀ 1) ^ 7) ^ 2 := by ring
    _ ≤ (max N₀ 1) ^ 18 * ((max N₀ 1) ^ 7 + 1) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) 2)
    _ < ((max N₀ 1) ^ 18 + 1) * ((max N₀ 1) ^ 7 + 1) ^ 2 :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hpos

/-- **O3: the Hermite–Lindemann input is necessary for the multiplicity estimate.** For
`a = √2`, `b = 1 - √2`, `γ = 1`, `τ = 2πi`: `a, b` are `ℚ`-independent, `τ ∉ ℚ` and `γ ≠ 0` is
algebraic, but `(a, b, γ)` is `ℚ`-dependent and the estimate fails on the engine's scale. So the
hypothesis `LinearIndependent ℚ ![a, b, γ]` of the Stage-2 statements cannot be weakened to
"`a, b` independent and `γ ≠ 0`". -/
theorem o3_hermite_lindemann_input_necessary :
    LinearIndependent ℚ ![((Real.sqrt 2 : ℝ) : ℂ), 1 - ((Real.sqrt 2 : ℝ) : ℂ)] ∧
      (¬ ∃ q : ℚ, (2 * Real.pi * Complex.I : ℂ) = (q : ℂ)) ∧
      IsAlgebraic ℚ (1 : ℂ) ∧ (1 : ℂ) ≠ 0 ∧
      ¬ LinearIndependent ℚ ![((Real.sqrt 2 : ℝ) : ℂ), 1 - ((Real.sqrt 2 : ℝ) : ℂ), 1] ∧
      ¬ GaGm3ZeroEstimateOnScale ((Real.sqrt 2 : ℝ) : ℂ) (1 - ((Real.sqrt 2 : ℝ) : ℂ)) 1
        (2 * Real.pi * Complex.I) := by
  refine ⟨?_, ?_, isAlgebraic_one, one_ne_zero, ?_, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t h
    simp only [Rat.smul_def] at h
    have hre : (s : ℝ) * Real.sqrt 2 + (t : ℝ) * (1 - Real.sqrt 2) = 0 := by
      have := congrArg Complex.re h
      simpa using this
    have hst : s = t := by
      by_contra hne
      have hne' : (s - t : ℚ) ≠ 0 := sub_ne_zero.mpr hne
      have hirr := (irrational_sqrt_two.ratCast_mul hne')
      refine hirr.ne_rat (-t) ?_
      push_cast
      linarith
    subst hst
    have ht : (s : ℝ) = 0 := by linarith
    have : s = 0 := by exact_mod_cast ht
    exact ⟨this, this⟩
  · rintro ⟨q, hq⟩
    have him := congrArg Complex.im hq
    simp [Real.pi_ne_zero] at him
  · intro h
    rw [Fintype.linearIndependent_iff] at h
    have h0 := h ![1, 1, -1] (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Rat.smul_def]
      push_cast
      ring) 0
    simp at h0
  · refine not_gaGm3ZeroEstimateOnScale_of_dependent_triple (by ring) ?_
    rw [one_mul, Complex.exp_two_pi_mul_I]

end PiTower.ZeroEstimateGaGm3TwoVar
