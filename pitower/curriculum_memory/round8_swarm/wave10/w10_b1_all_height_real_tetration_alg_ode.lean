/-
Copyright (c) 2026 PiTower Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Block
import PiTower.Verified.Round8AllHeightMinimalAlgOde

/-!
# Round 8 Wave 10 (`w10_b1_all_height_real_tetration_alg_ode`): Unconditional All-Height Exact Minimal Nonlinear Algebraic ODE Order of Direct Real Tetration `x ↦ PiTower.tetration x h`

Track B, proving unconditionally in Lean 4 (zero `sorry`, standard axioms
`{propext, Classical.choice, Quot.sound}` only) the exact all-height minimal nonlinear algebraic ODE
order of direct real tetration `x ↦ PiTower.tetration x h` on `Set.Ioi (1 : ℝ)` by transferring
from `PiTower.Round8AllHeightMinimalAlgOde` via the logarithmic change of variables `x = Real.exp s`:

1. **Predicate, Monotonicity & Phase-Transition Controls (`Section 1`):**
   - `SatisfiesAlgOdeOnIoi r f` on `Set.Ioi (1 : ℝ)`, characterization
     `satisfiesAlgOdeOnIoi_iff_not_algIndep`, and order monotonicity `satisfiesAlgOdeOnIoi_mono`.
   - `h = 0` (`y - 1 = 0`) and `h = 1` (`y - x = 0`) satisfy order-`0` algebraic ODEs on `(1, ∞)`.

2. **`x`-Chart Jet Polynomials `xJetPoly`, All-Height Upper Bound & Explicit `x ^ x` ODE (`Section 2`):**
   - `xJetPoly h k` satisfies `x ^ k * iteratedDeriv k (fun y => PiTower.tetration y h) x =
     eval (fun i => sScale i.1 (Real.log x)) (xJetPoly h k)` for `x > 0`.
   - Clearing powers of `x` via `scaleJetPoly` yields `satisfiesAlgOdeOnIoi_tetration_all_heights`:
     `∀ h ≥ 2, SatisfiesAlgOdeOnIoi h (fun x => PiTower.tetration x h)`.
   - Explicit order-`2` nonlinear algebraic ODE for `x ↦ x ^ x`:
     `x * (y * y'' - (y')^2) - y^2 = 0`.

3. **Stirling Triangular Relation, `clearXScale`, & Lower-Bound Reduction (`Section 3`):**
   - Signed Stirling numbers of the first kind `stirling1` give
     `xJetPoly h k = ∑ j ≤ k, C (stirling1 k j) * jetPoly h j`, so `jacMatrix (xOdeJetPolyPred h hh)`
     factors as `jacMatrix (f1OdeJetPolyPred h hh) * stirlingMat h` with `(stirlingMat h).det = 1`.
   - Clearing denominators via `clearXScale` reduces `¬ SatisfiesAlgOdeOnIoi (h - 1) (T h)` for
     `h ≥ 2` directly to `(jacMatrix (f1OdeJetPolyPred h hh)).det ≠ 0`.

4. **`DegLe` Algebra & Univariate `t`-Degree/Coefficient Recurrences (`Section 4`):**
   - Specializing at `(s = 0, f_1 = t, f_2 = ⋯ = f_h = 1)` over `Polynomial ℝ` (`evalT`,
     `evalPDerivT`) yields exact degree and leading-coefficient inductions (`E0`–`E2`, `D_j`, `D_0`).

5. **All-Height Jacobian Nonvanishing (`Section 5`):**
   - For `h = 2`, `(jacMatrix (f1OdeJetPolyPred 2 _)).det ≠ 0` at `xZeroOne 2`.
   - For all `h ≥ 3`, Leibniz expansion of `(jacF1Perm h _).det` shows
     `2 * (jacF1Perm h _).det.coeff 2 = -(∏_{k=0}^{h-2} k!) * ((h - 2) * (h - 1)!) ≠ 0`,
     hence `(jacMatrix (f1OdeJetPolyPred h _)).det ≠ 0` for every `h ≥ 2`.

6. **All-Height Minimal Order, Phase Transition & O3 Controls (`Section 6`):**
   - `satisfiesAlgOdeOnIoi_tetration_iff_of_two_le`: `∀ h ≥ 2, ∀ r, SatisfiesAlgOdeOnIoi r (T h) ↔ h ≤ r`.
   - `minimal_alg_ode_order_real_tetration_classification` and O3 / non-holonomic controls.
-/

namespace PiTower.Staging.W10B1RealTetrationAlgOde

open MvPolynomial Matrix Filter Topology
open PiTower.Round8MinimalAlgOdeOrder
open PiTower.Round8AllHeightMinimalAlgOde
open scoped Cardinal

/-! ## Section 1: `SatisfiesAlgOdeOnIoi`, Monotonicity, & `h = 0, 1` Phase-Transition Controls -/

/-- `f : ℝ → ℝ` satisfies a nontrivial algebraic ODE of order `r` over `ℝ` on `Set.Ioi (1 : ℝ)`
if there exists a nonzero multivariate polynomial `P ∈ ℝ[x, y_0, ..., y_r]` vanishing on
`(x, f(x), f'(x), ..., f^{(r)}(x))` for every `x > 1`. -/
def SatisfiesAlgOdeOnIoi (r : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin (r + 2)) ℝ, P ≠ 0 ∧
    ∀ x ∈ Set.Ioi (1 : ℝ), MvPolynomial.eval
      (fun i : Fin (r + 2) => if (i : ℕ) = 0 then x else iteratedDeriv ((i : ℕ) - 1) f x) P = 0

/-- Equivalence between `SatisfiesAlgOdeOnIoi r f` and algebraic dependence of the order-`r` jet
tuple restricted to `Set.Ioi (1 : ℝ)`. -/
theorem satisfiesAlgOdeOnIoi_iff_not_algIndep (r : ℕ) (f : ℝ → ℝ) :
    SatisfiesAlgOdeOnIoi r f ↔
      ¬ AlgebraicIndependent ℝ
        (fun (i : Fin (r + 2)) (x : Set.Ioi (1 : ℝ)) => odeJet r f i x.1) := by
  rw [algebraicIndependent_iff]
  push Not
  constructor
  · rintro ⟨P, hP0, hPeval⟩
    refine ⟨P, ?_, hP0⟩
    ext x
    rw [aeval_fun_apply_ring, Pi.zero_apply]
    exact hPeval x.1 x.2
  · rintro ⟨P, hPaeval, hP0⟩
    refine ⟨P, hP0, fun x hx => ?_⟩
    have hx' := congrFun hPaeval ⟨x, hx⟩
    rw [aeval_fun_apply_ring, Pi.zero_apply] at hx'
    exact hx'

/-- Monotonicity of `SatisfiesAlgOdeOnIoi` in the differential order `r`. -/
theorem satisfiesAlgOdeOnIoi_mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {f : ℝ → ℝ}
    (h : SatisfiesAlgOdeOnIoi r₁ f) : SatisfiesAlgOdeOnIoi r₂ f := by
  rw [satisfiesAlgOdeOnIoi_iff_not_algIndep] at h ⊢
  intro hind
  apply h
  have hcomp := hind.comp (Fin.castLE (Nat.add_le_add_right hr 2))
    (Fin.castLE_injective (Nat.add_le_add_right hr 2))
  have heq :
      (fun (i : Fin (r₂ + 2)) (x : Set.Ioi (1 : ℝ)) => odeJet r₂ f i x.1) ∘
          Fin.castLE (Nat.add_le_add_right hr 2) =
        fun (i : Fin (r₁ + 2)) (x : Set.Ioi (1 : ℝ)) => odeJet r₁ f i x.1 := by
    ext i x
    dsimp [Function.comp_def, odeJet]
  rwa [heq] at hcomp

/-- `h = 0` (`x ↦ 1`) satisfies the order-`0` algebraic ODE `y - 1 = 0` on `Set.Ioi (1 : ℝ)`. -/
theorem satisfiesAlgOdeOnIoi_tetration_zero :
    SatisfiesAlgOdeOnIoi 0 (fun x => PiTower.tetration x 0) := by
  refine ⟨X 1 - 1, ?_, fun x _ => ?_⟩
  · intro h0
    have h1 : eval ![0, 0] (X 1 - 1 : MvPolynomial (Fin 2) ℝ) = 0 := by rw [h0, map_zero]
    norm_num at h1
  · simp [iteratedDeriv_zero]

/-- `h = 1` (`x ↦ x`) satisfies the order-`0` algebraic ODE `y - x = 0` on `Set.Ioi (1 : ℝ)`. -/
theorem satisfiesAlgOdeOnIoi_tetration_one :
    SatisfiesAlgOdeOnIoi 0 (fun x => PiTower.tetration x 1) := by
  refine ⟨X 1 - X 0, ?_, fun x _ => ?_⟩
  · intro h0
    have h1 : eval ![0, 1] (X 1 - X 0 : MvPolynomial (Fin 2) ℝ) = 0 := by rw [h0, map_zero]
    norm_num at h1
  · simp [iteratedDeriv_zero]

/-- Combined order-`0` algebraic ODE witnesses for `h = 0` and `h = 1` on `Set.Ioi (1 : ℝ)`. -/
theorem satisfiesAlgOdeOnIoi_tetration_zero_one :
    SatisfiesAlgOdeOnIoi 0 (fun x => PiTower.tetration x 0) ∧
      SatisfiesAlgOdeOnIoi 0 (fun x => PiTower.tetration x 1) :=
  ⟨satisfiesAlgOdeOnIoi_tetration_zero, satisfiesAlgOdeOnIoi_tetration_one⟩

/-- For every `r : ℕ`, `x ↦ PiTower.tetration x 0` satisfies an order-`r` algebraic ODE on `(1, ∞)`. -/
theorem satisfiesAlgOdeOnIoi_tetration_zero_all (r : ℕ) :
    SatisfiesAlgOdeOnIoi r (fun x => PiTower.tetration x 0) :=
  satisfiesAlgOdeOnIoi_mono (Nat.zero_le r) satisfiesAlgOdeOnIoi_tetration_zero

/-- For every `r : ℕ`, `x ↦ PiTower.tetration x 1` satisfies an order-`r` algebraic ODE on `(1, ∞)`. -/
theorem satisfiesAlgOdeOnIoi_tetration_one_all (r : ℕ) :
    SatisfiesAlgOdeOnIoi r (fun x => PiTower.tetration x 1) :=
  satisfiesAlgOdeOnIoi_mono (Nat.zero_le r) satisfiesAlgOdeOnIoi_tetration_one

/-! ## Section 2: `x`-Chart Formal Jet `xJetPoly`, Change of Variable, All-Height Upper Bound, & Explicit `x ^ x` ODE -/

/-- `x`-chart formal jet polynomial `xJetPoly h k` in `MvPolynomial (Fin (h + 1)) ℝ`, representing
`x ^ k * (d/dx)^k (PiTower.tetration x h)` under `x = Real.exp s`. -/
noncomputable def xJetPoly (h : ℕ) : ℕ → MvPolynomial (Fin (h + 1)) ℝ
  | 0 => varTower h h
  | k + 1 => towerDerivation h (xJetPoly h k) - C (k : ℝ) * xJetPoly h k

@[simp]
theorem xJetPoly_zero (h : ℕ) : xJetPoly h 0 = varTower h h := rfl

@[simp]
theorem xJetPoly_succ (h k : ℕ) :
    xJetPoly h (k + 1) = towerDerivation h (xJetPoly h k) - C (k : ℝ) * xJetPoly h k := rfl

theorem hasDerivAt_inv_pow : ∀ (k : ℕ) {x : ℝ}, x ≠ 0 →
    HasDerivAt (fun y : ℝ => (y⁻¹) ^ k) (-(k : ℝ) * (x⁻¹) ^ (k + 1)) x
  | 0, x, _ => by
    simpa using hasDerivAt_const x (1 : ℝ)
  | k + 1, x, hx => by
    have ih := hasDerivAt_inv_pow k hx
    have hmul := ih.mul (hasDerivAt_inv hx)
    convert hmul using 1
    · funext y
      rw [pow_succ]
      rfl
    · rw [pow_succ, pow_succ]
      push_cast
      field_simp [hx]
      ring

/-- Exact logarithmic change-of-variable formula on `(0, ∞)`:
`(d/dx)^k (PiTower.tetration x h) = x^(-k) * eval (sScale · (Real.log x)) (xJetPoly h k)`. -/
theorem iteratedDeriv_tetration_eq_inv_pow_mul_eval_xJetPoly (h : ℕ) :
    ∀ (k : ℕ) {x : ℝ}, 0 < x →
      iteratedDeriv k (fun y : ℝ => PiTower.tetration y h) x =
        (x⁻¹) ^ k * eval (fun i : Fin (h + 1) => sScale i.1 (Real.log x)) (xJetPoly h k)
  | 0, x, hx => by
    rw [iteratedDeriv_zero, pow_zero, one_mul, xJetPoly_zero,
      eval_sScale_varTower h le_rfl (Real.log x), towerGen_log_eq_tetration h hx]
  | k + 1, x, hx => by
    rw [iteratedDeriv_succ]
    let g : ℝ → ℝ := fun y =>
      (y⁻¹) ^ k * eval (fun i : Fin (h + 1) => sScale i.1 (Real.log y)) (xJetPoly h k)
    have h1 : HasDerivAt (fun y : ℝ => (y⁻¹) ^ k) (-(k : ℝ) * (x⁻¹) ^ (k + 1)) x :=
      hasDerivAt_inv_pow k hx.ne'
    have h2 : HasDerivAt
        (fun y : ℝ => eval (fun i : Fin (h + 1) => sScale i.1 (Real.log y)) (xJetPoly h k))
        (eval (fun i : Fin (h + 1) => sScale i.1 (Real.log x)) (towerDerivation h (xJetPoly h k)) *
          x⁻¹) x := by
      exact HasDerivAt.comp x
        (hasDerivAt_eval_sScale h (xJetPoly h k) (Real.log x))
        (Real.hasDerivAt_log hx.ne')
    have hprod : HasDerivAt g
        ((x⁻¹) ^ (k + 1) *
          eval (fun i : Fin (h + 1) => sScale i.1 (Real.log x)) (xJetPoly h (k + 1))) x := by
      convert h1.mul h2 using 1
      rw [xJetPoly_succ, map_sub, map_mul, eval_C, pow_succ]
      ring
    have hev : g =ᶠ[nhds x] iteratedDeriv k (fun y : ℝ => PiTower.tetration y h) := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      exact (iteratedDeriv_tetration_eq_inv_pow_mul_eval_xJetPoly h k hy).symm
    exact (hprod.congr_of_eventuallyEq hev.symm).deriv

/-- Cleared-denominator `x`-chart jet identity on `(0, ∞)`:
`x ^ k * iteratedDeriv k (PiTower.tetration · h) x = eval (sScale · (Real.log x)) (xJetPoly h k)`. -/
theorem pow_mul_iteratedDeriv_tetration_eq_eval_xJetPoly (h k : ℕ) {x : ℝ} (hx : 0 < x) :
    x ^ k * iteratedDeriv k (fun y : ℝ => PiTower.tetration y h) x =
      eval (fun i : Fin (h + 1) => sScale i.1 (Real.log x)) (xJetPoly h k) := by
  rw [iteratedDeriv_tetration_eq_inv_pow_mul_eval_xJetPoly h k hx, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ hx.ne', one_pow, one_mul]

/-- Scaling map `scaleJetPoly r : (x, y_0, ..., y_r) ↦ (x, y_0, x * y_1, ..., x ^ r * y_r)`. -/
noncomputable def scaleJetPoly (r : ℕ) : Fin (r + 2) → MvPolynomial (Fin (r + 2)) ℝ :=
  fun j => if (j : ℕ) = 0 then X 0 else (X 0) ^ ((j : ℕ) - 1) * X j

theorem algIndep_scaleJetPoly (r : ℕ) : AlgebraicIndependent ℝ (scaleJetPoly r) := by
  let x₀ : Fin (r + 2) → ℝ := fun i => if (i : ℕ) = 0 then 1 else 0
  apply algIndep_mvPoly_of_jacobian_det_eval_ne_zero (scaleJetPoly r) x₀
  have hmat :
      (Matrix.of fun j i : Fin (r + 2) => eval x₀ (pderiv j (scaleJetPoly r i))) =
        (1 : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ) := by
    ext j i
    dsimp [Matrix.of_apply, scaleJetPoly]
    split_ifs with hi
    · have hi0 : i = 0 := Fin.ext hi
      subst hi0
      rw [pderiv_X]
      by_cases hj : (0 : Fin (r + 2)) = j
      · subst hj; simp
      · simp [hj, Matrix.one_apply_ne (Ne.symm hj)]
    · rw [pderiv_mul, map_add, map_mul, map_mul, eval_X]
      have hx0i : x₀ i = 0 := by dsimp [x₀]; simp [hi]
      have hpow : eval x₀ ((X (0 : Fin (r + 2))) ^ ((i : ℕ) - 1)) = 1 := by
        simp [x₀]
      rw [hx0i, mul_zero, zero_add, hpow, one_mul, pderiv_X]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Matrix.one_apply_ne (Ne.symm hij)]
  rw [hmat, Matrix.det_one]
  exact one_ne_zero

/-- The `(h + 2)`-tuple `(f_1, xJetPoly h 0, ..., xJetPoly h h)` inside `MvPolynomial (Fin (h + 1)) ℝ`
for `1 ≤ h`. -/
noncomputable def xOdeJetPoly (h : ℕ) (hh : 1 ≤ h) :
    Fin (h + 2) → MvPolynomial (Fin (h + 1)) ℝ :=
  fun j => if (j : ℕ) = 0 then X ⟨1, by omega⟩ else xJetPoly h ((j : ℕ) - 1)

theorem sScale_one_log_eq {x : ℝ} (hx : 0 < x) :
    sScale 1 (Real.log x) = x := by
  rw [sScale_succ, towerGen_log_eq_tetration 1 hx, PiTower.tetration_one]

/-- All-height upper bound for `1 ≤ h`: `x ↦ PiTower.tetration x h` satisfies a nontrivial
algebraic ODE of order `h` on `Set.Ioi (1 : ℝ)`. -/
theorem satisfiesAlgOdeOnIoi_tetration_of_ge_one {h : ℕ} (hh : 1 ≤ h) :
    SatisfiesAlgOdeOnIoi h (fun x => PiTower.tetration x h) := by
  have hdep := not_algIndep_mvPoly_succ (xOdeJetPoly h hh)
  rw [algebraicIndependent_iff] at hdep
  push Not at hdep
  rcases hdep with ⟨R, hRaeval, hR0⟩
  let P : MvPolynomial (Fin (h + 2)) ℝ := aeval (scaleJetPoly h) R
  have hP0 : P ≠ 0 := by
    intro h0
    exact hR0 ((algebraicIndependent_iff.mp (algIndep_scaleJetPoly h)) R h0)
  refine ⟨P, hP0, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  let jet : Fin (h + 2) → ℝ := fun i =>
    if (i : ℕ) = 0 then x else iteratedDeriv ((i : ℕ) - 1) (fun y => PiTower.tetration y h) x
  change eval jet P = 0
  dsimp only [P]
  rw [eval_aeval_mvPoly]
  have hmatch :
      (fun j : Fin (h + 2) => eval jet (scaleJetPoly h j)) =
        fun j : Fin (h + 2) =>
          eval (fun i : Fin (h + 1) => sScale i.1 (Real.log x)) (xOdeJetPoly h hh j) := by
    ext j
    dsimp only [scaleJetPoly, xOdeJetPoly]
    split_ifs with hj
    · rw [eval_X, eval_X]
      have hjet0 : jet 0 = x := by simp [jet]
      rw [hjet0]
      exact (sScale_one_log_eq hx0).symm
    · simp only [map_mul, map_pow, eval_X, jet, hj, ↓reduceIte]
      exact pow_mul_iteratedDeriv_tetration_eq_eval_xJetPoly h ((j : ℕ) - 1) hx0
  rw [hmatch, ← eval_aeval_mvPoly, hRaeval, map_zero]

/-- **All-Height Upper Bound (`satisfiesAlgOdeOnIoi_tetration_all_heights`):**
For every tower height `h ≥ 2`, `x ↦ PiTower.tetration x h` satisfies a nontrivial nonlinear
algebraic ODE of order `h` on `Set.Ioi (1 : ℝ)`. -/
theorem satisfiesAlgOdeOnIoi_tetration_all_heights :
    ∀ h ≥ 2, SatisfiesAlgOdeOnIoi h (fun x => PiTower.tetration x h) :=
  fun _ hh => satisfiesAlgOdeOnIoi_tetration_of_ge_one (by omega)

/-- Explicit polynomial witness for `x ↦ x ^ x` (`h = 2`):
`x * (y * y'' - (y')^2) - y^2 = 0`. -/
noncomputable def polyRealOdeTwo : MvPolynomial (Fin 4) ℝ :=
  X 0 * (X 1 * X 3 - X 2 ^ 2) - X 1 ^ 2

theorem polyRealOdeTwo_ne_zero : polyRealOdeTwo ≠ 0 := by
  intro h0
  have h1 : eval ![0, 1, 0, 0] polyRealOdeTwo = 0 := by rw [h0, map_zero]
  norm_num [polyRealOdeTwo] at h1

/-- Direct verification of the explicit order-`2` nonlinear algebraic ODE for `x ↦ x ^ x` on `(0, ∞)`:
`x * (y * y'' - (y')^2) - y^2 = 0`. -/
theorem tetration_two_explicit_alg_ode {x : ℝ} (hx : 0 < x) :
    x * (PiTower.tetration x 2 * iteratedDeriv 2 (fun y => PiTower.tetration y 2) x -
        (iteratedDeriv 1 (fun y => PiTower.tetration y 2) x) ^ 2) -
      (PiTower.tetration x 2) ^ 2 = 0 := by
  have h0 : PiTower.tetration x 2 =
      eval (fun i : Fin 3 => sScale i.1 (Real.log x)) (varTower 2 2) := by
    rw [eval_sScale_varTower 2 le_rfl (Real.log x), towerGen_log_eq_tetration 2 hx]
  have h1 := iteratedDeriv_tetration_eq_inv_pow_mul_eval_xJetPoly 2 1 hx
  have h2 := iteratedDeriv_tetration_eq_inv_pow_mul_eval_xJetPoly 2 2 hx
  rw [h0, h1, h2]
  simp [xJetPoly, varDeriv, LPoly, varTower]
  rw [Real.exp_log hx]
  have hne : x ≠ 0 := hx.ne'
  field_simp [hne]
  ring

/-- Explicit order-`2` algebraic ODE witness for `x ↦ x ^ x` on `Set.Ioi (1 : ℝ)`. -/
theorem satisfiesAlgOdeOnIoi_tetration_two_explicit :
    SatisfiesAlgOdeOnIoi 2 (fun x => PiTower.tetration x 2) := by
  refine ⟨polyRealOdeTwo, polyRealOdeTwo_ne_zero, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hderiv0 : iteratedDeriv 0 (fun y => PiTower.tetration y 2) x = PiTower.tetration x 2 :=
    congrFun iteratedDeriv_zero x
  simp only [polyRealOdeTwo, map_sub, map_mul, map_pow, eval_X, Fin.val_zero, Fin.val_one,
    Fin.val_two, ↓reduceIte, hderiv0]
  exact tetration_two_explicit_alg_ode hx0

/-! ## Section 3: Stirling Triangular Relation, `clearXScale`, & Lower-Bound Reduction -/

/-- Signed Stirling numbers of the first kind `s(k, j)` over `ℝ`, satisfying
`x(x - 1)⋯(x - k + 1) = ∑ j ≤ k, s(k, j) x^j`. -/
def stirling1 : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, 0 => -(k : ℝ) * stirling1 k 0
  | k + 1, j + 1 => stirling1 k j - (k : ℝ) * stirling1 k (j + 1)

@[simp]
theorem stirling1_zero_zero : stirling1 0 0 = 1 := rfl

@[simp]
theorem stirling1_zero_succ (j : ℕ) : stirling1 0 (j + 1) = 0 := rfl

@[simp]
theorem stirling1_succ_zero (k : ℕ) : stirling1 (k + 1) 0 = -(k : ℝ) * stirling1 k 0 := rfl

@[simp]
theorem stirling1_succ_succ (k j : ℕ) :
    stirling1 (k + 1) (j + 1) = stirling1 k j - (k : ℝ) * stirling1 k (j + 1) := rfl

theorem stirling1_eq_zero_of_lt : ∀ (k j : ℕ), k < j → stirling1 k j = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | k + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | k + 1, j + 1, h => by
    have hk1 : k < j := by omega
    have hk2 : k < j + 1 := by omega
    rw [stirling1_succ_succ, stirling1_eq_zero_of_lt k j hk1,
      stirling1_eq_zero_of_lt k (j + 1) hk2]
    ring

theorem stirling1_diag : ∀ k : ℕ, stirling1 k k = 1
  | 0 => rfl
  | k + 1 => by
    rw [stirling1_succ_succ, stirling1_diag k,
      stirling1_eq_zero_of_lt k (k + 1) (Nat.lt_succ_self k)]
    ring

/-- Exact triangular relation between `xJetPoly` and `jetPoly`:
`xJetPoly h k = ∑ j ∈ Finset.range (k + 1), C (stirling1 k j) * jetPoly h j`. -/
theorem xJetPoly_eq_sum_stirling1_jetPoly (h : ℕ) :
    ∀ k : ℕ, xJetPoly h k = ∑ j ∈ Finset.range (k + 1), C (stirling1 k j) * jetPoly h j
  | 0 => by
    simp [xJetPoly, jetPoly]
  | k + 1 => by
    rw [xJetPoly_succ, xJetPoly_eq_sum_stirling1_jetPoly h k, map_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    let a : ℕ → MvPolynomial (Fin (h + 1)) ℝ := fun j =>
      C (-(k : ℝ) * stirling1 k j) * jetPoly h j
    let b : ℕ → MvPolynomial (Fin (h + 1)) ℝ := fun j =>
      C (stirling1 k j) * jetPoly h (j + 1)
    let c : ℕ → MvPolynomial (Fin (h + 1)) ℝ := fun j =>
      C (stirling1 (k + 1) j) * jetPoly h j
    have hterm :
        (∑ x ∈ Finset.range (k + 1),
          ((towerDerivation h) (C (stirling1 k x) * jetPoly h x) -
            C (k : ℝ) * (C (stirling1 k x) * jetPoly h x))) =
          ∑ j ∈ Finset.range (k + 1), (a j + b j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [a, b]
      rw [towerDerivation_mul, towerDerivation_C, zero_mul, zero_add]
      change C (stirling1 k j) * jetPoly h (j + 1) -
          C (k : ℝ) * (C (stirling1 k j) * jetPoly h j) =
        C (-(k : ℝ) * stirling1 k j) * jetPoly h j + C (stirling1 k j) * jetPoly h (j + 1)
      rw [map_mul, map_neg]
      ring
    rw [hterm]
    refine sum_range_step_reindex_ring k a b c ?_ ?_ (fun j => ?_)
    · dsimp only [a]
      rw [stirling1_eq_zero_of_lt k (k + 1) (Nat.lt_succ_self k), mul_zero, map_zero, zero_mul]
    · dsimp only [a, c]
      rw [stirling1_succ_zero]
    · dsimp only [a, b, c]
      rw [stirling1_succ_succ, map_sub]
      simp only [neg_mul, map_neg]
      ring

/-- `(h + 1)`-tuple `(f_1, jetPoly h 0, ..., jetPoly h (h - 1))` in `MvPolynomial (Fin (h + 1)) ℝ`. -/
noncomputable def f1OdeJetPolyPred (h : ℕ) (hh : 1 ≤ h) :
    Fin (h + 1) → MvPolynomial (Fin (h + 1)) ℝ :=
  fun j => if (j : ℕ) = 0 then X ⟨1, by omega⟩ else jetPoly h ((j : ℕ) - 1)

/-- `(h + 1)`-tuple `(f_1, xJetPoly h 0, ..., xJetPoly h (h - 1))` in `MvPolynomial (Fin (h + 1)) ℝ`. -/
noncomputable def xOdeJetPolyPred (h : ℕ) (hh : 1 ≤ h) :
    Fin (h + 1) → MvPolynomial (Fin (h + 1)) ℝ :=
  fun j => if (j : ℕ) = 0 then X ⟨1, by omega⟩ else xJetPoly h ((j : ℕ) - 1)

/-- Upper-triangular unit-diagonal Stirling transition matrix over `MvPolynomial (Fin (h + 1)) ℝ`. -/
noncomputable def stirlingMat (h : ℕ) :
    Matrix (Fin (h + 1)) (Fin (h + 1)) (MvPolynomial (Fin (h + 1)) ℝ) :=
  Matrix.of fun l i =>
    if (i : ℕ) = 0 then (if (l : ℕ) = 0 then 1 else 0)
    else if (l : ℕ) = 0 then 0
    else C (stirling1 ((i : ℕ) - 1) ((l : ℕ) - 1))

theorem isUpperTriangular_stirlingMat (h : ℕ) : (stirlingMat h).IsUpperTriangular := by
  intro l i hil
  dsimp [stirlingMat]
  have hil' : (i : ℕ) < (l : ℕ) := hil
  split_ifs with hi hl
  · omega
  · rfl
  · rfl
  · have hlt : (i : ℕ) - 1 < (l : ℕ) - 1 := by omega
    rw [stirling1_eq_zero_of_lt _ _ hlt, map_zero]

theorem det_stirlingMat (h : ℕ) : (stirlingMat h).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_stirlingMat h)]
  refine Finset.prod_eq_one fun i _ => ?_
  dsimp [stirlingMat]
  split_ifs with hi
  · rfl
  · rw [stirling1_diag, map_one]

theorem pderiv_C_mul {σ R : Type*} [CommRing R] (j : σ) (a : R) (P : MvPolynomial σ R) :
    pderiv j (C a * P) = C a * pderiv j P := by
  rw [pderiv_mul, pderiv_C, zero_mul, zero_add]

theorem jacMatrix_xOdeJetPolyPred_eq_mul (h : ℕ) (hh : 1 ≤ h) :
    jacMatrix (xOdeJetPolyPred h hh) = jacMatrix (f1OdeJetPolyPred h hh) * stirlingMat h := by
  refine Matrix.ext fun j i => ?_
  rw [jacMatrix, Matrix.mul_apply]
  dsimp only [Matrix.of_apply, xOdeJetPolyPred]
  by_cases hi : (i : ℕ) = 0
  · have hi0 : i = 0 := Fin.ext hi
    subst hi0
    rw [Finset.sum_eq_single (0 : Fin (h + 1))]
    · simp [stirlingMat, jacMatrix, f1OdeJetPolyPred]
    · intro l _ hl0
      have hl' : (l : ℕ) ≠ 0 := fun h0 => hl0 (Fin.ext h0)
      simp only [stirlingMat, Matrix.of_apply, Fin.val_zero, ↓reduceIte, hl', mul_zero]
    · intro h0
      exact (h0 (Finset.mem_univ _)).elim
  · have hi_ne0 : i ≠ 0 := fun h0 => hi (congrArg Fin.val h0)
    have hi_pos : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero hi
    rcases Nat.exists_eq_add_of_le' hi_pos with ⟨k, hk⟩
    have hk_lt : k < h := by omega
    have hk0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
    simp only [hk, hk0, ↓reduceIte, Nat.add_sub_cancel]
    rw [xJetPoly_eq_sum_stirling1_jetPoly h k, map_sum, Fin.sum_univ_succ]
    have hzero :
        jacMatrix (f1OdeJetPolyPred h hh) j 0 * stirlingMat h 0 i = 0 := by
      simp [stirlingMat, hi_ne0]
    rw [hzero, zero_add]
    have hcongr :
        (∑ l : Fin h, jacMatrix (f1OdeJetPolyPred h hh) j l.succ * stirlingMat h l.succ i) =
          ∑ m ∈ Finset.range h,
            C (stirling1 k m) * pderiv j (jetPoly h m) := by
      rw [← Fin.sum_univ_eq_sum_range (fun m => C (stirling1 k m) * pderiv j (jetPoly h m)) h]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [jacMatrix, f1OdeJetPolyPred, stirlingMat, hi_ne0, hk, mul_comm]
    rw [hcongr]
    symm
    rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ h))]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [pderiv_C_mul]
    · intro m hm hm_not
      have hkm : k < m := by
        simp only [Finset.mem_range, not_lt] at hm hm_not
        omega
      rw [stirling1_eq_zero_of_lt k m hkm, map_zero, zero_mul]

theorem det_jacMatrix_xOdeJetPolyPred_eq (h : ℕ) (hh : 1 ≤ h) :
    (jacMatrix (xOdeJetPolyPred h hh)).det = (jacMatrix (f1OdeJetPolyPred h hh)).det := by
  rw [jacMatrix_xOdeJetPolyPred_eq_mul h hh, Matrix.det_mul, det_stirlingMat, mul_one]

/-- Weighted degree `∑ j, ((j : ℕ) - 1) * m j` of a monomial exponent `m : Fin (r + 2) →₀ ℕ`. -/
def xWeight {r : ℕ} (m : Fin (r + 2) →₀ ℕ) : ℕ :=
  ∑ j : Fin (r + 2), ((j : ℕ) - 1) * m j

theorem xWeight_le_mul_totalDegree {r : ℕ} {P : MvPolynomial (Fin (r + 2)) ℝ}
    {m : Fin (r + 2) →₀ ℕ} (hm : m ∈ P.support) :
    xWeight m ≤ r * P.totalDegree := by
  have hle : ∑ j : Fin (r + 2), m j ≤ P.totalDegree := by
    have h1 := le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
  calc xWeight m
      = ∑ j : Fin (r + 2), ((j : ℕ) - 1) * m j := rfl
    _ ≤ ∑ j : Fin (r + 2), r * m j := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact Nat.mul_le_mul_right (m j) (by omega)
    _ = r * ∑ j : Fin (r + 2), m j := (Finset.mul_sum _ _ _).symm
    _ ≤ r * P.totalDegree := Nat.mul_le_mul_left r hle

/-- Denominator-clearing substitution `(x, y_0, ..., y_r) ↦ (x, y_0, x y_1, ..., x^r y_r)`
multiplied by `x^(r * P.totalDegree)` inside `MvPolynomial (Fin (r + 2)) ℝ`. -/
noncomputable def clearXScale {r : ℕ} (P : MvPolynomial (Fin (r + 2)) ℝ) :
    MvPolynomial (Fin (r + 2)) ℝ :=
  ∑ m ∈ P.support,
    monomial (m + Finsupp.single (0 : Fin (r + 2)) (r * P.totalDegree - xWeight m)) (P.coeff m)

theorem clearXScale_eq_zero_imp {r : ℕ} {P : MvPolynomial (Fin (r + 2)) ℝ}
    (h : clearXScale P = 0) : P = 0 := by
  ext m₀
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hm₀ : m₀ ∈ P.support
  · let n₀ : Fin (r + 2) →₀ ℕ :=
      m₀ + Finsupp.single (0 : Fin (r + 2)) (r * P.totalDegree - xWeight m₀)
    have hc := congrArg (fun p : MvPolynomial (Fin (r + 2)) ℝ => p.coeff n₀) h
    rw [clearXScale, coeff_sum] at hc
    have hc0 : (0 : MvPolynomial (Fin (r + 2)) ℝ).coeff n₀ = 0 := by
      simp
    rw [hc0] at hc
    have huniq :
        (∑ m ∈ P.support,
          (monomial (m + Finsupp.single (0 : Fin (r + 2)) (r * P.totalDegree - xWeight m))
            (P.coeff m)).coeff n₀) = P.coeff m₀ := by
      rw [Finset.sum_eq_single m₀]
      · simp [n₀]
      · intro m hm hne
        rw [coeff_monomial]
        split_ifs with heq
        · exfalso
          apply hne
          have hcoord : ∀ j : Fin (r + 2), j ≠ 0 → m j = m₀ j := by
            intro j hj
            have hj' := congrArg (fun f : Fin (r + 2) →₀ ℕ => f j) heq
            simpa [n₀, hj] using hj'
          have hw : xWeight m = xWeight m₀ := by
            dsimp only [xWeight]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : j = 0
            · subst hj; simp
            · rw [hcoord j hj]
          have heq0 := congrArg (fun f : Fin (r + 2) →₀ ℕ => f 0) heq
          dsimp only [n₀] at heq0
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at heq0
          rw [hw] at heq0
          have hm0_0 : m 0 = m₀ 0 := by omega
          ext j
          by_cases hj : j = 0
          · subst hj; exact hm0_0
          · exact hcoord j hj
        · rfl
      · intro hnot
        exact (hnot hm₀).elim
    rwa [huniq] at hc
  · exact notMem_support_iff.mp hm₀

theorem eval_clearXScale {r : ℕ} (P : MvPolynomial (Fin (r + 2)) ℝ) (x : ℝ)
    (y : Fin (r + 1) → ℝ) :
    eval (fun j : Fin (r + 2) =>
        if (j : ℕ) = 0 then x else x ^ ((j : ℕ) - 1) * y ⟨(j : ℕ) - 1, by omega⟩)
      (clearXScale P) =
      x ^ (r * P.totalDegree) *
        eval (fun j : Fin (r + 2) =>
          if (j : ℕ) = 0 then x else y ⟨(j : ℕ) - 1, by omega⟩) P := by
  let v : Fin (r + 2) → ℝ := fun j =>
    if (j : ℕ) = 0 then x else x ^ ((j : ℕ) - 1) * y ⟨(j : ℕ) - 1, by omega⟩
  let u : Fin (r + 2) → ℝ := fun j =>
    if (j : ℕ) = 0 then x else y ⟨(j : ℕ) - 1, by omega⟩
  change eval v (clearXScale P) = x ^ (r * P.totalDegree) * eval u P
  rw [clearXScale, map_sum, eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hprod :
      (∏ j : Fin (r + 2), v j ^ (m + Finsupp.single (0 : Fin (r + 2)) (r * P.totalDegree - xWeight m)) j) =
        x ^ (r * P.totalDegree - xWeight m) *
          (∏ j : Fin (r + 2), x ^ (((j : ℕ) - 1) * m j)) *
          (∏ j : Fin (r + 2), u j ^ m j) := by
    have hsplit :
        (∏ j : Fin (r + 2),
          v j ^ (m + Finsupp.single (0 : Fin (r + 2)) (r * P.totalDegree - xWeight m)) j) =
          (∏ j : Fin (r + 2), v j ^ m j) *
            (∏ j : Fin (r + 2),
              v j ^ (Finsupp.single (0 : Fin (r + 2)) (r * P.totalDegree - xWeight m) j)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Finsupp.coe_add, Pi.add_apply, pow_add]
    have hsingle :
        (∏ j : Fin (r + 2),
          v j ^ (Finsupp.single (0 : Fin (r + 2)) (r * P.totalDegree - xWeight m) j)) =
          x ^ (r * P.totalDegree - xWeight m) := by
      rw [Finset.prod_eq_single (0 : Fin (r + 2))]
      · simp [v]
      · intro j _ hj0
        simp [hj0]
      · intro h0
        exact (h0 (Finset.mem_univ _)).elim
    have hscale :
        (∏ j : Fin (r + 2), v j ^ m j) =
          (∏ j : Fin (r + 2), x ^ (((j : ℕ) - 1) * m j)) *
            (∏ j : Fin (r + 2), u j ^ m j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : (j : ℕ) = 0
      · simp [v, u, hj]
      · simp only [v, u, hj, ↓reduceIte, mul_pow, pow_mul]
    rw [hsplit, hsingle, hscale]
    ring
  rw [hprod]
  have hpowsum :
      (∏ j : Fin (r + 2), x ^ (((j : ℕ) - 1) * m j)) = x ^ xWeight m := by
    rw [Finset.prod_pow_eq_pow_sum Finset.univ (fun j : Fin (r + 2) => ((j : ℕ) - 1) * m j) x]
    rfl
  have hexp : x ^ (r * P.totalDegree - xWeight m) * x ^ xWeight m = x ^ (r * P.totalDegree) := by
    rw [← pow_add, Nat.sub_add_cancel (xWeight_le_mul_totalDegree hm)]
  rw [hpowsum]
  calc P.coeff m * (x ^ (r * P.totalDegree - xWeight m) * x ^ xWeight m * ∏ j : Fin (r + 2), u j ^ m j)
      = P.coeff m * (x ^ (r * P.totalDegree) * ∏ j : Fin (r + 2), u j ^ m j) := by rw [hexp]
    _ = x ^ (r * P.totalDegree) * (P.coeff m * ∏ j : Fin (r + 2), u j ^ m j) := by ring

/-- Functional algebraic independence of `(Real.log x, towerGen 1 (Real.log x), ...,
towerGen h (Real.log x))` on `Set.Ioi (1 : ℝ)`. -/
theorem algIndep_sScale_log_Ioi (h : ℕ) :
    AlgebraicIndependent ℝ
      (fun (i : Fin (h + 1)) (x : Set.Ioi (1 : ℝ)) => sScale i.1 (Real.log x.1)) := by
  have hC : AlgebraicIndependent ℂ
      (fun (i : Fin (h + 1)) (x : Set.Ioi (1 : ℝ)) =>
        (PiTower.FunctionalTowerAndModularDenom.realTowerScale i.1 x.1 : ℂ)) := by
    have hcomp :=
      (PiTower.FunctionalTowerAndModularDenom.algIndep_realTowerAsc_Ioi (h + 1)).comp
        Fin.succ (Fin.succ_injective (h + 1))
    simpa [Function.comp_def] using hcomp
  rw [algebraicIndependent_iff]
  intro P hP
  let PC : MvPolynomial (Fin (h + 1)) ℂ := MvPolynomial.map (algebraMap ℝ ℂ) P
  have hPC : MvPolynomial.aeval
      (fun (i : Fin (h + 1)) (x : Set.Ioi (1 : ℝ)) =>
        (PiTower.FunctionalTowerAndModularDenom.realTowerScale i.1 x.1 : ℂ)) PC = 0 := by
    ext x
    have hx_pos : 0 < x.1 := lt_trans zero_lt_one x.2
    have hlog := congrFun hP x
    rw [aeval_fun_apply_ring, Pi.zero_apply] at hlog
    rw [aeval_fun_apply_ring, Pi.zero_apply]
    have hfun : (fun i : Fin (h + 1) =>
          (PiTower.FunctionalTowerAndModularDenom.realTowerScale i.1 x.1 : ℂ)) =
        (fun i : Fin (h + 1) => (sScale i.1 (Real.log x.1) : ℂ)) := by
      ext i
      rw [sScale_log_eq_realTowerScale i.1 hx_pos]
    rw [hfun]
    dsimp only [PC]
    rw [eval_map_ofReal, hlog, Complex.ofReal_zero]
  have hPC0 : PC = 0 := (algebraicIndependent_iff.mp hC) PC hPC
  exact MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
    (by simpa [PC] using hPC0)

/-- General lower-bound reduction: for `h = m + 2`, nonvanishing of the formal Jacobian determinant
`(jacMatrix (f1OdeJetPolyPred (m + 2) _)).det` implies `¬ SatisfiesAlgOdeOnIoi (m + 1) (T (m + 2))`. -/
theorem not_satisfiesAlgOdeOnIoi_pred_succ (m : ℕ)
    (hdet : (jacMatrix (f1OdeJetPolyPred (m + 2) (by omega))).det ≠ 0) :
    ¬ SatisfiesAlgOdeOnIoi (m + 1) (fun x => PiTower.tetration x (m + 2)) := by
  rintro ⟨P, hP0, hPeval⟩
  let Q : MvPolynomial (Fin (m + 3)) ℝ := clearXScale P
  have hQ0 : Q ≠ 0 := fun h0 => hP0 (clearXScale_eq_zero_imp h0)
  have hQ_aeval : aeval (xOdeJetPolyPred (m + 2) (by omega)) Q = 0 := by
    apply (algebraicIndependent_iff.mp (algIndep_sScale_log_Ioi (m + 2)))
      (aeval (xOdeJetPolyPred (m + 2) (by omega)) Q)
    ext x
    have hx_pos : 0 < x.1 := lt_trans zero_lt_one x.2
    rw [aeval_fun_apply_ring, Pi.zero_apply, eval_aeval_mvPoly]
    let y : Fin (m + 2) → ℝ := fun k =>
      iteratedDeriv k.1 (fun t => PiTower.tetration t (m + 2)) x.1
    have hmatch :
        (fun j : Fin (m + 3) =>
            eval (fun i : Fin (m + 3) => sScale i.1 (Real.log x.1))
              (xOdeJetPolyPred (m + 2) (by omega) j)) =
          fun j : Fin (m + 3) =>
            if (j : ℕ) = 0 then x.1 else x.1 ^ ((j : ℕ) - 1) * y ⟨(j : ℕ) - 1, by omega⟩ := by
      ext j
      dsimp only [xOdeJetPolyPred]
      split_ifs with hj
      · simp only [eval_X]
        exact sScale_one_log_eq hx_pos
      · dsimp only [y]
        exact (pow_mul_iteratedDeriv_tetration_eq_eval_xJetPoly (m + 2) ((j : ℕ) - 1) hx_pos).symm
    rw [hmatch]
    dsimp only [Q]
    rw [eval_clearXScale]
    have hP_zero :
        eval (fun j : Fin (m + 3) =>
          if (j : ℕ) = 0 then x.1 else y ⟨(j : ℕ) - 1, by omega⟩) P = 0 := by
      exact hPeval x.1 x.2
    rw [hP_zero, mul_zero]
  have hdet_x : (jacMatrix (xOdeJetPolyPred (m + 2) (by omega))).det ≠ 0 := by
    rw [det_jacMatrix_xOdeJetPolyPred_eq (m + 2) (by omega)]
    exact hdet
  have hind : AlgebraicIndependent ℝ (xOdeJetPolyPred (m + 2) (by omega)) :=
    algIndep_mvPoly_of_jacobian_det_ne_zero _ hdet_x
  exact hQ0 ((algebraicIndependent_iff.mp hind) Q hQ_aeval)

/-! ## Section 4: `DegLe` Algebra & Univariate `t`-Degree/Coefficient Recurrences -/

/-- Upper degree bound `n` on a univariate real polynomial `p : Polynomial ℝ`. -/
def DegLe (n : ℕ) (p : Polynomial ℝ) : Prop :=
  ∀ d : ℕ, n < d → p.coeff d = 0

theorem DegLe.zero (n : ℕ) : DegLe n (0 : Polynomial ℝ) := by
  intro d _
  simp

theorem DegLe.C (c : ℝ) : DegLe 0 (Polynomial.C c) := by
  intro d hd
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  simp [Polynomial.coeff_C, hd0]

theorem DegLe.X : DegLe 1 (Polynomial.X : Polynomial ℝ) := by
  intro d hd
  have hd1 : d ≠ 1 := Nat.ne_of_gt hd
  simp [Polynomial.coeff_X, hd1.symm]

theorem DegLe.mono {m n : ℕ} (hmn : m ≤ n) {p : Polynomial ℝ} (hp : DegLe m p) :
    DegLe n p :=
  fun d hd => hp d (lt_of_le_of_lt hmn hd)

theorem DegLe.add {n : ℕ} {p q : Polynomial ℝ} (hp : DegLe n p) (hq : DegLe n q) :
    DegLe n (p + q) := by
  intro d hd
  rw [Polynomial.coeff_add, hp d hd, hq d hd, add_zero]

theorem DegLe.sum {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → Polynomial ℝ)
    (hf : ∀ i ∈ s, DegLe n (f i)) : DegLe n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DegLe.zero n
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

theorem DegLe.C_mul {n : ℕ} (c : ℝ) {p : Polynomial ℝ} (hp : DegLe n p) :
    DegLe n (Polynomial.C c * p) := by
  intro d hd
  rw [Polynomial.coeff_C_mul, hp d hd, mul_zero]

theorem DegLe.mul {m n : ℕ} {p q : Polynomial ℝ} (hp : DegLe m p) (hq : DegLe n q) :
    DegLe (m + n) (p * q) := by
  intro d hd
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
  by_cases hx1 : m < x.1
  · rw [hp x.1 hx1, zero_mul]
  · have hx2 : n < x.2 := by omega
    rw [hq x.2 hx2, mul_zero]

theorem DegLe.mul_degZero {p q : Polynomial ℝ} (hp : DegLe 0 p) (hq : DegLe 0 q) :
    DegLe 0 (p * q) :=
  hp.mul hq

theorem DegLe.mul_one_left {p q : Polynomial ℝ} (hp : DegLe 1 p) (hq : DegLe 0 q) :
    DegLe 1 (p * q) :=
  hp.mul hq

theorem DegLe.mul_one_right {p q : Polynomial ℝ} (hp : DegLe 0 p) (hq : DegLe 1 q) :
    DegLe 1 (p * q) := by
  rw [show (1 : ℕ) = 0 + 1 from rfl]
  exact hp.mul hq

theorem DegLe.mul_coeff_add {m n : ℕ} {p q : Polynomial ℝ} (hp : DegLe m p) (hq : DegLe n q) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
  · intro x hx hne
    have hsum : x.1 + x.2 = m + n := Finset.mem_antidiagonal.mp hx
    by_cases hx1 : x.1 = m
    · have hx2 : x.2 = n := by omega
      exact (hne (Prod.ext hx1 hx2)).elim
    · by_cases hlt : m < x.1
      · rw [hp x.1 hlt, zero_mul]
      · have hlt2 : n < x.2 := by omega
        rw [hq x.2 hlt2, mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim

theorem DegLe.prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (deg : ι → ℕ)
    (f : ι → Polynomial ℝ) (hf : ∀ i ∈ s, DegLe (deg i) (f i)) :
    DegLe (∑ i ∈ s, deg i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using DegLe.C 1
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

theorem DegLe.prod_coeff {ι : Type*} [DecidableEq ι] (s : Finset ι) (deg : ι → ℕ)
    (f : ι → Polynomial ℝ) (hf : ∀ i ∈ s, DegLe (deg i) (f i)) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, deg i) = ∏ i ∈ s, (f i).coeff (deg i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    have hs : DegLe (∑ i ∈ s, deg i) (∏ i ∈ s, f i) :=
      DegLe.prod s deg f fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [DegLe.mul_coeff_add (hf a (Finset.mem_insert_self a s)) hs,
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

/-- Specialization `(s = 0, f_1 = t, f_2 = ⋯ = f_h = 1)` inside `Polynomial ℝ`. -/
noncomputable def xZeroT (h : ℕ) : Fin (h + 1) → Polynomial ℝ :=
  fun i => if (i : ℕ) = 0 then 0 else if (i : ℕ) = 1 then Polynomial.X else 1

/-- Evaluation of `MvPolynomial (Fin (h + 1)) ℝ` at `(s = 0, f_1 = t, f_2 = ⋯ = f_h = 1)`. -/
noncomputable def evalT (h : ℕ) (P : MvPolynomial (Fin (h + 1)) ℝ) : Polynomial ℝ :=
  MvPolynomial.aeval (xZeroT h) P

/-- Evaluation of `pderiv j P` at `(s = 0, f_1 = t, f_2 = ⋯ = f_h = 1)`. -/
noncomputable def evalPDerivT (h : ℕ) (j : Fin (h + 1)) (P : MvPolynomial (Fin (h + 1)) ℝ) :
    Polynomial ℝ :=
  evalT h (pderiv j P)

@[simp] theorem evalT_zero (h : ℕ) : evalT h 0 = 0 := map_zero _
@[simp] theorem evalT_one (h : ℕ) : evalT h 1 = 1 := map_one _
@[simp] theorem evalT_C (h : ℕ) (a : ℝ) : evalT h (C a) = Polynomial.C a := by
  simp [evalT]
@[simp] theorem evalT_add (h : ℕ) (p q : MvPolynomial (Fin (h + 1)) ℝ) :
    evalT h (p + q) = evalT h p + evalT h q := map_add _ p q
@[simp] theorem evalT_sub (h : ℕ) (p q : MvPolynomial (Fin (h + 1)) ℝ) :
    evalT h (p - q) = evalT h p - evalT h q := map_sub _ p q
@[simp] theorem evalT_mul (h : ℕ) (p q : MvPolynomial (Fin (h + 1)) ℝ) :
    evalT h (p * q) = evalT h p * evalT h q := map_mul _ p q
@[simp] theorem evalT_sum {ι : Type*} (h : ℕ) (s : Finset ι)
    (f : ι → MvPolynomial (Fin (h + 1)) ℝ) :
    evalT h (∑ i ∈ s, f i) = ∑ i ∈ s, evalT h (f i) := map_sum _ f s
@[simp] theorem evalT_X (h : ℕ) (i : Fin (h + 1)) :
    evalT h (X i) = if (i : ℕ) = 0 then 0 else if (i : ℕ) = 1 then Polynomial.X else 1 := by
  simp [evalT, xZeroT]

@[simp] theorem evalPDerivT_zero (h : ℕ) (j : Fin (h + 1)) : evalPDerivT h j 0 = 0 := by
  simp [evalPDerivT]
@[simp] theorem evalPDerivT_one (h : ℕ) (j : Fin (h + 1)) : evalPDerivT h j 1 = 0 := by
  simp [evalPDerivT]
@[simp] theorem evalPDerivT_C (h : ℕ) (j : Fin (h + 1)) (a : ℝ) :
    evalPDerivT h j (C a) = 0 := by
  simp [evalPDerivT]
@[simp] theorem evalPDerivT_add (h : ℕ) (j : Fin (h + 1)) (p q : MvPolynomial (Fin (h + 1)) ℝ) :
    evalPDerivT h j (p + q) = evalPDerivT h j p + evalPDerivT h j q := by
  simp [evalPDerivT]
@[simp] theorem evalPDerivT_mul (h : ℕ) (j : Fin (h + 1)) (p q : MvPolynomial (Fin (h + 1)) ℝ) :
    evalPDerivT h j (p * q) =
      evalPDerivT h j p * evalT h q + evalT h p * evalPDerivT h j q := by
  simp [evalPDerivT, evalT]
  ring
@[simp] theorem evalPDerivT_sum {ι : Type*} (h : ℕ) (j : Fin (h + 1)) (s : Finset ι)
    (f : ι → MvPolynomial (Fin (h + 1)) ℝ) :
    evalPDerivT h j (∑ i ∈ s, f i) = ∑ i ∈ s, evalPDerivT h j (f i) := by
  simp [evalPDerivT]
@[simp] theorem evalPDerivT_X (h : ℕ) (j i : Fin (h + 1)) :
    evalPDerivT h j (X i) = if i = j then 1 else 0 := by
  simp only [evalPDerivT, pderiv_X, Pi.single_apply]
  split_ifs with hij
  · subst hij; simp
  · simp

@[simp]
theorem evalT_varTower_zero (h : ℕ) : evalT h (varTower h 0) = 1 := by
  simp [varTower]

theorem evalT_varTower_one {h : ℕ} (hh : 1 ≤ h) : evalT h (varTower h 1) = Polynomial.X := by
  have hlt : 1 < h + 1 := by omega
  simp [varTower, hlt]

theorem evalT_varTower_of_two_le {h m : ℕ} (hm2 : 2 ≤ m) (hm : m ≤ h) :
    evalT h (varTower h m) = 1 := by
  have hm0 : m ≠ 0 := by omega
  have hm1 : m ≠ 1 := by omega
  have hlt : m < h + 1 := by omega
  simp [varTower, hm0, hm1, hlt]

theorem iterD_varTower_one {h : ℕ} (hh : 1 ≤ h) :
    ∀ k : ℕ, iterD h k (varTower h 1) = varTower h 1
  | 0 => rfl
  | k + 1 => by
    rw [iterD_succ, iterD_varTower_one hh k]
    have hlt : 1 < h + 1 := by omega
    simp [varTower, hlt, varDeriv, LPoly]

theorem evalT_iterD_varTower_one {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    evalT h (iterD h k (varTower h 1)) = Polynomial.X := by
  rw [iterD_varTower_one hh k, evalT_varTower_one hh]

theorem evalPDerivT_iterD_varTower_one_of_ne_one {h : ℕ} (hh : 1 ≤ h) {j : Fin (h + 1)}
    (hj : j.1 ≠ 1) (k : ℕ) :
    evalPDerivT h j (iterD h k (varTower h 1)) = 0 := by
  rw [iterD_varTower_one hh k]
  have hlt : 1 < h + 1 := by omega
  have hne : (⟨1, hlt⟩ : Fin (h + 1)) ≠ j := by
    intro heq
    exact hj (congrArg Fin.val heq).symm
  simp [varTower, hlt, hne]

@[simp]
theorem evalT_X_zero_mul (h : ℕ) (P : MvPolynomial (Fin (h + 1)) ℝ) :
    evalT h (X 0 * P) = 0 := by
  simp

theorem evalPDerivT_X_zero_mul_of_pos {h : ℕ} {j : Fin (h + 1)} (hj : 1 ≤ j.1)
    (P : MvPolynomial (Fin (h + 1)) ℝ) :
    evalPDerivT h j (X 0 * P) = 0 := by
  have hj0 : (0 : Fin (h + 1)) ≠ j := by
    intro heq
    have : (0 : ℕ) = j.1 := congrArg Fin.val heq
    omega
  simp [hj0]

theorem evalPDerivT_zero_X_zero_mul (h : ℕ) (P : MvPolynomial (Fin (h + 1)) ℝ) :
    evalPDerivT h 0 (X 0 * P) = evalT h P := by
  simp

theorem evalT_iterD_UPoly {h r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ h) (i : ℕ) :
    evalT h (iterD h i (UPoly h r)) =
      Polynomial.C ((i + 1 : ℕ) : ℝ) * evalT h (iterD h i (varTower h r)) := by
  rw [iterD_UPoly hr1 hr i, evalT_add, evalT_mul, evalT_C, evalT_X_zero_mul, add_zero]

theorem evalPDerivT_iterD_UPoly {h r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ h) {j : Fin (h + 1)}
    (hj : 1 ≤ j.1) (i : ℕ) :
    evalPDerivT h j (iterD h i (UPoly h r)) =
      Polynomial.C ((i + 1 : ℕ) : ℝ) * evalPDerivT h j (iterD h i (varTower h r)) := by
  rw [iterD_UPoly hr1 hr i, evalPDerivT_add, evalPDerivT_mul, evalPDerivT_C, zero_mul, zero_add,
    evalT_C, evalPDerivT_X_zero_mul_of_pos hj, add_zero]

theorem evalPDerivT_zero_iterD_UPoly {h r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ h) (i : ℕ) :
    evalPDerivT h 0 (iterD h i (UPoly h r)) =
      Polynomial.C ((i + 1 : ℕ) : ℝ) * evalPDerivT h 0 (iterD h i (varTower h r)) +
        evalT h (iterD h (i + 1) (varTower h r)) := by
  rw [iterD_UPoly hr1 hr i, evalPDerivT_add, evalPDerivT_mul, evalPDerivT_C, zero_mul, zero_add,
    evalT_C, evalPDerivT_zero_X_zero_mul]

/-- Master `evalT` recurrence for `iterD h (k + 1) (varTower h (r + 1))` (`1 ≤ r < h`). -/
theorem evalT_iterD_succ_varTower_succ {h r : ℕ} (hr1 : 1 ≤ r) (hr : r < h) (k : ℕ) :
    evalT h (iterD h (k + 1) (varTower h (r + 1))) =
      ∑ i ∈ Finset.range (k + 1),
        Polynomial.C ((k.choose i : ℝ) * ((i + 1 : ℕ) : ℝ)) *
          (evalT h (iterD h i (varTower h r)) *
            evalT h (iterD h (k - i) (varTower h (r + 1)))) := by
  rw [iterD_succ_right, towerDerivation_varTower_succ hr, iterD_mul, evalT_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr_le : r ≤ h := Nat.le_of_lt hr
  simp only [evalT_mul, evalT_C, evalT_iterD_UPoly hr1 hr_le, map_mul]
  ring

/-- Master `evalPDerivT` recurrence for `1 ≤ j.1` and `1 ≤ r < h`. -/
theorem evalPDerivT_iterD_succ_varTower_succ {h r : ℕ} (hr1 : 1 ≤ r) (hr : r < h)
    {j : Fin (h + 1)} (hj : 1 ≤ j.1) (k : ℕ) :
    evalPDerivT h j (iterD h (k + 1) (varTower h (r + 1))) =
      ∑ i ∈ Finset.range (k + 1),
        Polynomial.C ((k.choose i : ℝ) * ((i + 1 : ℕ) : ℝ)) *
          (evalPDerivT h j (iterD h i (varTower h r)) *
              evalT h (iterD h (k - i) (varTower h (r + 1))) +
            evalT h (iterD h i (varTower h r)) *
              evalPDerivT h j (iterD h (k - i) (varTower h (r + 1)))) := by
  rw [iterD_succ_right, towerDerivation_varTower_succ hr, iterD_mul, evalPDerivT_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr_le : r ≤ h := Nat.le_of_lt hr
  simp only [evalPDerivT_mul, evalPDerivT_C, zero_mul, zero_add, evalT_mul, evalT_C,
    evalT_iterD_UPoly hr1 hr_le, evalPDerivT_iterD_UPoly hr1 hr_le hj, map_mul]
  ring

/-- Master `evalPDerivT h 0` (`∂/∂s`) recurrence for `1 ≤ r < h`. -/
theorem evalPDerivT_zero_iterD_succ_varTower_succ {h r : ℕ} (hr1 : 1 ≤ r) (hr : r < h) (k : ℕ) :
    evalPDerivT h 0 (iterD h (k + 1) (varTower h (r + 1))) =
      ∑ i ∈ Finset.range (k + 1),
        Polynomial.C (k.choose i : ℝ) *
          ((Polynomial.C ((i + 1 : ℕ) : ℝ) * evalPDerivT h 0 (iterD h i (varTower h r)) +
              evalT h (iterD h (i + 1) (varTower h r))) *
            evalT h (iterD h (k - i) (varTower h (r + 1))) +
            Polynomial.C ((i + 1 : ℕ) : ℝ) * evalT h (iterD h i (varTower h r)) *
              evalPDerivT h 0 (iterD h (k - i) (varTower h (r + 1)))) := by
  rw [iterD_succ_right, towerDerivation_varTower_succ hr, iterD_mul, evalPDerivT_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr_le : r ≤ h := Nat.le_of_lt hr
  simp only [evalPDerivT_mul, evalPDerivT_C, zero_mul, zero_add, evalT_mul, evalT_C,
    evalT_iterD_UPoly hr1 hr_le, evalPDerivT_zero_iterD_UPoly hr1 hr_le]
  ring

/-- **(E0):** For `k + 1 < m ≤ h`, `evalT h (iterD h k (varTower h m))` has degree `≤ 0`. -/
theorem degLe_zero_evalT_of_lt {h : ℕ} :
    ∀ (k : ℕ) {m : ℕ} (_hm : m ≤ h) (_hlt : k + 1 < m),
      DegLe 0 (evalT h (iterD h k (varTower h m)))
  | 0, m, hm, hlt => by
    rw [iterD_zero, evalT_varTower_of_two_le (by omega) hm]
    exact DegLe.C 1
  | k + 1, m, hm, hlt => by
    rcases Nat.exists_eq_add_of_le' (by omega : 2 ≤ m) with ⟨r, rfl⟩
    have hr1 : 1 ≤ r + 1 := by omega
    have hr : r + 1 < h := by omega
    rw [show r + 2 = (r + 1) + 1 from rfl, evalT_iterD_succ_varTower_succ hr1 hr k]
    refine DegLe.sum _ 0 _ fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : DegLe 0 (evalT h (iterD h i (varTower h (r + 1)))) :=
      degLe_zero_evalT_of_lt i (Nat.le_of_lt hr) (by omega)
    have h2 : DegLe 0 (evalT h (iterD h (k - i) (varTower h ((r + 1) + 1)))) :=
      degLe_zero_evalT_of_lt (k - i) hm (by omega)
    exact DegLe.C_mul _ (h1.mul_degZero h2)
termination_by k => k

/-- **(E1):** For `r + 1 ≤ h`, `evalT h (iterD h r (varTower h (r + 1)))` has degree `≤ 1` and
coefficient of `t` equal to `r!`. -/
theorem degLe_one_and_coeff_one_evalT_sub_one {h : ℕ} :
    ∀ r : ℕ, r + 1 ≤ h →
      DegLe 1 (evalT h (iterD h r (varTower h (r + 1)))) ∧
        (evalT h (iterD h r (varTower h (r + 1)))).coeff 1 = (r.factorial : ℝ)
  | 0, hh => by
    rw [iterD_zero, evalT_varTower_one hh]
    exact ⟨DegLe.X, by simp⟩
  | r + 1, hh => by
    have hr1 : 1 ≤ r + 1 := by omega
    have hr : r + 1 < h := by omega
    rw [evalT_iterD_succ_varTower_succ hr1 hr r, Finset.sum_range_succ]
    have hlow : ∀ i ∈ Finset.range r,
        DegLe 0 (Polynomial.C ((r.choose i : ℝ) * ((i + 1 : ℕ) : ℝ)) *
          (evalT h (iterD h i (varTower h (r + 1))) *
            evalT h (iterD h (r - i) (varTower h (r + 2))))) := by
      intro i hi
      have hir : i < r := Finset.mem_range.mp hi
      have h1 := degLe_zero_evalT_of_lt i (Nat.le_of_lt hr) (by omega)
      have h2 := degLe_zero_evalT_of_lt (r - i) hh (by omega)
      exact DegLe.C_mul _ (h1.mul_degZero h2)
    have hlow_sum : DegLe 0 (∑ i ∈ Finset.range r,
        Polynomial.C ((r.choose i : ℝ) * ((i + 1 : ℕ) : ℝ)) *
          (evalT h (iterD h i (varTower h (r + 1))) *
            evalT h (iterD h (r - i) (varTower h (r + 2))))) :=
      DegLe.sum _ 0 _ hlow
    have hih := degLe_one_and_coeff_one_evalT_sub_one r (Nat.le_of_lt hr)
    have hlast0 : evalT h (iterD h 0 (varTower h (r + 2))) = 1 := by
      rw [iterD_zero, evalT_varTower_of_two_le (by omega) hh]
    have hlast_deg : DegLe 1 (Polynomial.C ((r.choose r : ℝ) * ((r + 1 : ℕ) : ℝ)) *
        (evalT h (iterD h r (varTower h (r + 1))) *
          evalT h (iterD h (r - r) (varTower h (r + 2))))) := by
      rw [Nat.sub_self, hlast0, mul_one]
      exact DegLe.C_mul _ hih.1
    refine ⟨(hlow_sum.mono (by omega : 0 ≤ 1)).add hlast_deg, ?_⟩
    rw [Polynomial.coeff_add, hlow_sum 1 (by omega), zero_add, Nat.sub_self, hlast0, mul_one,
      Polynomial.coeff_C_mul, hih.2, Nat.choose_self, Nat.cast_one, one_mul, Nat.factorial_succ]
    push_cast
    ring

private theorem degLe_two_and_coeff_two_evalT_diag_zero {h : ℕ} (hh : 0 + 2 ≤ h) :
    DegLe 2 (evalT h (iterD h 2 (varTower h 2))) ∧
      2 * (evalT h (iterD h 2 (varTower h 2))).coeff 2 = ((2 : ℕ).factorial : ℝ) := by
  have hr1 : 1 ≤ 1 := le_rfl
  have hr : 1 < h := by omega
  rw [evalT_iterD_succ_varTower_succ hr1 hr 1, Finset.sum_range_succ, Finset.sum_range_one]
  have hI01 : evalT h (iterD h 0 (varTower h 1)) = Polynomial.X :=
    evalT_iterD_varTower_one (by omega) 0
  have hI11 : evalT h (iterD h 1 (varTower h 1)) = Polynomial.X :=
    evalT_iterD_varTower_one (by omega) 1
  have hI02 : evalT h (iterD h 0 (varTower h 2)) = 1 := by
    rw [iterD_zero, evalT_varTower_of_two_le (by omega) hh]
  have hI12 : evalT h (iterD h 1 (varTower h 2)) = Polynomial.X := by
    rw [evalT_iterD_succ_varTower_succ hr1 hr 0, Finset.sum_range_one, hI01, Nat.sub_zero, hI02]
    simp
  rw [hI01, hI11, Nat.sub_zero, Nat.sub_self, hI12, hI02]
  have hexact :
      Polynomial.C ((Nat.choose 1 0 : ℝ) * ((0 + 1 : ℕ) : ℝ)) * (Polynomial.X * Polynomial.X) +
          Polynomial.C ((Nat.choose 1 1 : ℝ) * ((1 + 1 : ℕ) : ℝ)) * (Polynomial.X * 1) =
        Polynomial.X * Polynomial.X + Polynomial.C 2 * Polynomial.X := by
    rw [Nat.choose_zero_right, Nat.choose_self]
    push_cast
    rw [mul_one, one_mul, map_one]
    ring
  rw [hexact]
  have hX2 : DegLe 2 (Polynomial.X * Polynomial.X) := DegLe.X.mul DegLe.X
  have h2X : DegLe 2 (Polynomial.C 2 * Polynomial.X) :=
    (DegLe.C_mul 2 DegLe.X).mono (by omega : 1 ≤ 2)
  refine ⟨hX2.add h2X, ?_⟩
  rw [Polynomial.coeff_add, DegLe.mul_coeff_add DegLe.X DegLe.X, Polynomial.coeff_C_mul,
    DegLe.X 2 (by omega), Polynomial.coeff_X]
  norm_num

private theorem degLe_two_and_coeff_two_evalT_diag_step {h r : ℕ} (hh : r + 1 + 2 ≤ h)
    (hih : DegLe 2 (evalT h (iterD h (r + 2) (varTower h (r + 2)))) ∧
      2 * (evalT h (iterD h (r + 2) (varTower h (r + 2)))).coeff 2 = ((r + 2).factorial : ℝ)) :
    DegLe 2 (evalT h (iterD h (r + 1 + 2) (varTower h (r + 1 + 2)))) ∧
      2 * (evalT h (iterD h (r + 1 + 2) (varTower h (r + 1 + 2)))).coeff 2 =
        ((r + 1 + 2).factorial : ℝ) := by
  have hr1 : 1 ≤ r + 2 := by omega
  have hr : r + 2 < h := by omega
  have hsucc : r + 1 + 2 = (r + 2) + 1 := by omega
  rw [hsucc, evalT_iterD_succ_varTower_succ hr1 hr (r + 2), Finset.sum_range_succ,
    Finset.sum_range_succ]
  have hlow : DegLe 1 (∑ i ∈ Finset.range (r + 1),
      Polynomial.C (((r + 2).choose i : ℝ) * ((i + 1 : ℕ) : ℝ)) *
        (evalT h (iterD h i (varTower h (r + 2))) *
          evalT h (iterD h (r + 2 - i) (varTower h (r + 2 + 1))))) := by
    refine DegLe.sum _ 1 _ fun i hi => ?_
    have hir : i < r + 1 := Finset.mem_range.mp hi
    have h1 := degLe_zero_evalT_of_lt i (Nat.le_of_lt hr) (by omega)
    have h2 : DegLe 1 (evalT h (iterD h (r + 2 - i) (varTower h (r + 2 + 1)))) := by
      by_cases hi0 : i = 0
      · subst hi0
        rw [Nat.sub_zero]
        exact (degLe_one_and_coeff_one_evalT_sub_one (r + 2) hh).1
      · exact (degLe_zero_evalT_of_lt (r + 2 - i) hh (by omega)).mono (by omega)
    exact DegLe.C_mul _ (h1.mul_one_right h2)
  have hmid :
      DegLe 1 (Polynomial.C (((r + 2).choose (r + 1) : ℝ) * (((r + 1) + 1 : ℕ) : ℝ)) *
        (evalT h (iterD h (r + 1) (varTower h (r + 2))) *
          evalT h (iterD h (r + 2 - (r + 1)) (varTower h (r + 2 + 1))))) := by
    have h1 := (degLe_one_and_coeff_one_evalT_sub_one (r + 1) (Nat.le_of_lt hr)).1
    have hsub : r + 2 - (r + 1) = 1 := by omega
    have h2 := degLe_zero_evalT_of_lt 1 hh (by omega)
    rw [hsub]
    exact DegLe.C_mul _ (h1.mul_one_left h2)
  have hlast0 : evalT h (iterD h 0 (varTower h (r + 2 + 1))) = 1 := by
    rw [iterD_zero, evalT_varTower_of_two_le (by omega) hh]
  have hlast :
      DegLe 2 (Polynomial.C (((r + 2).choose (r + 2) : ℝ) * (((r + 2) + 1 : ℕ) : ℝ)) *
        (evalT h (iterD h (r + 2) (varTower h (r + 2))) *
          evalT h (iterD h (r + 2 - (r + 2)) (varTower h (r + 2 + 1))))) := by
    rw [Nat.sub_self, hlast0, mul_one]
    exact DegLe.C_mul _ hih.1
  refine ⟨((hlow.mono (by omega : 1 ≤ 2)).add (hmid.mono (by omega : 1 ≤ 2))).add hlast, ?_⟩
  have hlow2 : (∑ i ∈ Finset.range (r + 1),
      Polynomial.C (((r + 2).choose i : ℝ) * ((i + 1 : ℕ) : ℝ)) *
        (evalT h (iterD h i (varTower h (r + 2))) *
          evalT h (iterD h (r + 2 - i) (varTower h (r + 2 + 1))))).coeff 2 = 0 :=
    hlow 2 (by omega)
  have hmid2 : (Polynomial.C (((r + 2).choose (r + 1) : ℝ) * (((r + 1) + 1 : ℕ) : ℝ)) *
        (evalT h (iterD h (r + 1) (varTower h (r + 2))) *
          evalT h (iterD h (r + 2 - (r + 1)) (varTower h (r + 2 + 1))))).coeff 2 = 0 :=
    hmid 2 (by omega)
  rw [Polynomial.coeff_add, Polynomial.coeff_add, hlow2, hmid2,
    zero_add, zero_add, Nat.sub_self, hlast0, mul_one, Polynomial.coeff_C_mul,
    Nat.choose_self, Nat.cast_one, one_mul]
  have hmul : 2 * (((r + 2 + 1 : ℕ) : ℝ) *
      (evalT h (iterD h (r + 2) (varTower h (r + 2)))).coeff 2) =
      ((r + 2 + 1 : ℕ) : ℝ) * (2 * (evalT h (iterD h (r + 2) (varTower h (r + 2)))).coeff 2) := by
    ring
  rw [hmul, hih.2,
    show (r + 2 + 1 : ℕ).factorial = (r + 2 + 1) * (r + 2).factorial from
      Nat.factorial_succ (r + 2)]
  push_cast
  ring

/-- **(E2):** For `r + 2 ≤ h`, `evalT h (iterD h (r + 2) (varTower h (r + 2)))` has degree `≤ 2` and
satisfies `2 * coeff 2 = (r + 2)!`. -/
theorem degLe_two_and_coeff_two_evalT_diag {h : ℕ} :
    ∀ r : ℕ, r + 2 ≤ h →
      DegLe 2 (evalT h (iterD h (r + 2) (varTower h (r + 2)))) ∧
        2 * (evalT h (iterD h (r + 2) (varTower h (r + 2)))).coeff 2 = ((r + 2).factorial : ℝ)
  | 0, hh => degLe_two_and_coeff_two_evalT_diag_zero hh
  | r + 1, hh =>
      degLe_two_and_coeff_two_evalT_diag_step hh
        (degLe_two_and_coeff_two_evalT_diag r (by omega))

/-- **(D_j-1a):** For `2 ≤ j.1` and `j.1 + k < m ≤ h`,
`evalPDerivT h j (iterD h k (varTower h m)) = 0`. -/
theorem evalPDerivT_iterD_varTower_eq_zero {h : ℕ} :
    ∀ (k : ℕ) {m : ℕ} (_hm : m ≤ h) (j : Fin (h + 1)) (_hj : 2 ≤ j.1) (_hlt : j.1 + k < m),
      evalPDerivT h j (iterD h k (varTower h m)) = 0
  | 0, m, hm, j, hj, hlt => by
    rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ m) with ⟨r, rfl⟩
    rw [iterD_zero, varTower_succ_eq_X (by omega), evalPDerivT_X]
    have hne : (⟨r + 1, Nat.succ_lt_succ (by omega)⟩ : Fin (h + 1)) ≠ j := by
      intro heq
      have : r + 1 = j.1 := congrArg Fin.val heq
      omega
    simp [hne]
  | k + 1, m, hm, j, hj, hlt => by
    rcases Nat.exists_eq_add_of_le' (by omega : 3 ≤ m) with ⟨r, rfl⟩
    have hr1 : 1 ≤ r + 2 := by omega
    have hr : r + 2 < h := by omega
    have h1j : 1 ≤ j.1 := by omega
    have hsucc : r + 3 = (r + 2) + 1 := by omega
    rw [hsucc, evalPDerivT_iterD_succ_varTower_succ hr1 hr h1j k]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := evalPDerivT_iterD_varTower_eq_zero i (Nat.le_of_lt hr) j hj (by omega)
    have h2 := evalPDerivT_iterD_varTower_eq_zero (k - i) hm j hj (by omega)
    rw [h1, h2]
    ring
termination_by k => k

/-- **(D_j-1b):** For `2 ≤ j.1` and `j.1 + k = m ≤ h`,
`evalPDerivT h j (iterD h k (varTower h m)) = Polynomial.C (k.factorial : ℝ)`. -/
theorem evalPDerivT_iterD_varTower_diag {h : ℕ} :
    ∀ (k : ℕ) {m : ℕ} (_hm : m ≤ h) (j : Fin (h + 1)) (_hj : 2 ≤ j.1) (_hdiag : j.1 + k = m),
      evalPDerivT h j (iterD h k (varTower h m)) = Polynomial.C (k.factorial : ℝ)
  | 0, m, hm, j, hj, hdiag => by
    rcases Nat.exists_eq_add_of_le' (by omega : 2 ≤ m) with ⟨r, rfl⟩
    rw [iterD_zero, varTower_succ_eq_X (by omega), evalPDerivT_X]
    have heq : (⟨r + 2, Nat.succ_lt_succ (by omega)⟩ : Fin (h + 1)) = j := by
      ext
      dsimp
      omega
    simp [heq]
  | k + 1, m, hm, j, hj, hdiag => by
    rcases Nat.exists_eq_add_of_le' (by omega : 3 ≤ m) with ⟨r, rfl⟩
    have hr1 : 1 ≤ r + 2 := by omega
    have hr : r + 2 < h := by omega
    have h1j : 1 ≤ j.1 := by omega
    have hsucc : r + 3 = (r + 2) + 1 := by omega
    rw [hsucc, evalPDerivT_iterD_succ_varTower_succ hr1 hr h1j k, Finset.sum_range_succ]
    have hlow : ∑ i ∈ Finset.range k,
        Polynomial.C ((k.choose i : ℝ) * ((i + 1 : ℕ) : ℝ)) *
          (evalPDerivT h j (iterD h i (varTower h (r + 2))) *
              evalT h (iterD h (k - i) (varTower h ((r + 2) + 1))) +
            evalT h (iterD h i (varTower h (r + 2))) *
              evalPDerivT h j (iterD h (k - i) (varTower h ((r + 2) + 1)))) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hik : i < k := Finset.mem_range.mp hi
      have h1 := evalPDerivT_iterD_varTower_eq_zero i (Nat.le_of_lt hr) j hj (by omega)
      have h2 := evalPDerivT_iterD_varTower_eq_zero (k - i) hm j hj (by omega)
      rw [h1, h2]
      ring
    have hlast2 : evalPDerivT h j (iterD h 0 (varTower h ((r + 2) + 1))) = 0 :=
      evalPDerivT_iterD_varTower_eq_zero 0 hm j hj (by omega)
    have hih : evalPDerivT h j (iterD h k (varTower h (r + 2))) =
        Polynomial.C (k.factorial : ℝ) :=
      evalPDerivT_iterD_varTower_diag k (Nat.le_of_lt hr) j hj (by omega)
    have hlast0 : evalT h (iterD h 0 (varTower h ((r + 2) + 1))) = 1 := by
      rw [iterD_zero, evalT_varTower_of_two_le (by omega) hm]
    rw [hlow, zero_add, Nat.sub_self, hlast2, hlast0, hih, Nat.choose_self, Nat.cast_one,
      one_mul, mul_one, mul_zero, add_zero, ← map_mul, Nat.factorial_succ]
    simp [mul_comm]

/-- **(D_j-2):** For `2 ≤ j.1` and `k + 1 < m ≤ h`,
`evalPDerivT h j (iterD h k (varTower h m))` has degree `≤ 0`. -/
theorem degLe_zero_evalPDerivT_of_lt {h : ℕ} :
    ∀ (k : ℕ) {m : ℕ} (_hm : m ≤ h) (j : Fin (h + 1)) (_hj : 2 ≤ j.1) (_hlt : k + 1 < m),
      DegLe 0 (evalPDerivT h j (iterD h k (varTower h m)))
  | 0, m, hm, j, hj, hlt => by
    rcases Nat.exists_eq_add_of_le' (by omega : 2 ≤ m) with ⟨r, rfl⟩
    rw [iterD_zero, varTower_succ_eq_X (by omega), evalPDerivT_X]
    split_ifs
    · exact DegLe.C 1
    · exact DegLe.zero 0
  | k + 1, m, hm, j, hj, hlt => by
    rcases Nat.exists_eq_add_of_le' (by omega : 3 ≤ m) with ⟨r, rfl⟩
    have hr1 : 1 ≤ r + 2 := by omega
    have hr : r + 2 < h := by omega
    have h1j : 1 ≤ j.1 := by omega
    have hsucc : r + 3 = (r + 2) + 1 := by omega
    rw [hsucc, evalPDerivT_iterD_succ_varTower_succ hr1 hr h1j k]
    refine DegLe.sum _ 0 _ fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hd1 := degLe_zero_evalPDerivT_of_lt i (Nat.le_of_lt hr) j hj (by omega)
    have he1 := degLe_zero_evalT_of_lt (k - i) hm (by omega)
    have he2 := degLe_zero_evalT_of_lt i (Nat.le_of_lt hr) (by omega)
    have hd2 := degLe_zero_evalPDerivT_of_lt (k - i) hm j hj (by omega)
    exact DegLe.C_mul _ ((hd1.mul_degZero he1).add (he2.mul_degZero hd2))
termination_by k => k

/-- **(D_j-3a):** For `2 ≤ j.1` and `r + 1 ≤ h`,
`evalPDerivT h j (iterD h r (varTower h (r + 1)))` has degree `≤ 1`. -/
theorem degLe_one_evalPDerivT_sub_one {h : ℕ} :
    ∀ (r : ℕ) (_hh : r + 1 ≤ h) (j : Fin (h + 1)) (_hj : 2 ≤ j.1),
      DegLe 1 (evalPDerivT h j (iterD h r (varTower h (r + 1))))
  | 0, hh, j, hj => by
    rw [evalPDerivT_iterD_varTower_one_of_ne_one hh (by omega) 0]
    exact DegLe.zero 1
  | r + 1, hh, j, hj => by
    have hr1 : 1 ≤ r + 1 := by omega
    have hr : r + 1 < h := by omega
    have h1j : 1 ≤ j.1 := by omega
    rw [evalPDerivT_iterD_succ_varTower_succ hr1 hr h1j r, Finset.sum_range_succ]
    have hlow : DegLe 0 (∑ i ∈ Finset.range r,
        Polynomial.C ((r.choose i : ℝ) * ((i + 1 : ℕ) : ℝ)) *
          (evalPDerivT h j (iterD h i (varTower h (r + 1))) *
              evalT h (iterD h (r - i) (varTower h (r + 2))) +
            evalT h (iterD h i (varTower h (r + 1))) *
              evalPDerivT h j (iterD h (r - i) (varTower h (r + 2))))) := by
      refine DegLe.sum _ 0 _ fun i hi => ?_
      have hir : i < r := Finset.mem_range.mp hi
      have hd1 := degLe_zero_evalPDerivT_of_lt i (Nat.le_of_lt hr) j hj (by omega)
      have he1 := degLe_zero_evalT_of_lt (r - i) hh (by omega)
      have he2 := degLe_zero_evalT_of_lt i (Nat.le_of_lt hr) (by omega)
      have hd2 := degLe_zero_evalPDerivT_of_lt (r - i) hh j hj (by omega)
      exact DegLe.C_mul _ ((hd1.mul_degZero he1).add (he2.mul_degZero hd2))
    have hlast_hd1 := degLe_one_evalPDerivT_sub_one r (Nat.le_of_lt hr) j hj
    have hlast_he1 : DegLe 0 (evalT h (iterD h 0 (varTower h (r + 2)))) := by
      rw [iterD_zero, evalT_varTower_of_two_le (by omega) hh]
      exact DegLe.C 1
    have hlast_he2 := (degLe_one_and_coeff_one_evalT_sub_one r (Nat.le_of_lt hr)).1
    have hlast_hd2 : DegLe 0 (evalPDerivT h j (iterD h 0 (varTower h (r + 2)))) := by
      rw [iterD_zero, varTower_succ_eq_X (by omega), evalPDerivT_X]
      split_ifs
      · exact DegLe.C 1
      · exact DegLe.zero 0
    have hlast :
        DegLe 1 (Polynomial.C ((r.choose r : ℝ) * ((r + 1 : ℕ) : ℝ)) *
          (evalPDerivT h j (iterD h r (varTower h (r + 1))) *
              evalT h (iterD h (r - r) (varTower h (r + 2))) +
            evalT h (iterD h r (varTower h (r + 1))) *
              evalPDerivT h j (iterD h (r - r) (varTower h (r + 2))))) := by
      rw [Nat.sub_self]
      exact DegLe.C_mul _ ((hlast_hd1.mul_one_left hlast_he1).add
        (hlast_he2.mul_one_left hlast_hd2))
    exact (hlow.mono (by omega : 0 ≤ 1)).add hlast

/-- **(D_j-3b):** For `j = 2` and `r + 2 ≤ h`,
`(evalPDerivT h ⟨2, _⟩ (iterD h (r + 1) (varTower h (r + 2)))).coeff 1 = (r + 1)!`. -/
theorem coeff_one_evalPDerivT_two_sub_one {h : ℕ} (hh : 2 ≤ h) :
    ∀ (r : ℕ) (_hr : r + 2 ≤ h),
      (evalPDerivT h ⟨2, by omega⟩ (iterD h (r + 1) (varTower h (r + 2)))).coeff 1 =
        ((r + 1).factorial : ℝ)
  | 0, hr => by
    rw [evalPDerivT_iterD_succ_varTower_succ (by omega : 1 ≤ 1) (by omega : 1 < h)
      (show 1 ≤ (⟨2, by omega⟩ : Fin (h + 1)).1 by dsimp; omega) 0, Finset.sum_range_one]
    have hd1 : evalPDerivT h ⟨2, by omega⟩ (iterD h 0 (varTower h 1)) = 0 :=
      evalPDerivT_iterD_varTower_one_of_ne_one (by omega) (by simp) 0
    have he2 : evalT h (iterD h 0 (varTower h 1)) = Polynomial.X :=
      evalT_iterD_varTower_one (by omega) 0
    have h02 : evalT h (iterD h 0 (varTower h 2)) = 1 := by
      rw [iterD_zero, evalT_varTower_of_two_le (by omega) hr]
    have hd2 : evalPDerivT h ⟨2, by omega⟩ (iterD h 0 (varTower h 2)) = 1 := by
      rw [iterD_zero, varTower_succ_eq_X (by omega), evalPDerivT_X]
      simp
    rw [Nat.sub_zero, hd1, he2, h02, hd2]
    simp
  | r + 1, hr => by
    have hr1 : 1 ≤ r + 2 := by omega
    have hrh : r + 2 < h := by omega
    rw [evalPDerivT_iterD_succ_varTower_succ hr1 hrh
      (show 1 ≤ (⟨2, by omega⟩ : Fin (h + 1)).1 by dsimp; omega) (r + 1), Finset.sum_range_succ]
    have hlow : DegLe 0 (∑ i ∈ Finset.range (r + 1),
        Polynomial.C (((r + 1).choose i : ℝ) * ((i + 1 : ℕ) : ℝ)) *
          (evalPDerivT h ⟨2, by omega⟩ (iterD h i (varTower h (r + 2))) *
              evalT h (iterD h (r + 1 - i) (varTower h (r + 3))) +
            evalT h (iterD h i (varTower h (r + 2))) *
              evalPDerivT h ⟨2, by omega⟩ (iterD h (r + 1 - i) (varTower h (r + 3))))) := by
      refine DegLe.sum _ 0 _ fun i hi => ?_
      have hir : i < r + 1 := Finset.mem_range.mp hi
      have hd1 := degLe_zero_evalPDerivT_of_lt i (Nat.le_of_lt hrh) ⟨2, by omega⟩ (by simp)
        (by omega)
      have he1 := degLe_zero_evalT_of_lt (r + 1 - i) hr (by omega)
      have he2 := degLe_zero_evalT_of_lt i (Nat.le_of_lt hrh) (by omega)
      have hd2 := degLe_zero_evalPDerivT_of_lt (r + 1 - i) hr ⟨2, by omega⟩ (by simp) (by omega)
      exact DegLe.C_mul _ ((hd1.mul_degZero he1).add (he2.mul_degZero hd2))
    have hlast0 : evalT h (iterD h 0 (varTower h (r + 3))) = 1 := by
      rw [iterD_zero, evalT_varTower_of_two_le (by omega) hr]
    have hlast_d0 : evalPDerivT h ⟨2, by omega⟩ (iterD h 0 (varTower h (r + 3))) = 0 :=
      evalPDerivT_iterD_varTower_eq_zero 0 hr ⟨2, by omega⟩ (by simp) (by simp)
    rw [Polynomial.coeff_add, hlow 1 (by omega), zero_add, Nat.sub_self, hlast0, hlast_d0,
      mul_one, mul_zero, add_zero, Polynomial.coeff_C_mul,
      coeff_one_evalPDerivT_two_sub_one hh r (Nat.le_of_lt hrh),
      Nat.choose_self, Nat.cast_one, one_mul,
      show (r + 1 + 1 : ℕ).factorial = (r + 2) * (r + 1).factorial from
        Nat.factorial_succ (r + 1)]
    push_cast
    ring

/-- **(D_0-1):** For `k + 2 < m ≤ h`, `evalPDerivT h 0 (iterD h k (varTower h m))` has degree `≤ 0`. -/
theorem degLe_zero_evalPDerivT_zero_of_lt {h : ℕ} :
    ∀ (k : ℕ) {m : ℕ} (_hm : m ≤ h) (_hlt : k + 2 < m),
      DegLe 0 (evalPDerivT h 0 (iterD h k (varTower h m)))
  | 0, m, hm, hlt => by
    rcases Nat.exists_eq_add_of_le' (by omega : 3 ≤ m) with ⟨r, rfl⟩
    rw [iterD_zero, varTower_succ_eq_X (by omega), evalPDerivT_X]
    have hne : (⟨r + 3, Nat.succ_lt_succ (by omega)⟩ : Fin (h + 1)) ≠ 0 := by
      intro heq
      have : r + 3 = 0 := congrArg Fin.val heq
      omega
    simp only [hne, ↓reduceIte]
    exact DegLe.zero 0
  | k + 1, m, hm, hlt => by
    rcases Nat.exists_eq_add_of_le' (by omega : 4 ≤ m) with ⟨r, rfl⟩
    have hr1 : 1 ≤ r + 3 := by omega
    have hr : r + 3 < h := by omega
    have hsucc : r + 4 = (r + 3) + 1 := by omega
    rw [hsucc, evalPDerivT_zero_iterD_succ_varTower_succ hr1 hr k]
    refine DegLe.sum _ 0 _ fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hd1 := degLe_zero_evalPDerivT_zero_of_lt i (Nat.le_of_lt hr) (by omega)
    have he1 := degLe_zero_evalT_of_lt (i + 1) (Nat.le_of_lt hr) (by omega)
    have he2 := degLe_zero_evalT_of_lt (k - i) hm (by omega)
    have he3 := degLe_zero_evalT_of_lt i (Nat.le_of_lt hr) (by omega)
    have hd2 := degLe_zero_evalPDerivT_zero_of_lt (k - i) hm (by omega)
    exact DegLe.C_mul _ ((((DegLe.C_mul _ hd1).add he1).mul_degZero he2).add
      ((DegLe.C_mul _ he3).mul_degZero hd2))
termination_by k => k

/-- **(D_0-2):** For `r + 2 ≤ h`, `evalPDerivT h 0 (iterD h r (varTower h (r + 2)))` has
degree `≤ 1` and `coeff 1 = r * r!`. -/
theorem degLe_one_and_coeff_one_evalPDerivT_zero_sub_two {h : ℕ} :
    ∀ (r : ℕ) (_hr : r + 2 ≤ h),
      DegLe 1 (evalPDerivT h 0 (iterD h r (varTower h (r + 2)))) ∧
        (evalPDerivT h 0 (iterD h r (varTower h (r + 2)))).coeff 1 = (r : ℝ) * (r.factorial : ℝ)
  | 0, hr => by
    rw [iterD_zero, varTower_succ_eq_X (by omega), evalPDerivT_X]
    have hne : (⟨2, Nat.succ_lt_succ (by omega)⟩ : Fin (h + 1)) ≠ 0 := by simp
    simp only [hne, ↓reduceIte, Nat.cast_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
    exact ⟨DegLe.zero 1, by simp⟩
  | r + 1, hr => by
    have hr1 : 1 ≤ r + 2 := by omega
    have hrh : r + 2 < h := by omega
    rw [show (r + 1) + 2 = (r + 2) + 1 from rfl,
      evalPDerivT_zero_iterD_succ_varTower_succ hr1 hrh r, Finset.sum_range_succ]
    have hlow : DegLe 0 (∑ i ∈ Finset.range r,
        Polynomial.C (r.choose i : ℝ) *
          ((Polynomial.C ((i + 1 : ℕ) : ℝ) * evalPDerivT h 0 (iterD h i (varTower h (r + 2))) +
              evalT h (iterD h (i + 1) (varTower h (r + 2)))) *
            evalT h (iterD h (r - i) (varTower h ((r + 2) + 1))) +
            Polynomial.C ((i + 1 : ℕ) : ℝ) * evalT h (iterD h i (varTower h (r + 2))) *
              evalPDerivT h 0 (iterD h (r - i) (varTower h ((r + 2) + 1))))) := by
      refine DegLe.sum _ 0 _ fun i hi => ?_
      have hir : i < r := Finset.mem_range.mp hi
      have hd1 := degLe_zero_evalPDerivT_zero_of_lt i (Nat.le_of_lt hrh) (by omega)
      have he1 := degLe_zero_evalT_of_lt (i + 1) (Nat.le_of_lt hrh) (by omega)
      have he2 := degLe_zero_evalT_of_lt (r - i) hr (by omega)
      have he3 := degLe_zero_evalT_of_lt i (Nat.le_of_lt hrh) (by omega)
      have hd2 := degLe_zero_evalPDerivT_zero_of_lt (r - i) hr (by omega)
      exact DegLe.C_mul _ ((((DegLe.C_mul _ hd1).add he1).mul_degZero he2).add
        ((DegLe.C_mul _ he3).mul_degZero hd2))
    have hih := degLe_one_and_coeff_one_evalPDerivT_zero_sub_two r (Nat.le_of_lt hrh)
    have hE1 := degLe_one_and_coeff_one_evalT_sub_one (r + 1) (Nat.le_of_lt hrh)
    have hlast0 : evalT h (iterD h 0 (varTower h ((r + 2) + 1))) = 1 := by
      rw [iterD_zero, evalT_varTower_of_two_le (by omega) hr]
    have hlast_d0 : evalPDerivT h 0 (iterD h 0 (varTower h ((r + 2) + 1))) = 0 := by
      rw [iterD_zero, varTower_succ_eq_X (by omega), evalPDerivT_X]
      simp
    have hlast_deg : DegLe 1 (Polynomial.C (r.choose r : ℝ) *
        ((Polynomial.C ((r + 1 : ℕ) : ℝ) * evalPDerivT h 0 (iterD h r (varTower h (r + 2))) +
            evalT h (iterD h (r + 1) (varTower h (r + 2)))) *
          evalT h (iterD h (r - r) (varTower h ((r + 2) + 1))) +
          Polynomial.C ((r + 1 : ℕ) : ℝ) * evalT h (iterD h r (varTower h (r + 2))) *
            evalPDerivT h 0 (iterD h (r - r) (varTower h ((r + 2) + 1))))) := by
      rw [Nat.sub_self, hlast0, hlast_d0, mul_one, mul_zero, add_zero]
      exact DegLe.C_mul _ ((DegLe.C_mul _ hih.1).add hE1.1)
    refine ⟨(hlow.mono (by omega : 0 ≤ 1)).add hlast_deg, ?_⟩
    rw [Polynomial.coeff_add, hlow 1 (by omega), zero_add, Nat.sub_self, hlast0, hlast_d0,
      mul_one, mul_zero, add_zero, Polynomial.coeff_C_mul, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, hih.2, hE1.2, Nat.choose_self, Nat.cast_one, one_mul,
      show (r + 1).factorial = (r + 1) * r.factorial from Nat.factorial_succ r]
    push_cast
    ring

/-- **(D_0-3):** For `r + 2 ≤ h`, `evalPDerivT h 0 (iterD h (r + 1) (varTower h (r + 2)))` has
degree `≤ 2` and satisfies `2 * coeff 2 = r * (r + 1)!`. -/
theorem degLe_two_and_coeff_two_evalPDerivT_zero_sub_one {h : ℕ} :
    ∀ (r : ℕ) (_hr : r + 2 ≤ h),
      DegLe 2 (evalPDerivT h 0 (iterD h (r + 1) (varTower h (r + 2)))) ∧
        2 * (evalPDerivT h 0 (iterD h (r + 1) (varTower h (r + 2)))).coeff 2 =
          (r : ℝ) * ((r + 1).factorial : ℝ)
  | 0, hr => by
    rw [evalPDerivT_zero_iterD_succ_varTower_succ (by omega : 1 ≤ 1) (by omega : 1 < h) 0,
      Finset.sum_range_one]
    have hd1 : evalPDerivT h 0 (iterD h 0 (varTower h 1)) = 0 :=
      evalPDerivT_iterD_varTower_one_of_ne_one (by omega) (by simp) 0
    have he1 : evalT h (iterD h 1 (varTower h 1)) = Polynomial.X :=
      evalT_iterD_varTower_one (by omega) 1
    have h02 : evalT h (iterD h 0 (varTower h 2)) = 1 := by
      rw [iterD_zero, evalT_varTower_of_two_le (by omega) hr]
    have hd2 : evalPDerivT h 0 (iterD h 0 (varTower h 2)) = 0 := by
      rw [iterD_zero, varTower_succ_eq_X (by omega), evalPDerivT_X]
      simp
    simp only [Nat.choose_zero_right, Nat.cast_one, map_one, hd1, mul_zero,
      zero_add, he1, Nat.sub_zero, h02, mul_one, hd2, add_zero, one_mul]
    refine ⟨DegLe.X.mono (by omega : 1 ≤ 2), ?_⟩
    norm_num [Polynomial.coeff_X]
  | r + 1, hr => by
    have hr1 : 1 ≤ r + 2 := by omega
    have hrh : r + 2 < h := by omega
    rw [show (r + 1) + 1 = r + 2 from rfl,
      evalPDerivT_zero_iterD_succ_varTower_succ hr1 hrh (r + 1), Finset.sum_range_succ,
      Finset.sum_range_succ]
    have hlow : DegLe 1 (∑ i ∈ Finset.range r,
        Polynomial.C ((r + 1).choose i : ℝ) *
          ((Polynomial.C ((i + 1 : ℕ) : ℝ) * evalPDerivT h 0 (iterD h i (varTower h (r + 2))) +
              evalT h (iterD h (i + 1) (varTower h (r + 2)))) *
            evalT h (iterD h (r + 1 - i) (varTower h (r + 3))) +
            Polynomial.C ((i + 1 : ℕ) : ℝ) * evalT h (iterD h i (varTower h (r + 2))) *
              evalPDerivT h 0 (iterD h (r + 1 - i) (varTower h (r + 3))))) := by
      refine DegLe.sum _ 1 _ fun i hi => ?_
      have hir : i < r := Finset.mem_range.mp hi
      have hd1 := degLe_zero_evalPDerivT_zero_of_lt i (Nat.le_of_lt hrh) (by omega)
      have he1 := degLe_zero_evalT_of_lt (i + 1) (Nat.le_of_lt hrh) (by omega)
      have he2 := degLe_zero_evalT_of_lt (r + 1 - i) hr (by omega)
      have he3 := degLe_zero_evalT_of_lt i (Nat.le_of_lt hrh) (by omega)
      have hd2 : DegLe 1 (evalPDerivT h 0 (iterD h (r + 1 - i) (varTower h (r + 3)))) := by
        by_cases hi0 : i = 0
        · subst hi0
          rw [Nat.sub_zero]
          exact (degLe_one_and_coeff_one_evalPDerivT_zero_sub_two (r + 1) hr).1
        · exact (degLe_zero_evalPDerivT_zero_of_lt (r + 1 - i) hr (by omega)).mono (by omega)
      have hterm1 : DegLe 1
          ((Polynomial.C ((i + 1 : ℕ) : ℝ) * evalPDerivT h 0 (iterD h i (varTower h (r + 2))) +
              evalT h (iterD h (i + 1) (varTower h (r + 2)))) *
            evalT h (iterD h (r + 1 - i) (varTower h (r + 3)))) :=
        ((((DegLe.C_mul _ hd1).add he1).mul_degZero he2).mono (by omega : 0 ≤ 1))
      have hterm2 : DegLe 1
          (Polynomial.C ((i + 1 : ℕ) : ℝ) * evalT h (iterD h i (varTower h (r + 2))) *
            evalPDerivT h 0 (iterD h (r + 1 - i) (varTower h (r + 3)))) :=
        (DegLe.C_mul _ he3).mul_one_right hd2
      exact DegLe.C_mul _ (hterm1.add hterm2)
    have hmid :
        DegLe 1 (Polynomial.C ((r + 1).choose r : ℝ) *
          ((Polynomial.C ((r + 1 : ℕ) : ℝ) * evalPDerivT h 0 (iterD h r (varTower h (r + 2))) +
              evalT h (iterD h (r + 1) (varTower h (r + 2)))) *
            evalT h (iterD h (r + 1 - r) (varTower h (r + 3))) +
            Polynomial.C ((r + 1 : ℕ) : ℝ) * evalT h (iterD h r (varTower h (r + 2))) *
              evalPDerivT h 0 (iterD h (r + 1 - r) (varTower h (r + 3))))) := by
      have hsub : r + 1 - r = 1 := by omega
      rw [hsub]
      have hd1 := (degLe_one_and_coeff_one_evalPDerivT_zero_sub_two r (Nat.le_of_lt hrh)).1
      have he1 := (degLe_one_and_coeff_one_evalT_sub_one (r + 1) (Nat.le_of_lt hrh)).1
      have he2 := degLe_zero_evalT_of_lt 1 hr (by omega)
      have he3 := degLe_zero_evalT_of_lt r (Nat.le_of_lt hrh) (by omega)
      have hd2 : DegLe 1 (evalPDerivT h 0 (iterD h 1 (varTower h (r + 3)))) := by
        by_cases hr0 : r = 0
        · subst hr0
          exact (degLe_one_and_coeff_one_evalPDerivT_zero_sub_two 1 hr).1
        · exact (degLe_zero_evalPDerivT_zero_of_lt 1 hr (by omega)).mono (by omega)
      have hterm1 : DegLe 1
          ((Polynomial.C ((r + 1 : ℕ) : ℝ) * evalPDerivT h 0 (iterD h r (varTower h (r + 2))) +
              evalT h (iterD h (r + 1) (varTower h (r + 2)))) *
            evalT h (iterD h 1 (varTower h (r + 3)))) :=
        ((DegLe.C_mul _ hd1).add he1).mul_one_left he2
      have hterm2 : DegLe 1
          (Polynomial.C ((r + 1 : ℕ) : ℝ) * evalT h (iterD h r (varTower h (r + 2))) *
            evalPDerivT h 0 (iterD h 1 (varTower h (r + 3)))) :=
        (DegLe.C_mul _ he3).mul_one_right hd2
      exact DegLe.C_mul _ (hterm1.add hterm2)
    have hih := degLe_two_and_coeff_two_evalPDerivT_zero_sub_one r (Nat.le_of_lt hrh)
    have hE2 := degLe_two_and_coeff_two_evalT_diag r (Nat.le_of_lt hrh)
    have hlast0 : evalT h (iterD h 0 (varTower h (r + 3))) = 1 := by
      rw [iterD_zero, evalT_varTower_of_two_le (by omega) hr]
    have hlast_d0 : evalPDerivT h 0 (iterD h 0 (varTower h (r + 3))) = 0 := by
      rw [iterD_zero, varTower_succ_eq_X (by omega), evalPDerivT_X]
      simp
    have hlast :
        DegLe 2 (Polynomial.C ((r + 1).choose (r + 1) : ℝ) *
          ((Polynomial.C ((r + 1 + 1 : ℕ) : ℝ) *
              evalPDerivT h 0 (iterD h (r + 1) (varTower h (r + 2))) +
              evalT h (iterD h (r + 2) (varTower h (r + 2)))) *
            evalT h (iterD h (r + 1 - (r + 1)) (varTower h (r + 3))) +
            Polynomial.C ((r + 1 + 1 : ℕ) : ℝ) * evalT h (iterD h (r + 1) (varTower h (r + 2))) *
              evalPDerivT h 0 (iterD h (r + 1 - (r + 1)) (varTower h (r + 3))))) := by
      rw [Nat.sub_self, hlast0, hlast_d0, mul_one, mul_zero, add_zero]
      exact DegLe.C_mul _ ((DegLe.C_mul _ hih.1).add hE2.1)
    refine ⟨((hlow.mono (by omega : 1 ≤ 2)).add (hmid.mono (by omega : 1 ≤ 2))).add hlast, ?_⟩
    rw [Polynomial.coeff_add, Polynomial.coeff_add, hlow 2 (by omega), hmid 2 (by omega),
      zero_add, zero_add, Nat.sub_self, hlast0, hlast_d0, mul_one, mul_zero, add_zero,
      Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Nat.choose_self, Nat.cast_one, one_mul]
    have hring :
        2 * (((r + 1 + 1 : ℕ) : ℝ) *
            (evalPDerivT h 0 (iterD h (r + 1) (varTower h (r + 2)))).coeff 2 +
            (evalT h (iterD h (r + 2) (varTower h (r + 2)))).coeff 2) =
          ((r + 1 + 1 : ℕ) : ℝ) *
            (2 * (evalPDerivT h 0 (iterD h (r + 1) (varTower h (r + 2)))).coeff 2) +
            2 * (evalT h (iterD h (r + 2) (varTower h (r + 2)))).coeff 2 := by
      ring
    rw [hring, hih.2, hE2.2,
      show (r + 1 + 1 : ℕ).factorial = (r + 2) * (r + 1).factorial from
        Nat.factorial_succ (r + 1)]
    push_cast
    ring

/-! ## Section 5: All-Height Nonvanishing of `(jacMatrix (f1OdeJetPolyPred h hh)).det` -/

/-- Direct point-evaluation check for `h = 2`: `(jacMatrix (f1OdeJetPolyPred 2 _)).det ≠ 0`. -/
theorem det_jacMatrix_f1OdeJetPolyPred_two_ne_zero :
    (jacMatrix (f1OdeJetPolyPred 2 (by omega))).det ≠ 0 := by
  intro h0
  have heval :
      (Matrix.of fun j i : Fin 3 => eval (xZeroOne 2) (pderiv j (f1OdeJetPolyPred 2 (by omega) i))).det =
        0 := by
    have hmap :
        (Matrix.of fun j i : Fin 3 =>
            eval (xZeroOne 2) (pderiv j (f1OdeJetPolyPred 2 (by omega) i))) =
          (eval (xZeroOne 2)).mapMatrix (jacMatrix (f1OdeJetPolyPred 2 (by omega))) := rfl
    rw [hmap, ← RingHom.map_det, h0, map_zero]
  have hmat :
      (Matrix.of fun j i : Fin 3 =>
          eval (xZeroOne 2) (pderiv j (f1OdeJetPolyPred 2 (by omega) i))) =
        Matrix.of ![![0, 0, 1], ![1, 0, 1], ![0, 1, 1]] := by
    ext j i
    fin_cases i <;> fin_cases j <;>
      simp [f1OdeJetPolyPred, jetPoly, varDeriv, LPoly, varTower, xZeroOne]
  rw [hmat, Matrix.det_fin_three] at heval
  norm_num at heval

/-- Univariate polynomial Jacobian matrix `(evalPDerivT h j (f1OdeJetPolyPred h hh i))_{j, i}`. -/
noncomputable def jacF1EvalT (h : ℕ) (hh : 1 ≤ h) :
    Matrix (Fin (h + 1)) (Fin (h + 1)) (Polynomial ℝ) :=
  Matrix.of fun j i => evalPDerivT h j (f1OdeJetPolyPred h hh i)

/-- Deleting row `1` (`X 1`) and column `0` (`f_1`) from `jacF1EvalT h hh`. -/
noncomputable def jacF1Sub (h : ℕ) (hh : 1 ≤ h) : Matrix (Fin h) (Fin h) (Polynomial ℝ) :=
  (jacF1EvalT h hh).submatrix (⟨1, by omega⟩ : Fin (h + 1)).succAbove Fin.succ

theorem det_jacF1EvalT_eq_neg_sub (h : ℕ) (hh : 1 ≤ h) :
    (jacF1EvalT h hh).det = -(jacF1Sub h hh).det := by
  rw [Matrix.det_succ_column_zero]
  let j₀ : Fin (h + 1) := ⟨1, by omega⟩
  rw [Finset.sum_eq_single j₀]
  · have hj0_val : (j₀ : ℕ) = 1 := rfl
    have hcol : jacF1EvalT h hh j₀ 0 = 1 := by
      simp [jacF1EvalT, f1OdeJetPolyPred, j₀]
    rw [hj0_val, pow_one, hcol, mul_one]
    change (-1 : Polynomial ℝ) * (jacF1Sub h hh).det = -(jacF1Sub h hh).det
    ring
  · intro j _ hjne
    have hne : (⟨1, by omega⟩ : Fin (h + 1)) ≠ j := fun heq => hjne heq.symm
    have hcol : jacF1EvalT h hh j 0 = 0 := by
      simp [jacF1EvalT, f1OdeJetPolyPred, hne]
    rw [hcol, mul_zero, zero_mul]
  · intro hj
    exact (hj (Finset.mem_univ j₀)).elim

/-- Row permutation moving `(h - 2, ..., 1, 0)` into `(0, ..., h - 2, h - 1)` in `Fin h`. -/
def permRow (h : ℕ) (hh : 1 ≤ h) : Equiv.Perm (Fin h) where
  toFun r := if hr : r.1 = h - 1 then ⟨0, by omega⟩ else ⟨h - 1 - r.1, by omega⟩
  invFun x := if hx : x.1 = 0 then ⟨h - 1, by omega⟩ else ⟨h - 1 - x.1, by omega⟩
  left_inv r := by
    apply Fin.ext
    have hr_lt : r.1 < h := r.2
    by_cases hr : r.1 = h - 1
    · simp [hr]
    · have hne : h - 1 - r.1 ≠ 0 := by omega
      simp [hr, hne]
      omega
  right_inv x := by
    apply Fin.ext
    have hx_lt : x.1 < h := x.2
    by_cases hx : x.1 = 0
    · simp [hx]
    · have hne : h - 1 - x.1 ≠ h - 1 := by omega
      simp [hx, hne]
      omega

/-- Row-permuted `h × h` univariate Jacobian matrix in `Polynomial ℝ`. -/
noncomputable def jacF1Perm (h : ℕ) (hh : 1 ≤ h) : Matrix (Fin h) (Fin h) (Polynomial ℝ) :=
  (jacF1Sub h hh).submatrix (permRow h hh) id

theorem jacF1Perm_apply_of_lt (h : ℕ) (hh : 1 ≤ h) {r : Fin h} (hr : r.1 < h - 1) (k : Fin h) :
    jacF1Perm h hh r k = evalPDerivT h ⟨h - r.1, by omega⟩ (iterD h k.1 (varTower h h)) := by
  dsimp [jacF1Perm, jacF1Sub, jacF1EvalT, f1OdeJetPolyPred, permRow]
  have hrne : r.1 ≠ h - 1 := Nat.ne_of_lt hr
  simp only [hrne, ↓reduceIte, ← jetPoly_eq_iterD]
  have hsuccAbove :
      ((⟨1, by omega⟩ : Fin (h + 1)).succAbove ⟨h - 1 - r.1, by omega⟩) =
        ⟨h - r.1, by omega⟩ := by
    have hnot : ¬ (⟨h - 1 - r.1, by omega⟩ : Fin h).castSucc < ⟨1, by omega⟩ := by
      simp [Fin.lt_def]
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hnot)]
    ext
    dsimp
    omega
  rw [hsuccAbove]

theorem jacF1Perm_apply_last (h : ℕ) (hh : 1 ≤ h) {r : Fin h} (hr : r.1 = h - 1) (k : Fin h) :
    jacF1Perm h hh r k = evalPDerivT h 0 (iterD h k.1 (varTower h h)) := by
  dsimp [jacF1Perm, jacF1Sub, jacF1EvalT, f1OdeJetPolyPred, permRow]
  simp only [hr, ↓reduceIte, ← jetPoly_eq_iterD]
  have hsuccAbove :
      ((⟨1, by omega⟩ : Fin (h + 1)).succAbove ⟨0, by omega⟩) = (0 : Fin (h + 1)) := by
    have hlt : (⟨0, by omega⟩ : Fin h).castSucc < ⟨1, by omega⟩ := by
      simp [Fin.lt_def]
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    ext
    rfl
  rw [hsuccAbove]

theorem perm_fixed_of_le_prefix {h : ℕ} (σ : Equiv.Perm (Fin h)) :
    ∀ n : ℕ, n ≤ h → (∀ k : Fin h, k.1 < n → (σ k).1 ≤ k.1) →
      ∀ k : Fin h, k.1 < n → σ k = k
  | 0, _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, hn, hle, k, hk => by
    have hprev : ∀ m : Fin h, m.1 < n → σ m = m :=
      perm_fixed_of_le_prefix σ n (Nat.le_of_lt hn) (fun m hm => hle m (Nat.lt_succ_of_lt hm))
    by_cases hkn : k.1 < n
    · exact hprev k hkn
    · have hkeq : k.1 = n := by omega
      have hle_k : (σ k).1 ≤ n := by simpa [hkeq] using hle k hk
      by_contra hne
      have hval_ne : (σ k).1 ≠ n := by
        intro hval
        apply hne
        ext
        omega
      have hlt_n : (σ k).1 < n := by omega
      let m : Fin h := ⟨(σ k).1, by omega⟩
      have hm_eq : σ m = m := hprev m hlt_n
      have hinj : σ k = σ m := by
        rw [hm_eq]
      have hkm : k = m := σ.injective hinj
      have : k.1 = (σ k).1 := congrArg Fin.val hkm
      omega

theorem prod_fin_erase_last {h : ℕ} (hh : 1 ≤ h) (g : ℕ → ℝ) :
    (∏ k ∈ (Finset.univ : Finset (Fin h)).erase ⟨h - 1, by omega⟩, g k.1) =
      ∏ i ∈ Finset.range (h - 1), g i := by
  refine Finset.prod_bij (fun k _ => k.1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_erase] at hk
    have hk_lt : k.1 < h := k.2
    have hkne : k.1 ≠ h - 1 := fun heq => hk.1 (Fin.ext heq)
    rw [Finset.mem_range]
    omega
  · intro k₁ _ k₂ _ heq
    exact Fin.ext heq
  · intro i hi
    rw [Finset.mem_range] at hi
    refine ⟨⟨i, by omega⟩, ?_, rfl⟩
    rw [Finset.mem_erase]
    refine ⟨fun heq => by have hval := congrArg Fin.val heq; dsimp at hval; omega, Finset.mem_univ _⟩
  · intro k _
    rfl

theorem prod_fin_erase_last_two {h : ℕ} (hh : 2 ≤ h) (g : ℕ → ℝ) :
    (∏ k ∈ ((Finset.univ : Finset (Fin h)).erase ⟨h - 1, by omega⟩).erase ⟨h - 2, by omega⟩,
        g k.1) =
      ∏ i ∈ Finset.range (h - 2), g i := by
  refine Finset.prod_bij (fun k _ => k.1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    have hk_lt : k.1 < h := k.2
    have hne2 : k.1 ≠ h - 2 := fun heq => hk.1 (Fin.ext heq)
    have hne1 : k.1 ≠ h - 1 := fun heq => hk.2.1 (Fin.ext heq)
    rw [Finset.mem_range]
    omega
  · intro k₁ _ k₂ _ heq
    exact Fin.ext heq
  · intro i hi
    rw [Finset.mem_range] at hi
    refine ⟨⟨i, by omega⟩, ?_, rfl⟩
    rw [Finset.mem_erase, Finset.mem_erase]
    refine ⟨fun heq => by have hval := congrArg Fin.val heq; dsimp at hval; omega,
      fun heq => by have hval := congrArg Fin.val heq; dsimp at hval; omega, Finset.mem_univ _⟩
  · intro k _
    rfl

theorem smul_sign_coeff {h : ℕ} {σ : Equiv.Perm (Fin h)} (p : Polynomial ℝ) :
    (Equiv.Perm.sign σ • p).coeff 2 =
      (Equiv.Perm.sign σ : ℝ) * p.coeff 2 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

/-- Exact Leibniz `[t^2]` coefficient of `(jacF1Perm h _).det` for every `h ≥ 3`:
`2 * (jacF1Perm h _).det.coeff 2 = -(∏ k ∈ range (h - 1), k!) * ((h - 2) * (h - 1)!) ≠ 0`. -/
theorem two_mul_coeff_two_det_jacF1Perm (h : ℕ) (hh : 3 ≤ h) :
    2 * (jacF1Perm h (by omega)).det.coeff 2 =
      -((∏ k ∈ Finset.range (h - 1), (k.factorial : ℝ)) *
        (((h - 2 : ℕ) : ℝ) * ((h - 1).factorial : ℝ))) := by
  let a : Fin h := ⟨h - 2, by omega⟩
  let b : Fin h := ⟨h - 1, by omega⟩
  let τ : Equiv.Perm (Fin h) := Equiv.swap a b
  have hab : a ≠ b := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp [a, b] at hval
    omega
  have hτ_ne : τ ≠ 1 := by
    intro h1
    have := congrArg (fun p : Equiv.Perm (Fin h) => p a) h1
    simp [τ, Equiv.swap_apply_left] at this
    exact hab this.symm
  have hτ_mem : τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin h))).erase 1 :=
    Finset.mem_erase.mpr ⟨hτ_ne, Finset.mem_univ τ⟩
  rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin h)))]
  rw [← Finset.add_sum_erase _ _ hτ_mem]
  -- Show all remaining permutations σ ∉ {1, τ} contribute 0 to coeff 2.
  have hrest' :
      (∑ σ ∈ ((Finset.univ : Finset (Equiv.Perm (Fin h))).erase 1).erase τ,
          (Equiv.Perm.sign σ • ∏ k : Fin h, jacF1Perm h (by omega) (σ k) k).coeff 2) = 0 := by
    refine Finset.sum_eq_zero fun σ hσ => ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hσ
    have hσ_ne_τ : σ ≠ τ := hσ.1
    have hσ_ne_1 : σ ≠ 1 := hσ.2.1
    rw [smul_sign_coeff]
    suffices hcoeff : (∏ k : Fin h, jacF1Perm h (by omega) (σ k) k).coeff 2 = 0 by
      rw [hcoeff, mul_zero]
    by_cases hσb : σ b = b
    · have hgt : ∃ k : Fin h, k.1 < h - 1 ∧ k.1 < (σ k).1 := by
        by_contra hno
        push Not at hno
        have hfix := perm_fixed_of_le_prefix σ (h - 1) (by omega) hno
        apply hσ_ne_1
        ext k
        have hk_lt : k.1 < h := k.2
        by_cases hk : k.1 < h - 1
        · exact congrArg Fin.val (hfix k hk)
        · have hkb : k = b := by ext; dsimp [b]; omega
          rw [hkb, hσb, Equiv.Perm.one_apply]
      rcases hgt with ⟨k, hk1, hk2⟩
      have hσk_ne_b : σ k ≠ b := by
        intro heq
        rw [← hσb] at heq
        have hkb := σ.injective heq
        have hval := congrArg Fin.val hkb
        dsimp [b] at hval
        omega
      have hσk_lt : (σ k).1 < h - 1 := by
        have h_lt := (σ k).2
        have h_ne : (σ k).1 ≠ h - 1 := fun heq => hσk_ne_b (Fin.ext heq)
        omega
      have hzero : jacF1Perm h (by omega) (σ k) k = 0 := by
        rw [jacF1Perm_apply_of_lt h (by omega) hσk_lt k]
        exact evalPDerivT_iterD_varTower_eq_zero k.1 le_rfl ⟨h - (σ k).1, by omega⟩
          (by dsimp; omega) (by dsimp; omega)
      have hprod0 : (∏ j : Fin h, jacF1Perm h (by omega) (σ j) j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) hzero
      rw [hprod0, Polynomial.coeff_zero]
    · by_cases hσa : σ a = b
      · have hgt : ∃ k : Fin h, k.1 < h - 2 ∧ k.1 < (σ k).1 := by
          by_contra hno
          push Not at hno
          have hfix := perm_fixed_of_le_prefix σ (h - 2) (by omega) hno
          have hσb_eq_a : σ b = a := by
            have hne1 : (σ b).1 ≠ h - 1 := fun heq => hσb (Fin.ext heq)
            have hlt : (σ b).1 < h - 1 := by have h_lt := (σ b).2; omega
            by_contra hne2
            have hlt2 : (σ b).1 < h - 2 := by
              have h_ne : (σ b).1 ≠ h - 2 := fun heq => hne2 (Fin.ext heq)
              omega
            let m : Fin h := ⟨(σ b).1, by omega⟩
            have hm_eq := hfix m hlt2
            have hinj : σ b = σ m := by rw [hm_eq]
            have hbm := σ.injective hinj
            have hval := congrArg Fin.val hbm
            dsimp [b] at hval
            omega
          apply hσ_ne_τ
          ext k
          have hk_lt : k.1 < h := k.2
          by_cases hk : k.1 < h - 2
          · have h1 := congrArg Fin.val (hfix k hk)
            have hka : k ≠ a := by
              intro heq
              have hval := congrArg Fin.val heq
              dsimp [a] at hval
              omega
            have hkb : k ≠ b := by
              intro heq
              have hval := congrArg Fin.val heq
              dsimp [b] at hval
              omega
            simpa [τ, Equiv.swap_apply_of_ne_of_ne hka hkb] using h1
          · by_cases hka : k = a
            · rw [hka, hσa]; simp [τ, Equiv.swap_apply_left]
            · have hka_val : k.1 ≠ h - 2 := fun heq => hka (Fin.ext heq)
              have hkb : k = b := by ext; dsimp [b]; omega
              rw [hkb, hσb_eq_a]; simp [τ, Equiv.swap_apply_right]
        rcases hgt with ⟨k, hk1, hk2⟩
        have hσk_ne_b : σ k ≠ b := by
          intro heq
          rw [← hσa] at heq
          have hka := σ.injective heq
          have hval := congrArg Fin.val hka
          dsimp [a] at hval
          omega
        have hσk_lt : (σ k).1 < h - 1 := by
          have h_lt := (σ k).2
          have h_ne : (σ k).1 ≠ h - 1 := fun heq => hσk_ne_b (Fin.ext heq)
          omega
        have hzero : jacF1Perm h (by omega) (σ k) k = 0 := by
          rw [jacF1Perm_apply_of_lt h (by omega) hσk_lt k]
          exact evalPDerivT_iterD_varTower_eq_zero k.1 le_rfl ⟨h - (σ k).1, by omega⟩
            (by dsimp; omega) (by dsimp; omega)
        have hprod0 : (∏ j : Fin h, jacF1Perm h (by omega) (σ j) j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) hzero
        rw [hprod0, Polynomial.coeff_zero]
      · let deg : Fin h → ℕ := fun k => if k = b then 1 else 0
        have hdeg : ∀ k ∈ (Finset.univ : Finset (Fin h)),
            DegLe (deg k) (jacF1Perm h (by omega) (σ k) k) := by
          intro k _
          by_cases hkb : k = b
          · subst hkb
            have hσb_lt : (σ b).1 < h - 1 := by
              have h_lt := (σ b).2
              have h_ne : (σ b).1 ≠ h - 1 := fun heq => hσb (Fin.ext heq)
              omega
            rw [jacF1Perm_apply_of_lt h (by omega) hσb_lt b]
            dsimp [deg]
            simp only [↓reduceIte]
            have hD1 := degLe_one_evalPDerivT_sub_one (h := h) (h - 1) (by omega)
              ⟨h - (σ b).1, by omega⟩ (by dsimp; omega)
            have heq_h : h - 1 + 1 = h := by omega
            rw [heq_h] at hD1
            exact hD1
          · have hdeg0 : deg k = 0 := by simp [deg, hkb]
            rw [hdeg0]
            have hk_lt : k.1 < h - 1 := by
              have h_lt := k.2
              have h_ne : k.1 ≠ h - 1 := fun heq => hkb (Fin.ext heq)
              omega
            by_cases hσkb : σ k = b
            · have hka : k ≠ a := by
                intro heq
                rw [heq] at hσkb
                exact hσa hσkb
              have hk_lt2 : k.1 < h - 2 := by
                have h_ne : k.1 ≠ h - 2 := fun heq => hka (Fin.ext heq)
                omega
              rw [jacF1Perm_apply_last h (by omega) (by rw [hσkb])]
              exact degLe_zero_evalPDerivT_zero_of_lt k.1 le_rfl (by omega)
            · have hσk_lt : (σ k).1 < h - 1 := by
                have h_lt := (σ k).2
                have h_ne : (σ k).1 ≠ h - 1 := fun heq => hσkb (Fin.ext heq)
                omega
              rw [jacF1Perm_apply_of_lt h (by omega) hσk_lt k]
              exact degLe_zero_evalPDerivT_of_lt k.1 le_rfl ⟨h - (σ k).1, by omega⟩
                (by dsimp; omega) (by omega)
        have hprod_deg := DegLe.prod Finset.univ deg (fun k => jacF1Perm h (by omega) (σ k) k) hdeg
        have hsum_deg : ∑ k : Fin h, deg k = 1 := by
          rw [Finset.sum_eq_single b]
          · simp [deg]
          · intro k _ hkb; simp [deg, hkb]
          · intro hb; exact (hb (Finset.mem_univ b)).elim
        rw [hsum_deg] at hprod_deg
        exact hprod_deg 2 (by omega)
  rw [hrest', add_zero]
  -- Compute σ = 1 contribution:
  have h1_prod :
      (∏ k : Fin h, jacF1Perm h (by omega) ((1 : Equiv.Perm (Fin h)) k) k) =
        (∏ k ∈ (Finset.univ : Finset (Fin h)).erase b, Polynomial.C (k.1.factorial : ℝ)) *
          jacF1Perm h (by omega) b b := by
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ b)]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
    have hk_lt : k.1 < h - 1 := by
      have h_lt := k.2
      have h_ne : k.1 ≠ h - 1 := fun heq => hkb (Fin.ext heq)
      omega
    dsimp [Equiv.Perm.one_apply]
    rw [jacF1Perm_apply_of_lt h (by omega) hk_lt k]
    exact evalPDerivT_iterD_varTower_diag k.1 le_rfl ⟨h - k.1, by omega⟩
      (by dsimp; omega) (by dsimp; omega)
  have h1_deg :
      (∏ k ∈ (Finset.univ : Finset (Fin h)).erase b, Polynomial.C (k.1.factorial : ℝ)) =
        Polynomial.C (∏ k ∈ Finset.range (h - 1), (k.factorial : ℝ)) := by
    rw [← map_prod]
    congr 1
    exact prod_fin_erase_last (by omega) (fun k => (k.factorial : ℝ))
  have h1_term :
      2 * (Equiv.Perm.sign (1 : Equiv.Perm (Fin h)) •
          ∏ k : Fin h, jacF1Perm h (by omega) ((1 : Equiv.Perm (Fin h)) k) k).coeff 2 =
        (∏ k ∈ Finset.range (h - 1), (k.factorial : ℝ)) *
          (((h - 2 : ℕ) : ℝ) * ((h - 1).factorial : ℝ)) := by
    rw [smul_sign_coeff, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, h1_prod,
      h1_deg, Polynomial.coeff_C_mul, jacF1Perm_apply_last h (by omega) rfl b]
    have hD03 := degLe_two_and_coeff_two_evalPDerivT_zero_sub_one (h := h) (h - 2) (by omega)
    have hsub1 : (b : ℕ) = (h - 2) + 1 := by dsimp [b]; omega
    have hsub2 : h = (h - 2) + 2 := by omega
    have hcoeff :
        2 * (evalPDerivT h 0 (iterD h b.1 (varTower h h))).coeff 2 =
          ((h - 2 : ℕ) : ℝ) * ((h - 1).factorial : ℝ) := by
      have hmul := hD03.2
      rw [← hsub1, ← hsub2] at hmul
      simpa [show (h - 2) + 1 = h - 1 from by omega] using hmul
    calc 2 * ((∏ k ∈ Finset.range (h - 1), (k.factorial : ℝ)) *
            (evalPDerivT h 0 (iterD h b.1 (varTower h h))).coeff 2)
        = (∏ k ∈ Finset.range (h - 1), (k.factorial : ℝ)) *
            (2 * (evalPDerivT h 0 (iterD h b.1 (varTower h h))).coeff 2) := by ring
      _ = (∏ k ∈ Finset.range (h - 1), (k.factorial : ℝ)) *
            (((h - 2 : ℕ) : ℝ) * ((h - 1).factorial : ℝ)) := by rw [hcoeff]
  -- Compute σ = τ contribution:
  have ha_mem_erase : a ∈ (Finset.univ : Finset (Fin h)).erase b :=
    Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩
  have hτ_prod :
      (∏ k : Fin h, jacF1Perm h (by omega) (τ k) k) =
        (∏ k ∈ ((Finset.univ : Finset (Fin h)).erase b).erase a, Polynomial.C (k.1.factorial : ℝ)) *
          (jacF1Perm h (by omega) b a * jacF1Perm h (by omega) a b) := by
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ b)]
    rw [← Finset.prod_erase_mul _ _ ha_mem_erase]
    have hτa : τ a = b := Equiv.swap_apply_left a b
    have hτb : τ b = a := Equiv.swap_apply_right a b
    rw [hτa, hτb]
    have hcongr :
        (∏ k ∈ ((Finset.univ : Finset (Fin h)).erase b).erase a,
            jacF1Perm h (by omega) (τ k) k) =
          ∏ k ∈ ((Finset.univ : Finset (Fin h)).erase b).erase a,
            Polynomial.C (k.1.factorial : ℝ) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      have hka : k ≠ a := hk.1
      have hkb : k ≠ b := hk.2.1
      have hτk : τ k = k := Equiv.swap_apply_of_ne_of_ne hka hkb
      have hk_lt : k.1 < h - 1 := by
        have h_lt := k.2
        have h_ne : k.1 ≠ h - 1 := fun heq => hkb (Fin.ext heq)
        omega
      rw [hτk, jacF1Perm_apply_of_lt h (by omega) hk_lt k]
      exact evalPDerivT_iterD_varTower_diag k.1 le_rfl ⟨h - k.1, by omega⟩
        (by dsimp; omega) (by dsimp; omega)
    rw [hcongr]
    ring
  have hτ_C :
      (∏ k ∈ ((Finset.univ : Finset (Fin h)).erase b).erase a,
          Polynomial.C (k.1.factorial : ℝ)) =
        Polynomial.C (∏ k ∈ Finset.range (h - 2), (k.factorial : ℝ)) := by
    rw [← map_prod]
    congr 1
    exact prod_fin_erase_last_two (by omega) (fun k => (k.factorial : ℝ))
  have hba_deg : DegLe 1 (jacF1Perm h (by omega) b a) := by
    rw [jacF1Perm_apply_last h (by omega) rfl a]
    have hD02 := degLe_one_and_coeff_one_evalPDerivT_zero_sub_two (h := h) (h - 2) (by omega)
    have hh2 : h - 2 + 2 = h := by omega
    rw [hh2] at hD02
    exact hD02.1
  have hab_deg : DegLe 1 (jacF1Perm h (by omega) a b) := by
    rw [jacF1Perm_apply_of_lt h (by omega) (by dsimp [a]; omega) b]
    have hD2 := degLe_one_evalPDerivT_sub_one (h := h) (h - 1) (by omega) ⟨h - a.1, by omega⟩
      (by dsimp [a]; omega)
    have heq_h : h - 1 + 1 = h := by omega
    rw [heq_h] at hD2
    exact hD2
  have hba_coeff1 :
      (jacF1Perm h (by omega) b a).coeff 1 = ((h - 2 : ℕ) : ℝ) * ((h - 2).factorial : ℝ) := by
    rw [jacF1Perm_apply_last h (by omega) rfl a]
    have hD02 := degLe_one_and_coeff_one_evalPDerivT_zero_sub_two (h := h) (h - 2) (by omega)
    have hh2 : h - 2 + 2 = h := by omega
    rw [hh2] at hD02
    exact hD02.2
  have hab_coeff1 :
      (jacF1Perm h (by omega) a b).coeff 1 = ((h - 1).factorial : ℝ) := by
    rw [jacF1Perm_apply_of_lt h (by omega) (by dsimp [a]; omega) b]
    have h2eq : (⟨h - a.1, by omega⟩ : Fin (h + 1)) = ⟨2, by omega⟩ := by
      ext; dsimp [a]; omega
    rw [h2eq]
    have hc := coeff_one_evalPDerivT_two_sub_one (h := h) (by omega) (h - 2) (by omega)
    have hh2 : h - 2 + 2 = h := by omega
    have hb1 : h - 2 + 1 = h - 1 := by omega
    rw [hh2, hb1] at hc
    exact hc
  have hτ_term :
      2 * (Equiv.Perm.sign τ •
          ∏ k : Fin h, jacF1Perm h (by omega) (τ k) k).coeff 2 =
        -(2 * ((∏ k ∈ Finset.range (h - 1), (k.factorial : ℝ)) *
          (((h - 2 : ℕ) : ℝ) * ((h - 1).factorial : ℝ)))) := by
    rw [smul_sign_coeff]
    have hsign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hab
    rw [hsign, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, hτ_prod, hτ_C,
      Polynomial.coeff_C_mul, DegLe.mul_coeff_add hba_deg hab_deg, hba_coeff1, hab_coeff1]
    have hprod_succ :
        (∏ k ∈ Finset.range (h - 2), (k.factorial : ℝ)) * ((h - 2).factorial : ℝ) =
          ∏ k ∈ Finset.range (h - 1), (k.factorial : ℝ) := by
      rw [show h - 1 = (h - 2) + 1 from by omega, Finset.prod_range_succ]
    calc 2 * (-1 * ((∏ k ∈ Finset.range (h - 2), (k.factorial : ℝ)) *
            (((h - 2 : ℕ) : ℝ) * ((h - 2).factorial : ℝ) * ((h - 1).factorial : ℝ))))
        = -(2 * (((∏ k ∈ Finset.range (h - 2), (k.factorial : ℝ)) * ((h - 2).factorial : ℝ)) *
            (((h - 2 : ℕ) : ℝ) * ((h - 1).factorial : ℝ)))) := by ring
      _ = -(2 * ((∏ k ∈ Finset.range (h - 1), (k.factorial : ℝ)) *
            (((h - 2 : ℕ) : ℝ) * ((h - 1).factorial : ℝ)))) := by rw [hprod_succ]
  rw [mul_add, h1_term, hτ_term]
  ring

theorem det_jacF1Perm_ne_zero_of_three_le (h : ℕ) (hh : 3 ≤ h) :
    (jacF1Perm h (by omega)).det ≠ 0 := by
  intro h0
  have hcoeff := congrArg (fun p : Polynomial ℝ => 2 * p.coeff 2) h0
  rw [Polynomial.coeff_zero, mul_zero, two_mul_coeff_two_det_jacF1Perm h hh] at hcoeff
  have hprod_pos : 0 < ∏ k ∈ Finset.range (h - 1), (k.factorial : ℝ) :=
    Finset.prod_pos fun k _ => by exact_mod_cast Nat.factorial_pos k
  have hm2_pos : (0 : ℝ) < ((h - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h - 2)
  have hfac_pos : (0 : ℝ) < ((h - 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (h - 1)
  have hneg : -((∏ k ∈ Finset.range (h - 1), (k.factorial : ℝ)) *
      (((h - 2 : ℕ) : ℝ) * ((h - 1).factorial : ℝ))) < 0 := by
    nlinarith [mul_pos hm2_pos hfac_pos]
  linarith

theorem det_jacMatrix_f1OdeJetPolyPred_ne_zero_of_three_le (h : ℕ) (hh : 3 ≤ h) :
    (jacMatrix (f1OdeJetPolyPred h (by omega))).det ≠ 0 := by
  intro h0
  have hdetT : (jacF1EvalT h (by omega)).det = 0 := by
    have hmap : jacF1EvalT h (by omega) =
        (aeval (xZeroT h)).toRingHom.mapMatrix
          (jacMatrix (f1OdeJetPolyPred h (by omega))) := by
      ext j i
      simp [jacF1EvalT, jacMatrix, evalPDerivT, evalT]
    rw [hmap, ← RingHom.map_det, h0, map_zero]
  rw [det_jacF1EvalT_eq_neg_sub, neg_eq_zero] at hdetT
  have hperm : (jacF1Perm h (by omega)).det =
      (Equiv.Perm.sign (permRow h (by omega)) : Polynomial ℝ) * (jacF1Sub h (by omega)).det :=
    Matrix.det_permute (permRow h (by omega)) (jacF1Sub h (by omega))
  rw [hdetT, mul_zero] at hperm
  exact det_jacF1Perm_ne_zero_of_three_le h hh hperm

/-- **All-Height Nonvanishing of `det (Jac (f_1, f_h, ..., f_h^{(h-1)}))`:**
For EVERY `h ≥ 2`, `(jacMatrix (f1OdeJetPolyPred h _)).det ≠ 0`. -/
theorem det_jacMatrix_f1OdeJetPolyPred_ne_zero (h : ℕ) (hh : 2 ≤ h) :
    (jacMatrix (f1OdeJetPolyPred h (by omega))).det ≠ 0 := by
  by_cases h2 : h = 2
  · subst h2
    exact det_jacMatrix_f1OdeJetPolyPred_two_ne_zero
  · exact det_jacMatrix_f1OdeJetPolyPred_ne_zero_of_three_le h (by omega)

/-! ## Section 6: All-Height Exact Minimal Algebraic ODE Order, Phase Transition, & O3 Controls -/

/-- **All-Height Exact Order-`(h - 1)` Lower Bound (`not_satisfiesAlgOdeOnIoi_pred_exact`):**
For every `h ≥ 2`, `x ↦ PiTower.tetration x h` satisfies NO algebraic ODE of order `h - 1` on
`Set.Ioi (1 : ℝ)`. -/
theorem not_satisfiesAlgOdeOnIoi_pred_exact :
    ∀ h ≥ 2, ¬ SatisfiesAlgOdeOnIoi (h - 1) (fun x => PiTower.tetration x h) := by
  intro h hh
  rcases Nat.exists_eq_add_of_le' hh with ⟨m, rfl⟩
  simpa using not_satisfiesAlgOdeOnIoi_pred_succ m
    (det_jacMatrix_f1OdeJetPolyPred_ne_zero (m + 2) (by omega))

/-- **All-Height Strict Lower Bound (`not_satisfiesAlgOdeOnIoi_pred`):**
For every `h ≥ 2` and every `r < h`, `x ↦ PiTower.tetration x h` satisfies NO algebraic ODE of
order `r` on `Set.Ioi (1 : ℝ)`. -/
theorem not_satisfiesAlgOdeOnIoi_pred :
    ∀ h ≥ 2, ∀ r < h, ¬ SatisfiesAlgOdeOnIoi r (fun x => PiTower.tetration x h) := by
  intro h hh r hr hode
  exact not_satisfiesAlgOdeOnIoi_pred_exact h hh
    (satisfiesAlgOdeOnIoi_mono (by omega : r ≤ h - 1) hode)

/-- **Exact Minimal Algebraic ODE Order Characterization (`h ≥ 2`):**
For every tower height `h ≥ 2` and every differential order `r : ℕ`, `x ↦ PiTower.tetration x h`
satisfies a nontrivial nonlinear algebraic ODE of order `r` on `Set.Ioi (1 : ℝ)` iff `h ≤ r`. -/
theorem satisfiesAlgOdeOnIoi_tetration_iff_of_two_le :
    ∀ h ≥ 2, ∀ r : ℕ,
      SatisfiesAlgOdeOnIoi r (fun x => PiTower.tetration x h) ↔ h ≤ r := by
  intro h hh r
  constructor
  · intro hode
    by_contra hlt
    exact not_satisfiesAlgOdeOnIoi_pred h hh r (by omega) hode
  · intro hr
    exact satisfiesAlgOdeOnIoi_mono hr (satisfiesAlgOdeOnIoi_tetration_all_heights h hh)

/-- **Unconditional All-Height Minimal Order Theorem (`minimal_alg_ode_order_real_tetration_ge_two`):**
For every height `h ≥ 2`, `x ↦ PiTower.tetration x h` satisfies an algebraic ODE of order `h` on
`Set.Ioi (1 : ℝ)` and satisfies no algebraic ODE of any order `r < h`. -/
theorem minimal_alg_ode_order_real_tetration_ge_two :
    ∀ h ≥ 2,
      SatisfiesAlgOdeOnIoi h (fun x => PiTower.tetration x h) ∧
        ∀ r < h, ¬ SatisfiesAlgOdeOnIoi r (fun x => PiTower.tetration x h) :=
  fun h hh => ⟨satisfiesAlgOdeOnIoi_tetration_all_heights h hh,
    not_satisfiesAlgOdeOnIoi_pred h hh⟩

/-- **Unified All-Height Phase-Transition Formula (`∀ h r : ℕ`):**
`SatisfiesAlgOdeOnIoi r (fun x => PiTower.tetration x h) ↔ (if h ≤ 1 then 0 else h) ≤ r`. -/
theorem satisfiesAlgOdeOnIoi_tetration_iff_all_heights (h r : ℕ) :
    SatisfiesAlgOdeOnIoi r (fun x => PiTower.tetration x h) ↔ (if h ≤ 1 then 0 else h) ≤ r := by
  by_cases hh : h ≤ 1
  · simp only [hh, ↓reduceIte, Nat.zero_le, iff_true]
    by_cases h0 : h = 0
    · subst h0
      exact satisfiesAlgOdeOnIoi_tetration_zero_all r
    · have h1 : h = 1 := by omega
      subst h1
      exact satisfiesAlgOdeOnIoi_tetration_one_all r
  · have h2 : 2 ≤ h := by omega
    simp only [hh, ↓reduceIte]
    exact satisfiesAlgOdeOnIoi_tetration_iff_of_two_le h h2 r

/-- **Complete Phase-Transition Classification (`h = 0`, `h = 1`, and every `h ≥ 2`):**
- `h = 0`: minimal algebraic ODE order on `Set.Ioi (1 : ℝ)` is `0` (`y - 1 = 0`).
- `h = 1`: minimal algebraic ODE order on `Set.Ioi (1 : ℝ)` is `0` (`y - x = 0`).
- Every `h ≥ 2`: minimal algebraic ODE order on `Set.Ioi (1 : ℝ)` is `h`. -/
theorem minimal_alg_ode_order_real_tetration_classification :
    (∀ r : ℕ, SatisfiesAlgOdeOnIoi r (fun x => PiTower.tetration x 0)) ∧
      (∀ r : ℕ, SatisfiesAlgOdeOnIoi r (fun x => PiTower.tetration x 1)) ∧
      (∀ h ≥ 2, ∀ r : ℕ,
        SatisfiesAlgOdeOnIoi r (fun x => PiTower.tetration x h) ↔ h ≤ r) :=
  ⟨satisfiesAlgOdeOnIoi_tetration_zero_all,
    satisfiesAlgOdeOnIoi_tetration_one_all,
    satisfiesAlgOdeOnIoi_tetration_iff_of_two_le⟩

/-- **O3 Control (Order-0 Phase Transition):**
Order-`0` algebraic ODE on `Set.Ioi (1 : ℝ)` holds for `h = 0` (`y - 1 = 0`) and `h = 1`
(`y - x = 0`), and fails strictly for every `h ≥ 2`. -/
theorem o3_real_tetration_phase_transition_order_zero :
    SatisfiesAlgOdeOnIoi 0 (fun x => PiTower.tetration x 0) ∧
      SatisfiesAlgOdeOnIoi 0 (fun x => PiTower.tetration x 1) ∧
      ∀ h ≥ 2, ¬ SatisfiesAlgOdeOnIoi 0 (fun x => PiTower.tetration x h) :=
  ⟨satisfiesAlgOdeOnIoi_tetration_zero,
    satisfiesAlgOdeOnIoi_tetration_one,
    fun h hh => not_satisfiesAlgOdeOnIoi_pred h hh 0 (by omega)⟩

/-- **O3 Chart-Sensitivity Control at `h = 1`:**
In the `x`-chart (`x ↦ PiTower.tetration x 1 = x`), height `1` satisfies the order-`0` algebraic
relation `y - x = 0`, whereas in the `s`-chart (`towerGen 1 s = Real.exp s`), height `1` satisfies
no order-`0` algebraic relation (`¬ SatisfiesAlgOde 0 (towerGen 1)`). -/
theorem o3_real_tetration_vs_towerGen_height_one_contrast :
    SatisfiesAlgOdeOnIoi 0 (fun x => PiTower.tetration x 1) ∧
      ¬ SatisfiesAlgOde 0 (towerGen 1) :=
  ⟨satisfiesAlgOdeOnIoi_tetration_one, not_satisfiesAlgOde_zero_towerGen_one⟩

/-- `f : ℝ → ℝ` satisfies a nontrivial homogeneous linear ODE of order `r` with polynomial
coefficients over `ℝ[X]` on `Set.Ioi (1 : ℝ)`. -/
def IsLinearOdeOnIoiOfOrder (r : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ P : Fin (r + 1) → Polynomial ℝ, (∃ j : Fin (r + 1), P j ≠ 0) ∧
    ∀ x ∈ Set.Ioi (1 : ℝ), ∑ j : Fin (r + 1), (P j).eval x * iteratedDeriv (j : ℕ) f x = 0

/-- Every order-`r` homogeneous linear ODE with polynomial coefficients on `Set.Ioi (1 : ℝ)` is a
special case of `SatisfiesAlgOdeOnIoi r f`. -/
theorem satisfiesAlgOdeOnIoi_of_isLinearOdeOnIoiOfOrder {r : ℕ} {f : ℝ → ℝ}
    (hlin : IsLinearOdeOnIoiOfOrder r f) : SatisfiesAlgOdeOnIoi r f := by
  rcases hlin with ⟨P, hne, hode⟩
  refine ⟨polyToMv P, polyToMv_ne_zero hne, fun x hx => ?_⟩
  rw [odeJet_eq_cons, eval_polyToMv]
  exact hode x hx

/-- For every `h ≥ 2` and every `r < h`, `x ↦ PiTower.tetration x h` satisfies no homogeneous linear
ODE of order `r` over `ℝ[X]` on `Set.Ioi (1 : ℝ)`. -/
theorem not_isLinearOdeOnIoiOfOrder_of_lt :
    ∀ h ≥ 2, ∀ r < h, ¬ IsLinearOdeOnIoiOfOrder r (fun x => PiTower.tetration x h) :=
  fun h hh r hr hlin =>
    not_satisfiesAlgOdeOnIoi_pred h hh r hr (satisfiesAlgOdeOnIoi_of_isLinearOdeOnIoiOfOrder hlin)

end PiTower.Staging.W10B1RealTetrationAlgOde
