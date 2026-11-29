import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import PiTower.Verified.Defs
import PiTower.Verified.ArcsinDenominatorAndS6

/-!
# Elementary Functional Algebraic Independence of the Coupled Tetration Tower & Universal `q`-Series Polylogarithm Denominator Preservation
(`PiTower.Verified.FunctionalTowerAndModularDenom`, Round 5 Track `R5.2b` / Cycle #2 `#5`, `#8`, `#10`)

Clean-room Lean 4 formalization of two foundational analytic and arithmetic results:

1. **Part 1 — Unconditional Functional Algebraic Independence of `(x, e^{ix}, log x, x^x, ^3 x, ^4 x)`
   and General Height `H` over `ℂ` on `(1, ∞)` (Without Ax–Schanuel):**
   - Defines the real asymptotic scale hierarchy `realTowerScale : ℕ → ℝ → ℝ`
     (`realTowerScale 0 = Real.log`, `realTowerScale (n + 1) x = tetration x (n + 1)`)
     and proves strict super-polynomial dominance at each rung:
     `(Real.log x)^d / x → 0` and `(tetration x m)^d / tetration x (m + 1) → 0` as `x → +∞`.
   - Proves the general 1-step asymptotic dominance lemma `tendstoZeroImpliesZero_cons` and the
     periodic-plus-asymptotic elimination theorem `mvPoly_eq_zero_of_periodic_and_asymptotic`:
     restricting along arithmetic progressions `x_k = x₀ + 2π k` (`k → ∞`) freezes `e^{i x_k} = e^{i x₀}`
     while the real tower scales grow super-polynomially, forcing every coefficient polynomial in
     `e^{i x₀}` to vanish for all `x₀ > 1`, and hence vanish identically by injectivity of
     `x₀ ↦ e^{i x₀}` on `(1, π]`.
   - Deduces `algIndep_realTowerDesc_Ioi` and `algIndep_realTowerAsc_Ioi` for arbitrary height `r : ℕ`,
     and `algIndep_functionalTowerSix` / `algIndep_functionalTowerSix_real` certifying that
     `(x, e^{ix}, log x, x^x, ^3 x, ^4 x)` are algebraically independent over `ℂ` on `Set.Ioi (1 : ℝ)`
     and on `ℝ`.

2. **Part 2 — Universal `q`-Series Polylogarithm Denominator Preservation & Catalan `X(4) / X_0(8)`
   Schwarz Ceiling:**
   - Defines formal polylogarithms `polylogSer (s : ℕ) : PowerSeries ℚ` (`coeff 0 = 0`,
     `coeff m = 1 / m^s` for `m ≥ 1`) and proves `coeff_subst_polylogSer`, expressing the `n`-th
     coefficient of `(polylogSer s).subst b` (`constantCoeff b = 0`) as the finite sum
     `∑ m ∈ Finset.Icc 1 n, (1 / (m : ℚ)^s) * coeff n (b ^ m)`.
   - Proves `polylog_subst_denom`, `lcm_pow_s_denominator_type`, `polylog_subst_pow_denom`,
     `polylog_subst_pow_coarse_denom`, and `polylog_subst_pow_mul_int_denom`: for any integral
     power series `z : PowerSeries ℤ` with `constantCoeff z = 0`, any `s, j, n : ℕ`, and any
     integral weight series `G : PowerSeries ℤ`, the `n`-th coefficient of
     `G_ℚ * ((polylogSer s).subst z_ℚ) ^ j` has denominator dividing
     `(∏ i ∈ Finset.range j, lcmUpto (n / (i + 1))) ^ s` (and `lcmUpto n ^ (s * j)`).
   - Proves `catalan_cusp_width_four_slack_neg` and `catalan_cusp_width_four_jensen_slack_neg`:
     on `X(4) / X_0(8)` where cusp width `4` and Schwarz's lemma cap `L ≤ log 4`, any univalent /
     Jensen integral `I ≥ 0` (in particular `I ≥ L`) has asymptotic Bost–Charles / CDT slope slack
     `L - 2 - I / m ≤ 2 log 2 - 2 < 0` for all `m ≥ 1`.

3. **Part 3 — O3 True-Negative & Hypothesis-Necessity Witnesses:**
   - `o3_constant_function_algDep` & `o3_exp_I_and_neg_I_algDep`: adding a constant function or
     `e^{-ix}` destroys algebraic independence over `ℂ`.
   - `o3_non_integral_qseries_breaks_lcm_denom` & `o3_non_integral_dilog_deg2_breaks_lcm_denom`:
     replacing `z ∈ q ℤ[[q]]` by `z(q) = q / 2` breaks the `lcmUpto n ^ s` denominator bound
     (replicating the 2-adic denominator blowup of `w_{X(4)}(q / 2)`).
   - `o3_x2_lambda_sixteen_slack_pos`: on `X(2)` where `|λ'(0)| = 16`, `log 16 - 2 - log 16 / m ≥ 3 log 2 - 2 > 0`
     for all `m ≥ 4`.
-/

namespace PiTower.FunctionalTowerAndModularDenom

open Filter Topology
open PiTower.ArcsinDenominatorAndS6

/-! ## Section 1: Real Tower Asymptotic Hierarchy & Super-Polynomial Dominance -/

/-- The `m`-th real asymptotic scale of the logarithmic-tetration hierarchy:
`realTowerScale 0 x = Real.log x`, and `realTowerScale (n + 1) x = tetration x (n + 1)`
(`x` for `m = 1`, `x^x` for `m = 2`, `^3 x` for `m = 3`, `^4 x` for `m = 4`, etc.). -/
noncomputable def realTowerScale : ℕ → ℝ → ℝ
  | 0 => Real.log
  | n + 1 => fun x => PiTower.tetration x (n + 1)

theorem realTowerScale_zero (x : ℝ) : realTowerScale 0 x = Real.log x := rfl

theorem realTowerScale_succ (n : ℕ) (x : ℝ) :
    realTowerScale (n + 1) x = PiTower.tetration x (n + 1) := rfl

/-- For every `m ≥ 1`, `tetration x m → +∞` as `x → +∞`. -/
theorem tendsto_tetration_atTop (m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun x : ℝ => PiTower.tetration x m) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  simpa [PiTower.tetration_one] using (PiTower.tetration_strictMono_nat hx).monotone hm

/-- Every rung `realTowerScale m` tends to `+∞` as `x → +∞`. -/
theorem realTowerScale_tendsto_atTop (m : ℕ) :
    Tendsto (realTowerScale m) atTop atTop := by
  cases m with
  | zero => exact Real.tendsto_log_atTop
  | succ n => exact tendsto_tetration_atTop (n + 1) (Nat.succ_pos n)

/-- Every rung `realTowerScale m x` is eventually `≥ 1` as `x → +∞`. -/
theorem realTowerScale_eventually_ge_one (m : ℕ) :
    ∀ᶠ x in atTop, 1 ≤ realTowerScale m x :=
  (realTowerScale_tendsto_atTop m).eventually_ge_atTop 1

/-- Each rung `realTowerScale m x` is eventually bounded above by `realTowerScale (m + 1) x`. -/
theorem realTowerScale_eventually_le_succ (m : ℕ) :
    ∀ᶠ x in atTop, realTowerScale m x ≤ realTowerScale (m + 1) x := by
  cases m with
  | zero =>
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [realTowerScale, Nat.zero_add, PiTower.tetration_one]
    linarith [Real.log_le_sub_one_of_pos hx]
  | succ n =>
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    simp only [realTowerScale]
    exact (PiTower.tetration_lt_succ hx (n + 1)).le

/-- Monotonicity of asymptotic scales: for `i ≤ j`, `realTowerScale i x ≤ realTowerScale j x`
eventually as `x → +∞`. -/
theorem realTowerScale_eventually_le {i j : ℕ} (hij : i ≤ j) :
    ∀ᶠ x in atTop, realTowerScale i x ≤ realTowerScale j x := by
  induction hij with
  | refl => exact Eventually.of_forall fun _ => le_rfl
  | @step k _ ih =>
    filter_upwards [ih, realTowerScale_eventually_le_succ k] with x h1 h2
    exact le_trans h1 h2

/-- Super-polynomial dominance of `x` over `Real.log x`: for every `d : ℕ`,
`(Real.log x) ^ d / x → 0` as `x → +∞`. -/
theorem tendsto_log_pow_div_id (d : ℕ) :
    Tendsto (fun x : ℝ => (Real.log x) ^ d / x) atTop (nhds 0) := by
  have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp Real.tendsto_log_atTop
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp [Function.comp]
  rw [Real.exp_neg, Real.exp_log hx, div_eq_mul_inv]

/-- Super-polynomial dominance of `tetration x (m + 1)` over `tetration x m`:
for every `m ≥ 1` and `d : ℕ`, `(tetration x m) ^ d / tetration x (m + 1) → 0` as `x → +∞`. -/
theorem tendsto_tetration_pow_div_succ (m : ℕ) (hm : 1 ≤ m) (d : ℕ) :
    Tendsto (fun x : ℝ => (PiTower.tetration x m) ^ d / PiTower.tetration x (m + 1))
      atTop (nhds 0) := by
  have hcomp :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp (tendsto_tetration_atTop m hm)
  refine squeeze_zero' ?_ ?_ hcomp
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_nonneg (pow_nonneg (PiTower.tetration_nonneg hx m) d)
      (PiTower.tetration_nonneg hx (m + 1))
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hlog : 1 ≤ Real.log x := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hx
    have htm_nonneg : 0 ≤ PiTower.tetration x m := PiTower.tetration_nonneg hx_pos m
    have hexp_le : Real.exp (PiTower.tetration x m) ≤ PiTower.tetration x (m + 1) := by
      rw [PiTower.tetration_exp_log hx_pos m]
      exact Real.exp_le_exp.mpr (le_mul_of_one_le_right htm_nonneg hlog)
    dsimp [Function.comp]
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (pow_nonneg htm_nonneg d)
      (Real.exp_pos _) hexp_le

/-- Unified rung dominance: for every `m, d : ℕ`,
`(realTowerScale m x) ^ d / realTowerScale (m + 1) x → 0` as `x → +∞`. -/
theorem realTowerScale_pow_div_succ_tendsto_zero (m d : ℕ) :
    Tendsto (fun x : ℝ => (realTowerScale m x) ^ d / realTowerScale (m + 1) x)
      atTop (nhds 0) := by
  cases m with
  | zero =>
    simpa [realTowerScale, PiTower.tetration_one] using tendsto_log_pow_div_id d
  | succ n =>
    exact tendsto_tetration_pow_div_succ (n + 1) (Nat.succ_pos n) d

/-- Descending `r`-tuple of complexified real tower scales
`i ↦ (realTowerScale (r - 1 - i) x : ℂ)`, placing the fastest-growing scale `realTowerScale (r - 1)`
at index `0` so that `realTowerDesc (r + 1) = Fin.cons (realTowerScale r) (realTowerDesc r)`. -/
noncomputable def realTowerDesc (r : ℕ) : Fin r → ℝ → ℂ :=
  fun i x => (realTowerScale (r - 1 - i.1) x : ℂ)

/-- Asymptotic polynomial non-degeneracy predicate for an `r`-tuple of complex sequences
`s : Fin r → ℕ → ℂ`: any multivariate polynomial `q ∈ ℂ[X_0, ..., X_{r-1}]` whose evaluation
along `s` tends to `0` as `k → ∞` is identically zero. -/
def TendstoZeroImpliesZero {r : ℕ} (s : Fin r → ℕ → ℂ) : Prop :=
  ∀ q : MvPolynomial (Fin r) ℂ,
    Tendsto (fun k => MvPolynomial.eval (fun i => s i k) q) atTop (nhds 0) → q = 0

/-- Base case `r = 0`: a polynomial in `0` variables whose constant evaluation tends to `0` is `0`. -/
theorem tendstoZeroImpliesZero_fin_zero (s : Fin 0 → ℕ → ℂ) :
    TendstoZeroImpliesZero s := by
  intro q hq
  have hqC : q = MvPolynomial.C (MvPolynomial.constantCoeff q) := by
    ext m
    rw [Subsingleton.elim m 0, MvPolynomial.coeff_C]
    simp [MvPolynomial.constantCoeff]
  rw [hqC] at hq ⊢
  simp only [MvPolynomial.eval_C] at hq
  have h0 : MvPolynomial.constantCoeff q = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hq
  simp [h0]

/-- Every multivariate polynomial evaluated on sequences `s : Fin r → ℕ → ℂ` bounded by `M k ≥ 1`
is eventually bounded in norm by `C * (M k) ^ d`. -/
theorem mvPoly_eventually_norm_le {r : ℕ} (s : Fin r → ℕ → ℂ) (M : ℕ → ℝ)
    (hM1 : ∀ᶠ k in atTop, 1 ≤ M k)
    (hs : ∀ i : Fin r, ∀ᶠ k in atTop, ‖s i k‖ ≤ M k)
    (q : MvPolynomial (Fin r) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ,
      ∀ᶠ k in atTop, ‖MvPolynomial.eval (fun i => s i k) q‖ ≤ C * (M k) ^ d := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨‖a‖, norm_nonneg a, 0, Eventually.of_forall fun k => ?_⟩
    simp
  | add p q hp hq =>
    rcases hp with ⟨Cp, hCp, dp, hp⟩
    rcases hq with ⟨Cq, hCq, dq, hq⟩
    refine ⟨Cp + Cq, add_nonneg hCp hCq, dp + dq, ?_⟩
    filter_upwards [hM1, hp, hq] with k hk1 hpk hqk
    have hpow_p : (M k) ^ dp ≤ (M k) ^ (dp + dq) :=
      pow_le_pow_right₀ hk1 (Nat.le_add_right dp dq)
    have hpow_q : (M k) ^ dq ≤ (M k) ^ (dp + dq) :=
      pow_le_pow_right₀ hk1 (Nat.le_add_left dq dp)
    calc ‖MvPolynomial.eval (fun i => s i k) (p + q)‖
        ≤ ‖MvPolynomial.eval (fun i => s i k) p‖ +
            ‖MvPolynomial.eval (fun i => s i k) q‖ := by
          rw [map_add]; exact norm_add_le _ _
      _ ≤ Cp * (M k) ^ dp + Cq * (M k) ^ dq := add_le_add hpk hqk
      _ ≤ Cp * (M k) ^ (dp + dq) + Cq * (M k) ^ (dp + dq) :=
          add_le_add (mul_le_mul_of_nonneg_left hpow_p hCp)
            (mul_le_mul_of_nonneg_left hpow_q hCq)
      _ = (Cp + Cq) * (M k) ^ (dp + dq) := by ring
  | mul_X p i hp =>
    rcases hp with ⟨Cp, hCp, dp, hp⟩
    refine ⟨Cp, hCp, dp + 1, ?_⟩
    filter_upwards [hM1, hp, hs i] with k hk1 hpk hsik
    have hM0 : 0 ≤ M k := by linarith
    calc ‖MvPolynomial.eval (fun i => s i k) (p * MvPolynomial.X i)‖
        = ‖MvPolynomial.eval (fun i => s i k) p‖ * ‖s i k‖ := by
          rw [map_mul, MvPolynomial.eval_X, norm_mul]
      _ ≤ (Cp * (M k) ^ dp) * M k :=
          mul_le_mul hpk hsik (norm_nonneg _) (mul_nonneg hCp (pow_nonneg hM0 dp))
      _ = Cp * (M k) ^ (dp + 1) := by rw [pow_succ]; ring

/-- Finite sum of sequences tending to `0` in `ℂ` tends to `0`. -/
theorem tendsto_finset_sum_zero {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ → ℂ)
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (nhds 0)) :
    Tendsto (fun k => ∑ a ∈ s, f a k) atTop (nhds 0) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- **General 1-Step Asymptotic Dominance Lemma:**
If `s : Fin r → ℕ → ℂ` satisfies `TendstoZeroImpliesZero s` and `y : ℕ → ℂ` satisfies
`1 ≤ ‖y k‖` eventually while dominating every polynomial in `s`
(`∀ q, eval (s k) q / y k → 0`), then `Fin.cons y s` satisfies `TendstoZeroImpliesZero`. -/
theorem tendstoZeroImpliesZero_cons {r : ℕ} (y : ℕ → ℂ) (s : Fin r → ℕ → ℂ)
    (hs_ind : TendstoZeroImpliesZero s)
    (hy1 : ∀ᶠ k in atTop, 1 ≤ ‖y k‖)
    (hdom : ∀ q : MvPolynomial (Fin r) ℂ,
      Tendsto (fun k => MvPolynomial.eval (fun i => s i k) q / y k) atTop (nhds 0)) :
    TendstoZeroImpliesZero (Fin.cons (α := fun _ => ℕ → ℂ) y s) := by
  intro P hP
  let ys : Fin (r + 1) → ℕ → ℂ := Fin.cons (α := fun _ => ℕ → ℂ) y s
  let Q : Polynomial (MvPolynomial (Fin r) ℂ) := MvPolynomial.finSuccEquiv ℂ r P
  let D : ℕ := Q.natDegree
  have hP_div : Tendsto (fun k => MvPolynomial.eval (fun i => ys i k) P / (y k) ^ D)
      atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp hP)
    filter_upwards [hy1] with k hk1
    rw [norm_div, norm_pow]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ hk1)
  have hlow : ∀ m ∈ Finset.range D,
      Tendsto (fun k => MvPolynomial.eval (fun i => s i k) (Q.coeff m) * (y k) ^ m / (y k) ^ D)
        atTop (nhds 0) := by
    intro m hm
    have hmD : m + 1 ≤ D := Finset.mem_range.mp hm
    refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp (hdom (Q.coeff m)))
    filter_upwards [hy1] with k hk1
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_div]
    have hypos : 0 < ‖y k‖ := by linarith
    have hpow_le : ‖y k‖ * ‖y k‖ ^ m ≤ ‖y k‖ ^ D := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hk1 hmD
    calc ‖MvPolynomial.eval (fun i => s i k) (Q.coeff m)‖ * ‖y k‖ ^ m / ‖y k‖ ^ D
        ≤ ‖MvPolynomial.eval (fun i => s i k) (Q.coeff m)‖ * ‖y k‖ ^ m / (‖y k‖ * ‖y k‖ ^ m) :=
          div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (pow_nonneg hypos.le m))
            (mul_pos hypos (pow_pos hypos m)) hpow_le
      _ = ‖MvPolynomial.eval (fun i => s i k) (Q.coeff m)‖ / ‖y k‖ :=
          mul_div_mul_right _ _ (ne_of_gt (pow_pos hypos m))
  have hsum_low :
      Tendsto (fun k => (∑ m ∈ Finset.range D,
        MvPolynomial.eval (fun i => s i k) (Q.coeff m) * (y k) ^ m) / (y k) ^ D)
        atTop (nhds 0) := by
    have hsum := tendsto_finset_sum_zero (Finset.range D) _ hlow
    refine hsum.congr' (Eventually.of_forall fun k => ?_)
    simp [div_eq_mul_inv, Finset.sum_mul]
  have hlead_tendsto :
      Tendsto (fun k => MvPolynomial.eval (fun i => s i k) (Q.coeff D)) atTop (nhds 0) := by
    have hsub := hP_div.sub hsum_low
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [hy1] with k hk1
    have hy_ne : y k ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hypow_ne : (y k) ^ D ≠ 0 := pow_ne_zero D hy_ne
    have hcons : (fun i => ys i k) = Fin.cons (y k) (fun i => s i k) := by
      ext i; refine Fin.cases rfl (fun j => rfl) i
    have heval : MvPolynomial.eval (fun i => ys i k) P =
        (∑ m ∈ Finset.range D, MvPolynomial.eval (fun i => s i k) (Q.coeff m) * (y k) ^ m) +
          MvPolynomial.eval (fun i => s i k) (Q.coeff D) * (y k) ^ D := by
      rw [hcons, MvPolynomial.eval_eq_eval_mv_eval', Polynomial.eval_map,
        Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ]
    rw [heval, add_div, mul_div_cancel_right₀ _ hypow_ne, add_sub_cancel_left]
  have hlead_zero : Q.coeff D = 0 := hs_ind (Q.coeff D) hlead_tendsto
  have hQ_zero : Q = 0 := Polynomial.leadingCoeff_eq_zero.mp hlead_zero
  exact (MvPolynomial.finSuccEquiv ℂ r).injective (by simpa [Q] using hQ_zero)

/-- Along ANY sequence `a : ℕ → ℝ` tending to `+∞`, the `r` real tower scales
`realTowerDesc r` satisfy `TendstoZeroImpliesZero`. -/
theorem tendstoZeroImpliesZero_realTowerDesc (r : ℕ) {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    TendstoZeroImpliesZero (fun i k => realTowerDesc r i (a k)) := by
  induction r with
  | zero => exact tendstoZeroImpliesZero_fin_zero _
  | succ r ih =>
    have hcons_eq : (fun i k => realTowerDesc (r + 1) i (a k)) =
        Fin.cons (α := fun _ => ℕ → ℂ)
          (fun k => (realTowerScale r (a k) : ℂ))
          (fun i k => realTowerDesc r i (a k)) := by
      ext i k
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [realTowerDesc]
      · simp only [Fin.cons_succ, realTowerDesc, Fin.val_succ]
        have hsub : r + 1 - 1 - (j.1 + 1) = r - 1 - j.1 := by omega
        rw [hsub]
    rw [hcons_eq]
    refine tendstoZeroImpliesZero_cons _ _ ih ?_ ?_
    · filter_upwards [ha.eventually (realTowerScale_eventually_ge_one r)] with k hk
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact hk
    · intro q
      cases r with
      | zero =>
        have hqC : q = MvPolynomial.C (MvPolynomial.constantCoeff q) := by
          ext m
          rw [Subsingleton.elim m 0, MvPolynomial.coeff_C]
          simp [MvPolynomial.constantCoeff]
        rw [hqC]
        simp only [MvPolynomial.eval_C]
        have hinv : Tendsto (fun k => (realTowerScale 0 (a k))⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp ((realTowerScale_tendsto_atTop 0).comp ha)
        have h0 : Tendsto (fun k => ‖MvPolynomial.constantCoeff q‖ * (realTowerScale 0 (a k))⁻¹)
            atTop (nhds 0) := by
          simpa using hinv.const_mul ‖MvPolynomial.constantCoeff q‖
        refine squeeze_zero_norm' ?_ h0
        filter_upwards [ha.eventually (realTowerScale_eventually_ge_one 0)] with k hk
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith), div_eq_mul_inv]
      | succ m =>
        obtain ⟨C, _hC, d, hbound⟩ := mvPoly_eventually_norm_le
          (fun i k => realTowerDesc (m + 1) i (a k))
          (fun k => realTowerScale m (a k))
          (ha.eventually (realTowerScale_eventually_ge_one m))
          (fun i => by
            filter_upwards [ha.eventually (realTowerScale_eventually_ge_one (m - i.1)),
              ha.eventually (realTowerScale_eventually_le (Nat.sub_le m i.1))] with k hk1 hkle
            simp only [realTowerDesc, Nat.add_sub_cancel, Complex.norm_real]
            rw [Real.norm_of_nonneg (by linarith)]
            exact hkle)
          q
        have hdiv0 := ((realTowerScale_pow_div_succ_tendsto_zero m d).comp ha).const_mul C
        rw [mul_zero] at hdiv0
        refine squeeze_zero_norm' ?_ hdiv0
        filter_upwards [hbound, ha.eventually (realTowerScale_eventually_ge_one (m + 1))]
          with k hbk hk1
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        dsimp [Function.comp]
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hbk (by linarith)

/-! ## Section 2: Periodic-Plus-Asymptotic Elimination & Functional Algebraic Independence -/

/-- Real part of `e^{ix}` for real `x` is `Real.cos x`. -/
theorem exp_I_re (x : ℝ) : (Complex.exp (Complex.I * (x : ℂ))).re = Real.cos x := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]

/-- Periodicity of `x ↦ e^{ix}` along the arithmetic progression `x₀ + 2π k` (`k : ℕ`). -/
theorem exp_I_add_two_pi_nat (x₀ : ℝ) (k : ℕ) :
    Complex.exp (Complex.I * ((x₀ + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (x₀ : ℂ)) := by
  have hsplit :
      Complex.I * ((x₀ + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) =
        Complex.I * (x₀ : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

/-- The arithmetic progression `k ↦ x₀ + 2π k` tends to `+∞` as `k → ∞`. -/
theorem tendsto_add_two_pi_mul_nat_atTop (x₀ : ℝ) :
    Tendsto (fun k : ℕ => x₀ + 2 * Real.pi * (k : ℝ)) atTop atTop :=
  tendsto_atTop_add_const_left atTop x₀
    (Tendsto.const_mul_atTop (by positivity : 0 < 2 * Real.pi) tendsto_natCast_atTop_atTop)

/-- **Periodic-Plus-Asymptotic Multivariate Polynomial Vanishing Theorem:**
If `s : Fin r → ℝ → ℂ` satisfies `TendstoZeroImpliesZero` along every progression
`x_k = x₀ + 2π k` (`x₀ > 1`), then any polynomial `P ∈ ℂ[X_0, ..., X_r]` vanishing on
`(e^{ix}, s_0(x), ..., s_{r-1}(x))` for all `x > 1` is identically zero. -/
theorem mvPoly_eq_zero_of_periodic_and_asymptotic {r : ℕ} (s : Fin r → ℝ → ℂ)
    (hs : ∀ x₀ : ℝ, 1 < x₀ →
      TendstoZeroImpliesZero (fun i k => s i (x₀ + 2 * Real.pi * (k : ℝ))))
    (P : MvPolynomial (Fin (r + 1)) ℂ)
    (hP : ∀ x : ℝ, 1 < x →
      MvPolynomial.eval (Fin.cons (Complex.exp (Complex.I * (x : ℂ))) (fun i => s i x)) P = 0) :
    P = 0 := by
  let Q : Polynomial (MvPolynomial (Fin r) ℂ) := MvPolynomial.finSuccEquiv ℂ r P
  have hQ_eval_zero : ∀ x₀ : ℝ, 1 < x₀ →
      Polynomial.eval (MvPolynomial.C (Complex.exp (Complex.I * (x₀ : ℂ)))) Q = 0 := by
    intro x₀ hx₀
    let ζ : ℂ := Complex.exp (Complex.I * (x₀ : ℂ))
    apply hs x₀ hx₀ (Polynomial.eval (MvPolynomial.C ζ) Q)
    have hzero : (fun k : ℕ => MvPolynomial.eval
        (fun i => s i (x₀ + 2 * Real.pi * (k : ℝ))) (Polynomial.eval (MvPolynomial.C ζ) Q)) =
        fun _ => 0 := by
      ext k
      have hk_gt1 : 1 < x₀ + 2 * Real.pi * (k : ℝ) := by
        have : 0 ≤ 2 * Real.pi * (k : ℝ) := by positivity
        linarith
      have hhom := Polynomial.hom_eval₂ Q (RingHom.id (MvPolynomial (Fin r) ℂ))
        (MvPolynomial.eval (fun i => s i (x₀ + 2 * Real.pi * (k : ℝ)))) (MvPolynomial.C ζ)
      simp only [RingHom.comp_id, MvPolynomial.eval_C] at hhom
      change (MvPolynomial.eval (fun i => s i (x₀ + 2 * Real.pi * (k : ℝ))))
        (Polynomial.eval₂ (RingHom.id _) (MvPolynomial.C ζ) Q) = 0
      rw [hhom, ← Polynomial.eval_map, ← MvPolynomial.eval_eq_eval_mv_eval']
      dsimp only [ζ]
      rw [← exp_I_add_two_pi_nat x₀ k]
      exact hP (x₀ + 2 * Real.pi * (k : ℝ)) hk_gt1
    rw [hzero]
    exact tendsto_const_nhds
  let xSeq : Fin (Q.natDegree + 1) → ℝ := fun n => 2 + 1 / ((n.1 : ℝ) + 1)
  let f : Fin (Q.natDegree + 1) → MvPolynomial (Fin r) ℂ :=
    fun n => MvPolynomial.C (Complex.exp (Complex.I * (xSeq n : ℂ)))
  have hx_gt1 : ∀ n, 1 < xSeq n := by
    intro n
    dsimp [xSeq]
    have : 0 < 1 / ((n.1 : ℝ) + 1) := by positivity
    linarith
  have hx_mem : ∀ n, xSeq n ∈ Set.Icc (0 : ℝ) Real.pi := by
    intro n
    refine ⟨by linarith [hx_gt1 n], ?_⟩
    dsimp [xSeq]
    have h1 : 1 / ((n.1 : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n.1]) (by positivity)
    linarith [Real.pi_gt_three]
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hC : Complex.exp (Complex.I * (xSeq a : ℂ)) = Complex.exp (Complex.I * (xSeq b : ℂ)) :=
      MvPolynomial.C_injective (Fin r) ℂ hab
    have hcos : Real.cos (xSeq a) = Real.cos (xSeq b) := by
      have hre := congrArg Complex.re hC
      simpa [exp_I_re] using hre
    have hx_eq : xSeq a = xSeq b := Real.strictAntiOn_cos.injOn (hx_mem a) (hx_mem b) hcos
    dsimp [xSeq] at hx_eq
    have hdiv : ((a.1 : ℝ) + 1)⁻¹ = ((b.1 : ℝ) + 1)⁻¹ := by
      have : (1 : ℝ) / ((a.1 : ℝ) + 1) = 1 / ((b.1 : ℝ) + 1) := by linarith
      simpa only [one_div] using this
    have hab_real : (a.1 : ℝ) + 1 = (b.1 : ℝ) + 1 := inv_injective hdiv
    ext
    exact_mod_cast (by linarith : (a.1 : ℝ) = (b.1 : ℝ))
  have hQ_zero : Q = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hf_inj
      (fun n => hQ_eval_zero (xSeq n) (hx_gt1 n)) (by simp)
  exact (MvPolynomial.finSuccEquiv ℂ r).injective (by simpa [Q] using hQ_zero)

/-- Pointwise evaluation of `MvPolynomial.aeval` in a function algebra `X → ℂ`. -/
theorem aeval_fun_apply {ι X : Type*} (f : ι → X → ℂ) (P : MvPolynomial ι ℂ) (x : X) :
    (MvPolynomial.aeval f P) x = MvPolynomial.eval (fun i => f i x) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]
    rfl
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp [map_mul, hp]

/-- **General-Height Functional Algebraic Independence (Descending Scale Order) on `(1, ∞)`:**
For any height `r : ℕ`, the `r + 1` functions
`Fin.cons (x ↦ e^{ix}) (realTowerDesc r)` on `Set.Ioi (1 : ℝ) → ℂ` are algebraically independent
over `ℂ`. -/
theorem algIndep_realTowerDesc_Ioi (r : ℕ) :
    AlgebraicIndependent ℂ
      (Fin.cons (α := fun _ => Set.Ioi (1 : ℝ) → ℂ)
        (fun x : Set.Ioi (1 : ℝ) => Complex.exp (Complex.I * (x.1 : ℂ)))
        (fun i (x : Set.Ioi (1 : ℝ)) => realTowerDesc r i x.1)) := by
  rw [algebraicIndependent_iff]
  intro P hP
  apply mvPoly_eq_zero_of_periodic_and_asymptotic (realTowerDesc r)
    (fun x₀ _ => tendstoZeroImpliesZero_realTowerDesc r (tendsto_add_two_pi_mul_nat_atTop x₀)) P
  intro x hx
  have hPx := congrFun hP ⟨x, hx⟩
  rw [aeval_fun_apply] at hPx
  have hcons :
      (fun i : Fin (r + 1) =>
        Fin.cons (α := fun _ => Set.Ioi (1 : ℝ) → ℂ)
          (fun y : Set.Ioi (1 : ℝ) => Complex.exp (Complex.I * (y.1 : ℂ)))
          (fun j (y : Set.Ioi (1 : ℝ)) => realTowerDesc r j y.1) i ⟨x, hx⟩) =
      Fin.cons (Complex.exp (Complex.I * (x : ℂ))) (fun j => realTowerDesc r j x) := by
    ext i
    refine Fin.cases rfl (fun j => rfl) i
  rwa [hcons] at hPx

/-- **General-Height Functional Algebraic Independence (Ascending Scale Order) on `(1, ∞)`:**
For any height `r : ℕ`, the `r + 1` functions
`(e^{ix}, log x, x, x^x, ^3 x, ..., ^r x)` on `Set.Ioi (1 : ℝ) → ℂ` are algebraically independent
over `ℂ`. -/
theorem algIndep_realTowerAsc_Ioi (r : ℕ) :
    AlgebraicIndependent ℂ
      (Fin.cons (α := fun _ => Set.Ioi (1 : ℝ) → ℂ)
        (fun x : Set.Ioi (1 : ℝ) => Complex.exp (Complex.I * (x.1 : ℂ)))
        (fun (i : Fin r) (x : Set.Ioi (1 : ℝ)) => (realTowerScale i.1 x.1 : ℂ))) := by
  let σ : Fin (r + 1) → Fin (r + 1) := Fin.cons 0 (fun i : Fin r => (Fin.rev i).succ)
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    revert hab
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;> intro hab
    · rfl
    · simp only [σ, Fin.cons_zero, Fin.cons_succ] at hab
      exact absurd hab.symm (Fin.succ_ne_zero _)
    · simp only [σ, Fin.cons_zero, Fin.cons_succ] at hab
      exact absurd hab (Fin.succ_ne_zero _)
    · simp only [σ, Fin.cons_succ] at hab
      rw [Fin.rev_injective (Fin.succ_injective _ hab)]
  have hcomp := (algIndep_realTowerDesc_Ioi r).comp σ hσ_inj
  have heq :
      (Fin.cons (α := fun _ => Set.Ioi (1 : ℝ) → ℂ)
        (fun x : Set.Ioi (1 : ℝ) => Complex.exp (Complex.I * (x.1 : ℂ)))
        (fun i (x : Set.Ioi (1 : ℝ)) => realTowerDesc r i x.1) ∘ σ) =
      Fin.cons (α := fun _ => Set.Ioi (1 : ℝ) → ℂ)
        (fun x : Set.Ioi (1 : ℝ) => Complex.exp (Complex.I * (x.1 : ℂ)))
        (fun (i : Fin r) (x : Set.Ioi (1 : ℝ)) => (realTowerScale i.1 x.1 : ℂ)) := by
    ext i x
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp only [Function.comp_apply, σ, Fin.cons_succ, realTowerDesc, Fin.val_rev]
      have hsub : r - 1 - (r - (j.1 + 1)) = j.1 := by omega
      rw [hsub]
  rwa [heq] at hcomp

/-- The 6 coupled Euler-tetration functions `(x, e^{ix}, log x, x^x, ^3 x, ^4 x)` on `(1, ∞)`. -/
noncomputable def functionalTowerSix : Fin 6 → Set.Ioi (1 : ℝ) → ℂ :=
  ![fun x => (x.1 : ℂ),
    fun x => Complex.exp (Complex.I * (x.1 : ℂ)),
    fun x => (Real.log x.1 : ℂ),
    fun x => (PiTower.tetration x.1 2 : ℂ),
    fun x => (PiTower.tetration x.1 3 : ℂ),
    fun x => (PiTower.tetration x.1 4 : ℂ)]

/-- **Unconditional Functional Algebraic Independence of `(x, e^{ix}, log x, x^x, ^3 x, ^4 x)`
over `ℂ` on `(1, ∞)`:**
The 6 functions `x`, `e^{ix}`, `log x`, `x^x`, `^3 x`, `^4 x` on `Set.Ioi (1 : ℝ)` are
algebraically independent over `ℂ` (proved via elementary periodic-plus-asymptotic tower dominance,
with zero use of Ax–Schanuel). -/
theorem algIndep_functionalTowerSix :
    AlgebraicIndependent ℂ functionalTowerSix := by
  let τ : Fin 6 → Fin 6 := ![4, 0, 5, 3, 2, 1]
  have hτ_inj : Function.Injective τ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> revert hab <;> decide
  have hcomp := (algIndep_realTowerDesc_Ioi 5).comp τ hτ_inj
  have heq :
      (Fin.cons (α := fun _ => Set.Ioi (1 : ℝ) → ℂ)
        (fun x : Set.Ioi (1 : ℝ) => Complex.exp (Complex.I * (x.1 : ℂ)))
        (fun i (x : Set.Ioi (1 : ℝ)) => realTowerDesc 5 i x.1) ∘ τ) =
      functionalTowerSix := by
    ext i x
    fin_cases i
    · change (PiTower.tetration x.1 1 : ℂ) = (x.1 : ℂ)
      rw [PiTower.tetration_one]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  rwa [heq] at hcomp

/-- Unconditional functional algebraic independence of `(x, e^{ix}, log x, x^x, ^3 x, ^4 x)`
over `ℂ` in the full function algebra `ℝ → ℂ`. -/
theorem algIndep_functionalTowerSix_real :
    AlgebraicIndependent ℂ
      (![fun x : ℝ => (x : ℂ),
         fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)),
         fun x : ℝ => (Real.log x : ℂ),
         fun x : ℝ => (PiTower.tetration x 2 : ℂ),
         fun x : ℝ => (PiTower.tetration x 3 : ℂ),
         fun x : ℝ => (PiTower.tetration x 4 : ℂ)] : Fin 6 → ℝ → ℂ) := by
  rw [algebraicIndependent_iff]
  intro P hP
  apply (algebraicIndependent_iff.mp algIndep_functionalTowerSix) P
  ext x
  have hPx := congrFun hP x.1
  rw [aeval_fun_apply, Pi.zero_apply] at hPx ⊢
  have hv :
      (fun i : Fin 6 => functionalTowerSix i x) =
      (fun i : Fin 6 =>
        (![fun y : ℝ => (y : ℂ),
           fun y : ℝ => Complex.exp (Complex.I * (y : ℂ)),
           fun y : ℝ => (Real.log y : ℂ),
           fun y : ℝ => (PiTower.tetration y 2 : ℂ),
           fun y : ℝ => (PiTower.tetration y 3 : ℂ),
           fun y : ℝ => (PiTower.tetration y 4 : ℂ)] : Fin 6 → ℝ → ℂ) i x.1) := by
    ext i
    fin_cases i <;> rfl
  rw [hv, hPx]

/-! ## Section 3: Universal `q`-Series Polylogarithm Denominator Preservation & Catalan Ceiling -/

/-- Formal polylogarithm series `Li_s(X) = ∑_{m ≥ 1} (1 / m^s) X^m ∈ ℚ⟦X⟧`. -/
noncomputable def polylogSer (s : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => if m = 0 then 0 else 1 / (m : ℚ) ^ s

@[simp]
theorem coeff_polylogSer_zero (s : ℕ) : PowerSeries.coeff 0 (polylogSer s) = 0 := by
  simp [polylogSer]

@[simp]
theorem constantCoeff_polylogSer (s : ℕ) : PowerSeries.constantCoeff (polylogSer s) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_polylogSer_zero]

theorem coeff_polylogSer_pos (s : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.coeff m (polylogSer s) = 1 / (m : ℚ) ^ s := by
  simp [polylogSer, show m ≠ 0 by omega]

/-- If a power series `b` has zero constant coefficient, then `b ^ m` has zero `n`-th coefficient
for all `n < m`. -/
theorem coeff_pow_eq_zero_of_constantCoeff_zero {R : Type*} [Semiring R] {b : PowerSeries R}
    (hb : PowerSeries.constantCoeff b = 0) :
    ∀ {m n : ℕ}, n < m → PowerSeries.coeff n (b ^ m) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, n, h => by
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, hb, mul_zero]
    · rw [coeff_pow_eq_zero_of_constantCoeff_zero hb (by omega : p.1 < m), zero_mul]

/-- Explicit finite-sum formula for the `n`-th coefficient of the formal polylogarithm composition
`(polylogSer s).subst b` when `constantCoeff b = 0`:
`coeff n ((polylogSer s).subst b) = ∑ m ∈ Finset.Icc 1 n, (1 / m^s) * coeff n (b ^ m)`. -/
theorem coeff_subst_polylogSer (s : ℕ) {b : PowerSeries ℚ}
    (hb : PowerSeries.constantCoeff b = 0) (n : ℕ) :
    PowerSeries.coeff n ((polylogSer s).subst b) =
      ∑ m ∈ Finset.Icc 1 n, (1 / (m : ℚ) ^ s) * PowerSeries.coeff n (b ^ m) := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hb)]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.Icc 1 n)]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [smul_eq_mul, coeff_polylogSer_pos s hm1]
  · intro m hm
    simp only [Function.mem_support, smul_eq_mul, ne_eq] at hm
    rw [Finset.mem_coe, Finset.mem_Icc]
    constructor
    · by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      exact hm (by rw [coeff_polylogSer_zero, zero_mul])
    · by_contra hgt
      exact hm (by rw [coeff_pow_eq_zero_of_constantCoeff_zero hb (by omega : n < m), mul_zero])

/-- **Universal `q`-Series Polylogarithm Denominator Preservation (`j = 1`):**
For ANY integral formal power series `z : PowerSeries ℤ` with `constantCoeff z = 0` and any
`s, n : ℕ`, the `n`-th coefficient of `(polylogSer s).subst (z.map (Int.castRingHom ℚ))`
has denominator dividing `lcmUpto n ^ s`. -/
theorem polylog_subst_denom (s : ℕ) (z : PowerSeries ℤ)
    (hz : PowerSeries.constantCoeff z = 0) (n : ℕ) :
    ∃ a : ℤ,
      ((lcmUpto n ^ s : ℕ) : ℚ) *
        PowerSeries.coeff n ((polylogSer s).subst (z.map (Int.castRingHom ℚ))) = (a : ℚ) := by
  have hzQ : PowerSeries.constantCoeff (z.map (Int.castRingHom ℚ)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hz, map_zero]
  rw [coeff_subst_polylogSer s hzQ n, Finset.mul_sum]
  have hterm : ∀ m ∈ Finset.Icc 1 n,
      ∃ a : ℤ,
        ((lcmUpto n ^ s : ℕ) : ℚ) *
          ((1 / (m : ℚ) ^ s) * PowerSeries.coeff n ((z.map (Int.castRingHom ℚ)) ^ m)) = (a : ℚ) := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
    have hdvd : m ^ s ∣ lcmUpto n ^ s := pow_dvd_pow_of_dvd (dvd_lcmUpto_of_le hm1 hmn) s
    refine exists_int_of_dvd hdvd ⟨PowerSeries.coeff n (z ^ m), ?_⟩
    have hne : ((m : ℚ) ^ s) ≠ 0 := pow_ne_zero s (Nat.cast_ne_zero.mpr (by omega))
    have hmap_pow : (z.map (Int.castRingHom ℚ)) ^ m = (z ^ m).map (Int.castRingHom ℚ) :=
      (map_pow (PowerSeries.map (Int.castRingHom ℚ)) z m).symm
    rw [hmap_pow, PowerSeries.coeff_map]
    push_cast
    field_simp [hne]
    rfl
  choose afn hafn using fun m : {m // m ∈ Finset.Icc 1 n} => hterm m.1 m.2
  refine ⟨∑ m ∈ (Finset.Icc 1 n).attach, afn m, ?_⟩
  rw [← Finset.sum_attach (Finset.Icc 1 n), Int.cast_sum]
  exact Finset.sum_congr rfl fun m _ => hafn m

/-- **General Weight-`s` Sharp Harmonic-Denominator Power Theorem:**
For any series `F : PowerSeries ℚ` whose `m`-th coefficient has denominator dividing `lcmUpto m ^ s`,
the `n`-th coefficient of `F ^ j` has denominator dividing
`(∏ i ∈ Finset.range j, lcmUpto (n / (i + 1))) ^ s`. -/
theorem lcm_pow_s_denominator_type {F : PowerSeries ℚ} (s : ℕ)
    (hF : ∀ m : ℕ, ∃ z : ℤ, ((lcmUpto m ^ s : ℕ) : ℚ) * PowerSeries.coeff m F = (z : ℚ))
    (j n : ℕ) :
    ∃ z : ℤ,
      (((∏ i ∈ Finset.range j, lcmUpto (n / (i + 1))) ^ s : ℕ) : ℚ) *
        PowerSeries.coeff n (F ^ j) = (z : ℚ) := by
  let D : ℕ := (∏ i ∈ Finset.range j, lcmUpto (n / (i + 1))) ^ s
  rw [coeff_pow_eq_sum_fin F n j n le_rfl, Finset.mul_sum]
  let S := Finset.univ.filter (fun m : Fin j → Fin (n + 1) => ∑ i, (m i).1 = n)
  have hterm : ∀ m ∈ S,
      ∃ z : ℤ, (D : ℚ) * (∏ i : Fin j, PowerSeries.coeff (m i).1 F) = (z : ℚ) := by
    intro m hm
    have hsum : ∑ i : Fin j, (m i).1 = n := (Finset.mem_filter.mp hm).2
    have hdvd : (∏ i : Fin j, lcmUpto (m i).1 ^ s) ∣ D := by
      rw [Finset.prod_pow]
      exact pow_dvd_pow_of_dvd (prod_lcmUpto_dvd_of_sum_eq (fun i => (m i).1) hsum) s
    choose zfn hzfn using fun i : Fin j => hF (m i).1
    refine exists_int_of_dvd hdvd ⟨∏ i : Fin j, zfn i, ?_⟩
    push_cast
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by simpa using hzfn i
  choose zfn hzfn using fun m : {m // m ∈ S} => hterm m.1 m.2
  refine ⟨∑ m ∈ S.attach, zfn m, ?_⟩
  rw [← Finset.sum_attach S, Int.cast_sum]
  exact Finset.sum_congr rfl fun m _ => hzfn m

/-- **Universal `q`-Series Polylogarithm Power Denominator Theorem (Sharp `S6`-Type Form):**
For ANY integral formal power series `z : PowerSeries ℤ` with `constantCoeff z = 0` and any
`s, j, n : ℕ`, the `n`-th coefficient of `((polylogSer s).subst (z.map (Int.castRingHom ℚ))) ^ j`
has denominator dividing `(∏ i ∈ Finset.range j, lcmUpto (n / (i + 1))) ^ s`. -/
theorem polylog_subst_pow_denom (s : ℕ) (z : PowerSeries ℤ)
    (hz : PowerSeries.constantCoeff z = 0) (j n : ℕ) :
    ∃ a : ℤ,
      (((∏ i ∈ Finset.range j, lcmUpto (n / (i + 1))) ^ s : ℕ) : ℚ) *
        PowerSeries.coeff n (((polylogSer s).subst (z.map (Int.castRingHom ℚ))) ^ j) = (a : ℚ) :=
  lcm_pow_s_denominator_type s (polylog_subst_denom s z hz) j n

/-- Coarse uniform denominator bound: `lcmUpto n ^ (s * j)` clears the `n`-th coefficient of
`((polylogSer s).subst (z.map (Int.castRingHom ℚ))) ^ j`. -/
theorem polylog_subst_pow_coarse_denom (s : ℕ) (z : PowerSeries ℤ)
    (hz : PowerSeries.constantCoeff z = 0) (j n : ℕ) :
    ∃ a : ℤ,
      ((lcmUpto n ^ (s * j) : ℕ) : ℚ) *
        PowerSeries.coeff n (((polylogSer s).subst (z.map (Int.castRingHom ℚ))) ^ j) = (a : ℚ) := by
  have hdvd : (∏ i ∈ Finset.range j, lcmUpto (n / (i + 1))) ^ s ∣ lcmUpto n ^ (s * j) := by
    rw [mul_comm s j, pow_mul]
    refine pow_dvd_pow_of_dvd ?_ s
    calc (∏ i ∈ Finset.range j, lcmUpto (n / (i + 1)))
        ∣ ∏ _i ∈ Finset.range j, lcmUpto n :=
          Finset.prod_dvd_prod_of_dvd _ _ fun i _ => lcmUpto_dvd_of_le (Nat.div_le_self n (i + 1))
      _ = lcmUpto n ^ j := by simp
  exact exists_int_of_dvd hdvd (polylog_subst_pow_denom s z hz j n)

/-- Divisibility monotonicity of `n ↦ (∏ i ∈ Finset.range j, lcmUpto (n / (i + 1))) ^ s`. -/
theorem prod_lcmUpto_div_pow_dvd_of_le (s j : ℕ) {a b : ℕ} (hab : a ≤ b) :
    (∏ i ∈ Finset.range j, lcmUpto (a / (i + 1))) ^ s ∣
      (∏ i ∈ Finset.range j, lcmUpto (b / (i + 1))) ^ s := by
  refine pow_dvd_pow_of_dvd ?_ s
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ =>
    lcmUpto_dvd_of_le (Nat.div_le_div_right hab)

/-- **Universal Modular Pullback Weight-Times-Polylogarithm Denominator Theorem:**
Multiplying `((polylogSer s).subst z_ℚ) ^ j` by ANY integral weight formal power series
`G : PowerSeries ℤ` preserves the sharp denominator `(∏ i ∈ Finset.range j, lcmUpto (n / (i + 1))) ^ s`. -/
theorem polylog_subst_pow_mul_int_denom (s : ℕ) (G z : PowerSeries ℤ)
    (hz : PowerSeries.constantCoeff z = 0) (j n : ℕ) :
    ∃ a : ℤ,
      (((∏ i ∈ Finset.range j, lcmUpto (n / (i + 1))) ^ s : ℕ) : ℚ) *
        PowerSeries.coeff n
          (G.map (Int.castRingHom ℚ) *
            ((polylogSer s).subst (z.map (Int.castRingHom ℚ))) ^ j) = (a : ℚ) := by
  have hconv := cauchy_mul_denominator_type
    (u := G.map (Int.castRingHom ℚ))
    (v := ((polylogSer s).subst (z.map (Int.castRingHom ℚ))) ^ j)
    (D_u := fun _ => 1)
    (D_v := fun k => (∏ i ∈ Finset.range j, lcmUpto (k / (i + 1))) ^ s)
    (fun _ => dvd_refl 1)
    (fun h => prod_lcmUpto_div_pow_dvd_of_le s j h)
    (fun k => ⟨PowerSeries.coeff k G, by simp⟩)
    (polylog_subst_pow_denom s z hz j)
    n
  simpa only [one_mul] using hconv

/-- **Catalan `X(4) / X_0(8)` Schwarz Cusp-Width-`4` Slack Ceiling (`M4` of `R5.2b`):**
Under the `X(4)` cusp-width-`4` Schwarz conformal derivative cap `L ≤ Real.log 4`
(`|φ'(0)| = |z'(0)| · |ψ'(0)| ≤ 4`) and dilogarithm denominator exponent `τ = 2`,
every non-negative logarithmic integral `I ≥ 0` and rank `m ≥ 1` satisfies
`L - 2 - I / m ≤ 2 * Real.log 2 - 2 < 0`. -/
theorem catalan_cusp_width_four_slack_neg {L I : ℝ} {m : ℕ}
    (hL : L ≤ Real.log 4) (hI : 0 ≤ I) (hm : 1 ≤ m) :
    L - 2 - I / (m : ℝ) ≤ 2 * Real.log 2 - 2 ∧ 2 * Real.log 2 - 2 < 0 := by
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv_nonneg : 0 ≤ I / (m : ℝ) := div_nonneg hI hm_pos.le
  constructor
  · linarith
  · linarith [Real.log_two_lt_d9]

/-- Univalent / Jensen specialization of the Catalan `X(4)` Schwarz ceiling:
when `0 ≤ L ≤ Real.log 4` and `L ≤ I` (Jensen lower bound), `L - 2 - I / m ≤ 2 * Real.log 2 - 2 < 0`
for all `m ≥ 1`. -/
theorem catalan_cusp_width_four_jensen_slack_neg {L I : ℝ} {m : ℕ}
    (hL0 : 0 ≤ L) (hL : L ≤ Real.log 4) (hLI : L ≤ I) (hm : 1 ≤ m) :
    L - 2 - I / (m : ℝ) ≤ 2 * Real.log 2 - 2 ∧ 2 * Real.log 2 - 2 < 0 :=
  catalan_cusp_width_four_slack_neg hL (le_trans hL0 hLI) hm

/-! ## Section 4: O3 True-Negative & Hypothesis-Necessity Witnesses -/

/-- **O3 Witness 1a (`o3_constant_function_algDep`):**
Any constant function `x ↦ c` on `Set.Ioi (1 : ℝ) → ℂ` is algebraically dependent over `ℂ`
(annihilated by the nonzero linear polynomial `X 0 - C c`). -/
theorem o3_constant_function_algDep (c : ℂ) :
    ¬ AlgebraicIndependent ℂ (![fun _ : Set.Ioi (1 : ℝ) => c] : Fin 1 → Set.Ioi (1 : ℝ) → ℂ) := by
  intro hind
  have hzero : (MvPolynomial.X 0 - MvPolynomial.C c : MvPolynomial (Fin 1) ℂ) = 0 := by
    apply algebraicIndependent_iff.mp hind
    ext x
    rw [aeval_fun_apply, Pi.zero_apply]
    simp
  have h1 : MvPolynomial.eval (fun _ : Fin 1 => c + 1)
      (MvPolynomial.X 0 - MvPolynomial.C c : MvPolynomial (Fin 1) ℂ) = 0 := by
    rw [hzero, map_zero]
  simp at h1

/-- **O3 Witness 1b (`o3_exp_I_and_neg_I_algDep`):**
Including both `e^{ix}` and `e^{-ix}` on `Set.Ioi (1 : ℝ) → ℂ` breaks algebraic independence
over `ℂ` via the multiplicative relation `e^{ix} · e^{-ix} - 1 = 0`. -/
theorem o3_exp_I_and_neg_I_algDep :
    ¬ AlgebraicIndependent ℂ
      (![fun x : Set.Ioi (1 : ℝ) => Complex.exp (Complex.I * (x.1 : ℂ)),
         fun x : Set.Ioi (1 : ℝ) => Complex.exp (-Complex.I * (x.1 : ℂ))] :
        Fin 2 → Set.Ioi (1 : ℝ) → ℂ) := by
  intro hind
  have hzero : (MvPolynomial.X 0 * MvPolynomial.X 1 - 1 : MvPolynomial (Fin 2) ℂ) = 0 := by
    apply algebraicIndependent_iff.mp hind
    ext x
    rw [aeval_fun_apply, Pi.zero_apply]
    simp only [map_sub, map_mul, map_one, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, ← Complex.exp_add]
    have hadd : Complex.I * (x.1 : ℂ) + -Complex.I * (x.1 : ℂ) = 0 := by ring
    rw [hadd, Complex.exp_zero, sub_self]
  have h0 : MvPolynomial.constantCoeff
      (MvPolynomial.X 0 * MvPolynomial.X 1 - 1 : MvPolynomial (Fin 2) ℂ) = 0 := by
    rw [hzero, map_zero]
  simp at h0

/-- **O3 Witness 2a (`o3_non_integral_qseries_breaks_lcm_denom`):**
Hypothesis necessity of `z ∈ q ℤ[[q]]` in `polylog_subst_denom`: for the non-integral series
`z(q) = (1/2) q ∈ q ℚ[[q]]` (replicating the `2`-adic blowup of `w_{X(4)}(q/2)`),
`(lcmUpto 1 ^ s : ℚ) * coeff 1 ((polylogSer s).subst z) = 1 / 2 ∉ ℤ` for every `s : ℕ`. -/
theorem o3_non_integral_qseries_breaks_lcm_denom (s : ℕ) :
    let z : PowerSeries ℚ := (1 / 2 : ℚ) • PowerSeries.X
    PowerSeries.constantCoeff z = 0 ∧
      ((lcmUpto 1 ^ s : ℕ) : ℚ) * PowerSeries.coeff 1 ((polylogSer s).subst z) = 1 / 2 ∧
      ¬ ∃ a : ℤ,
        ((lcmUpto 1 ^ s : ℕ) : ℚ) * PowerSeries.coeff 1 ((polylogSer s).subst z) = (a : ℚ) := by
  dsimp only
  have hz0 : PowerSeries.constantCoeff ((1 / 2 : ℚ) • (PowerSeries.X : PowerSeries ℚ)) = 0 := by
    simp
  have hval : ((lcmUpto 1 ^ s : ℕ) : ℚ) *
      PowerSeries.coeff 1 ((polylogSer s).subst ((1 / 2 : ℚ) • PowerSeries.X)) = 1 / 2 := by
    rw [coeff_subst_polylogSer s hz0 1]
    have hlcm1 : lcmUpto 1 = 1 := by simp [lcmUpto]
    simp [hlcm1]
  refine ⟨hz0, hval, ?_⟩
  rintro ⟨a, ha⟩
  rw [hval] at ha
  have h2a : (2 * a : ℤ) = 1 := by
    exact_mod_cast (by linarith : (2 : ℚ) * (a : ℚ) = 1)
  omega

/-- **O3 Witness 2b (`o3_non_integral_dilog_deg2_breaks_lcm_denom`):**
At degree `n = 2` and weight `s = 2` (dilogarithm `Li_2(q/2)`), even though `lcmUpto 2 ^ 2 = 4`
clears `1 / 2^2`, the extra `2^{-2}` from `z(q) = q / 2` leaves
`(lcmUpto 2 ^ 2 : ℚ) * coeff 2 ((polylogSer 2).subst (q / 2)) = 1 / 4 ∉ ℤ`. -/
theorem o3_non_integral_dilog_deg2_breaks_lcm_denom :
    let z : PowerSeries ℚ := (1 / 2 : ℚ) • PowerSeries.X
    ((lcmUpto 2 ^ 2 : ℕ) : ℚ) * PowerSeries.coeff 2 ((polylogSer 2).subst z) = 1 / 4 ∧
      ¬ ∃ a : ℤ,
        ((lcmUpto 2 ^ 2 : ℕ) : ℚ) * PowerSeries.coeff 2 ((polylogSer 2).subst z) = (a : ℚ) := by
  dsimp only
  have hz0 : PowerSeries.constantCoeff ((1 / 2 : ℚ) • (PowerSeries.X : PowerSeries ℚ)) = 0 := by
    simp
  have hlcm2 : lcmUpto 2 = 2 := by decide
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  have hval : ((lcmUpto 2 ^ 2 : ℕ) : ℚ) *
      PowerSeries.coeff 2 ((polylogSer 2).subst ((1 / 2 : ℚ) • PowerSeries.X)) = 1 / 4 := by
    rw [coeff_subst_polylogSer 2 hz0 2, hlcm2, hIcc]
    simp [smul_pow, PowerSeries.coeff_X_pow]
    norm_num
  refine ⟨hval, ?_⟩
  rintro ⟨a, ha⟩
  rw [hval] at ha
  have h4a : (4 * a : ℤ) = 1 := by
    exact_mod_cast (by linarith : (4 : ℚ) * (a : ℚ) = 1)
  omega

/-- **O3 Witness 3 (`o3_x2_lambda_sixteen_slack_pos`):**
Hypothesis necessity of the `X(4)` cusp-width-`4` ceiling `L ≤ log 4`: on `X(2)` where the modular
lambda series `λ(q) = 16 q - 128 q^2 + ⋯ ∈ q ℤ[[q]]` has cusp-width derivative `|λ'(0)| = 16`
(`L = log 16 = 4 log 2`), the univalent (`I = L`) slope slack `L - 2 - I / m` is strictly positive
(`≥ 3 log 2 - 2 > 0`) for every rank `m ≥ 4`. -/
theorem o3_x2_lambda_sixteen_slack_pos {m : ℕ} (hm : 4 ≤ m) :
    0 < 3 * Real.log 2 - 2 ∧
      3 * Real.log 2 - 2 ≤ Real.log 16 - 2 - Real.log 16 / (m : ℝ) := by
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, Real.log_pow]
    ring
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hm_ge : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hdiv_le : Real.log 16 / (m : ℝ) ≤ Real.log 2 := by
    rw [hlog16]
    have h1 : 4 * Real.log 2 / (m : ℝ) ≤ 4 * Real.log 2 / 4 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hm_ge
    linarith
  constructor
  · linarith [Real.log_two_gt_d9]
  · linarith

end PiTower.FunctionalTowerAndModularDenom
