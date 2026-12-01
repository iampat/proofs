import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Topology.Algebra.Polynomial
import PiTower.Verified.BarrierModelsSatisfyAil
import PiTower.Verified.BarrierSchanuelDefectAndEulerGs
import PiTower.Verified.Defs
import PiTower.Verified.ExponentialFieldBarrier
import PiTower.Verified.FrozenRound4
import PiTower.Verified.MoonshotSuperRootDichotomyAndBounds

/-!
# Round 8 Wave 6 (`w6_b3_twosqrt2_nonholonomic_lock3`): Unconditional Non-Holonomicity of `a^(a^z)` / `2^(2^z)` and Formal Lock-3 Non-Transfer Obstruction for `2^(2^√2)`

Track B (`two_pow_two_sqrt2_irrational`), Niche `N5_hybrid_transcendence`.

## Main Results (`PiTower.Staging.W6B3TwoSqrt2NonHolLock3`)

1. **Unconditional All-Order Non-Holonomicity of `dblExp a z = a ^ (a ^ z)` and `2 ^ (2 ^ z)` (`Section 1`):**
   - Defines `dblExp a z := a ^ (a ^ z)` (`twoPowTwoZ := dblExp 2`) and proves the exact
     differential equation `dblExp a'(z) = (log a)^2 * exp (log a * z) * dblExp a z`.
   - Defines the constant-coefficient jet table `dblExpCoeff L n k : ℝ` with diagonal
     `dblExpCoeff L n n = (L ^ 2) ^ n` and proves by induction on `n : ℕ`:
     `iteratedDeriv n (dblExp a) z = (((log a)^2)^n * (exp (log a * z))^n + ∑_{k < n} dblExpCoeff (log a) n k * (exp (log a * z))^k) * dblExp a z`.
   - Using asymptotic dominance `P(z) * (exp (L z))^k / (exp (L z))^m → 0` (`k < m`, `L > 0`),
     proves **`not_holonomic_dblExp`**: for every `a > 1`, `r : ℕ`, and `P : Fin (r + 1) → Polynomial ℝ`,
     `(∀ z : ℝ, ∑ j : Fin (r + 1), (P j).eval z * iteratedDeriv (j : ℕ) (dblExp a) z = 0) → ∀ j, P j = 0`,
     and specializes cleanly to **`not_holonomic_two_pow_two_z`** (`a = 2`), ruling out
     Siegel–Shidlovskii / $D$-finite ODE methods for `2^(2^√2)`.

2. **Formal Lock-3 (`p`-adic vs Archimedean Exponential Non-Transfer) Barrier for `2^(2^√2)` (`Section 2`):**
   - Proves `lock3_abstract_two_field_transfer_iff_two_pow_two_sqrt2`: over a shared algebraic base
     `QBar`, transfer of `2^(2^√2) = 6` across a `QBar`-fixing embedding `σ` agreeing at `ℓ` and
     `√2 * ℓ` is equivalent to `σ` intertwining `E₁` and `E₂` at the transcendental element `γ * ℓ`.
   - Proves **`lock3_same_field_non_transfer_two_pow_two_sqrt2`** (and two-field version
     `lock3_two_exp_fields_sharing_qbar_non_transfer_two_pow_two_sqrt2`): constructs two surjective
     exponential homomorphisms `E₁, E₂ : K → Kˣ` with cyclic kernels on the SAME countable
     algebraically closed characteristic-zero field `K` that agree identically on
     `algebraicClosure ℚ K` and on `{ℓ, α * ℓ}` (`α ^ 2 = 2`, `Eᵢ ℓ = 2`, `Eᵢ (α * ℓ) = γ`
     transcendental), yet `E₁(γ * ℓ) = 6` (`2^(2^√2) = 6` in `(K, E₁)`) while `E₂(γ * ℓ) ≠ 6`.

3. **Mandatory O3 Controls (`Section 3`):**
   - `o3_control_two_rpow_holonomic`: `z ↦ (2 : ℝ) ^ z` IS holonomic of order `1` (`y' - (log 2) y = 0`).
   - `o3_control_dblExp_two_two`: `dblExp 2 2 = 16`.
   - `o3_control_dblExp_base_one_holonomic`: `dblExp 1` is constant `1`, hence holonomic (`y' = 0`),
     confirming necessity of `1 < a`.
-/

namespace PiTower.Staging.W6B3TwoSqrt2NonHolLock3

open Filter Topology Polynomial
open scoped Cardinal Polynomial
open IntermediateField
open PiTower.FrozenRound4
open PiTower.BarrierModelsSatisfyAil
open PiTower.BarrierSchanuelDefectAndEulerGs
open PiTower.MoonshotSuperRootDichotomyAndBounds

/-! ## Section 1: Unconditional All-Order Non-Holonomicity of `dblExp a z = a ^ (a ^ z)` and `2 ^ (2 ^ z)` -/

/-- Double exponential function `dblExp a z = a ^ (a ^ z)`. -/
noncomputable def dblExp (a : ℝ) (z : ℝ) : ℝ :=
  a ^ (a ^ z)

/-- Specialization to base `2`: `twoPowTwoZ z = 2 ^ (2 ^ z)`. -/
noncomputable abbrev twoPowTwoZ (z : ℝ) : ℝ :=
  dblExp 2 z

theorem dblExp_pos {a : ℝ} (ha : 0 < a) (z : ℝ) : 0 < dblExp a z :=
  Real.rpow_pos_of_pos ha _

theorem dblExp_ne_zero {a : ℝ} (ha : 0 < a) (z : ℝ) : dblExp a z ≠ 0 :=
  (dblExp_pos ha z).ne'

theorem rpow_eq_exp_log_mul {a : ℝ} (ha : 0 < a) (z : ℝ) :
    a ^ z = Real.exp (Real.log a * z) :=
  Real.rpow_def_of_pos ha z

theorem dblExp_eq_exp_log_mul_exp {a : ℝ} (ha : 0 < a) (z : ℝ) :
    dblExp a z = Real.exp (Real.log a * Real.exp (Real.log a * z)) := by
  unfold dblExp
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos ha]

/-- Exact derivative of `w ↦ (Real.exp (L * w)) ^ k`. -/
theorem hasDerivAt_exp_const_mul_pow (L : ℝ) (k : ℕ) (z : ℝ) :
    HasDerivAt (fun w : ℝ => (Real.exp (L * w)) ^ k)
      ((k : ℝ) * L * (Real.exp (L * z)) ^ k) z := by
  have hlin : HasDerivAt (fun w : ℝ => ((k : ℝ) * L) * w) ((k : ℝ) * L) z := by
    simpa using (hasDerivAt_id z).const_mul ((k : ℝ) * L)
  have hexp : HasDerivAt (fun w : ℝ => Real.exp (((k : ℝ) * L) * w))
      (Real.exp (((k : ℝ) * L) * z) * ((k : ℝ) * L)) z := hlin.exp
  convert hexp using 1
  · funext w
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  · rw [mul_comm ((k : ℝ) * L), ← Real.exp_nat_mul]
    congr 2
    ring

/-- Exact derivative of `dblExp a` for `a > 0`:
`d/dz (a^(a^z)) = (log a)^2 * exp (log a * z) * dblExp a z`. -/
theorem hasDerivAt_dblExp {a : ℝ} (ha : 0 < a) (z : ℝ) :
    HasDerivAt (dblExp a) ((Real.log a) ^ 2 * Real.exp (Real.log a * z) * dblExp a z) z := by
  have hlin : HasDerivAt (fun w : ℝ => Real.log a * w) (Real.log a) z := by
    simpa using (hasDerivAt_id z).const_mul (Real.log a)
  have hexp1 : HasDerivAt (fun w : ℝ => Real.log a * Real.exp (Real.log a * w))
      (Real.log a * (Real.exp (Real.log a * z) * Real.log a)) z :=
    hlin.exp.const_mul (Real.log a)
  have hexp2 := hexp1.exp
  convert hexp2 using 1
  · funext w
    exact dblExp_eq_exp_log_mul_exp ha w
  · rw [← dblExp_eq_exp_log_mul_exp ha z]
    ring

/-- Recursive constant coefficient table `dblExpCoeff L n k : ℝ` (`0 ≤ k ≤ n`) such that
`iteratedDeriv n (dblExp a) z = ∑_{k=0}^n dblExpCoeff (log a) n k * (exp (log a * z))^k * dblExp a z`. -/
noncomputable def dblExpCoeff (L : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
      ((k + 1 : ℕ) : ℝ) * L * dblExpCoeff L n (k + 1) + L ^ 2 * dblExpCoeff L n k

/-- `dblExpCoeff L n k = 0` whenever `n < k`. -/
theorem dblExpCoeff_eq_zero_of_gt (L : ℝ) : ∀ (n k : ℕ), n < k → dblExpCoeff L n k = 0
  | 0, 0, h => (lt_irrefl 0 h).elim
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => (Nat.not_lt_zero (n + 1) h).elim
  | n + 1, k + 1, h => by
    have hnk : n < k := Nat.lt_of_succ_lt_succ h
    have hnk1 : n < k + 1 := Nat.lt_trans hnk (Nat.lt_succ_self k)
    simp [dblExpCoeff, dblExpCoeff_eq_zero_of_gt L n (k + 1) hnk1,
      dblExpCoeff_eq_zero_of_gt L n k hnk]

/-- On the diagonal `k = n`, the leading `(exp (L z))^n` coefficient is `(L ^ 2) ^ n`. -/
theorem dblExpCoeff_diag (L : ℝ) : ∀ n : ℕ, dblExpCoeff L n n = (L ^ 2) ^ n
  | 0 => rfl
  | n + 1 => by
    have hgt : dblExpCoeff L n (n + 1) = 0 :=
      dblExpCoeff_eq_zero_of_gt L n (n + 1) (Nat.lt_succ_self n)
    simp [dblExpCoeff, hgt, dblExpCoeff_diag L n, pow_succ']

/-- Reindexing identity for one step of a triangular derivative recurrence. -/
theorem sum_range_step_reindex (n : ℕ) (a b c : ℕ → ℝ) (ha_zero : a (n + 1) = 0)
    (hc0 : a 0 = c 0) (hck : ∀ k, a (k + 1) + b k = c (k + 1)) :
    ∑ k ∈ Finset.range (n + 1), (a k + b k) = ∑ k ∈ Finset.range (n + 2), c k := by
  have ha_ext : ∑ k ∈ Finset.range (n + 1), a k = a 0 + ∑ k ∈ Finset.range (n + 1), a (k + 1) := by
    calc ∑ k ∈ Finset.range (n + 1), a k
        = ∑ k ∈ Finset.range (n + 1), a k + a (n + 1) := by rw [ha_zero, add_zero]
      _ = ∑ k ∈ Finset.range (n + 2), a k := (Finset.sum_range_succ a (n + 1)).symm
      _ = (∑ k ∈ Finset.range (n + 1), a (k + 1)) + a 0 := Finset.sum_range_succ' a (n + 1)
      _ = a 0 + ∑ k ∈ Finset.range (n + 1), a (k + 1) := add_comm _ _
  rw [Finset.sum_add_distrib, ha_ext, add_assoc, ← Finset.sum_add_distrib,
    Finset.sum_range_succ' c (n + 1), add_comm (∑ k ∈ Finset.range (n + 1), c (k + 1)) (c 0), hc0]
  congr 1
  exact Finset.sum_congr rfl fun k _ => hck k

/-- Product rule for a single `dblExp`-jet term `c * (exp (log a * w))^k * dblExp a w`. -/
theorem hasDerivAt_const_mul_exp_pow_mul_dblExp {a : ℝ} (ha : 0 < a) (c : ℝ) (k : ℕ) (z : ℝ) :
    HasDerivAt (fun w : ℝ => c * (Real.exp (Real.log a * w)) ^ k * dblExp a w)
      ((c * (k : ℝ) * Real.log a * (Real.exp (Real.log a * z)) ^ k +
        (Real.log a) ^ 2 * c * (Real.exp (Real.log a * z)) ^ (k + 1)) * dblExp a z) z := by
  have h1 : HasDerivAt (fun w : ℝ => c * (Real.exp (Real.log a * w)) ^ k)
      (c * ((k : ℝ) * Real.log a * (Real.exp (Real.log a * z)) ^ k)) z :=
    (hasDerivAt_exp_const_mul_pow (Real.log a) k z).const_mul c
  have h2 := h1.mul (hasDerivAt_dblExp ha z)
  convert h2 using 1
  rw [pow_succ]
  ring

/-- Exact expansion of the `n`-th derivative of `dblExp a`:
`iteratedDeriv n (dblExp a) z = ∑_{k=0}^n dblExpCoeff (log a) n k * (exp (log a * z))^k * dblExp a z`. -/
theorem iteratedDeriv_dblExp_eq_sum {a : ℝ} (ha : 0 < a) (n : ℕ) :
    iteratedDeriv n (dblExp a) =
      fun z : ℝ =>
        ∑ k ∈ Finset.range (n + 1),
          dblExpCoeff (Real.log a) n k * (Real.exp (Real.log a * z)) ^ k * dblExp a z := by
  induction n with
  | zero =>
    funext z
    simp [iteratedDeriv_zero, dblExpCoeff]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    have hsum : HasDerivAt
        (fun w : ℝ =>
          ∑ k ∈ Finset.range (n + 1),
            dblExpCoeff (Real.log a) n k * (Real.exp (Real.log a * w)) ^ k * dblExp a w)
        (∑ k ∈ Finset.range (n + 1),
          ((dblExpCoeff (Real.log a) n k * (k : ℝ) * Real.log a *
              (Real.exp (Real.log a * z)) ^ k +
            (Real.log a) ^ 2 * dblExpCoeff (Real.log a) n k *
              (Real.exp (Real.log a * z)) ^ (k + 1)) * dblExp a z)) z :=
      HasDerivAt.fun_sum fun k _ =>
        hasDerivAt_const_mul_exp_pow_mul_dblExp ha (dblExpCoeff (Real.log a) n k) k z
    rw [hsum.deriv]
    let tA : ℕ → ℝ := fun k =>
      dblExpCoeff (Real.log a) n k * (k : ℝ) * Real.log a *
        (Real.exp (Real.log a * z)) ^ k * dblExp a z
    let tB : ℕ → ℝ := fun k =>
      (Real.log a) ^ 2 * dblExpCoeff (Real.log a) n k *
        (Real.exp (Real.log a * z)) ^ (k + 1) * dblExp a z
    have hsplit : (∑ k ∈ Finset.range (n + 1),
        ((dblExpCoeff (Real.log a) n k * (k : ℝ) * Real.log a *
            (Real.exp (Real.log a * z)) ^ k +
          (Real.log a) ^ 2 * dblExpCoeff (Real.log a) n k *
            (Real.exp (Real.log a * z)) ^ (k + 1)) * dblExp a z)) =
        ∑ k ∈ Finset.range (n + 1), (tA k + tB k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [tA, tB]
      ring
    have ha_zero : tA (n + 1) = 0 := by
      dsimp [tA]
      rw [dblExpCoeff_eq_zero_of_gt (Real.log a) n (n + 1) (Nat.lt_succ_self n)]
      simp
    rw [hsplit]
    refine sum_range_step_reindex n tA tB
      (fun k => dblExpCoeff (Real.log a) (n + 1) k * (Real.exp (Real.log a * z)) ^ k * dblExp a z)
      ha_zero ?_ (fun k => ?_)
    · dsimp [tA, dblExpCoeff]
      simp
    · dsimp [tA, tB, dblExpCoeff]
      ring

/-- **Leading-Term Jet Decomposition for `dblExp a`:**
For every `n : ℕ` and `a > 0`, `iteratedDeriv n (dblExp a) z` decomposes as the leading term
`((log a)^2)^n * (exp (log a * z))^n * dblExp a z` plus lower powers `(exp (log a * z))^k` (`k < n`)
with constant coefficients. -/
theorem iteratedDeriv_dblExp_eq_lead_add_lower {a : ℝ} (ha : 0 < a) (n : ℕ) (z : ℝ) :
    iteratedDeriv n (dblExp a) z =
      (((Real.log a) ^ 2) ^ n * (Real.exp (Real.log a * z)) ^ n +
        ∑ k ∈ Finset.range n,
          dblExpCoeff (Real.log a) n k * (Real.exp (Real.log a * z)) ^ k) * dblExp a z := by
  rw [congrFun (iteratedDeriv_dblExp_eq_sum ha n) z, Finset.sum_range_succ, dblExpCoeff_diag,
    ← Finset.sum_mul]
  ring

/-- Distributivity of division over a `Finset.sum` in `ℝ`. -/
theorem finset_sum_div {α : Type*} (s : Finset α) (f : α → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c := by
  simp [div_eq_mul_inv, Finset.sum_mul]

/-- Finite sum of real functions tending to `0` at `+∞` tends to `0`. -/
theorem tendsto_finset_sum_zero_atTop {α : Type*} [DecidableEq α] (s : Finset α)
    (g : α → ℝ → ℝ) (hg : ∀ a ∈ s, Tendsto (g a) atTop (nhds 0)) :
    Tendsto (fun x => ∑ a ∈ s, g a x) atTop (nhds 0) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hg a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

/-- For `L > 0` and `m : ℕ`, `z^m / exp (L * z) → 0` as `z → +∞`. -/
theorem tendsto_pow_div_exp_const_mul_atTop {L : ℝ} (hL : 0 < L) (m : ℕ) :
    Tendsto (fun z : ℝ => z ^ m / Real.exp (L * z)) atTop (nhds 0) := by
  have hcomp : Tendsto (fun z : ℝ => (L * z) ^ m * Real.exp (-(L * z))) atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp (tendsto_id.const_mul_atTop hL)
  have hscaled : Tendsto (fun z : ℝ => (L ^ m)⁻¹ * ((L * z) ^ m * Real.exp (-(L * z))))
      atTop (nhds ((L ^ m)⁻¹ * 0)) := hcomp.const_mul ((L ^ m)⁻¹)
  rw [mul_zero] at hscaled
  refine hscaled.congr fun z => ?_
  have hLm : L ^ m ≠ 0 := (pow_pos hL m).ne'
  rw [mul_pow, Real.exp_neg, div_eq_mul_inv]
  field_simp [hLm]

/-- For `L > 0` and any `P : Polynomial ℝ`, `P(z) / exp (L * z) → 0` as `z → +∞`. -/
theorem tendsto_poly_div_exp_const_mul_atTop {L : ℝ} (hL : 0 < L) (P : Polynomial ℝ) :
    Tendsto (fun z : ℝ => P.eval z / Real.exp (L * z)) atTop (nhds 0) := by
  have hsum : Tendsto (fun z : ℝ =>
      ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (z ^ i / Real.exp (L * z)))
      atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun i _ => ?_
    simpa using (tendsto_pow_div_exp_const_mul_atTop hL i).const_mul (P.coeff i)
  refine hsum.congr fun z => ?_
  rw [Polynomial.eval_eq_sum_range, finset_sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- For `L > 0`, `P : Polynomial ℝ`, and `k < m`,
`P(z) * (exp (L * z))^k / (exp (L * z))^m → 0` as `z → +∞`. -/
theorem tendsto_poly_mul_exp_pow_div_exp_pow_const_mul_atTop {L : ℝ} (hL : 0 < L)
    (P : Polynomial ℝ) {k m : ℕ} (hkm : k < m) :
    Tendsto (fun z : ℝ => P.eval z * (Real.exp (L * z)) ^ k / (Real.exp (L * z)) ^ m)
      atTop (nhds 0) := by
  have hdom : Tendsto (fun z : ℝ => ‖P.eval z / Real.exp (L * z)‖) atTop (nhds 0) :=
    (tendsto_poly_div_exp_const_mul_atTop hL P).norm
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
  have hexp_pos : 0 < Real.exp (L * z) := Real.exp_pos _
  have hexp_ge_one : 1 ≤ Real.exp (L * z) := Real.one_le_exp (mul_nonneg hL.le hz)
  have hpow_le : Real.exp (L * z) * (Real.exp (L * z)) ^ k ≤ (Real.exp (L * z)) ^ m := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ hexp_ge_one hkm
  rw [norm_div, norm_mul, norm_div, Real.norm_of_nonneg (pow_nonneg hexp_pos.le k),
    Real.norm_of_nonneg (pow_nonneg hexp_pos.le m), Real.norm_of_nonneg hexp_pos.le]
  calc ‖P.eval z‖ * (Real.exp (L * z)) ^ k / (Real.exp (L * z)) ^ m
      ≤ ‖P.eval z‖ * (Real.exp (L * z)) ^ k / (Real.exp (L * z) * (Real.exp (L * z)) ^ k) :=
        div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (pow_nonneg hexp_pos.le k))
          (mul_pos hexp_pos (pow_pos hexp_pos k)) hpow_le
    _ = ‖P.eval z‖ / Real.exp (L * z) :=
        mul_div_mul_right _ _ (pow_pos hexp_pos k).ne'

/-- If a real polynomial `P : Polynomial ℝ` satisfies `P(z) → 0` as `z → +∞`, then `P = 0`. -/
theorem poly_eq_zero_of_tendsto_zero (P : Polynomial ℝ)
    (hP : Tendsto (fun z : ℝ => P.eval z) atTop (nhds 0)) : P = 0 := by
  let d := P.natDegree
  have hlhs : Tendsto (fun z : ℝ => P.eval z / z ^ d) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hP.norm
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz
    have hpow_ge : 1 ≤ z ^ d := one_le_pow₀ hz
    rw [norm_div, Real.norm_of_nonneg (pow_nonneg hz_pos.le d)]
    exact div_le_self (norm_nonneg _) hpow_ge
  have hlow : Tendsto (fun z : ℝ =>
      ∑ i ∈ Finset.range d, P.coeff i * (z ^ i / z ^ d)) atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun i hi => ?_
    have hid : i + 1 ≤ d := Finset.mem_range.mp hi
    have hpow0 : Tendsto (fun z : ℝ => z ^ i / z ^ d) atTop (nhds 0) := by
      refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
        have hz0 : 0 ≤ z := le_trans zero_le_one hz
        exact div_nonneg (pow_nonneg hz0 i) (pow_nonneg hz0 d)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
        have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz
        have hle : z * z ^ i ≤ z ^ d := by
          rw [← pow_succ']
          exact pow_le_pow_right₀ hz hid
        calc z ^ i / z ^ d
            ≤ z ^ i / (z * z ^ i) :=
              div_le_div_of_nonneg_left (pow_nonneg hz_pos.le i)
                (mul_pos hz_pos (pow_pos hz_pos i)) hle
          _ = z⁻¹ := by
              have hne : z ^ i ≠ 0 := (pow_pos hz_pos i).ne'
              field_simp [hne, hz_pos.ne']
    simpa using hpow0.const_mul (P.coeff i)
  have hsub : Tendsto (fun z : ℝ =>
      P.eval z / z ^ d - ∑ i ∈ Finset.range d, P.coeff i * (z ^ i / z ^ d)) atTop (nhds 0) := by
    simpa using hlhs.sub hlow
  have hconst : Tendsto (fun _ : ℝ => P.leadingCoeff) atTop (nhds 0) := by
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz
    have hzd_ne : z ^ d ≠ 0 := (pow_pos hz_pos d).ne'
    have heval : P.eval z = (∑ i ∈ Finset.range d, P.coeff i * z ^ i) + P.leadingCoeff * z ^ d := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree]
    rw [heval, add_div, mul_div_cancel_right₀ _ hzd_ne, finset_sum_div]
    have hsum_eq : (∑ i ∈ Finset.range d, P.coeff i * z ^ i / z ^ d) =
        ∑ i ∈ Finset.range d, P.coeff i * (z ^ i / z ^ d) := by
      refine Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _
    rw [hsum_eq, add_sub_cancel_left]
  have hlc : P.leadingCoeff = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
  exact Polynomial.leadingCoeff_eq_zero.mp hlc

/-- For `a > 1` and `n < m`, `Q(z) * (dblExp a)^{(n)}(z) / ((exp (log a * z))^m * dblExp a z) → 0`. -/
theorem tendsto_poly_mul_iteratedDeriv_dblExp_div_of_lt {a : ℝ} (ha : 1 < a)
    (Q : Polynomial ℝ) {n m : ℕ} (hnm : n < m) :
    Tendsto (fun z : ℝ =>
      Q.eval z * iteratedDeriv n (dblExp a) z /
        ((Real.exp (Real.log a * z)) ^ m * dblExp a z)) atTop (nhds 0) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hL : 0 < Real.log a := Real.log_pos ha
  have hsum : Tendsto (fun z : ℝ =>
      ∑ k ∈ Finset.range (n + 1),
        (Polynomial.C (dblExpCoeff (Real.log a) n k) * Q).eval z *
          (Real.exp (Real.log a * z)) ^ k / (Real.exp (Real.log a * z)) ^ m) atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun k hk => ?_
    have hkm : k < m := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hnm
    exact tendsto_poly_mul_exp_pow_div_exp_pow_const_mul_atTop hL
      (Polynomial.C (dblExpCoeff (Real.log a) n k) * Q) hkm
  refine hsum.congr fun z => ?_
  rw [congrFun (iteratedDeriv_dblExp_eq_sum ha0 n) z, ← Finset.sum_mul, ← mul_assoc,
    mul_div_mul_right _ _ (dblExp_ne_zero ha0 z), Finset.mul_sum, finset_sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  ring

/-- For `a > 1`, subtracting the leading term `Q(z) * ((log a)^2)^m * (exp (log a * z))^m * dblExp a z`
and dividing by `(exp (log a * z))^m * dblExp a z` leaves lower terms tending to `0`. -/
theorem tendsto_poly_mul_iteratedDeriv_dblExp_sub_lead_div {a : ℝ} (ha : 1 < a)
    (Q : Polynomial ℝ) (m : ℕ) :
    Tendsto (fun z : ℝ =>
      Q.eval z * iteratedDeriv m (dblExp a) z /
        ((Real.exp (Real.log a * z)) ^ m * dblExp a z) -
        Q.eval z * ((Real.log a) ^ 2) ^ m) atTop (nhds 0) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hL : 0 < Real.log a := Real.log_pos ha
  have hsum : Tendsto (fun z : ℝ =>
      ∑ k ∈ Finset.range m,
        (Polynomial.C (dblExpCoeff (Real.log a) m k) * Q).eval z *
          (Real.exp (Real.log a * z)) ^ k / (Real.exp (Real.log a * z)) ^ m) atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun k hk => ?_
    exact tendsto_poly_mul_exp_pow_div_exp_pow_const_mul_atTop hL
      (Polynomial.C (dblExpCoeff (Real.log a) m k) * Q) (Finset.mem_range.mp hk)
  refine hsum.congr fun z => ?_
  have hexp_ne : (Real.exp (Real.log a * z)) ^ m ≠ 0 := (pow_pos (Real.exp_pos _) m).ne'
  rw [iteratedDeriv_dblExp_eq_lead_add_lower ha0 m z, ← mul_assoc,
    mul_div_mul_right _ _ (dblExp_ne_zero ha0 z), mul_add, add_div,
    ← mul_assoc, mul_div_cancel_right₀ _ hexp_ne, add_sub_cancel_left,
    Finset.mul_sum, finset_sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  ring

/-- In any homogeneous linear ODE `∑_{j=0}^m P_j(z) (dblExp a)^{(j)}(z) = 0` (`a > 1`),
the highest-order coefficient polynomial `P (Fin.last m)` vanishes identically. -/
theorem last_coeff_eq_zero_of_dblExp_ode {a : ℝ} (ha : 1 < a) (m : ℕ)
    (P : Fin (m + 1) → Polynomial ℝ)
    (hode : ∀ z : ℝ,
      ∑ j : Fin (m + 1), (P j).eval z * iteratedDeriv (j : ℕ) (dblExp a) z = 0) :
    P (Fin.last m) = 0 := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hL : 0 < Real.log a := Real.log_pos ha
  have hlow_sum : Tendsto (fun z : ℝ =>
      ∑ j : Fin m, (P j.castSucc).eval z * iteratedDeriv (j : ℕ) (dblExp a) z /
        ((Real.exp (Real.log a * z)) ^ m * dblExp a z)) atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun j _ => ?_
    exact tendsto_poly_mul_iteratedDeriv_dblExp_div_of_lt ha (P j.castSucc) j.2
  have hlast_rem := tendsto_poly_mul_iteratedDeriv_dblExp_sub_lead_div ha (P (Fin.last m)) m
  have hcomb : Tendsto (fun z : ℝ =>
      (∑ j : Fin m, (P j.castSucc).eval z * iteratedDeriv (j : ℕ) (dblExp a) z /
        ((Real.exp (Real.log a * z)) ^ m * dblExp a z)) +
      ((P (Fin.last m)).eval z * iteratedDeriv m (dblExp a) z /
        ((Real.exp (Real.log a * z)) ^ m * dblExp a z) -
        (P (Fin.last m)).eval z * ((Real.log a) ^ 2) ^ m)) atTop (nhds 0) := by
    simpa using hlow_sum.add hlast_rem
  have hlead_tend :
      Tendsto (fun z : ℝ => (P (Fin.last m)).eval z * ((Real.log a) ^ 2) ^ m) atTop (nhds 0) := by
    have hneg := hcomb.neg
    rw [neg_zero] at hneg
    refine hneg.congr fun z => ?_
    have htot : (∑ j : Fin m, (P j.castSucc).eval z * iteratedDeriv (j : ℕ) (dblExp a) z /
          ((Real.exp (Real.log a * z)) ^ m * dblExp a z)) +
        (P (Fin.last m)).eval z * iteratedDeriv m (dblExp a) z /
          ((Real.exp (Real.log a * z)) ^ m * dblExp a z) = 0 := by
      rw [← finset_sum_div, ← add_div]
      have hsplit := Fin.sum_univ_castSucc
        (fun j : Fin (m + 1) => (P j).eval z * iteratedDeriv (j : ℕ) (dblExp a) z)
      simp only [Fin.val_castSucc, Fin.val_last] at hsplit
      rw [← hsplit, hode z, zero_div]
    linarith
  have hLm_pos : 0 < ((Real.log a) ^ 2) ^ m := pow_pos (sq_pos_of_pos hL) m
  have hP_tend : Tendsto (fun z : ℝ => (P (Fin.last m)).eval z) atTop (nhds 0) := by
    have hscaled := hlead_tend.const_mul ((((Real.log a) ^ 2) ^ m)⁻¹)
    rw [mul_zero] at hscaled
    refine hscaled.congr fun z => ?_
    field_simp [hLm_pos.ne']
  exact poly_eq_zero_of_tendsto_zero (P (Fin.last m)) hP_tend

/-- **Unconditional All-Order Non-Holonomicity of `dblExp a z = a ^ (a ^ z)` (`not_holonomic_dblExp`):**
For EVERY real `a > 1`, EVERY differential order `r : ℕ`, and EVERY tuple of real polynomials
`P : Fin (r + 1) → Polynomial ℝ`, if `∑_{j=0}^r P_j(z) (dblExp a)^{(j)}(z) = 0` for all `z : ℝ`,
then `P_j = 0` for all `j : Fin (r + 1)`. -/
theorem not_holonomic_dblExp {a : ℝ} (ha : 1 < a) (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ)
    (hode : ∀ z : ℝ,
      ∑ j : Fin (r + 1), (P j).eval z * iteratedDeriv (j : ℕ) (dblExp a) z = 0) :
    ∀ j : Fin (r + 1), P j = 0 := by
  induction r with
  | zero =>
    intro j
    have hj : j = Fin.last 0 := Fin.ext (by omega)
    rw [hj]
    exact last_coeff_eq_zero_of_dblExp_ode ha 0 P hode
  | succ r ih =>
    have hlast : P (Fin.last (r + 1)) = 0 := last_coeff_eq_zero_of_dblExp_ode ha (r + 1) P hode
    have hode' : ∀ z : ℝ,
        ∑ j : Fin (r + 1), (P j.castSucc).eval z * iteratedDeriv (j : ℕ) (dblExp a) z = 0 := by
      intro z
      have hsplit := hode z
      rw [Fin.sum_univ_castSucc] at hsplit
      simp only [Fin.val_castSucc, hlast, Polynomial.eval_zero, zero_mul, add_zero] at hsplit
      exact hsplit
    have hprev := ih (fun j => P j.castSucc) hode'
    intro j
    refine Fin.lastCases hlast hprev j

/-- Existential non-holonomicity corollary for `dblExp a`: no nonzero polynomial tuple `(P_0, ..., P_r)`
can annihilate `(dblExp a, (dblExp a)', ..., (dblExp a)^{(r)})`. -/
theorem no_nontrivial_linear_ode_dblExp {a : ℝ} (ha : 1 < a) (r : ℕ)
    (P : Fin (r + 1) → Polynomial ℝ) (hne : ∃ j : Fin (r + 1), P j ≠ 0) :
    ∃ z : ℝ, ∑ j : Fin (r + 1), (P j).eval z * iteratedDeriv (j : ℕ) (dblExp a) z ≠ 0 := by
  by_contra hall
  rcases hne with ⟨j, hj⟩
  exact hj (not_holonomic_dblExp ha r P (fun z => not_ne_iff.mp (fun h => hall ⟨z, h⟩)) j)

/-- **Unconditional All-Order Non-Holonomicity of `z ↦ 2 ^ (2 ^ z)` (`not_holonomic_two_pow_two_z`):**
Ruling out Siegel–Shidlovskii / $D$-finite linear ODE methods for `2^(2^√2)`. -/
theorem not_holonomic_two_pow_two_z (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ)
    (hode : ∀ z : ℝ,
      ∑ j : Fin (r + 1), (P j).eval z * iteratedDeriv (j : ℕ) (fun w : ℝ => (2 : ℝ) ^ ((2 : ℝ) ^ w)) z = 0) :
    ∀ j : Fin (r + 1), P j = 0 :=
  not_holonomic_dblExp (a := 2) one_lt_two r P hode

/-- Existential non-holonomicity corollary specialized to `z ↦ 2 ^ (2 ^ z)`. -/
theorem no_nontrivial_linear_ode_two_pow_two_z (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ)
    (hne : ∃ j : Fin (r + 1), P j ≠ 0) :
    ∃ z : ℝ,
      ∑ j : Fin (r + 1),
        (P j).eval z * iteratedDeriv (j : ℕ) (fun w : ℝ => (2 : ℝ) ^ ((2 : ℝ) ^ w)) z ≠ 0 :=
  no_nontrivial_linear_ode_dblExp (a := 2) one_lt_two r P hne

/-! ## Section 2: Formal Lock-3 (`p`-adic vs Archimedean Exponential Non-Transfer) Obstruction for `2^(2^√2)` -/

/-- Abstract two-field Lock-3 transfer theorem for `2^(2^√2) = 6` over a shared algebraic base `QBar`:
given any two characteristic-zero exponential fields `(K₁, E₁)` and `(K₂, E₂)` over `QBar` and a
`QBar`-fixing embedding `σ : K₁ →ₐ[QBar] K₂` matching `E(α₀ * ℓ)` (`E₂(α₀ * σ ℓ) = σ(E₁(α₀ * ℓ))`),
the target identity `2^(2^√2) = 6` transfers from `(K₁, E₁)` to `(K₂, E₂)` **if and only if**
`σ` intertwines `E₁` and `E₂` at the transcendental element `E₁(α₀ * ℓ) * ℓ`. -/
theorem lock3_abstract_two_field_transfer_iff_two_pow_two_sqrt2
    {QBar K₁ K₂ : Type*} [Field QBar] [CharZero QBar]
    [Field K₁] [CharZero K₁] [Field K₂] [CharZero K₂]
    [Algebra QBar K₁] [Algebra QBar K₂]
    (σ : K₁ →ₐ[QBar] K₂)
    (E₁ : K₁ → K₁ˣ) (E₂ : K₂ → K₂ˣ)
    {α₀ : QBar} {ℓ : K₁}
    (_hQBar : ∀ a : QBar,
      ((E₂ (algebraMap QBar K₂ a) : K₂ˣ) : K₂) =
        σ ((E₁ (algebraMap QBar K₁ a) : K₁ˣ) : K₁))
    (hEα : ((E₂ (algebraMap QBar K₂ α₀ * σ ℓ) : K₂ˣ) : K₂) =
      σ ((E₁ (algebraMap QBar K₁ α₀ * ℓ) : K₁ˣ) : K₁))
    (hid₁ : ((E₁ (((E₁ (algebraMap QBar K₁ α₀ * ℓ) : K₁ˣ) : K₁) * ℓ) : K₁ˣ) : K₁) = (6 : K₁)) :
    (((E₂ (((E₂ (algebraMap QBar K₂ α₀ * σ ℓ) : K₂ˣ) : K₂) * σ ℓ) : K₂ˣ) : K₂) = (6 : K₂)) ↔
      (((E₂ (σ (((E₁ (algebraMap QBar K₁ α₀ * ℓ) : K₁ˣ) : K₁) * ℓ)) : K₂ˣ) : K₂) =
        σ ((E₁ (((E₁ (algebraMap QBar K₁ α₀ * ℓ) : K₁ˣ) : K₁) * ℓ) : K₁ˣ) : K₁)) := by
  have harg : σ (((E₁ (algebraMap QBar K₁ α₀ * ℓ) : K₁ˣ) : K₁) * ℓ) =
      ((E₂ (algebraMap QBar K₂ α₀ * σ ℓ) : K₂ˣ) : K₂) * σ ℓ := by
    rw [map_mul, hEα]
  have hval : σ ((E₁ (((E₁ (algebraMap QBar K₁ α₀ * ℓ) : K₁ˣ) : K₁) * ℓ) : K₁ˣ) : K₁) = (6 : K₂) := by
    rw [hid₁, map_ofNat]
  rw [harg, hval]

/-- The `ℚ`-subspace `algebraicClosure ℚ K` inside `K`. -/
def qbarSubmodule (K : Type*) [Field K] [CharZero K] : Submodule ℚ K where
  carrier := (algebraicClosure ℚ K : Set K)
  add_mem' ha hb := (algebraicClosure ℚ K).add_mem ha hb
  zero_mem' := (algebraicClosure ℚ K).zero_mem
  smul_mem' q x hx := by
    rw [Rat.smul_def]
    exact (algebraicClosure ℚ K).mul_mem (SubfieldClass.ratCast_mem _ q) hx

/-- The fixed `ℚ`-subspace `ℚ̄ + ℚ · ℓ + ℚ · (α * ℓ) + ℚ · (z₁ - γ * ℓ)` on which `E₁` agrees
with `E₀` (on `ℚ̄, ℓ, α * ℓ`) and steers `γ * ℓ ↦ z₁`, while `E₂` fixes `ℚ̄, ℓ, α * ℓ` and
shears `γ * ℓ` by `+ ℓ`. -/
def lock3TwoSqrt2FixedSubspace (K : Type*) [Field K] [CharZero K]
    (ℓ α γ z₁ : K) : Submodule ℚ K :=
  qbarSubmodule K ⊔ Submodule.span ℚ ({ℓ} : Set K) ⊔
    Submodule.span ℚ ({α * ℓ} : Set K) ⊔ Submodule.span ℚ ({z₁ - γ * ℓ} : Set K)

private theorem algIndep_of_card_le_trdeg_adjoin {B K : Type} [Field B] [Field K] [Algebra B K]
    {m : ℕ} (f : Fin m → K)
    (hle : (m : Cardinal) ≤ Algebra.trdeg B (IntermediateField.adjoin B (Set.range f))) :
    AlgebraicIndependent B f := by
  let F := IntermediateField.adjoin B (Set.range f)
  let fF : Fin m → F := fun i => ⟨f i, IntermediateField.subset_adjoin B _ ⟨i, rfl⟩⟩
  have hrange : (IntermediateField.adjoin B (Set.range fF) : IntermediateField B F) = ⊤ := by
    ext ⟨x, hx⟩
    simp only [IntermediateField.mem_top, iff_true]
    have hsub : F ≤ (IntermediateField.adjoin B (Set.range fF)).map F.val := by
      rw [IntermediateField.adjoin_le_iff]
      rintro y ⟨i, rfl⟩
      exact ⟨fF i, IntermediateField.subset_adjoin B _ ⟨i, rfl⟩, rfl⟩
    obtain ⟨⟨y, hy⟩, _, hy_eq⟩ := hsub hx
    have hxy : (⟨y, hy⟩ : F) = ⟨x, hx⟩ := Subtype.ext hy_eq
    rwa [← hxy]
  have _halg : Algebra.IsAlgebraic (Algebra.adjoin B (Set.range fF)) F := by
    constructor
    intro x
    have hx_mem : x ∈ IntermediateField.adjoin B (Set.range fF) := by
      rw [hrange]; trivial
    rw [IntermediateField.mem_adjoin_iff_div] at hx_mem
    rcases hx_mem with ⟨a, ha, b, hb, rfl⟩
    by_cases hb0 : b = 0
    · simp [hb0, isAlgebraic_zero]
    · have ha_alg : IsAlgebraic (Algebra.adjoin B (Set.range fF)) a :=
        isAlgebraic_algebraMap (R := Algebra.adjoin B (Set.range fF)) (A := F) ⟨a, ha⟩
      have hbinv_alg : IsAlgebraic (Algebra.adjoin B (Set.range fF)) b⁻¹ := by
        refine ⟨Polynomial.C ⟨b, hb⟩ * Polynomial.X - 1, ?_, ?_⟩
        · intro h0
          have h1 := congrArg (fun p : Polynomial (Algebra.adjoin B (Set.range fF)) => p.coeff 0) h0
          simp at h1
        · simp [hb0]
      simpa [div_eq_mul_inv] using ha_alg.mul hbinv_alg
  have hle' : #(Fin m) ≤ Algebra.trdeg B F := by simpa using hle
  have hbasis : IsTranscendenceBasis B fF :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite B fF hle'
  exact hbasis.1.map' (f := F.val) F.val.injective

private theorem algIndep_qbar_pair_of_schanuelLe_two
    {K : Type} [Field K] [CharZero K] {E : K → Kˣ} (h0 : E 0 = 1)
    {r : ℚ} (hr : 1 < r) {lam β γ : K}
    (hElam : ((E lam : Kˣ) : K) = (r : K))
    (hβ_alg : IsAlgebraic ℚ β)
    (hβ_irr : ¬ ∃ q : ℚ, (q : K) = β)
    (hEβ : ((E (β * lam) : Kˣ) : K) = γ)
    (hS2 : ∀ (n : ℕ), n ≤ 2 → ∀ (u : Fin n → K), LinearIndependent ℚ u →
      (n : Cardinal) ≤
        Algebra.trdeg ℚ
          (IntermediateField.adjoin ℚ
            (Set.range u ∪ Set.range (fun i => ((E (u i) : Kˣ) : K))))) :
    AlgebraicIndependent ℚ (![lam, γ] : Fin 2 → K) ∧
      AlgebraicIndependent ↥(algebraicClosure ℚ K) (![lam, γ] : Fin 2 → K) := by
  have hlam_ne : lam ≠ 0 := by
    rintro rfl
    rw [h0, Units.val_one] at hElam
    have hr1 : r = 1 := by exact_mod_cast hElam.symm
    linarith
  let u2 : Fin 2 → K := ![lam, β * lam]
  have hli2 : LinearIndependent ℚ u2 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : ((c 0 : K) + (c 1 : K) * β) * lam = 0 := by
      have h1 : (c 0 : K) * lam + (c 1 : K) * (β * lam) = 0 := by
        simpa [u2, Fin.sum_univ_two, Rat.smul_def] using hc
      linear_combination h1
    have hlin : (c 0 : K) + (c 1 : K) * β = 0 := (mul_eq_zero.mp hsum).resolve_right hlam_ne
    have hc1 : c 1 = 0 := by
      by_contra hne
      apply hβ_irr
      refine ⟨-(c 0 / c 1), ?_⟩
      have hc1K : (c 1 : K) ≠ 0 := Rat.cast_ne_zero.mpr hne
      push_cast
      field_simp [hc1K]
      linear_combination -hlin
    have hc0 : c 0 = 0 := by
      rw [hc1, Rat.cast_zero, zero_mul, add_zero] at hlin
      exact Rat.cast_eq_zero.mp hlin
    intro idx; fin_cases idx
    · exact hc0
    · exact hc1
  let g2 : Fin 2 → K := ![lam, γ]
  let G2 : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g2)
  have hlam_G2 : lam ∈ G2 := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have hγ_G2 : γ ∈ G2 := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
  have hmem2 : ∀ z ∈ G2, IsAlgebraic ↥G2 z := fun z hz =>
    isAlgebraic_algebraMap (R := ↥G2) (A := K) ⟨z, hz⟩
  have halg2 : ∀ x ∈ Set.range u2 ∪ Set.range (fun i => ((E (u2 i) : Kˣ) : K)),
      IsAlgebraic ↥G2 x := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact hmem2 _ hlam_G2
      · exact (hβ_alg.tower_top ↥G2).mul (hmem2 _ hlam_G2)
    · fin_cases i
      · change IsAlgebraic ↥G2 ((E lam : Kˣ) : K)
        rw [hElam]; exact hmem2 _ (SubfieldClass.ratCast_mem G2 r)
      · change IsAlgebraic ↥G2 ((E (β * lam) : Kˣ) : K)
        rw [hEβ]; exact hmem2 _ hγ_G2
  have htr_ge2 : (2 : Cardinal) ≤ Algebra.trdeg ℚ G2 :=
    (hS2 2 le_rfl u2 hli2).trans (trdeg_adjoin_le_of_forall_isAlgebraic G2 halg2)
  have hindQ : AlgebraicIndependent ℚ g2 :=
    algIndep_of_card_le_trdeg_adjoin g2 htr_ge2
  have htr_algCl :
      (2 : Cardinal) ≤
        Algebra.trdeg ↥(algebraicClosure ℚ K)
          (IntermediateField.adjoin (E := K) ↥(algebraicClosure ℚ K) (Set.range g2)) := by
    rw [PiTower.ExponentialFieldBarrier.trdeg_adjoin_algCl_eq (F := K) (Set.range g2)]
    exact htr_ge2
  exact ⟨hindQ, algIndep_of_card_le_trdeg_adjoin g2 htr_algCl⟩

private theorem gamma_mul_ell_not_mem_lock3TwoSqrt2FixedSubspace
    {K : Type} [Field K] [CharZero K] {ℓ₀ ℓ α γ₀ γ : K}
    (hℓ_eq : ℓ = ℓ₀ + ℓ₀)
    (hγ_eq : γ = γ₀ ^ (2 : ℕ))
    (hind : AlgebraicIndependent ↥(algebraicClosure ℚ K) (![ℓ, γ] : Fin 2 → K))
    (hα_alg : IsAlgebraic ℚ α) :
    γ * ℓ ∉ lock3TwoSqrt2FixedSubspace K ℓ α γ (γ₀ * ℓ₀ + ℓ) := by
  intro hmem
  unfold lock3TwoSqrt2FixedSubspace at hmem
  obtain ⟨u₃, hu₃, w₃, hw₃, huw₃⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨u₂, hu₂, w₂, hw₂, huw₂⟩ := Submodule.mem_sup.mp hu₃
  obtain ⟨u, hu, w₁, hw₁, huw₁⟩ := Submodule.mem_sup.mp hu₂
  obtain ⟨q₁, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
  obtain ⟨q₂, rfl⟩ := Submodule.mem_span_singleton.mp hw₂
  obtain ⟨q₃, rfl⟩ := Submodule.mem_span_singleton.mp hw₃
  let F : IntermediateField ℚ K := algebraicClosure ℚ K
  have huF : u ∈ F := hu
  have hαF : α ∈ F := (mem_algebraicClosure_iff (F := ℚ) (E := K)).mpr hα_alg
  have hq₁F : (q₁ : K) ∈ F := SubfieldClass.ratCast_mem F q₁
  have hq₂F : (q₂ : K) ∈ F := SubfieldClass.ratCast_mem F q₂
  have hq₃F : (q₃ : K) ∈ F := SubfieldClass.ratCast_mem F q₃
  have hq₃_halfF : ((q₃ / 2 : ℚ) : K) ∈ F := SubfieldClass.ratCast_mem F (q₃ / 2)
  let c₀ : ↥F := ⟨u, huF⟩
  let c₁ : ↥F := ⟨(q₁ : K) + (q₂ : K) * α + (q₃ : K),
    F.add_mem (F.add_mem hq₁F (F.mul_mem hq₂F hαF)) hq₃F⟩
  let c₂ : ↥F := ⟨-(1 + (q₃ : K)), F.neg_mem (F.add_mem F.one_mem hq₃F)⟩
  let d : ↥F := ⟨((q₃ / 2 : ℚ) : K), hq₃_halfF⟩
  let P : MvPolynomial (Fin 2) ↥F :=
    (MvPolynomial.C c₀ + MvPolynomial.C c₁ * MvPolynomial.X 0 +
      MvPolynomial.C c₂ * (MvPolynomial.X 0 * MvPolynomial.X 1)) ^ 2 -
      MvPolynomial.C (d ^ 2) * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1)
  have hℓ₀_rel : ((q₃ / 2 : ℚ) : K) * (γ₀ * ℓ) = (q₃ : K) * (γ₀ * ℓ₀) := by
    rw [hℓ_eq]
    push_cast
    ring
  have hcomb : u + (q₁ : K) * ℓ + (q₂ : K) * (α * ℓ) + (q₃ : K) * ((γ₀ * ℓ₀ + ℓ) - γ * ℓ) =
      γ * ℓ := by
    rw [← huw₁] at huw₂
    rw [← huw₂] at huw₃
    simpa [Rat.smul_def, add_assoc] using huw₃
  have hlin : (c₀ : K) + (c₁ : K) * ℓ + (c₂ : K) * (ℓ * γ) = -(d : K) * (γ₀ * ℓ) := by
    dsimp only [c₀, c₁, c₂, d]
    calc u + ((q₁ : K) + (q₂ : K) * α + (q₃ : K)) * ℓ + (-(1 + (q₃ : K))) * (ℓ * γ)
        = (u + (q₁ : K) * ℓ + (q₂ : K) * (α * ℓ) + (q₃ : K) * ((γ₀ * ℓ₀ + ℓ) - γ * ℓ)) -
            γ * ℓ - (q₃ : K) * (γ₀ * ℓ₀) := by ring
      _ = -((q₃ : K) * (γ₀ * ℓ₀)) := by rw [hcomb]; ring
      _ = -(((q₃ / 2 : ℚ) : K) * (γ₀ * ℓ)) := by rw [hℓ₀_rel]
      _ = -((q₃ / 2 : ℚ) : K) * (γ₀ * ℓ) := by ring
  have heval : MvPolynomial.aeval (![ℓ, γ] : Fin 2 → K) P = 0 := by
    simp only [P, map_sub, map_pow, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change ((c₀ : K) + (c₁ : K) * ℓ + (c₂ : K) * (ℓ * γ)) ^ 2 -
      (d : K) ^ 2 * (ℓ ^ 2 * γ) = 0
    rw [hlin, hγ_eq]
    ring
  have hP0 : P = 0 := (algebraicIndependent_iff.mp hind) P heval
  have hev00 : MvPolynomial.eval (![0, 0] : Fin 2 → ↥F) P = 0 := by rw [hP0, map_zero]
  simp only [P, map_sub, map_pow, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
    sub_zero] at hev00
  have hc₀0 : c₀ = 0 := sq_eq_zero_iff.mp hev00
  have hev10 : MvPolynomial.eval (![1, 0] : Fin 2 → ↥F) P = 0 := by rw [hP0, map_zero]
  simp only [P, hc₀0, map_sub, map_pow, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, mul_one, mul_zero, zero_add, add_zero,
    sub_zero] at hev10
  have hc₁0 : c₁ = 0 := sq_eq_zero_iff.mp hev10
  have hev11 : MvPolynomial.eval (![1, 1] : Fin 2 → ↥F) P = 0 := by rw [hP0, map_zero]
  simp only [P, hc₀0, hc₁0, map_sub, map_pow, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, mul_one, zero_mul,
    zero_add, one_pow] at hev11
  have hev12 : MvPolynomial.eval (![1, 2] : Fin 2 → ↥F) P = 0 := by rw [hP0, map_zero]
  simp only [P, hc₀0, hc₁0, map_sub, map_pow, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, one_mul, zero_mul,
    zero_add, one_pow] at hev12
  have hc₂sq_eq : c₂ ^ 2 = d ^ 2 := sub_eq_zero.mp hev11
  have hd_sq0 : (2 : ↥F) * d ^ 2 = 0 := by
    have h4 : (c₂ * 2) ^ 2 - d ^ 2 * 2 = 0 := hev12
    rw [mul_pow, hc₂sq_eq] at h4
    linear_combination h4
  have hd0 : d = 0 := by
    have h2ne : (2 : ↥F) ≠ 0 := two_ne_zero
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hd_sq0).resolve_left h2ne)
  have hc₂0 : c₂ = 0 := by
    rw [hd0, zero_pow (by decide : 2 ≠ 0)] at hc₂sq_eq
    exact sq_eq_zero_iff.mp hc₂sq_eq
  have hdK : ((q₃ / 2 : ℚ) : K) = 0 := congrArg Subtype.val hd0
  have hq₃K : (q₃ : K) = 0 := by
    push_cast at hdK
    linear_combination 2 * hdK
  have hc₂K : -(1 + (q₃ : K)) = 0 := congrArg Subtype.val hc₂0
  rw [hq₃K, add_zero, neg_eq_zero] at hc₂K
  exact one_ne_zero hc₂K

private theorem exists_rat_linear_functional_vanishing_on_subspace
    {V : Type*} [AddCommGroup V] [Module ℚ V] (W : Submodule ℚ V) {v₀ : V} (hv₀ : v₀ ∉ W) :
    ∃ f : V →ₗ[ℚ] ℚ, (∀ w ∈ W, f w = 0) ∧ f v₀ = 1 := by
  let π : V →ₗ[ℚ] V ⧸ W := W.mkQ
  let u : V ⧸ W := π v₀
  have hu : u ≠ 0 := by
    intro h0
    exact hv₀ ((Submodule.Quotient.mk_eq_zero W).mp h0)
  let L : Submodule ℚ (V ⧸ W) := Submodule.span ℚ ({u} : Set (V ⧸ W))
  obtain ⟨C, hLC⟩ := Submodule.exists_isCompl L
  let pL : (V ⧸ W) →ₗ[ℚ] ↥L := L.projectionOnto C hLC
  let e : ℚ ≃ₗ[ℚ] ↥L := LinearEquiv.toSpanNonzeroSingleton ℚ (V ⧸ W) u hu
  let f : V →ₗ[ℚ] ℚ := e.symm.toLinearMap.comp (pL.comp π)
  refine ⟨f, ?_, ?_⟩
  · intro w hw
    have hπw : π w = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hw
    simp [f, hπw]
  · have hpL : pL u = ⟨u, Submodule.mem_span_singleton_self u⟩ :=
      Submodule.projectionOnto_apply_left hLC ⟨u, Submodule.mem_span_singleton_self u⟩
    have he1 : e 1 = ⟨u, Submodule.mem_span_singleton_self u⟩ :=
      LinearEquiv.toSpanNonzeroSingleton_one ℚ (V ⧸ W) u hu
    simp [f, u, hpL, ← he1]

private theorem transcendental_of_pow_two_transcendental
    {K : Type*} [Field K] [CharZero K] {x : K} (hx : Transcendental ℚ x) :
    Transcendental ℚ (x ^ (2 : ℕ)) := by
  rintro ⟨p, hp, hpe⟩
  apply hx
  by_cases hdeg : p.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hp hpe
    simp only [Polynomial.aeval_C, map_eq_zero] at hpe
    exact False.elim (hp (by rw [hpe, map_zero]))
  · refine ⟨p.comp (Polynomial.X ^ 2), ?_, ?_⟩
    · intro h0
      have hdeg_comp := Polynomial.natDegree_comp (p := p) (q := Polynomial.X ^ 2)
      rw [h0, Polynomial.natDegree_zero, Polynomial.natDegree_X_pow] at hdeg_comp
      omega
    · rw [Polynomial.aeval_comp]
      simpa using hpe

private theorem shear_exp_hom_data
    {K : Type*} [Field K] [CharZero K]
    (E : K → Kˣ) (h0 : E 0 = 1) (hadd : ∀ a b : K, E (a + b) = E a * E b)
    (hsurj : Function.Surjective E) (τ : K)
    (hker : ∀ z : K, E z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ)
    (f : K →ₗ[ℚ] ℚ) (δ : K) (hfδ : f δ = 0) :
    let E' : K → Kˣ := fun x => E (x + (f x : K) * δ)
    let τ' : K := τ - (f τ : K) * δ
    E' 0 = 1 ∧
      (∀ a b : K, E' (a + b) = E' a * E' b) ∧
      Function.Surjective E' ∧
      (∀ z : K, E' z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ') ∧
      (∀ x : K, f x = 0 → E' x = E x) := by
  intro E' τ'
  let φ : K → K := fun x => x + (f x : K) * δ
  let ψ : K → K := fun x => x - (f x : K) * δ
  have hφ_zero : φ 0 = 0 := by simp [φ]
  have hφ_add : ∀ a b : K, φ (a + b) = φ a + φ b := by
    intro a b
    simp only [φ, map_add, Rat.cast_add]
    ring
  have hf_mul_δ : ∀ q : ℚ, f ((q : K) * δ) = 0 := by
    intro q
    have hsmul : (q : K) * δ = q • δ := (Rat.smul_def q δ).symm
    rw [hsmul, f.map_smul, hfδ, smul_zero]
  have hψ_φ : ∀ x : K, ψ (φ x) = x := by
    intro x
    have hfx : f (φ x) = f x := by
      dsimp [φ]
      rw [map_add, hf_mul_δ (f x), add_zero]
    dsimp [ψ]
    rw [hfx]
    dsimp [φ]
    ring
  have hφ_ψ : ∀ x : K, φ (ψ x) = x := by
    intro x
    have hfx : f (ψ x) = f x := by
      dsimp [ψ]
      rw [map_sub, hf_mul_δ (f x), sub_zero]
    dsimp [φ]
    rw [hfx]
    dsimp [ψ]
    ring
  have hψ_int_mul : ∀ (k : ℤ) (z : K), ψ ((k : K) * z) = (k : K) * ψ z := by
    intro k z
    have hsmul : (k : K) * z = (k : ℚ) • z := by
      rw [Rat.smul_def, Rat.cast_intCast]
    have hf_kz : f ((k : K) * z) = (k : ℚ) * f z := by
      rw [hsmul, f.map_smul, smul_eq_mul]
    dsimp [ψ]
    rw [hf_kz, Rat.cast_mul, Rat.cast_intCast]
    ring
  have hφ_int_mul : ∀ (k : ℤ) (z : K), φ ((k : K) * z) = (k : K) * φ z := by
    intro k z
    have hsmul : (k : K) * z = (k : ℚ) • z := by
      rw [Rat.smul_def, Rat.cast_intCast]
    have hf_kz : f ((k : K) * z) = (k : ℚ) * f z := by
      rw [hsmul, f.map_smul, smul_eq_mul]
    dsimp [φ]
    rw [hf_kz, Rat.cast_mul, Rat.cast_intCast]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show E (φ 0) = 1
    rw [hφ_zero, h0]
  · intro a b
    show E (φ (a + b)) = E (φ a) * E (φ b)
    rw [hφ_add, hadd]
  · intro u
    obtain ⟨z, hz⟩ := hsurj u
    exact ⟨ψ z, by show E (φ (ψ z)) = u; rw [hφ_ψ, hz]⟩
  · intro z
    change E (φ z) = 1 ↔ ∃ k : ℤ, z = (k : K) * ψ τ
    rw [hker (φ z)]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have h1 := congrArg ψ hk
      rwa [hψ_φ, hψ_int_mul] at h1
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      rw [hφ_int_mul, hφ_ψ]
  · intro x hx
    simp [E', hx]

/-- **Goal 2 (`lock3_same_field_non_transfer_two_pow_two_sqrt2`):**
Formal Lock-3 (`p`-adic vs Archimedean exponential non-transfer) obstruction for `2^(2^√2)`:
on a single countable algebraically closed characteristic-zero field `K`, there exist two
surjective exponential structures `(K, E₁)` and `(K, E₂)` with cyclic kernels `τ₁ ℤ` and `τ₂ ℤ`
that agree identically on `algebraicClosure ℚ K` (`ℚ̄`) AND on `{ℓ, α * ℓ}` (`α ^ 2 = 2`,
`Eᵢ ℓ = 2`, `Eᵢ (α * ℓ) = γ` transcendental), yet `E₁(γ * ℓ) = 6` (`2^(2^√2) = 6` in `(K, E₁)`)
while `E₂(γ * ℓ) ≠ 6` (explaining formally why `7`-adic Hensel expansions cannot transfer to `ℝ`). -/
theorem lock3_same_field_non_transfer_two_pow_two_sqrt2 :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (_ : Countable K)
      (E₁ E₂ : K → Kˣ) (τ₁ τ₂ ℓ α γ : K),
      E₁ 0 = 1 ∧ (∀ a b : K, E₁ (a + b) = E₁ a * E₁ b) ∧ Function.Surjective E₁ ∧
      E₂ 0 = 1 ∧ (∀ a b : K, E₂ (a + b) = E₂ a * E₂ b) ∧ Function.Surjective E₂ ∧
      (∀ z : K, E₁ z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ₁) ∧
      (∀ z : K, E₂ z = 1 ↔ ∃ k : ℤ, z = (k : K) * τ₂) ∧
      ℓ ≠ 0 ∧ α ^ (2 : ℕ) = (2 : K) ∧ α ∈ algebraicClosure ℚ K ∧ ¬ (∃ q : ℚ, (q : K) = α) ∧
      Transcendental ℚ ℓ ∧ Transcendental ℚ γ ∧
      Transcendental ℚ (α * ℓ) ∧ Transcendental ℚ (γ * ℓ) ∧
      (∀ x ∈ algebraicClosure ℚ K, E₁ x = E₂ x) ∧
      ((E₁ ℓ : Kˣ) : K) = (2 : K) ∧ ((E₂ ℓ : Kˣ) : K) = (2 : K) ∧
      ((E₁ (α * ℓ) : Kˣ) : K) = γ ∧ ((E₂ (α * ℓ) : Kˣ) : K) = γ ∧
      ((E₁ (γ * ℓ) : Kˣ) : K) = (6 : K) ∧
      ((E₁ (((E₁ (α * ℓ) : Kˣ) : K) * ℓ) : Kˣ) : K) = (6 : K) ∧
      ((E₂ (γ * ℓ) : Kˣ) : K) ≠ (6 : K) ∧
      ((E₂ (((E₂ (α * ℓ) : Kˣ) : K) * ℓ) : Kˣ) : K) ≠ (6 : K) := by
  obtain ⟨K, i1, i2, i3, i4, E₀, τ₀, ℓ₀, α, γ₀, h0, hadd, hsurj, _hτ₀, hα_sq, hα_alg, hα_irr,
    hγ₀_tr, hEℓ₀, hEαℓ₀, hEγ₀ℓ₀, hker₀, _hS4F, _hS4, _h4, _h5, _h6, _hLWQ, _hLW, _hAIL,
    _hS1, _hS0, hUp2⟩ :=
    lock1_algBase_height3_barrier_prime 2 Nat.prime_two 3 (by decide) (by decide)
  let ℓ : K := ℓ₀ + ℓ₀
  let γ : K := γ₀ ^ (2 : ℕ)
  let z₁ : K := γ₀ * ℓ₀ + ℓ
  have hE₀_ℓ : ((E₀ ℓ : Kˣ) : K) = (2 : K) := by
    dsimp only [ℓ]
    rw [hadd, Units.val_mul, hEℓ₀, ← sq]
    exact hα_sq
  have hE₀_αℓ : ((E₀ (α * ℓ) : Kˣ) : K) = γ := by
    have hsplit : α * ℓ = α * ℓ₀ + α * ℓ₀ := by dsimp only [ℓ]; ring
    rw [hsplit, hadd, Units.val_mul, hEαℓ₀, ← sq]
  have hE₀_z₁ : ((E₀ z₁ : Kˣ) : K) = (6 : K) := by
    dsimp only [z₁]
    rw [hadd, Units.val_mul, hEγ₀ℓ₀, hE₀_ℓ]
    norm_num
  have hℓ_ne : ℓ ≠ 0 := by
    rintro hzero
    rw [hzero, h0, Units.val_one] at hE₀_ℓ
    have h12 : (1 : K) = 2 := hE₀_ℓ
    have h01 : (1 : K) = 0 := by linear_combination -h12
    exact one_ne_zero h01
  have hγ_tr : Transcendental ℚ γ := transcendental_of_pow_two_transcendental hγ₀_tr
  obtain ⟨hindQ, hindQBar⟩ :=
    algIndep_qbar_pair_of_schanuelLe_two h0 (by norm_num : (1 : ℚ) < 2) (by simpa using hE₀_ℓ)
      hα_alg hα_irr hE₀_αℓ hUp2
  have hℓ_tr : Transcendental ℚ ℓ := hindQ.transcendental 0
  have hα_ne : α ≠ 0 := fun h => hα_irr ⟨0, by simp [h]⟩
  have hαℓ_tr : Transcendental ℚ (α * ℓ) := by
    intro halg
    apply hℓ_tr
    have hinv : ℓ = α⁻¹ * (α * ℓ) := by rw [← mul_assoc, inv_mul_cancel₀ hα_ne, one_mul]
    rw [hinv]
    exact hα_alg.inv.mul halg
  have hγℓ_tr : Transcendental ℚ (γ * ℓ) := by
    rintro ⟨p, hp, hpe⟩
    let Q : MvPolynomial (Fin 2) ℚ :=
      Polynomial.aeval (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) p
    have hQ_eval : MvPolynomial.aeval (![ℓ, γ] : Fin 2 → K) Q = 0 := by
      dsimp only [Q]
      rw [← Polynomial.aeval_algHom_apply]
      simp only [map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_comm ℓ γ]
      exact hpe
    have hQ0 : Q = 0 := (algebraicIndependent_iff.mp hindQ) Q hQ_eval
    apply hp
    have hspec :
        MvPolynomial.aeval (![(1 : Polynomial ℚ), Polynomial.X] : Fin 2 → Polynomial ℚ) Q = 0 := by
      rw [hQ0, map_zero]
    dsimp only [Q] at hspec
    rw [← Polynomial.aeval_algHom_apply] at hspec
    simp only [map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul] at hspec
    simpa [Polynomial.aeval_def, Polynomial.C_eq_algebraMap, Polynomial.eval₂_C_X] using hspec
  have hnot_mem : γ * ℓ ∉ lock3TwoSqrt2FixedSubspace K ℓ α γ z₁ :=
    gamma_mul_ell_not_mem_lock3TwoSqrt2FixedSubspace rfl rfl hindQBar hα_alg
  obtain ⟨f, hf_zero, hf_one⟩ :=
    exists_rat_linear_functional_vanishing_on_subspace (lock3TwoSqrt2FixedSubspace K ℓ α γ z₁) hnot_mem
  have hmem_qbar : ∀ x ∈ algebraicClosure ℚ K, x ∈ lock3TwoSqrt2FixedSubspace K ℓ α γ z₁ :=
    fun _ hx => Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left hx))
  have hmem_ℓ : ℓ ∈ lock3TwoSqrt2FixedSubspace K ℓ α γ z₁ :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right
      (Submodule.mem_span_singleton_self ℓ)))
  have hmem_αℓ : α * ℓ ∈ lock3TwoSqrt2FixedSubspace K ℓ α γ z₁ :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (α * ℓ)))
  have hmem_δ : z₁ - γ * ℓ ∈ lock3TwoSqrt2FixedSubspace K ℓ α γ z₁ :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self (z₁ - γ * ℓ))
  have hf_qbar : ∀ x ∈ algebraicClosure ℚ K, f x = 0 := fun x hx => hf_zero x (hmem_qbar x hx)
  have hf_ℓ : f ℓ = 0 := hf_zero ℓ hmem_ℓ
  have hf_αℓ : f (α * ℓ) = 0 := hf_zero (α * ℓ) hmem_αℓ
  have hf_δ : f (z₁ - γ * ℓ) = 0 := hf_zero (z₁ - γ * ℓ) hmem_δ
  obtain ⟨hE₁_0, hE₁_add, hE₁_surj, hE₁_ker, hE₁_fix⟩ :=
    shear_exp_hom_data E₀ h0 hadd hsurj τ₀ hker₀ f (z₁ - γ * ℓ) hf_δ
  let E₁ : K → Kˣ := fun x => E₀ (x + (f x : K) * (z₁ - γ * ℓ))
  let τ₁ : K := τ₀ - (f τ₀ : K) * (z₁ - γ * ℓ)
  obtain ⟨hE₂_0, hE₂_add, hE₂_surj, hE₂_ker, hE₂_fix⟩ :=
    shear_exp_hom_data E₁ hE₁_0 hE₁_add hE₁_surj τ₁ hE₁_ker f ℓ hf_ℓ
  let E₂ : K → Kˣ := fun x => E₁ (x + (f x : K) * ℓ)
  let τ₂ : K := τ₁ - (f τ₁ : K) * ℓ
  have hagree_qbar : ∀ x ∈ algebraicClosure ℚ K, E₁ x = E₂ x := by
    intro x hx
    exact (hE₂_fix x (hf_qbar x hx)).symm
  have hE₁_ℓ : ((E₁ ℓ : Kˣ) : K) = (2 : K) := by
    rw [show E₁ ℓ = E₀ ℓ from hE₁_fix ℓ hf_ℓ]
    exact hE₀_ℓ
  have hE₂_ℓ : ((E₂ ℓ : Kˣ) : K) = (2 : K) := by
    rw [show E₂ ℓ = E₁ ℓ from hE₂_fix ℓ hf_ℓ]
    exact hE₁_ℓ
  have hE₁_αℓ : ((E₁ (α * ℓ) : Kˣ) : K) = γ := by
    rw [show E₁ (α * ℓ) = E₀ (α * ℓ) from hE₁_fix (α * ℓ) hf_αℓ]
    exact hE₀_αℓ
  have hE₂_αℓ : ((E₂ (α * ℓ) : Kˣ) : K) = γ := by
    rw [show E₂ (α * ℓ) = E₁ (α * ℓ) from hE₂_fix (α * ℓ) hf_αℓ]
    exact hE₁_αℓ
  have hE₁_γℓ : ((E₁ (γ * ℓ) : Kˣ) : K) = (6 : K) := by
    have harg : γ * ℓ + (f (γ * ℓ) : K) * (z₁ - γ * ℓ) = z₁ := by
      rw [hf_one]
      simp only [Rat.cast_one, one_mul]
      ring
    change ((E₀ (γ * ℓ + (f (γ * ℓ) : K) * (z₁ - γ * ℓ)) : Kˣ) : K) = (6 : K)
    rw [harg]
    exact hE₀_z₁
  have hE₁_tower : ((E₁ (((E₁ (α * ℓ) : Kˣ) : K) * ℓ) : Kˣ) : K) = (6 : K) := by
    rw [hE₁_αℓ]
    exact hE₁_γℓ
  have hE₂_γℓ : ((E₂ (γ * ℓ) : Kˣ) : K) ≠ (6 : K) := by
    have hE₁_add' : ∀ a b : K, E₁ (a + b) = E₁ a * E₁ b := hE₁_add
    have hval : ((E₂ (γ * ℓ) : Kˣ) : K) = (12 : K) := by
      have harg : γ * ℓ + (f (γ * ℓ) : K) * ℓ = γ * ℓ + ℓ := by
        rw [hf_one]
        simp
      change ((E₁ (γ * ℓ + (f (γ * ℓ) : K) * ℓ) : Kˣ) : K) = (12 : K)
      rw [harg, hE₁_add', Units.val_mul, hE₁_γℓ, hE₁_ℓ]
      norm_num
    rw [hval]
    intro h12
    have h6 : (6 : K) = 0 := by linear_combination h12
    exact (by norm_num : (6 : K) ≠ 0) h6
  have hE₂_tower : ((E₂ (((E₂ (α * ℓ) : Kˣ) : K) * ℓ) : Kˣ) : K) ≠ (6 : K) := by
    rw [hE₂_αℓ]
    exact hE₂_γℓ
  exact ⟨K, i1, i2, i3, i4, E₁, E₂, τ₁, τ₂, ℓ, α, γ,
    hE₁_0, hE₁_add, hE₁_surj, hE₂_0, hE₂_add, hE₂_surj, hE₁_ker, hE₂_ker,
    hℓ_ne, hα_sq, (mem_algebraicClosure_iff (F := ℚ) (E := K)).mpr hα_alg, hα_irr,
    hℓ_tr, hγ_tr, hαℓ_tr, hγℓ_tr, hagree_qbar,
    hE₁_ℓ, hE₂_ℓ, hE₁_αℓ, hE₂_αℓ, hE₁_γℓ, hE₁_tower, hE₂_γℓ, hE₂_tower⟩

/-- Two-field `(K₁, E₁)` vs `(K₂, E₂)` formulation of Lock-3 for `2^(2^√2)` over a shared algebraic
base `QBar` connected by a `QBar`-fixing field isomorphism `σ : K₁ ≃ₐ[QBar] K₂`. -/
theorem lock3_two_exp_fields_sharing_qbar_non_transfer_two_pow_two_sqrt2 :
    ∃ (QBar K₁ K₂ : Type) (_ : Field QBar) (_ : CharZero QBar) (_ : Algebra.IsAlgebraic ℚ QBar)
      (_ : Field K₁) (_ : CharZero K₁) (_ : IsAlgClosed K₁)
      (_ : Field K₂) (_ : CharZero K₂) (_ : IsAlgClosed K₂)
      (_ : Algebra QBar K₁) (_ : Algebra QBar K₂)
      (σ : K₁ ≃ₐ[QBar] K₂) (E₁ : K₁ → K₁ˣ) (E₂ : K₂ → K₂ˣ)
      (α₀ : QBar) (ℓ : K₁),
      E₁ 0 = 1 ∧ (∀ a b : K₁, E₁ (a + b) = E₁ a * E₁ b) ∧
      E₂ 0 = 1 ∧ (∀ a b : K₂, E₂ (a + b) = E₂ a * E₂ b) ∧
      α₀ ^ (2 : ℕ) = (2 : QBar) ∧ ¬ (∃ q : ℚ, (q : QBar) = α₀) ∧
      (∀ a : QBar,
        ((E₂ (algebraMap QBar K₂ a) : K₂ˣ) : K₂) =
          σ ((E₁ (algebraMap QBar K₁ a) : K₁ˣ) : K₁)) ∧
      ((E₁ ℓ : K₁ˣ) : K₁) = (2 : K₁) ∧ ((E₂ (σ ℓ) : K₂ˣ) : K₂) = (2 : K₂) ∧
      ((E₂ (algebraMap QBar K₂ α₀ * σ ℓ) : K₂ˣ) : K₂) =
        σ ((E₁ (algebraMap QBar K₁ α₀ * ℓ) : K₁ˣ) : K₁) ∧
      ((E₁ (((E₁ (algebraMap QBar K₁ α₀ * ℓ) : K₁ˣ) : K₁) * ℓ) : K₁ˣ) : K₁) = (6 : K₁) ∧
      ((E₂ (((E₂ (algebraMap QBar K₂ α₀ * σ ℓ) : K₂ˣ) : K₂) * σ ℓ) : K₂ˣ) : K₂) ≠ (6 : K₂) := by
  obtain ⟨K, iF, iCZ, iAC, _, E₁, E₂, _, _, ℓ, α, _,
    h0₁, hadd₁, _, h0₂, hadd₂, _, _, _,
    _, hα_sq, hα_mem, hα_irr, _, _, _, _, hagree,
    hE₁_ℓ, hE₂_ℓ, hE₁_αℓ, hE₂_αℓ, _, hE₁_tower, _, hE₂_tower⟩ :=
    lock3_same_field_non_transfer_two_pow_two_sqrt2
  let QBar : Type := ↥(algebraicClosure ℚ K)
  let α₀ : QBar := ⟨α, hα_mem⟩
  have hα₀_sq : α₀ ^ (2 : ℕ) = (2 : QBar) := Subtype.ext hα_sq
  have hα₀_irr : ¬ ∃ q : ℚ, (q : QBar) = α₀ := by
    rintro ⟨q, hq⟩
    exact hα_irr ⟨q, congrArg Subtype.val hq⟩
  refine ⟨QBar, K, K, inferInstance, inferInstance, algebraicClosure.isAlgebraic ℚ K,
    iF, iCZ, iAC, iF, iCZ, iAC, inferInstance, inferInstance,
    AlgEquiv.refl, E₁, E₂, α₀, ℓ,
    h0₁, hadd₁, h0₂, hadd₂, hα₀_sq, hα₀_irr, ?_,
    hE₁_ℓ, hE₂_ℓ, ?_, hE₁_tower, hE₂_tower⟩
  · intro a
    exact (congrArg Units.val (hagree a.1 a.2)).symm
  · change ((E₂ (α * ℓ) : Kˣ) : K) = ((E₁ (α * ℓ) : Kˣ) : K)
    rw [hE₂_αℓ, hE₁_αℓ]

/-! ## Section 3: Mandatory O3 Controls -/

/-- **O3 Positive Control (`o3_control_a_rpow_holonomic`):**
For every `a > 0`, `z ↦ a ^ z` IS holonomic of order `1`, satisfying `y' - (log a) y = 0`. -/
theorem o3_control_a_rpow_holonomic {a : ℝ} (ha : 0 < a) :
    ∃ P : Fin 2 → Polynomial ℝ, P 1 ≠ 0 ∧
      ∀ z : ℝ, ∑ j : Fin 2, (P j).eval z * iteratedDeriv (j : ℕ) (fun w : ℝ => a ^ w) z = 0 := by
  refine ⟨![-Polynomial.C (Real.log a), 1], one_ne_zero, fun z => ?_⟩
  have hderiv : HasDerivAt (fun w : ℝ => a ^ w) (Real.log a * a ^ z) z := by
    have h1 := hasDerivAt_exp_const_mul_pow (Real.log a) 1 z
    convert h1 using 1
    · funext w
      simp [rpow_eq_exp_log_mul ha w]
    · simp [rpow_eq_exp_log_mul ha z]
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero,
    Fin.val_one, iteratedDeriv_zero, iteratedDeriv_one, Polynomial.eval_neg, Polynomial.eval_C,
    Polynomial.eval_one, one_mul, hderiv.deriv]
  ring

/-- **O3 Positive Control (`o3_control_two_rpow_holonomic`):**
Unlike `2 ^ (2 ^ z)`, the single exponential `z ↦ (2 : ℝ) ^ z` IS holonomic of order `1`,
satisfying `-(log 2) * (2 ^ z) + 1 * (2 ^ z)' = 0`. -/
theorem o3_control_two_rpow_holonomic :
    ∃ P : Fin 2 → Polynomial ℝ, P 1 ≠ 0 ∧
      ∀ z : ℝ,
        ∑ j : Fin 2, (P j).eval z * iteratedDeriv (j : ℕ) (fun w : ℝ => (2 : ℝ) ^ w) z = 0 :=
  o3_control_a_rpow_holonomic (by norm_num : (0 : ℝ) < 2)

/-- **O3 Value Sanity Check (`o3_control_dblExp_two_two`):**
Evaluates `dblExp 2 2 = 2 ^ (2 ^ 2) = 16`. -/
theorem o3_control_dblExp_two_two : dblExp 2 2 = 16 := by
  unfold dblExp
  have h1 : (2 : ℝ) ^ (2 : ℝ) = 4 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h1, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- **O3 Necessity Control (`o3_control_dblExp_base_one_holonomic`):**
At the boundary `a = 1`, `dblExp 1 z = 1` IS holonomic of order `1` (`y' = 0`), confirming that
`1 < a` is strictly necessary in `not_holonomic_dblExp`. -/
theorem o3_control_dblExp_base_one_holonomic :
    ∃ P : Fin 2 → Polynomial ℝ, P 1 ≠ 0 ∧
      ∀ z : ℝ, ∑ j : Fin 2, (P j).eval z * iteratedDeriv (j : ℕ) (dblExp 1) z = 0 := by
  refine ⟨![0, 1], one_ne_zero, fun z => ?_⟩
  have hfun : dblExp 1 = fun _ : ℝ => (1 : ℝ) := by
    funext w
    simp [dblExp]
  rw [Fin.sum_univ_two, hfun]
  simp [iteratedDeriv_zero, iteratedDeriv_one]

end PiTower.Staging.W6B3TwoSqrt2NonHolLock3
