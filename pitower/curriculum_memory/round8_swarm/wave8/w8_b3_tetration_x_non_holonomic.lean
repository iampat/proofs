import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Polynomial
import PiTower.Verified.Defs

/-!
# Round 8 Wave 8 (`w8_b3_tetration_x_non_holonomic`): Unconditional All-Height Non-Holonomicity of Direct Real Tetration (`h ≥ 2`) and Exact Phase Transition at `h ≤ 1`

Track B, proving unconditionally (zero `sorry`, standard axioms `{propext, Classical.choice, Quot.sound}`)
that for EVERY tower height `h ≥ 2`, the direct real tetration function `x ↦ PiTower.tetration x h`
is non-holonomic of all orders on `Set.Ioi (1 : ℝ)` (and on every ray `Set.Ioi a`), together with
the exact phase transition at `h ≤ 1`.

## Main Results

1. **Real Tetration `T` & Logarithmic-Derivative Chain `B` (`Section 1`):**
   - `T h x := PiTower.tetration x h` satisfies `T (h + 1) x = Real.exp (Real.log x * T h x)`
     on `(0, ∞)`.
   - `B : ℕ → ℝ → ℝ` with `B 0 x = x⁻¹` and `B (k + 1) x = x⁻¹ + Real.log x * B k x * T k x`,
     satisfying `HasDerivAt (T (k + 1)) (B k x * T k x * T (k + 1) x) x` for `x > 0`,
     `B 1 x * T 1 x = 1 + Real.log x`, and `1 ≤ B (k + 2) x` for `Real.exp 1 ≤ x`.

2. **Inductive Differential Ring Hierarchy `IsLogLaurent` & `IsRealTetPoly` (`Section 2`):**
   - `IsLogLaurent`: differential ring generated on `(0, ∞)` by constants, `x`, `x⁻¹`, `Real.log`,
     with polynomial upper bounds `‖g x‖ ≤ C * x ^ N` for `Real.exp 1 ≤ x`.
   - `IsRealTetPoly k`: polynomials in `T 2, ..., T (k + 1)` over `IsLogLaurent`, closed under
     sums, products, `B (k + 1)`, `T (k + 1)`, `B (k + 2)`, and `deriv` on `(0, ∞)`.

3. **All-Level Exponential Dominance (`Section 3`):**
   - `T (k + 2) x * (T (k + 2) x) ^ m ≤ T (k + 3) x` for `Real.exp ((m + 1 : ℕ) : ℝ) ≤ x`.
   - `IsRealTetPoly.tendsto_mul_T_pow_div_T_pow_atTop`: for every `g` in `IsRealTetPoly k`
     and `a < b`, `g x * (T (k + 2) x) ^ a / (T (k + 2) x) ^ b → 0` as `x → +∞`.

4. **All-Height Jet Expansion & Non-Holonomicity for `h ≥ 3` (`Section 4`):**
   - `realJetCoeff k n m` belongs to `IsRealTetPoly k`, vanishes for `n < m`, has exact diagonal
     `(B (k + 2) x) ^ n`, and satisfies
     `iteratedDeriv n (T (k + 3)) x = ∑ m ≤ n, realJetCoeff k n m x * (T (k + 2) x) ^ m * T (k + 3) x`.
   - `not_holonomic_real_tetration_ge_three_inhom`: for all `h ≥ 3`, `x ↦ PiTower.tetration x h`
     satisfies no nontrivial homogeneous or inhomogeneous linear ODE over `ℝ[X]` on `Set.Ioi (1 : ℝ)`.

5. **Height `h = 2` (`x ↦ x ^ x`) Non-Holonomicity (`Section 5`):**
   - Uses `IsSubleadingLogInvPoly` and lexicographic `(deg(P_j), j)` asymptotic domination to prove
     `not_holonomic_real_tetration_two_inhom` on `Set.Ioi (1 : ℝ)`.

6. **Unified All-Height Theorems & Phase Transition (`Section 6`):**
   - `not_holonomic_real_tetration_all_heights_inhom` & `not_holonomic_real_tetration_all_heights`.
   - `isHolonomicOn_Ioi_tetration_iff : ∀ h : ℕ, IsHolonomicOnIoi (fun x => PiTower.tetration x h) ↔ h ≤ 1`
     and `isHolonomicOnRay_tetration_iff`.
-/

namespace PiTower.Staging.W8B3TetrationXNonHolonomic

open Filter Topology Polynomial

/-! ## Section 1: Real Tetration `T`, Logarithmic-Derivative Chain `B`, & Elementary Bounds -/

/-- Direct real tetration as a function of the base `x` at height `h : ℕ`. -/
noncomputable def T (h : ℕ) (x : ℝ) : ℝ :=
  PiTower.tetration x h

@[simp]
theorem T_zero (x : ℝ) : T 0 x = 1 := rfl

@[simp]
theorem T_succ (h : ℕ) (x : ℝ) : T (h + 1) x = x ^ T h x := rfl

@[simp]
theorem T_one (x : ℝ) : T 1 x = x :=
  PiTower.tetration_one x

@[simp]
theorem T_two (x : ℝ) : T 2 x = x ^ x :=
  PiTower.tetration_two x

theorem T_pos {x : ℝ} (hx : 0 < x) (h : ℕ) : 0 < T h x :=
  PiTower.tetration_pos hx h

theorem T_ne_zero {x : ℝ} (hx : 0 < x) (h : ℕ) : T h x ≠ 0 :=
  (T_pos hx h).ne'

theorem T_eq_exp_log {x : ℝ} (hx : 0 < x) (h : ℕ) :
    T (h + 1) x = Real.exp (Real.log x * T h x) := by
  unfold T
  rw [PiTower.tetration_exp_log hx h, mul_comm]

theorem one_le_T {x : ℝ} (hx : 1 < x) : ∀ h : ℕ, 1 ≤ T h x
  | 0 => le_rfl
  | h + 1 => (PiTower.one_lt_tetration hx (Nat.succ_pos h)).le

theorem exp_le_T_add_two (k : ℕ) {x : ℝ} (hx : Real.exp 1 ≤ x) :
    Real.exp x ≤ T (k + 2) x := by
  have hexp1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hx1 : 1 < x := lt_of_lt_of_le hexp1 hx
  have hx0 : 0 < x := lt_trans zero_lt_one hx1
  have hlog : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hx
  have hT_ge_x : x ≤ T (k + 1) x := by
    simpa [T, PiTower.tetration_one] using
      (PiTower.tetration_strictMono_nat hx1).monotone (Nat.succ_pos k)
  have hprod : x ≤ Real.log x * T (k + 1) x :=
    le_trans hT_ge_x (le_mul_of_one_le_left (T_pos hx0 (k + 1)).le hlog)
  rw [T_eq_exp_log hx0 (k + 1)]
  exact Real.exp_le_exp.mpr hprod

/-- Logarithmic-derivative multiplier chain `B k : ℝ → ℝ`:
`B 0 x = x⁻¹` and `B (k + 1) x = x⁻¹ + Real.log x * B k x * T k x`, so that
`d/dx (Real.log x * T k x) = B k x * T k x` and
`d/dx (T (k + 1) x) = B k x * T k x * T (k + 1) x` for all `x > 0`. -/
noncomputable def B : ℕ → ℝ → ℝ
  | 0, x => x⁻¹
  | k + 1, x => x⁻¹ + Real.log x * B k x * T k x

@[simp]
theorem B_zero (x : ℝ) : B 0 x = x⁻¹ := rfl

@[simp]
theorem B_succ (k : ℕ) (x : ℝ) : B (k + 1) x = x⁻¹ + Real.log x * B k x * T k x := rfl

theorem B_one_mul_T_one {x : ℝ} (hx : 0 < x) : B 1 x * T 1 x = 1 + Real.log x := by
  rw [B_succ, B_zero, T_zero, T_one, mul_one]
  have hne : x ≠ 0 := hx.ne'
  field_simp [hne]

theorem one_le_B_add_two : ∀ (k : ℕ) {x : ℝ}, Real.exp 1 ≤ x → 1 ≤ B (k + 2) x
  | 0, x, hx => by
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hlog : 1 ≤ Real.log x := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hx
    have hinv : 0 ≤ x⁻¹ := inv_nonneg.mpr hx0.le
    rw [B_succ, mul_assoc, B_one_mul_T_one hx0]
    have hprod : 1 ≤ Real.log x * (1 + Real.log x) := by nlinarith
    linarith
  | k + 1, x, hx => by
    have hexp1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    have hx1 : 1 < x := lt_of_lt_of_le hexp1 hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx1
    have hlog : 1 ≤ Real.log x := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hx
    have hBk : 1 ≤ B (k + 2) x := one_le_B_add_two k hx
    have hTk : 1 ≤ T (k + 2) x := one_le_T hx1 (k + 2)
    have hinv : 0 ≤ x⁻¹ := inv_nonneg.mpr hx0.le
    rw [B_succ]
    have hprod : 1 ≤ Real.log x * B (k + 2) x * T (k + 2) x := by
      have h12 : 1 ≤ Real.log x * B (k + 2) x := by nlinarith
      nlinarith
    linarith

/-- Exact derivative of `y ↦ Real.log y * T k y` on `(0, ∞)` for every `k : ℕ`. -/
theorem hasDerivAt_log_mul_T : ∀ (k : ℕ) {x : ℝ}, 0 < x →
    HasDerivAt (fun y : ℝ => Real.log y * T k y) (B k x * T k x) x
  | 0, x, hx => by
    convert Real.hasDerivAt_log hx.ne' using 1
    · funext y
      simp [T_zero]
    · simp [B_zero, T_zero]
  | k + 1, x, hx => by
    have hprev : HasDerivAt (fun y : ℝ => Real.log y * T k y) (B k x * T k x) x :=
      hasDerivAt_log_mul_T k hx
    have hgen : HasDerivAt (T (k + 1)) (B k x * T k x * T (k + 1) x) x := by
      have hexp : HasDerivAt (fun y : ℝ => Real.exp (Real.log y * T k y))
          (Real.exp (Real.log x * T k x) * (B k x * T k x)) x :=
        hprev.exp
      refine (hexp.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [eventually_gt_nhds hx] with y hy
        exact T_eq_exp_log hy k
      · rw [T_eq_exp_log hx k]
        ring
    have hmul : HasDerivAt (fun y : ℝ => Real.log y * T (k + 1) y)
        (x⁻¹ * T (k + 1) x + Real.log x * (B k x * T k x * T (k + 1) x)) x :=
      (Real.hasDerivAt_log hx.ne').mul hgen
    convert hmul using 1
    rw [B_succ]
    ring

/-- Exact derivative of `T (k + 1)` on `(0, ∞)` for every `k : ℕ`:
`(T (k + 1))'(x) = B k x * T k x * T (k + 1) x`. -/
theorem hasDerivAt_T_succ (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (T (k + 1)) (B k x * T k x * T (k + 1) x) x := by
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (Real.log y * T k y))
      (Real.exp (Real.log x * T k x) * (B k x * T k x)) x :=
    (hasDerivAt_log_mul_T k hx).exp
  refine (hexp.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_gt_nhds hx] with y hy
    exact T_eq_exp_log hy k
  · rw [T_eq_exp_log hx k]
    ring

/-- Exact derivative of `y ↦ (T (k + 1) y) ^ m` on `(0, ∞)` for all `k, m : ℕ`. -/
theorem hasDerivAt_T_succ_pow (k m : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (T (k + 1) y) ^ m)
      ((m : ℝ) * B k x * T k x * (T (k + 1) x) ^ m) x := by
  have hlin : HasDerivAt (fun y : ℝ => (m : ℝ) * (Real.log y * T k y))
      ((m : ℝ) * (B k x * T k x)) x :=
    (hasDerivAt_log_mul_T k hx).const_mul (m : ℝ)
  have hexp : HasDerivAt (fun y : ℝ => Real.exp ((m : ℝ) * (Real.log y * T k y)))
      (Real.exp ((m : ℝ) * (Real.log x * T k x)) * ((m : ℝ) * (B k x * T k x))) x :=
    hlin.exp
  refine (hexp.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_gt_nhds hx] with y hy
    rw [T_eq_exp_log hy k, Real.exp_nat_mul]
  · rw [T_eq_exp_log hx k, Real.exp_nat_mul]
    ring

/-- Exact derivative of `T 2` (`x ↦ x ^ x`) on `(0, ∞)`:
`HasDerivAt (T 2) ((Real.log x + 1) * T 2 x) x`. -/
theorem hasDerivAt_T_two {x : ℝ} (hx : 0 < x) :
    HasDerivAt (T 2) ((Real.log x + 1) * T 2 x) x := by
  have h := hasDerivAt_T_succ 1 hx
  rw [B_one_mul_T_one hx] at h
  convert h using 1
  ring

/-! ## Section 2: Inductive Differential Ring Hierarchy `IsLogLaurent` & `IsRealTetPoly` -/

/-- Differential ring on `(0, ∞)` generated by `ℝ`, `x`, `x⁻¹`, and `Real.log`. -/
inductive IsLogLaurent : (ℝ → ℝ) → Prop
  | const (c : ℝ) : IsLogLaurent (fun _ => c)
  | id : IsLogLaurent (fun x => x)
  | inv : IsLogLaurent (fun x => x⁻¹)
  | log : IsLogLaurent Real.log
  | add {f g : ℝ → ℝ} : IsLogLaurent f → IsLogLaurent g → IsLogLaurent (fun x => f x + g x)
  | mul {f g : ℝ → ℝ} : IsLogLaurent f → IsLogLaurent g → IsLogLaurent (fun x => f x * g x)
  | congr_Ioi {f g : ℝ → ℝ} : (∀ x > 0, f x = g x) → IsLogLaurent f → IsLogLaurent g

theorem IsLogLaurent.zero : IsLogLaurent (fun _ => 0) :=
  IsLogLaurent.const 0

theorem IsLogLaurent.pow {f : ℝ → ℝ} (hf : IsLogLaurent f) : ∀ n : ℕ, IsLogLaurent (fun x => f x ^ n)
  | 0 => (IsLogLaurent.const 1).congr_Ioi fun _ _ => by simp
  | n + 1 => ((IsLogLaurent.pow hf n).mul hf).congr_Ioi fun _ _ => by rw [pow_succ]

theorem IsLogLaurent.finset_sum {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (F : ι → ℝ → ℝ) (hF : ∀ i ∈ S, IsLogLaurent (F i)) :
    IsLogLaurent (fun x => ∑ i ∈ S, F i x) := by
  induction S using Finset.induction_on with
  | empty => simpa using IsLogLaurent.zero
  | @insert a S ha ih =>
    have hrest : IsLogLaurent (fun x => ∑ i ∈ S, F i x) :=
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have ha_mem : IsLogLaurent (F a) := hF a (Finset.mem_insert_self a S)
    exact (ha_mem.add hrest).congr_Ioi fun x _ => (Finset.sum_insert ha).symm

theorem IsLogLaurent.of_poly (P : Polynomial ℝ) : IsLogLaurent (fun x => P.eval x) := by
  have hsum : IsLogLaurent (fun x =>
      ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ i) := by
    refine IsLogLaurent.finset_sum _ _ fun i _ => ?_
    exact (IsLogLaurent.const (P.coeff i)).mul (IsLogLaurent.id.pow i)
  exact hsum.congr_Ioi fun x _ => by rw [Polynomial.eval_eq_sum_range]

/-- Every `IsLogLaurent` function is differentiable on `(0, ∞)` and closed under `deriv`. -/
theorem IsLogLaurent.hasDerivAt_and_deriv {g : ℝ → ℝ} (hg : IsLogLaurent g) :
    (∀ x > 0, HasDerivAt g (deriv g x) x) ∧ IsLogLaurent (deriv g) := by
  induction hg with
  | const c =>
    refine ⟨fun x _ => ?_, IsLogLaurent.zero.congr_Ioi fun x _ => by simp⟩
    have h := hasDerivAt_const x c
    rwa [h.deriv]
  | id =>
    refine ⟨fun x _ => ?_, (IsLogLaurent.const 1).congr_Ioi fun x _ => by simp⟩
    have h := hasDerivAt_id' x
    rwa [h.deriv]
  | inv =>
    let f' : ℝ → ℝ := fun x => (-1) * (x⁻¹ * x⁻¹)
    have hf' : IsLogLaurent f' :=
      (IsLogLaurent.const (-1)).mul (IsLogLaurent.inv.mul IsLogLaurent.inv)
    have hhas : ∀ x > 0, HasDerivAt (fun y : ℝ => y⁻¹) (f' x) x := by
      intro x hx
      convert hasDerivAt_inv hx.ne' using 1
      dsimp [f']
      have hne : x ≠ 0 := hx.ne'
      field_simp [hne]
    refine ⟨fun x hx => ?_, hf'.congr_Ioi fun x hx => (hhas x hx).deriv.symm⟩
    rw [(hhas x hx).deriv]
    exact hhas x hx
  | log =>
    refine ⟨fun x hx => ?_, IsLogLaurent.inv.congr_Ioi fun x hx => ?_⟩
    · have h := Real.hasDerivAt_log hx.ne'
      rwa [h.deriv]
    · exact (Real.hasDerivAt_log hx.ne').deriv.symm
  | @add f1 f2 _ _ ih1 ih2 =>
    have hhas : ∀ x > 0, HasDerivAt (fun y => f1 y + f2 y) (deriv f1 x + deriv f2 x) x :=
      fun x hx => (ih1.1 x hx).add (ih2.1 x hx)
    refine ⟨fun x hx => ?_, (ih1.2.add ih2.2).congr_Ioi fun x hx => (hhas x hx).deriv.symm⟩
    rw [(hhas x hx).deriv]
    exact hhas x hx
  | @mul f1 f2 hf1 hf2 ih1 ih2 =>
    have hhas : ∀ x > 0,
        HasDerivAt (fun y => f1 y * f2 y) (deriv f1 x * f2 x + f1 x * deriv f2 x) x :=
      fun x hx => (ih1.1 x hx).mul (ih2.1 x hx)
    have hmem : IsLogLaurent (fun x => deriv f1 x * f2 x + f1 x * deriv f2 x) :=
      (ih1.2.mul hf2).add (hf1.mul ih2.2)
    refine ⟨fun x hx => ?_, hmem.congr_Ioi fun x hx => (hhas x hx).deriv.symm⟩
    rw [(hhas x hx).deriv]
    exact hhas x hx
  | @congr_Ioi f1 f2 h_eq _ ih =>
    have hhas : ∀ x > 0, HasDerivAt f2 (deriv f1 x) x := by
      intro x hx
      refine (ih.1 x hx).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hx] with y hy
      exact (h_eq y hy).symm
    refine ⟨fun x hx => ?_, ih.2.congr_Ioi fun x hx => (hhas x hx).deriv.symm⟩
    rw [(hhas x hx).deriv]
    exact hhas x hx

/-- Polynomial growth bound for every `IsLogLaurent` function for `x ≥ Real.exp 1`. -/
theorem IsLogLaurent.exists_poly_bound {g : ℝ → ℝ} (hg : IsLogLaurent g) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ x : ℝ, Real.exp 1 ≤ x → ‖g x‖ ≤ C * x ^ N := by
  induction hg with
  | const c =>
    refine ⟨‖c‖, 0, norm_nonneg c, fun x _ => by simp⟩
  | id =>
    refine ⟨1, 1, zero_le_one, fun x hx => ?_⟩
    have hx0 : 0 ≤ x := le_trans (Real.exp_pos 1).le hx
    rw [Real.norm_of_nonneg hx0, one_mul, pow_one]
  | inv =>
    refine ⟨1, 0, zero_le_one, fun x hx => ?_⟩
    have hx1 : 1 ≤ x := le_trans (Real.one_le_exp zero_le_one) hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hx0.le), pow_zero, mul_one, ← one_div]
    exact div_le_self zero_le_one hx1
  | log =>
    refine ⟨1, 1, zero_le_one, fun x hx => ?_⟩
    have hx1 : 1 ≤ x := le_trans (Real.one_le_exp zero_le_one) hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    rw [Real.norm_of_nonneg hlog0, one_mul, pow_one]
    have h := Real.add_one_le_exp (Real.log x)
    rw [Real.exp_log hx0] at h
    linarith
  | @add f1 f2 _ _ ih1 ih2 =>
    rcases ih1 with ⟨C₁, N₁, hC₁, hb₁⟩
    rcases ih2 with ⟨C₂, N₂, hC₂, hb₂⟩
    refine ⟨C₁ + C₂, max N₁ N₂, add_nonneg hC₁ hC₂, fun x hx => ?_⟩
    have hx1 : 1 ≤ x := le_trans (Real.one_le_exp zero_le_one) hx
    calc ‖f1 x + f2 x‖
        ≤ ‖f1 x‖ + ‖f2 x‖ := norm_add_le _ _
      _ ≤ C₁ * x ^ N₁ + C₂ * x ^ N₂ := add_le_add (hb₁ x hx) (hb₂ x hx)
      _ ≤ C₁ * x ^ max N₁ N₂ + C₂ * x ^ max N₁ N₂ :=
          add_le_add
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (le_max_left _ _)) hC₁)
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (le_max_right _ _)) hC₂)
      _ = (C₁ + C₂) * x ^ max N₁ N₂ := by ring
  | @mul f1 f2 _ _ ih1 ih2 =>
    rcases ih1 with ⟨C₁, N₁, hC₁, hb₁⟩
    rcases ih2 with ⟨C₂, N₂, hC₂, hb₂⟩
    refine ⟨C₁ * C₂, N₁ + N₂, mul_nonneg hC₁ hC₂, fun x hx => ?_⟩
    have hx0 : 0 ≤ x := le_trans (Real.exp_pos 1).le hx
    calc ‖f1 x * f2 x‖
        = ‖f1 x‖ * ‖f2 x‖ := norm_mul _ _
      _ ≤ (C₁ * x ^ N₁) * (C₂ * x ^ N₂) :=
          mul_le_mul (hb₁ x hx) (hb₂ x hx) (norm_nonneg _) (by positivity)
      _ = (C₁ * C₂) * x ^ (N₁ + N₂) := by rw [pow_add]; ring
  | @congr_Ioi f1 f2 h_eq _ ih =>
    rcases ih with ⟨C, N, hC, hb⟩
    refine ⟨C, N, hC, fun x hx => ?_⟩
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    rw [← h_eq x hx0]
    exact hb x hx

/-- Inductive differential ring hierarchy `IsRealTetPoly k g` representing
`IsLogLaurent[T 2, ..., T (k + 1)]` on `(0, ∞)`. -/
def IsRealTetPoly : ℕ → (ℝ → ℝ) → Prop
  | 0, g => IsLogLaurent g
  | k + 1, g =>
      ∃ (M : ℕ) (A : ℕ → (ℝ → ℝ)), (∀ m, IsRealTetPoly k (A m)) ∧
        ∀ x : ℝ, 0 < x → g x = ∑ m ∈ Finset.range M, A m x * (T (k + 2) x) ^ m

theorem IsRealTetPoly.congr_Ioi : ∀ {k : ℕ} {g₁ g₂ : ℝ → ℝ},
    (∀ x : ℝ, 0 < x → g₁ x = g₂ x) → IsRealTetPoly k g₁ → IsRealTetPoly k g₂
  | 0, _, _, h_eq, hg => IsLogLaurent.congr_Ioi h_eq hg
  | _ + 1, _, _, h_eq, ⟨M, A, hA, hsum⟩ =>
    ⟨M, A, hA, fun x hx => by rw [← h_eq x hx, hsum x hx]⟩

theorem IsRealTetPoly.of_succ {k : ℕ} {g : ℝ → ℝ} (hg : IsRealTetPoly k g) :
    IsRealTetPoly (k + 1) g :=
  ⟨1, fun _ => g, fun _ => hg, fun x _ => by simp⟩

theorem IsRealTetPoly.of_logLaurent : ∀ {k : ℕ} {g : ℝ → ℝ}, IsLogLaurent g → IsRealTetPoly k g
  | 0, _, hg => hg
  | _ + 1, _, hg => (IsRealTetPoly.of_logLaurent hg).of_succ

theorem IsRealTetPoly.zero : ∀ k : ℕ, IsRealTetPoly k (fun _ => 0)
  | 0 => IsLogLaurent.zero
  | k + 1 => ⟨0, fun _ _ => 0, fun _ => IsRealTetPoly.zero k, fun _ _ => by simp⟩

theorem IsRealTetPoly.of_poly (k : ℕ) (P : Polynomial ℝ) :
    IsRealTetPoly k (fun x => P.eval x) :=
  IsRealTetPoly.of_logLaurent (IsLogLaurent.of_poly P)

theorem IsRealTetPoly.const (k : ℕ) (c : ℝ) : IsRealTetPoly k (fun _ => c) :=
  IsRealTetPoly.of_logLaurent (IsLogLaurent.const c)

theorem isRealTetPoly_extend {k M : ℕ} (A : ℕ → (ℝ → ℝ)) (N : ℕ) (hMN : M ≤ N) (x : ℝ) :
    ∑ m ∈ Finset.range M, A m x * (T (k + 2) x) ^ m =
      ∑ m ∈ Finset.range N, (if m < M then A m x else 0) * (T (k + 2) x) ^ m := by
  rw [← Finset.sum_subset (Finset.range_mono hMN)]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hlt : m < M := Finset.mem_range.mp hm
    simp [hlt]
  · intro m _ hm
    have hlt : ¬ m < M := by simpa [Finset.mem_range] using hm
    simp [hlt]

theorem IsRealTetPoly.add : ∀ {k : ℕ} {g₁ g₂ : ℝ → ℝ},
    IsRealTetPoly k g₁ → IsRealTetPoly k g₂ → IsRealTetPoly k (fun x => g₁ x + g₂ x)
  | 0, _, _, hg₁, hg₂ => IsLogLaurent.add hg₁ hg₂
  | k + 1, _, _, ⟨M₁, A₁, hA₁, hg₁⟩, ⟨M₂, A₂, hA₂, hg₂⟩ => by
    let A : ℕ → (ℝ → ℝ) := fun m x =>
      (if m < M₁ then A₁ m else fun _ => 0) x + (if m < M₂ then A₂ m else fun _ => 0) x
    have hA : ∀ m, IsRealTetPoly k (A m) := by
      intro m
      have h1 : IsRealTetPoly k (if m < M₁ then A₁ m else fun _ => 0) := by
        by_cases hm : m < M₁
        · simp [hm, hA₁ m]
        · simp [hm, IsRealTetPoly.zero k]
      have h2 : IsRealTetPoly k (if m < M₂ then A₂ m else fun _ => 0) := by
        by_cases hm : m < M₂
        · simp [hm, hA₂ m]
        · simp [hm, IsRealTetPoly.zero k]
      exact IsRealTetPoly.add h1 h2
    refine ⟨max M₁ M₂, A, hA, fun x hx => ?_⟩
    dsimp only
    rw [hg₁ x hx, hg₂ x hx, isRealTetPoly_extend (k := k) A₁ (max M₁ M₂) (le_max_left _ _) x,
      isRealTetPoly_extend (k := k) A₂ (max M₁ M₂) (le_max_right _ _) x, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [A]
    split_ifs <;> ring

theorem IsRealTetPoly.finset_sum {k : ℕ} {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (F : ι → ℝ → ℝ) (hF : ∀ i ∈ S, IsRealTetPoly k (F i)) :
    IsRealTetPoly k (fun x => ∑ i ∈ S, F i x) := by
  induction S using Finset.induction_on with
  | empty => simpa using IsRealTetPoly.zero k
  | @insert a S ha ih =>
    have hrest : IsRealTetPoly k (fun x => ∑ i ∈ S, F i x) :=
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have ha_mem : IsRealTetPoly k (F a) := hF a (Finset.mem_insert_self a S)
    exact (ha_mem.add hrest).congr_Ioi fun x _ => (Finset.sum_insert ha).symm

theorem IsRealTetPoly.T_add_two_mul {k : ℕ} {g : ℝ → ℝ} (hg : IsRealTetPoly (k + 1) g) :
    IsRealTetPoly (k + 1) (fun x => T (k + 2) x * g x) := by
  rcases hg with ⟨M, A, hA, hg_eq⟩
  let A' : ℕ → (ℝ → ℝ) := fun m => match m with | 0 => fun _ => 0 | j + 1 => A j
  have hA' : ∀ m, IsRealTetPoly k (A' m) := by
    intro m
    cases m with
    | zero => exact IsRealTetPoly.zero k
    | succ j => exact hA j
  refine ⟨M + 1, A', hA', fun x hx => ?_⟩
  dsimp only
  rw [Finset.sum_range_succ', zero_mul, add_zero, hg_eq x hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp [A']
  rw [pow_succ']
  ring

theorem IsRealTetPoly.T_add_two_pow_mul {k : ℕ} : ∀ (m : ℕ) {g : ℝ → ℝ},
    IsRealTetPoly (k + 1) g → IsRealTetPoly (k + 1) (fun x => (T (k + 2) x) ^ m * g x)
  | 0, _, hg => hg.congr_Ioi (fun _ _ => by simp)
  | m + 1, g, hg =>
    ((IsRealTetPoly.T_add_two_pow_mul m hg).T_add_two_mul).congr_Ioi fun x _ => by
      rw [pow_succ']
      ring

theorem IsRealTetPoly.mul : ∀ {k : ℕ} {g₁ g₂ : ℝ → ℝ},
    IsRealTetPoly k g₁ → IsRealTetPoly k g₂ → IsRealTetPoly k (fun x => g₁ x * g₂ x)
  | 0, _, _, hg₁, hg₂ => IsLogLaurent.mul hg₁ hg₂
  | k + 1, g₁, g₂, ⟨M₁, A₁, hA₁, hg₁⟩, hg₂ => by
    have hcoeff_mul : ∀ {C g : ℝ → ℝ}, IsRealTetPoly k C → IsRealTetPoly (k + 1) g →
        IsRealTetPoly (k + 1) (fun x => C x * g x) := by
      intro C g hC ⟨M, A, hA, hg_eq⟩
      refine ⟨M, fun m x => C x * A m x, fun m => IsRealTetPoly.mul hC (hA m), fun x hx => ?_⟩
      dsimp only
      rw [hg_eq x hx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    have hsum : IsRealTetPoly (k + 1) (fun x => ∑ m ∈ Finset.range M₁,
        A₁ m x * ((T (k + 2) x) ^ m * g₂ x)) :=
      IsRealTetPoly.finset_sum (Finset.range M₁)
        (fun m x => A₁ m x * ((T (k + 2) x) ^ m * g₂ x))
        fun m _ => hcoeff_mul (hA₁ m) (hg₂.T_add_two_pow_mul m)
    exact hsum.congr_Ioi fun x hx => by
      rw [hg₁ x hx, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring

theorem IsRealTetPoly.poly_mul {k : ℕ} (P : Polynomial ℝ) {g : ℝ → ℝ} (hg : IsRealTetPoly k g) :
    IsRealTetPoly k (fun x => P.eval x * g x) :=
  (IsRealTetPoly.of_poly k P).mul hg

theorem IsRealTetPoly.T_succ_mem : ∀ k : ℕ, IsRealTetPoly k (T (k + 1))
  | 0 => IsLogLaurent.id.congr_Ioi fun x _ => (T_one x).symm
  | k + 1 => ((IsRealTetPoly.const (k + 1) 1).T_add_two_mul).congr_Ioi fun x _ => by simp

theorem IsRealTetPoly.B_succ_succ_mem : ∀ k : ℕ, IsRealTetPoly k (B (k + 2))
  | 0 => by
    have h1 : IsLogLaurent (B 1) :=
      IsLogLaurent.inv.add
        ((IsLogLaurent.log.mul IsLogLaurent.inv).mul (IsLogLaurent.const 1))
    have hT1 : IsLogLaurent (T 1) := IsLogLaurent.id.congr_Ioi fun x _ => (T_one x).symm
    have h2 : IsLogLaurent (B 2) :=
      IsLogLaurent.inv.add ((IsLogLaurent.log.mul h1).mul hT1)
    exact h2.congr_Ioi fun x _ => by simp [B, T_zero]
  | k + 1 => by
    have hinv : IsRealTetPoly (k + 1) (fun x => x⁻¹) :=
      IsRealTetPoly.of_logLaurent IsLogLaurent.inv
    have hlog : IsRealTetPoly (k + 1) Real.log :=
      IsRealTetPoly.of_logLaurent IsLogLaurent.log
    have hB : IsRealTetPoly (k + 1) (B (k + 2)) :=
      (IsRealTetPoly.B_succ_succ_mem k).of_succ
    have hT : IsRealTetPoly (k + 1) (T (k + 2)) :=
      IsRealTetPoly.T_succ_mem (k + 1)
    exact (hinv.add ((hlog.mul hB).mul hT)).congr_Ioi fun x _ => by simp [B]

theorem IsRealTetPoly.B_succ_mem : ∀ k : ℕ, IsRealTetPoly k (B (k + 1))
  | 0 =>
    (IsLogLaurent.inv.add
      ((IsLogLaurent.log.mul IsLogLaurent.inv).mul (IsLogLaurent.const 1))).congr_Ioi
      fun x _ => by simp [B, T_zero]
  | k + 1 => (IsRealTetPoly.B_succ_succ_mem k).of_succ

/-- Every `IsRealTetPoly k` function is differentiable on `(0, ∞)` and closed under `deriv`. -/
theorem IsRealTetPoly.hasDerivAt_and_deriv :
    ∀ {k : ℕ} {g : ℝ → ℝ}, IsRealTetPoly k g →
      (∀ x : ℝ, 0 < x → HasDerivAt g (deriv g x) x) ∧ IsRealTetPoly k (deriv g)
  | 0, _, hg => IsLogLaurent.hasDerivAt_and_deriv hg
  | k + 1, g, ⟨M, A, hA, hg_eq⟩ => by
    let D : ℕ → (ℝ → ℝ) := fun m x =>
      deriv (A m) x + (m : ℝ) * B (k + 1) x * T (k + 1) x * A m x
    have hD : ∀ m, IsRealTetPoly k (D m) := by
      intro m
      have hA_deriv : IsRealTetPoly k (deriv (A m)) :=
        (IsRealTetPoly.hasDerivAt_and_deriv (hA m)).2
      have hA_mul : IsRealTetPoly k (fun x =>
          (m : ℝ) * B (k + 1) x * T (k + 1) x * A m x) := by
        have h1 := (IsRealTetPoly.const k (m : ℝ)).mul (IsRealTetPoly.B_succ_mem k)
        have h2 := h1.mul (IsRealTetPoly.T_succ_mem k)
        have h3 := h2.mul (hA m)
        exact h3.congr_Ioi fun x _ => by ring
      exact hA_deriv.add hA_mul
    have hhas : ∀ x : ℝ, 0 < x →
        HasDerivAt g (∑ m ∈ Finset.range M, D m x * (T (k + 2) x) ^ m) x := by
      intro x hx
      have hsum : HasDerivAt
          (fun y : ℝ => ∑ m ∈ Finset.range M, A m y * (T (k + 2) y) ^ m)
          (∑ m ∈ Finset.range M, D m x * (T (k + 2) x) ^ m) x := by
        refine HasDerivAt.fun_sum fun m _ => ?_
        have hAm := (IsRealTetPoly.hasDerivAt_and_deriv (hA m)).1 x hx
        have hterm := hAm.mul (hasDerivAt_T_succ_pow (k + 1) m hx)
        convert hterm using 1
        dsimp [D]
        ring
      refine hsum.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hx] with y hy
      exact hg_eq y hy
    refine ⟨fun x hx => ?_, ⟨M, D, hD, fun x hx => (hhas x hx).deriv⟩⟩
    rw [(hhas x hx).deriv]
    exact hhas x hx

/-! ## Section 3: Asymptotic Helpers & All-Level Dominance for `T (k + 2)` -/

theorem finset_sum_div {α : Type*} (s : Finset α) (f : α → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c := by
  simp [div_eq_mul_inv, Finset.sum_mul]

theorem tendsto_finset_sum_zero_atTop {α : Type*} [DecidableEq α] (s : Finset α)
    (g : α → ℝ → ℝ) (hg : ∀ a ∈ s, Tendsto (g a) atTop (nhds 0)) :
    Tendsto (fun x => ∑ a ∈ s, g a x) atTop (nhds 0) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hg a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))

theorem tendsto_pow_div_exp_atTop (m : ℕ) :
    Tendsto (fun x : ℝ => x ^ m / Real.exp x) atTop (nhds 0) := by
  refine (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).congr fun x => ?_
  rw [Real.exp_neg, div_eq_mul_inv]

theorem tendsto_poly_div_exp_atTop (P : Polynomial ℝ) :
    Tendsto (fun x : ℝ => P.eval x / Real.exp x) atTop (nhds 0) := by
  have hsum : Tendsto (fun x : ℝ =>
      ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (x ^ i / Real.exp x)) atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun i _ => ?_
    simpa using (tendsto_pow_div_exp_atTop i).const_mul (P.coeff i)
  refine hsum.congr fun x => ?_
  rw [Polynomial.eval_eq_sum_range, finset_sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem tendsto_log_pow_div_id (d : ℕ) :
    Tendsto (fun x : ℝ => (Real.log x) ^ d / x) atTop (nhds 0) := by
  have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp Real.tendsto_log_atTop
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp [Function.comp]
  rw [Real.exp_neg, Real.exp_log hx, div_eq_mul_inv]

theorem poly_eq_zero_of_tendsto_zero (P : Polynomial ℝ)
    (hP : Tendsto (fun x : ℝ => P.eval x) atTop (nhds 0)) : P = 0 := by
  let d := P.natDegree
  have hlhs : Tendsto (fun x : ℝ => P.eval x / x ^ d) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hP.norm
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hpow_ge : 1 ≤ x ^ d := one_le_pow₀ hx
    rw [norm_div, Real.norm_of_nonneg (pow_nonneg hx_pos.le d)]
    exact div_le_self (norm_nonneg _) hpow_ge
  have hlow : Tendsto (fun x : ℝ =>
      ∑ i ∈ Finset.range d, P.coeff i * (x ^ i / x ^ d)) atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun i hi => ?_
    have hid : i + 1 ≤ d := Finset.mem_range.mp hi
    have hpow0 : Tendsto (fun x : ℝ => x ^ i / x ^ d) atTop (nhds 0) := by
      refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hx0 : 0 ≤ x := le_trans zero_le_one hx
        exact div_nonneg (pow_nonneg hx0 i) (pow_nonneg hx0 d)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
        have hle : x * x ^ i ≤ x ^ d := by
          rw [← pow_succ']
          exact pow_le_pow_right₀ hx hid
        calc x ^ i / x ^ d
            ≤ x ^ i / (x * x ^ i) :=
              div_le_div_of_nonneg_left (pow_nonneg hx_pos.le i)
                (mul_pos hx_pos (pow_pos hx_pos i)) hle
          _ = x⁻¹ := by
              have hne : x ^ i ≠ 0 := (pow_pos hx_pos i).ne'
              field_simp [hne, hx_pos.ne']
    simpa using hpow0.const_mul (P.coeff i)
  have hsub : Tendsto (fun x : ℝ =>
      P.eval x / x ^ d - ∑ i ∈ Finset.range d, P.coeff i * (x ^ i / x ^ d)) atTop (nhds 0) := by
    simpa using hlhs.sub hlow
  have hconst : Tendsto (fun _ : ℝ => P.leadingCoeff) atTop (nhds 0) := by
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hxd_ne : x ^ d ≠ 0 := (pow_pos hx_pos d).ne'
    have heval : P.eval x = (∑ i ∈ Finset.range d, P.coeff i * x ^ i) + P.leadingCoeff * x ^ d := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree]
    rw [heval, add_div, mul_div_cancel_right₀ _ hxd_ne, finset_sum_div]
    have hsum_eq : (∑ i ∈ Finset.range d, P.coeff i * x ^ i / x ^ d) =
        ∑ i ∈ Finset.range d, P.coeff i * (x ^ i / x ^ d) := by
      refine Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _
    rw [hsum_eq, add_sub_cancel_left]
  have hlc : P.leadingCoeff = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
  exact Polynomial.leadingCoeff_eq_zero.mp hlc

/-- Uniform tower growth inequality for real tetration: for every `k, m : ℕ` and
`x ≥ Real.exp ((m + 1 : ℕ) : ℝ)`, `T (k + 2) x * (T (k + 2) x) ^ m ≤ T (k + 3) x`. -/
theorem T_add_two_pow_le_T_add_three (k m : ℕ) {x : ℝ}
    (hx : Real.exp ((m + 1 : ℕ) : ℝ) ≤ x) :
    T (k + 2) x * (T (k + 2) x) ^ m ≤ T (k + 3) x := by
  have hm1_pos : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hexp_ge_e : Real.exp 1 ≤ Real.exp ((m + 1 : ℕ) : ℝ) := Real.exp_le_exp.mpr hm1_pos
  have hexp1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hx1 : 1 < x := lt_of_lt_of_le hexp1 (le_trans hexp_ge_e hx)
  have hx0 : 0 < x := lt_trans zero_lt_one hx1
  have hs : ((m + 1 : ℕ) : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp ((m + 1 : ℕ) : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hs1 : 1 ≤ Real.log x := le_trans hm1_pos hs
  have hs0 : 0 ≤ Real.log x := le_trans zero_le_one hs1
  have hu1 : 1 ≤ T (k + 1) x := one_le_T hx1 (k + 1)
  have hu0 : 0 ≤ T (k + 1) x := le_trans zero_le_one hu1
  have hsm : (m : ℝ) ≤ Real.log x - 1 := by
    have hs' : (m : ℝ) + 1 ≤ Real.log x := by simpa [Nat.cast_add, Nat.cast_one] using hs
    linarith
  have hm_prod : (m : ℝ) ≤ (Real.log x - 1) * T (k + 1) x :=
    le_trans hsm (le_mul_of_one_le_right (sub_nonneg.mpr hs1) hu1)
  have hm1_exp : ((m + 1 : ℕ) : ℝ) ≤ Real.exp ((Real.log x - 1) * T (k + 1) x) := by
    have hadd : ((m + 1 : ℕ) : ℝ) ≤ (Real.log x - 1) * T (k + 1) x + 1 := by
      push_cast
      linarith
    exact le_trans hadd (Real.add_one_le_exp _)
  have hu_exp : T (k + 1) x ≤ Real.exp (T (k + 1) x) :=
    le_trans (by linarith) (Real.add_one_le_exp (T (k + 1) x))
  have hprod_le : ((m + 1 : ℕ) : ℝ) * T (k + 1) x ≤ T (k + 2) x := by
    calc ((m + 1 : ℕ) : ℝ) * T (k + 1) x
        ≤ Real.exp ((Real.log x - 1) * T (k + 1) x) * Real.exp (T (k + 1) x) :=
          mul_le_mul hm1_exp hu_exp hu0 (Real.exp_pos _).le
      _ = Real.exp ((Real.log x - 1) * T (k + 1) x + T (k + 1) x) := (Real.exp_add _ _).symm
      _ = Real.exp (Real.log x * T (k + 1) x) := by ring_nf
      _ = T (k + 2) x := (T_eq_exp_log hx0 (k + 1)).symm
  rw [← pow_succ', T_eq_exp_log hx0 (k + 1), ← Real.exp_nat_mul, T_eq_exp_log hx0 (k + 2)]
  apply Real.exp_le_exp.mpr
  calc ((m + 1 : ℕ) : ℝ) * (Real.log x * T (k + 1) x)
      = Real.log x * (((m + 1 : ℕ) : ℝ) * T (k + 1) x) := by ring
    _ ≤ Real.log x * T (k + 2) x := mul_le_mul_of_nonneg_left hprod_le hs0

/-- Inductive exponential-tower dominance: for every `k : ℕ`, every `g` in `IsRealTetPoly k`,
and all `a < b`, `g x * (T (k + 2) x) ^ a / (T (k + 2) x) ^ b → 0` as `x → +∞`. -/
theorem IsRealTetPoly.tendsto_mul_T_pow_div_T_pow_atTop :
    ∀ {k : ℕ} {g : ℝ → ℝ}, IsRealTetPoly k g →
      ∀ {a b : ℕ}, a < b →
        Tendsto (fun x : ℝ => g x * (T (k + 2) x) ^ a / (T (k + 2) x) ^ b)
          atTop (nhds 0)
  | 0, g, hg, a, b, hab => by
    rcases hg.exists_poly_bound with ⟨C, N, hC, hbound⟩
    have hdom : Tendsto (fun x : ℝ => ‖C * (x ^ N / Real.exp x)‖) atTop (nhds 0) := by
      have h0 : Tendsto (fun x : ℝ => C * (x ^ N / Real.exp x)) atTop (nhds 0) := by
        simpa using (tendsto_pow_div_exp_atTop N).const_mul C
      exact h0.norm
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hexp1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    have hx1 : 1 < x := lt_of_lt_of_le hexp1 hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx1
    have hT2_pos : 0 < T 2 x := T_pos hx0 2
    have hT2_ge_one : 1 ≤ T 2 x := one_le_T hx1 2
    have hexp_le_T2 : Real.exp x ≤ T 2 x := exp_le_T_add_two 0 hx
    have hpow_le : Real.exp x * (T 2 x) ^ a ≤ (T 2 x) ^ b := by
      calc Real.exp x * (T 2 x) ^ a
          ≤ T 2 x * (T 2 x) ^ a :=
            mul_le_mul_of_nonneg_right hexp_le_T2 (pow_nonneg hT2_pos.le a)
        _ = (T 2 x) ^ (a + 1) := (pow_succ' _ a).symm
        _ ≤ (T 2 x) ^ b := pow_le_pow_right₀ hT2_ge_one hab
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    have hpow_pos : 0 < (T 2 x) ^ a := pow_pos hT2_pos a
    have hnum_ge : 0 ≤ C * x ^ N * (T 2 x) ^ a := mul_nonneg (mul_nonneg hC (pow_nonneg hx0.le N)) hpow_pos.le
    rw [norm_div, norm_mul, Real.norm_of_nonneg hpow_pos.le,
      Real.norm_of_nonneg (pow_nonneg hT2_pos.le b),
      Real.norm_of_nonneg (mul_nonneg hC (div_nonneg (pow_nonneg hx0.le N) hexp_pos.le))]
    calc ‖g x‖ * (T 2 x) ^ a / (T 2 x) ^ b
        ≤ (C * x ^ N) * (T 2 x) ^ a / (T 2 x) ^ b :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hbound x hx) hpow_pos.le)
            (pow_nonneg hT2_pos.le b)
      _ ≤ (C * x ^ N) * (T 2 x) ^ a / (Real.exp x * (T 2 x) ^ a) :=
          div_le_div_of_nonneg_left hnum_ge (mul_pos hexp_pos hpow_pos) hpow_le
      _ = C * (x ^ N / Real.exp x) := by
          field_simp [hpow_pos.ne', hexp_pos.ne']
  | k + 1, g, ⟨M, A, hA, hg_eq⟩, a, b, hab => by
    have hsum : Tendsto (fun x : ℝ =>
        ∑ m ∈ Finset.range M,
          A m x * (T (k + 2) x) ^ m * (T (k + 3) x) ^ a / (T (k + 3) x) ^ b)
        atTop (nhds 0) := by
      refine tendsto_finset_sum_zero_atTop _ _ fun m _ => ?_
      have hih : Tendsto (fun x : ℝ => A m x / T (k + 2) x) atTop (nhds 0) := by
        simpa using IsRealTetPoly.tendsto_mul_T_pow_div_T_pow_atTop
          (hA m) (a := 0) (b := 1) Nat.zero_lt_one
      have hdom : Tendsto (fun x : ℝ => ‖A m x / T (k + 2) x‖) atTop (nhds 0) := hih.norm
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_ge_atTop (Real.exp ((m + 1 : ℕ) : ℝ))] with x hx
      have hm1_pos : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hexp1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
      have hx1 : 1 < x := lt_of_lt_of_le hexp1 (le_trans (Real.exp_le_exp.mpr hm1_pos) hx)
      have hx0 : 0 < x := lt_trans zero_lt_one hx1
      have hT2_pos : 0 < T (k + 2) x := T_pos hx0 (k + 2)
      have hT3_pos : 0 < T (k + 3) x := T_pos hx0 (k + 3)
      have hT3_ge_one : 1 ≤ T (k + 3) x := one_le_T hx1 (k + 3)
      have hpow_le : T (k + 2) x * (T (k + 2) x) ^ m ≤ T (k + 3) x :=
        T_add_two_pow_le_T_add_three k m hx
      have hden_le :
          T (k + 2) x * ((T (k + 2) x) ^ m * (T (k + 3) x) ^ a) ≤ (T (k + 3) x) ^ b := by
        calc T (k + 2) x * ((T (k + 2) x) ^ m * (T (k + 3) x) ^ a)
            = (T (k + 2) x * (T (k + 2) x) ^ m) * (T (k + 3) x) ^ a := by ring
          _ ≤ T (k + 3) x * (T (k + 3) x) ^ a :=
              mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hT3_pos.le a)
          _ = (T (k + 3) x) ^ (a + 1) := (pow_succ' _ a).symm
          _ ≤ (T (k + 3) x) ^ b := pow_le_pow_right₀ hT3_ge_one hab
      have hnum_pos : 0 < (T (k + 2) x) ^ m * (T (k + 3) x) ^ a :=
        mul_pos (pow_pos hT2_pos m) (pow_pos hT3_pos a)
      rw [mul_assoc, norm_div, norm_mul, norm_div,
        Real.norm_of_nonneg hnum_pos.le,
        Real.norm_of_nonneg (pow_nonneg hT3_pos.le b),
        Real.norm_of_nonneg hT2_pos.le]
      calc ‖A m x‖ * ((T (k + 2) x) ^ m * (T (k + 3) x) ^ a) / (T (k + 3) x) ^ b
          ≤ ‖A m x‖ * ((T (k + 2) x) ^ m * (T (k + 3) x) ^ a) /
              (T (k + 2) x * ((T (k + 2) x) ^ m * (T (k + 3) x) ^ a)) :=
            div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) hnum_pos.le)
              (mul_pos hT2_pos hnum_pos) hden_le
        _ = ‖A m x‖ / T (k + 2) x := mul_div_mul_right _ _ hnum_pos.ne'
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [hg_eq x hx, Finset.sum_mul, finset_sum_div]

/-! ## Section 4: All-Height Jet Expansion & Inhomogeneous Non-Holonomicity (`h ≥ 3`) -/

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

/-- Recursive jet coefficient functions `realJetCoeff k n m : ℝ → ℝ` (`0 ≤ m ≤ n`) such that
`iteratedDeriv n (T (k + 3)) x = ∑_{m=0}^n realJetCoeff k n m x * (T (k + 2) x)^m * T (k + 3) x`
for all `x > 0`. -/
noncomputable def realJetCoeff (k : ℕ) : ℕ → ℕ → (ℝ → ℝ)
  | 0, 0 => fun _ => 1
  | 0, _ + 1 => fun _ => 0
  | n + 1, 0 => deriv (realJetCoeff k n 0)
  | n + 1, m + 1 => fun x =>
      deriv (realJetCoeff k n (m + 1)) x +
        ((m + 1 : ℕ) : ℝ) * B (k + 1) x * T (k + 1) x * realJetCoeff k n (m + 1) x +
        B (k + 2) x * realJetCoeff k n m x

/-- `realJetCoeff k n m = 0` identically whenever `n < m`. -/
theorem realJetCoeff_eq_zero_of_gt (k : ℕ) :
    ∀ (n m : ℕ), n < m → realJetCoeff k n m = fun _ => 0
  | 0, 0, h => (lt_irrefl 0 h).elim
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => (Nat.not_lt_zero (n + 1) h).elim
  | n + 1, m + 1, h => by
    have hnm : n < m := Nat.lt_of_succ_lt_succ h
    have hnm1 : n < m + 1 := Nat.lt_trans hnm (Nat.lt_succ_self m)
    funext x
    simp [realJetCoeff, realJetCoeff_eq_zero_of_gt k n (m + 1) hnm1,
      realJetCoeff_eq_zero_of_gt k n m hnm]

/-- On the diagonal `m = n`, `realJetCoeff k n n x = (B (k + 2) x) ^ n`. -/
theorem realJetCoeff_diag (k : ℕ) :
    ∀ (n : ℕ) (x : ℝ), realJetCoeff k n n x = (B (k + 2) x) ^ n
  | 0, _ => rfl
  | n + 1, x => by
    have hgt : realJetCoeff k n (n + 1) = fun _ => 0 :=
      realJetCoeff_eq_zero_of_gt k n (n + 1) (Nat.lt_succ_self n)
    simp [realJetCoeff, hgt, realJetCoeff_diag k n x, pow_succ']

/-- Every jet coefficient `realJetCoeff k n m` belongs to `IsRealTetPoly k`. -/
theorem isRealTetPoly_realJetCoeff (k : ℕ) :
    ∀ (n m : ℕ), IsRealTetPoly k (realJetCoeff k n m)
  | 0, 0 => IsRealTetPoly.const k 1
  | 0, _ + 1 => IsRealTetPoly.zero k
  | n + 1, 0 => (isRealTetPoly_realJetCoeff k n 0).hasDerivAt_and_deriv.2
  | n + 1, m + 1 => by
    have ih1 := isRealTetPoly_realJetCoeff k n (m + 1)
    have ih0 := isRealTetPoly_realJetCoeff k n m
    have hterm1 : IsRealTetPoly k (deriv (realJetCoeff k n (m + 1))) :=
      ih1.hasDerivAt_and_deriv.2
    have hterm2 : IsRealTetPoly k (fun x =>
        ((m + 1 : ℕ) : ℝ) * B (k + 1) x * T (k + 1) x * realJetCoeff k n (m + 1) x) := by
      have h1 := (IsRealTetPoly.const k ((m + 1 : ℕ) : ℝ)).mul (IsRealTetPoly.B_succ_mem k)
      have h2 := h1.mul (IsRealTetPoly.T_succ_mem k)
      exact (h2.mul ih1).congr_Ioi fun x _ => by ring
    have hterm3 : IsRealTetPoly k (fun x => B (k + 2) x * realJetCoeff k n m x) :=
      (IsRealTetPoly.B_succ_succ_mem k).mul ih0
    exact ((hterm1.add hterm2).add hterm3).congr_Ioi fun x _ => by
      dsimp [realJetCoeff]

theorem hasDerivAt_realJetCoeff (k n m : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (realJetCoeff k n m) (deriv (realJetCoeff k n m) x) x :=
  (isRealTetPoly_realJetCoeff k n m).hasDerivAt_and_deriv.1 x hx

theorem hasDerivAt_realJetCoeff_term (k n m : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => realJetCoeff k n m y * (T (k + 2) y) ^ m * T (k + 3) y)
      (((deriv (realJetCoeff k n m) x +
            (m : ℝ) * B (k + 1) x * T (k + 1) x * realJetCoeff k n m x) *
          (T (k + 2) x) ^ m +
        (B (k + 2) x * realJetCoeff k n m x) * (T (k + 2) x) ^ (m + 1)) *
          T (k + 3) x) x := by
  have h1 :=
    ((hasDerivAt_realJetCoeff k n m hx).mul (hasDerivAt_T_succ_pow (k + 1) m hx)).mul
      (hasDerivAt_T_succ (k + 2) hx)
  convert h1 using 1
  dsimp only [Pi.mul_apply]
  rw [pow_succ]
  ring

/-- Exact jet expansion of the `n`-th derivative of `T (k + 3)` on `(0, ∞)` for every `k, n : ℕ`. -/
theorem iteratedDeriv_T_add_three_eq_sum (k n : ℕ) :
    ∀ x : ℝ, 0 < x →
      iteratedDeriv n (T (k + 3)) x =
        ∑ m ∈ Finset.range (n + 1),
          realJetCoeff k n m x * (T (k + 2) x) ^ m * T (k + 3) x := by
  induction n with
  | zero =>
    intro x _
    simp [iteratedDeriv_zero, realJetCoeff]
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have hsum : HasDerivAt
        (fun y : ℝ => ∑ m ∈ Finset.range (n + 1),
          realJetCoeff k n m y * (T (k + 2) y) ^ m * T (k + 3) y)
        (∑ m ∈ Finset.range (n + 1),
          (((deriv (realJetCoeff k n m) x +
                (m : ℝ) * B (k + 1) x * T (k + 1) x * realJetCoeff k n m x) *
              (T (k + 2) x) ^ m +
            (B (k + 2) x * realJetCoeff k n m x) * (T (k + 2) x) ^ (m + 1)) *
              T (k + 3) x)) x :=
      HasDerivAt.fun_sum fun m _ => hasDerivAt_realJetCoeff_term k n m hx
    have hcongr : HasDerivAt (iteratedDeriv n (T (k + 3)))
        (∑ m ∈ Finset.range (n + 1),
          (((deriv (realJetCoeff k n m) x +
                (m : ℝ) * B (k + 1) x * T (k + 1) x * realJetCoeff k n m x) *
              (T (k + 2) x) ^ m +
            (B (k + 2) x * realJetCoeff k n m x) * (T (k + 2) x) ^ (m + 1)) *
              T (k + 3) x)) x := by
      refine hsum.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hx] with y hy
      exact ih y hy
    rw [hcongr.deriv]
    let a : ℕ → ℝ := fun m =>
      (deriv (realJetCoeff k n m) x +
          (m : ℝ) * B (k + 1) x * T (k + 1) x * realJetCoeff k n m x) *
        (T (k + 2) x) ^ m * T (k + 3) x
    let b : ℕ → ℝ := fun m =>
      (B (k + 2) x * realJetCoeff k n m x) * (T (k + 2) x) ^ (m + 1) * T (k + 3) x
    have hsplit : (∑ m ∈ Finset.range (n + 1),
        (((deriv (realJetCoeff k n m) x +
              (m : ℝ) * B (k + 1) x * T (k + 1) x * realJetCoeff k n m x) *
            (T (k + 2) x) ^ m +
          (B (k + 2) x * realJetCoeff k n m x) * (T (k + 2) x) ^ (m + 1)) *
            T (k + 3) x)) =
        ∑ m ∈ Finset.range (n + 1), (a m + b m) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp [a, b]
      ring
    have ha_zero : a (n + 1) = 0 := by
      dsimp [a]
      rw [realJetCoeff_eq_zero_of_gt k n (n + 1) (Nat.lt_succ_self n)]
      simp
    rw [hsplit]
    refine sum_range_step_reindex n a b
      (fun m => realJetCoeff k (n + 1) m x * (T (k + 2) x) ^ m * T (k + 3) x)
      ha_zero ?_ (fun m => ?_)
    · dsimp [a, realJetCoeff]
      simp
    · dsimp [a, b, realJetCoeff]
      ring

/-- **Leading-Term Jet Decomposition for `T (k + 3)` on `(0, ∞)`:**
`iteratedDeriv n (T (k + 3)) x = ((B (k + 2) x)^n * (T (k + 2) x)^n + lower) * T (k + 3) x`. -/
theorem iteratedDeriv_T_add_three_eq_lead_add_lower (k n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv n (T (k + 3)) x =
      ((B (k + 2) x) ^ n * (T (k + 2) x) ^ n +
        ∑ m ∈ Finset.range n, realJetCoeff k n m x * (T (k + 2) x) ^ m) *
        T (k + 3) x := by
  rw [iteratedDeriv_T_add_three_eq_sum k n x hx, Finset.sum_range_succ,
    realJetCoeff_diag, ← Finset.sum_mul]
  ring

theorem tendsto_poly_mul_iteratedDeriv_T_div_of_lt (k : ℕ) (Q : Polynomial ℝ)
    {n r : ℕ} (hnr : n < r) :
    Tendsto (fun x : ℝ =>
        Q.eval x * iteratedDeriv n (T (k + 3)) x /
          ((T (k + 2) x) ^ r * T (k + 3) x))
      atTop (nhds 0) := by
  have hsum : Tendsto (fun x : ℝ =>
      ∑ m ∈ Finset.range (n + 1),
        (Q.eval x * realJetCoeff k n m x) * (T (k + 2) x) ^ m /
          (T (k + 2) x) ^ r) atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun m hm => ?_
    have hmr : m < r := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hnr
    exact ((isRealTetPoly_realJetCoeff k n m).poly_mul Q).tendsto_mul_T_pow_div_T_pow_atTop hmr
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [iteratedDeriv_T_add_three_eq_sum k n x hx, ← Finset.sum_mul, ← mul_assoc,
    mul_div_mul_right _ _ (T_ne_zero hx (k + 3)), Finset.mul_sum, finset_sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

theorem tendsto_poly_mul_iteratedDeriv_T_sub_lead_div (k : ℕ) (Q : Polynomial ℝ) (r : ℕ) :
    Tendsto (fun x : ℝ =>
      Q.eval x * iteratedDeriv r (T (k + 3)) x /
          ((T (k + 2) x) ^ r * T (k + 3) x) -
        Q.eval x * (B (k + 2) x) ^ r) atTop (nhds 0) := by
  have hsum : Tendsto (fun x : ℝ =>
      ∑ m ∈ Finset.range r,
        (Q.eval x * realJetCoeff k r m x) * (T (k + 2) x) ^ m /
          (T (k + 2) x) ^ r) atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun m hm => ?_
    exact ((isRealTetPoly_realJetCoeff k r m).poly_mul Q).tendsto_mul_T_pow_div_T_pow_atTop
      (Finset.mem_range.mp hm)
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hT2_ne : (T (k + 2) x) ^ r ≠ 0 := (pow_pos (T_pos hx (k + 2)) r).ne'
  rw [iteratedDeriv_T_add_three_eq_lead_add_lower k r hx, ← mul_assoc,
    mul_div_mul_right _ _ (T_ne_zero hx (k + 3)), mul_add, add_div,
    ← mul_assoc, mul_div_cancel_right₀ _ hT2_ne, add_sub_cancel_left,
    Finset.mul_sum, finset_sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

theorem tendsto_poly_div_T_pow_mul_T_atTop (k : ℕ) (Q : Polynomial ℝ) (r : ℕ) :
    Tendsto (fun x : ℝ => Q.eval x / ((T (k + 2) x) ^ r * T (k + 3) x))
      atTop (nhds 0) := by
  have hdom : Tendsto (fun x : ℝ => ‖Q.eval x / Real.exp x‖) atTop (nhds 0) :=
    (tendsto_poly_div_exp_atTop Q).norm
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have hexp1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hx1 : 1 < x := lt_of_lt_of_le hexp1 hx
  have hx0 : 0 < x := lt_trans zero_lt_one hx1
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hT2_ge_one : 1 ≤ T (k + 2) x := one_le_T hx1 (k + 2)
  have hT2_pow_ge_one : 1 ≤ (T (k + 2) x) ^ r := one_le_pow₀ hT2_ge_one
  have hexp_le_T3 : Real.exp x ≤ T (k + 3) x := exp_le_T_add_two (k + 1) hx
  have hexp_le_den : Real.exp x ≤ (T (k + 2) x) ^ r * T (k + 3) x :=
    le_trans hexp_le_T3 (le_mul_of_one_le_left (T_pos hx0 (k + 3)).le hT2_pow_ge_one)
  have hden_pos : 0 < (T (k + 2) x) ^ r * T (k + 3) x :=
    mul_pos (pow_pos (T_pos hx0 (k + 2)) r) (T_pos hx0 (k + 3))
  rw [norm_div, norm_div, Real.norm_of_nonneg hden_pos.le, Real.norm_of_nonneg hexp_pos.le]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hexp_pos hexp_le_den

theorem last_coeff_eq_zero_of_T_add_three_inhom_ode_eventually (k r : ℕ)
    (P : Fin (r + 1) → Polynomial ℝ) (Q : Polynomial ℝ)
    (hode : ∀ᶠ x in atTop,
      ∑ j : Fin (r + 1), (P j).eval x * iteratedDeriv (j : ℕ) (T (k + 3)) x = Q.eval x) :
    P (Fin.last r) = 0 := by
  have hlow_sum : Tendsto (fun x : ℝ =>
      ∑ j : Fin r, (P j.castSucc).eval x * iteratedDeriv (j : ℕ) (T (k + 3)) x /
        ((T (k + 2) x) ^ r * T (k + 3) x)) atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun j _ => ?_
    exact tendsto_poly_mul_iteratedDeriv_T_div_of_lt k (P j.castSucc) j.2
  have hlast_rem := tendsto_poly_mul_iteratedDeriv_T_sub_lead_div k (P (Fin.last r)) r
  have hQ_tend := tendsto_poly_div_T_pow_mul_T_atTop k Q r
  have hcomb : Tendsto (fun x : ℝ =>
      (∑ j : Fin r, (P j.castSucc).eval x * iteratedDeriv (j : ℕ) (T (k + 3)) x /
        ((T (k + 2) x) ^ r * T (k + 3) x)) +
      ((P (Fin.last r)).eval x * iteratedDeriv r (T (k + 3)) x /
          ((T (k + 2) x) ^ r * T (k + 3) x) -
        (P (Fin.last r)).eval x * (B (k + 2) x) ^ r) -
      Q.eval x / ((T (k + 2) x) ^ r * T (k + 3) x)) atTop (nhds 0) := by
    simpa using (hlow_sum.add hlast_rem).sub hQ_tend
  have hlead_tend : Tendsto (fun x : ℝ => (P (Fin.last r)).eval x * (B (k + 2) x) ^ r)
      atTop (nhds 0) := by
    have hneg := hcomb.neg
    rw [neg_zero] at hneg
    refine hneg.congr' ?_
    filter_upwards [hode] with x hx
    have htot : (∑ j : Fin r, (P j.castSucc).eval x * iteratedDeriv (j : ℕ) (T (k + 3)) x /
          ((T (k + 2) x) ^ r * T (k + 3) x)) +
        (P (Fin.last r)).eval x * iteratedDeriv r (T (k + 3)) x /
          ((T (k + 2) x) ^ r * T (k + 3) x) =
        Q.eval x / ((T (k + 2) x) ^ r * T (k + 3) x) := by
      rw [← finset_sum_div, ← add_div]
      have hsplit := Fin.sum_univ_castSucc
        (fun j : Fin (r + 1) => (P j).eval x * iteratedDeriv (j : ℕ) (T (k + 3)) x)
      simp only [Fin.val_castSucc, Fin.val_last] at hsplit
      rw [← hsplit, hx]
    linarith
  have hP_tend : Tendsto (fun x : ℝ => (P (Fin.last r)).eval x) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hlead_tend.norm
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hB : 1 ≤ (B (k + 2) x) ^ r := one_le_pow₀ (one_le_B_add_two k hx)
    have hB0 : 0 ≤ (B (k + 2) x) ^ r := le_trans zero_le_one hB
    rw [norm_mul, Real.norm_of_nonneg hB0]
    exact le_mul_of_one_le_right (norm_nonneg _) hB
  exact poly_eq_zero_of_tendsto_zero (P (Fin.last r)) hP_tend

theorem not_holonomic_T_add_three_inhom_eventually (k r : ℕ)
    (P : Fin (r + 1) → Polynomial ℝ) (Q : Polynomial ℝ)
    (hode : ∀ᶠ x in atTop,
      ∑ j : Fin (r + 1), (P j).eval x * iteratedDeriv (j : ℕ) (T (k + 3)) x = Q.eval x) :
    (∀ j : Fin (r + 1), P j = 0) ∧ Q = 0 := by
  have hP : ∀ j : Fin (r + 1), P j = 0 := by
    induction r with
    | zero =>
      intro j
      have hj : j = Fin.last 0 := Fin.ext (by omega)
      rw [hj]
      exact last_coeff_eq_zero_of_T_add_three_inhom_ode_eventually k 0 P Q hode
    | succ r ih =>
      have hlast : P (Fin.last (r + 1)) = 0 :=
        last_coeff_eq_zero_of_T_add_three_inhom_ode_eventually k (r + 1) P Q hode
      have hode' : ∀ᶠ x in atTop,
          ∑ j : Fin (r + 1), (P j.castSucc).eval x * iteratedDeriv (j : ℕ) (T (k + 3)) x =
            Q.eval x := by
        filter_upwards [hode] with x hx
        rw [Fin.sum_univ_castSucc] at hx
        simp only [Fin.val_castSucc, hlast, Polynomial.eval_zero, zero_mul, add_zero] at hx
        exact hx
      have hprev := ih (fun j => P j.castSucc) hode'
      intro j
      refine Fin.lastCases hlast hprev j
  refine ⟨hP, ?_⟩
  have hQ_zero : ∀ᶠ x in atTop, Q.eval x = 0 := by
    filter_upwards [hode] with x hx
    simp [hP] at hx
    exact hx.symm
  exact poly_eq_zero_of_tendsto_zero Q (tendsto_const_nhds.congr' (hQ_zero.mono fun _ hx => hx.symm))

/-- Unconditional inhomogeneous non-holonomicity for `h ≥ 3` eventually as `x → +∞`. -/
theorem not_holonomic_real_tetration_ge_three_inhom_eventually :
    ∀ h ≥ 3, ∀ (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ) (Q : Polynomial ℝ),
      (∀ᶠ x in atTop, ∑ j : Fin (r + 1),
        (P j).eval x * iteratedDeriv (j : ℕ) (fun y => PiTower.tetration y h) x = Q.eval x) →
        (∀ j : Fin (r + 1), P j = 0) ∧ Q = 0 := by
  intro h hh r P Q hode
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
  exact not_holonomic_T_add_three_inhom_eventually k r P Q hode

/-- **Unconditional Inhomogeneous Non-Holonomicity of Real Tetration (`h ≥ 3` on `Set.Ioi (1 : ℝ)`):**
For every height `h ≥ 3`, `x ↦ PiTower.tetration x h` satisfies no nontrivial homogeneous or
inhomogeneous linear ODE over `ℝ[X]` on `(1, ∞)`. -/
theorem not_holonomic_real_tetration_ge_three_inhom :
    ∀ h ≥ 3, ∀ (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ) (Q : Polynomial ℝ),
      (∀ x ∈ Set.Ioi (1 : ℝ), ∑ j : Fin (r + 1),
        (P j).eval x * iteratedDeriv (j : ℕ) (fun y => PiTower.tetration y h) x = Q.eval x) →
        (∀ j : Fin (r + 1), P j = 0) ∧ Q = 0 := by
  intro h hh r P Q hode
  refine not_holonomic_real_tetration_ge_three_inhom_eventually h hh r P Q ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact hode x hx

/-! ## Section 5: Height `h = 2` (`x ↦ x ^ x`) Non-Holonomicity on `(1, ∞)` -/

theorem hasDerivAt_poly_eval_inv (p : Polynomial ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => p.eval (y⁻¹))
      ((-Polynomial.X ^ 2 * p.derivative).eval (x⁻¹)) x := by
  have hcomp : HasDerivAt (fun y : ℝ => p.eval (y⁻¹))
      (p.derivative.eval (x⁻¹) * -(x ^ 2)⁻¹) x :=
    (p.hasDerivAt (x⁻¹)).comp x (hasDerivAt_inv hx.ne')
  convert hcomp using 1
  rw [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_X, inv_pow]
  ring

theorem hasDerivAt_log_add_one_pow (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (Real.log y + 1) ^ k)
      ((k : ℝ) * x⁻¹ * (Real.log x + 1) ^ (k - 1)) x := by
  have hlog1 : HasDerivAt (fun y : ℝ => Real.log y + 1) (x⁻¹) x := by
    simpa using (Real.hasDerivAt_log hx.ne').add_const (1 : ℝ)
  have hpow := hlog1.pow k
  convert hpow using 1
  ring

/-- Inductive class of subleading logarithmic-inverse-polynomial remainders of degree `< n`
in `Real.log x + 1` with coefficients in `ℝ[x⁻¹]`. -/
inductive IsSubleadingLogInvPoly (n : ℕ) : (ℝ → ℝ) → Prop
  | zero : IsSubleadingLogInvPoly n (fun _ => 0)
  | term (p : Polynomial ℝ) (k : ℕ) (hk : k < n) :
      IsSubleadingLogInvPoly n (fun x => p.eval (x⁻¹) * (Real.log x + 1) ^ k)
  | add {f g : ℝ → ℝ} :
      IsSubleadingLogInvPoly n f → IsSubleadingLogInvPoly n g →
      IsSubleadingLogInvPoly n (fun x => f x + g x)

theorem IsSubleadingLogInvPoly.mono {n m : ℕ} {f : ℝ → ℝ}
    (hf : IsSubleadingLogInvPoly n f) (hnm : n ≤ m) :
    IsSubleadingLogInvPoly m f := by
  induction hf with
  | zero => exact .zero
  | term p k hk => exact .term p k (lt_of_lt_of_le hk hnm)
  | add _ _ ih1 ih2 => exact .add ih1 ih2

theorem IsSubleadingLogInvPoly.mul_log_add_one {n : ℕ} {f : ℝ → ℝ}
    (hf : IsSubleadingLogInvPoly n f) :
    IsSubleadingLogInvPoly (n + 1) (fun x => f x * (Real.log x + 1)) := by
  induction hf with
  | zero =>
    have h0 : (fun x : ℝ => (0 : ℝ) * (Real.log x + 1)) = fun _ => 0 := by
      ext x; ring
    rw [h0]
    exact .zero
  | term p k hk =>
    have hterm :
        (fun x : ℝ => p.eval (x⁻¹) * (Real.log x + 1) ^ k * (Real.log x + 1)) =
        fun x : ℝ => p.eval (x⁻¹) * (Real.log x + 1) ^ (k + 1) := by
      ext x; rw [pow_succ, mul_assoc]
    rw [hterm]
    exact .term p (k + 1) (Nat.succ_lt_succ hk)
  | @add f1 f2 _ _ ih1 ih2 =>
    have hadd :
        (fun x : ℝ => (f1 x + f2 x) * (Real.log x + 1)) =
        fun x : ℝ => f1 x * (Real.log x + 1) + f2 x * (Real.log x + 1) := by
      ext x; exact add_mul _ _ _
    rw [hadd]
    exact .add ih1 ih2

theorem IsSubleadingLogInvPoly.exists_hasDerivAt {n : ℕ} {f : ℝ → ℝ}
    (hf : IsSubleadingLogInvPoly n f) :
    ∃ f' : ℝ → ℝ, IsSubleadingLogInvPoly n f' ∧ ∀ x > 0, HasDerivAt f (f' x) x := by
  induction hf with
  | zero =>
    refine ⟨fun _ => 0, .zero, fun x _ => hasDerivAt_const x 0⟩
  | term p k hk =>
    cases k with
    | zero =>
      refine ⟨fun x => (-Polynomial.X ^ 2 * p.derivative).eval (x⁻¹) * (Real.log x + 1) ^ 0,
        .term (-Polynomial.X ^ 2 * p.derivative) 0 hk, fun x hx => ?_⟩
      have h1 := (hasDerivAt_poly_eval_inv p hx).mul_const ((Real.log x + 1) ^ 0)
      simpa using h1
    | succ k =>
      let p1 : Polynomial ℝ := -Polynomial.X ^ 2 * p.derivative
      let p2 : Polynomial ℝ := Polynomial.C ((k + 1 : ℕ) : ℝ) * Polynomial.X * p
      refine ⟨fun x => p1.eval (x⁻¹) * (Real.log x + 1) ^ (k + 1) +
          p2.eval (x⁻¹) * (Real.log x + 1) ^ k,
        .add (.term p1 (k + 1) hk) (.term p2 k (Nat.lt_of_succ_lt hk)), fun x hx => ?_⟩
      have h1 := hasDerivAt_poly_eval_inv p hx
      have h2 := hasDerivAt_log_add_one_pow (k + 1) hx
      have hmul := h1.mul h2
      convert hmul using 1
      dsimp [p1, p2]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
  | add _ _ ih1 ih2 =>
    rcases ih1 with ⟨f1', hf1', hderiv1⟩
    rcases ih2 with ⟨f2', hf2', hderiv2⟩
    refine ⟨fun x => f1' x + f2' x, .add hf1' hf2', fun x hx => (hderiv1 x hx).add (hderiv2 x hx)⟩

theorem tendsto_log_add_one_div_log :
    Tendsto (fun x : ℝ => (Real.log x + 1) / Real.log x) atTop (nhds 1) := by
  have hinv : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have h1 : Tendsto (fun x : ℝ => 1 + (Real.log x)⁻¹) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add hinv
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  rw [add_div, div_self hlog, one_div]

theorem IsSubleadingLogInvPoly.tendsto_div_log_pow_zero {n : ℕ} {f : ℝ → ℝ}
    (hf : IsSubleadingLogInvPoly n f) :
    Tendsto (fun x : ℝ => f x / (Real.log x) ^ n) atTop (nhds 0) := by
  induction hf with
  | zero =>
    have h0 : (fun x : ℝ => (0 : ℝ) / (Real.log x) ^ n) = fun _ => 0 := by
      ext x; simp
    rw [h0]
    exact tendsto_const_nhds
  | term p k hk =>
    have hp : Tendsto (fun x : ℝ => p.eval (x⁻¹)) atTop (nhds (p.eval 0)) :=
      (p.continuous.tendsto 0).comp tendsto_inv_atTop_zero
    have hrat : Tendsto (fun x : ℝ => ((Real.log x + 1) / Real.log x) ^ k) atTop (nhds (1 ^ k)) :=
      tendsto_log_add_one_div_log.pow k
    have hlog_pow : Tendsto (fun x : ℝ => ((Real.log x) ^ (n - k))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hk)).comp Real.tendsto_log_atTop)
    have hprod := (hp.mul hrat).mul hlog_pow
    rw [one_pow, mul_one, mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    have hpow_split : (Real.log x) ^ n = (Real.log x) ^ k * (Real.log x) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk.le]
    rw [div_pow, hpow_split]
    field_simp [hlog]
  | add _ _ ih1 ih2 =>
    have hsum := ih1.add ih2
    rw [add_zero] at hsum
    refine hsum.congr fun x => ?_
    rw [← add_div]

/-- Inductive `n`-th derivative expansion for `T 2` (`x ↦ x ^ x`) on `(0, ∞)`. -/
theorem exists_iteratedDeriv_T_two_subleading (n : ℕ) :
    ∃ R : ℝ → ℝ, IsSubleadingLogInvPoly n R ∧
      ∀ x > 0, iteratedDeriv n (T 2) x = ((Real.log x + 1) ^ n + R x) * T 2 x := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, .zero, fun x _ => ?_⟩
    simp [iteratedDeriv_zero]
  | succ n ih =>
    rcases ih with ⟨R, hR_sub, hR_eq⟩
    rcases hR_sub.exists_hasDerivAt with ⟨R', hR'_sub, hR'_deriv⟩
    let Lderiv : ℝ → ℝ :=
      fun x => (Polynomial.C (n : ℝ) * Polynomial.X).eval (x⁻¹) * (Real.log x + 1) ^ (n - 1)
    have hLderiv_sub : IsSubleadingLogInvPoly (n + 1) Lderiv := by
      refine .term (Polynomial.C (n : ℝ) * Polynomial.X) (n - 1) ?_
      omega
    have hLderiv_hasDeriv : ∀ x > 0,
        HasDerivAt (fun y : ℝ => (Real.log y + 1) ^ n) (Lderiv x) x := by
      intro x hx
      have h := hasDerivAt_log_add_one_pow n hx
      convert h using 1
      dsimp [Lderiv]
      simp [Polynomial.eval_mul, Polynomial.eval_X]
    let R_next : ℝ → ℝ := fun x => (Lderiv x + R' x) + R x * (Real.log x + 1)
    have hR_next_sub : IsSubleadingLogInvPoly (n + 1) R_next :=
      .add (.add hLderiv_sub (hR'_sub.mono (Nat.le_succ n))) hR_sub.mul_log_add_one
    refine ⟨R_next, hR_next_sub, fun x hx => ?_⟩
    rw [iteratedDeriv_succ]
    have hA_deriv : HasDerivAt (fun y : ℝ => (Real.log y + 1) ^ n + R y)
        (Lderiv x + R' x) x :=
      (hLderiv_hasDeriv x hx).add (hR'_deriv x hx)
    have hprod_deriv : HasDerivAt (fun y : ℝ => ((Real.log y + 1) ^ n + R y) * T 2 y)
        (((Real.log x + 1) ^ (n + 1) + R_next x) * T 2 x) x := by
      have hm := hA_deriv.mul (hasDerivAt_T_two hx)
      convert hm using 1
      dsimp [R_next]
      rw [pow_succ]
      ring
    have hcongr : HasDerivAt (iteratedDeriv n (T 2))
        (((Real.log x + 1) ^ (n + 1) + R_next x) * T 2 x) x := by
      refine hprod_deriv.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hx] with y hy
      exact hR_eq y hy
    exact hcongr.deriv

theorem tendsto_iteratedDeriv_T_two_div_log_pow_mul_T_two (n : ℕ) :
    Tendsto (fun x : ℝ => iteratedDeriv n (T 2) x / ((Real.log x) ^ n * T 2 x))
      atTop (nhds 1) := by
  rcases exists_iteratedDeriv_T_two_subleading n with ⟨R, hR_sub, hR_eq⟩
  have hR_tendsto := hR_sub.tendsto_div_log_pow_zero
  have hmain : Tendsto (fun x : ℝ => ((Real.log x + 1) / Real.log x) ^ n + R x / (Real.log x) ^ n)
      atTop (nhds (1 ^ n + 0)) :=
    (tendsto_log_add_one_div_log.pow n).add hR_tendsto
  rw [one_pow, add_zero] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hT2 : T 2 x ≠ 0 := T_ne_zero hx0 2
  rw [hR_eq x hx0, mul_div_mul_right _ _ hT2, div_pow, add_div]

theorem tendsto_poly_eval_div_pow_natDegree (Q : Polynomial ℝ) :
    Tendsto (fun x : ℝ => Q.eval x / x ^ Q.natDegree) atTop (nhds Q.leadingCoeff) := by
  let D := Q.natDegree
  have hlow : ∀ k ∈ Finset.range D,
      Tendsto (fun x : ℝ => Q.coeff k * x ^ k / x ^ D) atTop (nhds 0) := by
    intro k hk
    have hkD : k < D := Finset.mem_range.mp hk
    have hinv : Tendsto (fun x : ℝ => (x ^ (D - k))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hkD))
    have hmul := hinv.const_mul (Q.coeff k)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx_ne : x ≠ 0 := hx.ne'
    have hpow : x ^ D = x ^ k * x ^ (D - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkD.le]
    rw [hpow]
    field_simp [hx_ne]
  have hsum := (tendsto_finset_sum_zero_atTop (Finset.range D) _ hlow).add
    (tendsto_const_nhds (x := Q.leadingCoeff))
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hx_ne : x ≠ 0 := hx.ne'
  have hpow_ne : x ^ D ≠ 0 := pow_ne_zero D hx_ne
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_div, finset_sum_div,
    Polynomial.coeff_natDegree, mul_div_cancel_right₀ _ hpow_ne]

/-- Unconditional inhomogeneous non-holonomicity for `h = 2` (`x ↦ x ^ x`) eventually as `x → +∞`. -/
theorem not_holonomic_real_tetration_two_inhom_eventually (r : ℕ)
    (P : Fin (r + 1) → Polynomial ℝ) (Q : Polynomial ℝ)
    (hode : ∀ᶠ x in atTop,
      ∑ j : Fin (r + 1),
        (P j).eval x * iteratedDeriv (j : ℕ) (fun y => PiTower.tetration y 2) x = Q.eval x) :
    (∀ j : Fin (r + 1), P j = 0) ∧ Q = 0 := by
  have hP : ∀ j : Fin (r + 1), P j = 0 := by
    by_contra hnot
    simp only [not_forall] at hnot
    rcases hnot with ⟨j₀, hPj₀_ne⟩
    let S : Finset (Fin (r + 1)) := Finset.univ.filter (fun j => P j ≠ 0)
    have hj₀_S : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hPj₀_ne⟩
    have hS_nonempty : S.Nonempty := ⟨j₀, hj₀_S⟩
    let d_max : ℕ := S.sup (fun j => (P j).natDegree)
    obtain ⟨j₁, hj₁_S, hdeg₁⟩ := Finset.exists_mem_eq_sup S hS_nonempty (fun j => (P j).natDegree)
    let S_top : Finset (Fin (r + 1)) := S.filter (fun j => (P j).natDegree = d_max)
    have hj₁_top : j₁ ∈ S_top := Finset.mem_filter.mpr ⟨hj₁_S, hdeg₁.symm⟩
    have hS_top_nonempty : S_top.Nonempty := ⟨j₁, hj₁_top⟩
    let j_max : Fin (r + 1) := S_top.max' hS_top_nonempty
    have hj_max_top : j_max ∈ S_top := Finset.max'_mem S_top hS_top_nonempty
    have hj_max_S : j_max ∈ S := (Finset.mem_filter.mp hj_max_top).1
    have hdeg_jmax : (P j_max).natDegree = d_max := (Finset.mem_filter.mp hj_max_top).2
    have hP_jmax_ne : P j_max ≠ 0 := (Finset.mem_filter.mp hj_max_S).2
    let W : ℝ → ℝ := fun x => x ^ d_max * (Real.log x) ^ (j_max : ℕ) * T 2 x
    let term : Fin (r + 1) → ℝ → ℝ :=
      fun j x => (P j).eval x * iteratedDeriv (j : ℕ) (T 2) x / W x
    have hterm_jmax : Tendsto (term j_max) atTop (nhds (P j_max).leadingCoeff) := by
      have h1 := tendsto_poly_eval_div_pow_natDegree (P j_max)
      rw [hdeg_jmax] at h1
      have h2 := tendsto_iteratedDeriv_T_two_div_log_pow_mul_T_two (j_max : ℕ)
      have hmul := h1.mul h2
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _
      dsimp [term, W]
      ring
    have hterm_other : ∀ j ∈ Finset.univ.erase j_max, Tendsto (term j) atTop (nhds 0) := by
      intro j hj_erase
      have hj_ne : j ≠ j_max := (Finset.mem_erase.mp hj_erase).1
      by_cases hPj : P j = 0
      · have h0 : term j = fun _ => 0 := by
          ext x; simp [term, hPj]
        rw [h0]
        exact tendsto_const_nhds
      · have hj_S : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hPj⟩
        by_cases hdeg_eq : (P j).natDegree = d_max
        · have hj_top : j ∈ S_top := Finset.mem_filter.mpr ⟨hj_S, hdeg_eq⟩
          have hj_le : j ≤ j_max := Finset.le_max' S_top j hj_top
          have hj_lt : (j : ℕ) < (j_max : ℕ) := show j < j_max from lt_of_le_of_ne hj_le hj_ne
          have h1 := tendsto_poly_eval_div_pow_natDegree (P j)
          rw [hdeg_eq] at h1
          have h2 := tendsto_iteratedDeriv_T_two_div_log_pow_mul_T_two (j : ℕ)
          have h3 : Tendsto (fun x : ℝ => ((Real.log x) ^ ((j_max : ℕ) - (j : ℕ)))⁻¹)
              atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp
              ((tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hj_lt)).comp Real.tendsto_log_atTop)
          have hmul := (h1.mul h2).mul h3
          rw [mul_one, mul_zero] at hmul
          refine hmul.congr' ?_
          filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
          have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
          have hpow : (Real.log x) ^ (j_max : ℕ) =
              (Real.log x) ^ (j : ℕ) * (Real.log x) ^ ((j_max : ℕ) - (j : ℕ)) := by
            rw [← pow_add, Nat.add_sub_of_le hj_lt.le]
          dsimp [term, W]
          rw [hpow]
          field_simp [hlog]
        · have hdeg_le' : (P j).natDegree ≤ d_max :=
            Finset.le_sup (f := fun k => (P k).natDegree) hj_S
          have hdeg_lt : (P j).natDegree < d_max := lt_of_le_of_ne hdeg_le' hdeg_eq
          have h1 := tendsto_poly_eval_div_pow_natDegree (P j)
          have h2 := tendsto_iteratedDeriv_T_two_div_log_pow_mul_T_two (j : ℕ)
          have h3 : Tendsto (fun x : ℝ =>
              (Real.log x) ^ (j : ℕ) /
                (x ^ (d_max - (P j).natDegree) * (Real.log x) ^ (j_max : ℕ)))
              atTop (nhds 0) := by
            refine squeeze_zero' ?_ ?_ (tendsto_log_pow_div_id (j : ℕ))
            · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
              have hx0 : 0 ≤ x := by linarith
              have hlog0 : 0 ≤ Real.log x := (Real.log_pos hx).le
              positivity
            · filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
              have hx1 : 1 ≤ x := le_trans (Real.one_le_exp zero_le_one) hx
              have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
              have hlog1 : 1 ≤ Real.log x := by
                rw [← Real.log_exp 1]
                exact Real.log_le_log (Real.exp_pos 1) hx
              have hpow_x : x ≤ x ^ (d_max - (P j).natDegree) := by
                simpa using pow_le_pow_right₀ hx1 (Nat.sub_pos_of_lt hdeg_lt)
              have hpow_log : 1 ≤ (Real.log x) ^ (j_max : ℕ) := one_le_pow₀ hlog1
              have hden : x ≤ x ^ (d_max - (P j).natDegree) * (Real.log x) ^ (j_max : ℕ) :=
                le_trans hpow_x (le_mul_of_one_le_right (by positivity) hpow_log)
              exact div_le_div_of_nonneg_left (pow_nonneg (by linarith) (j : ℕ)) hx_pos hden
          have hmul := (h1.mul h2).mul h3
          rw [mul_one, mul_zero] at hmul
          refine hmul.congr' ?_
          filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
          have hx_ne : x ≠ 0 := (lt_trans zero_lt_one hx).ne'
          have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
          have hpow_x : x ^ d_max = x ^ (P j).natDegree * x ^ (d_max - (P j).natDegree) := by
            rw [← pow_add, Nat.add_sub_of_le hdeg_lt.le]
          dsimp [term, W]
          rw [hpow_x]
          field_simp [hx_ne, hlog]
    have hsum_tendsto :
        Tendsto (fun x : ℝ => ∑ j : Fin (r + 1), term j x) atTop
          (nhds (P j_max).leadingCoeff) := by
      have hsplit := hterm_jmax.add
        (tendsto_finset_sum_zero_atTop (Finset.univ.erase j_max) term hterm_other)
      rw [add_zero] at hsplit
      refine hsplit.congr fun x => ?_
      exact Finset.add_sum_erase Finset.univ (fun j => term j x) (Finset.mem_univ j_max)
    have hQ_div_zero : Tendsto (fun x : ℝ => Q.eval x / W x) atTop (nhds 0) := by
      have hdom : Tendsto (fun x : ℝ => ‖Q.eval x / Real.exp x‖) atTop (nhds 0) :=
        (tendsto_poly_div_exp_atTop Q).norm
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
      have hx1 : 1 ≤ x := le_trans (Real.one_le_exp zero_le_one) hx
      have hexp_pos : 0 < Real.exp x := Real.exp_pos x
      have hlog1 : 1 ≤ Real.log x := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) hx
      have hpow_x : 1 ≤ x ^ d_max := one_le_pow₀ hx1
      have hpow_log : 1 ≤ (Real.log x) ^ (j_max : ℕ) := one_le_pow₀ hlog1
      have hpow_mul : 1 ≤ x ^ d_max * (Real.log x) ^ (j_max : ℕ) := by nlinarith
      have hexp_le_T2 : Real.exp x ≤ T 2 x := exp_le_T_add_two 0 hx
      have hW_ge : Real.exp x ≤ W x := by
        dsimp [W]
        exact le_trans hexp_le_T2 (le_mul_of_one_le_left (T_pos (lt_of_lt_of_le zero_lt_one hx1) 2).le hpow_mul)
      have hW_pos : 0 < W x := lt_of_lt_of_le hexp_pos hW_ge
      rw [norm_div, norm_div, Real.norm_of_nonneg hW_pos.le, Real.norm_of_nonneg hexp_pos.le]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hexp_pos hW_ge
    have hsum_zero : Tendsto (fun x : ℝ => ∑ j : Fin (r + 1), term j x) atTop (nhds 0) := by
      refine hQ_div_zero.congr' ?_
      filter_upwards [hode] with x hx
      dsimp [term]
      rw [← finset_sum_div]
      symm
      change (∑ j : Fin (r + 1),
        (P j).eval x * iteratedDeriv (j : ℕ) (fun y => PiTower.tetration y 2) x) / W x =
          Q.eval x / W x
      rw [hx]
    have hlead_zero : (P j_max).leadingCoeff = 0 :=
      tendsto_nhds_unique hsum_tendsto hsum_zero
    exact hP_jmax_ne (Polynomial.leadingCoeff_eq_zero.mp hlead_zero)
  refine ⟨hP, ?_⟩
  have hQ_zero : ∀ᶠ x in atTop, Q.eval x = 0 := by
    filter_upwards [hode] with x hx
    simp [hP] at hx
    exact hx.symm
  exact poly_eq_zero_of_tendsto_zero Q (tendsto_const_nhds.congr' (hQ_zero.mono fun _ hx => hx.symm))

/-- **Unconditional Inhomogeneous Non-Holonomicity of `x ↦ x ^ x` (`h = 2`) on `Set.Ioi (1 : ℝ)`:** -/
theorem not_holonomic_real_tetration_two_inhom (r : ℕ)
    (P : Fin (r + 1) → Polynomial ℝ) (Q : Polynomial ℝ)
    (hode : ∀ x ∈ Set.Ioi (1 : ℝ),
      ∑ j : Fin (r + 1),
        (P j).eval x * iteratedDeriv (j : ℕ) (fun y => PiTower.tetration y 2) x = Q.eval x) :
    (∀ j : Fin (r + 1), P j = 0) ∧ Q = 0 := by
  refine not_holonomic_real_tetration_two_inhom_eventually r P Q ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact hode x hx

/-! ## Section 6: Unified All-Height Non-Holonomicity (`h ≥ 2`) & Exact Phase Transition (`h ≤ 1`) -/

/-- Unconditional inhomogeneous non-holonomicity for EVERY height `h ≥ 2` eventually as `x → +∞`. -/
theorem not_holonomic_real_tetration_all_heights_inhom_eventually :
    ∀ h ≥ 2, ∀ (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ) (Q : Polynomial ℝ),
      (∀ᶠ x in atTop, ∑ j : Fin (r + 1),
        (P j).eval x * iteratedDeriv (j : ℕ) (fun y => PiTower.tetration y h) x = Q.eval x) →
        (∀ j : Fin (r + 1), P j = 0) ∧ Q = 0 := by
  intro h hh r P Q hode
  by_cases h2 : h = 2
  · subst h2
    exact not_holonomic_real_tetration_two_inhom_eventually r P Q hode
  · have hh3 : 3 ≤ h := by omega
    exact not_holonomic_real_tetration_ge_three_inhom_eventually h hh3 r P Q hode

/-- **Unconditional All-Height Inhomogeneous Non-Holonomicity on `Set.Ioi (1 : ℝ)` (`h ≥ 2`):**
For every height `h ≥ 2`, every differential order `r : ℕ`, and all polynomials
`P_0, ..., P_r, Q ∈ ℝ[X]`, if `∑_{j=0}^r P_j(x) (PiTower.tetration · h)^{(j)}(x) = Q(x)`
for all `x > 1`, then `∀ j, P_j = 0` and `Q = 0`. -/
theorem not_holonomic_real_tetration_all_heights_inhom :
    ∀ h ≥ 2, ∀ (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ) (Q : Polynomial ℝ),
      (∀ x ∈ Set.Ioi (1 : ℝ), ∑ j : Fin (r + 1),
        (P j).eval x * iteratedDeriv (j : ℕ) (fun y => PiTower.tetration y h) x = Q.eval x) →
        (∀ j : Fin (r + 1), P j = 0) ∧ Q = 0 := by
  intro h hh r P Q hode
  refine not_holonomic_real_tetration_all_heights_inhom_eventually h hh r P Q ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact hode x hx

/-- **Unconditional All-Height Homogeneous Non-Holonomicity on `Set.Ioi (1 : ℝ)` (`h ≥ 2`):**
For every height `h ≥ 2` and every differential order `r : ℕ`, any linear ODE
`∑_{j=0}^r P_j(x) (PiTower.tetration · h)^{(j)}(x) = 0` on `Set.Ioi (1 : ℝ)` forces `P_j = 0`
for all `j`. -/
theorem not_holonomic_real_tetration_all_heights :
    ∀ h ≥ 2, ∀ (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ),
      (∀ x ∈ Set.Ioi (1 : ℝ), ∑ j : Fin (r + 1),
        (P j).eval x * iteratedDeriv (j : ℕ) (fun y => PiTower.tetration y h) x = 0) →
        ∀ j : Fin (r + 1), P j = 0 := by
  intro h hh r P hode
  exact (not_holonomic_real_tetration_all_heights_inhom h hh r P 0 (by simpa using hode)).1

/-- Unconditional inhomogeneous non-holonomicity on any ray `Set.Ioi a` for every `h ≥ 2`. -/
theorem not_holonomic_real_tetration_all_heights_inhom_on_Ioi (a : ℝ) :
    ∀ h ≥ 2, ∀ (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ) (Q : Polynomial ℝ),
      (∀ x ∈ Set.Ioi a, ∑ j : Fin (r + 1),
        (P j).eval x * iteratedDeriv (j : ℕ) (fun y => PiTower.tetration y h) x = Q.eval x) →
        (∀ j : Fin (r + 1), P j = 0) ∧ Q = 0 := by
  intro h hh r P Q hode
  refine not_holonomic_real_tetration_all_heights_inhom_eventually h hh r P Q ?_
  filter_upwards [eventually_gt_atTop a] with x hx
  exact hode x hx

/-- Unconditional inhomogeneous non-holonomicity on any ray `Set.Ioi a` (`1 ≤ a`) for every `h ≥ 2`. -/
theorem not_holonomic_real_tetration_all_heights_inhom_on_ray (a : ℝ) (_ha : 1 ≤ a) :
    ∀ h ≥ 2, ∀ (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ) (Q : Polynomial ℝ),
      (∀ x ∈ Set.Ioi a, ∑ j : Fin (r + 1),
        (P j).eval x * iteratedDeriv (j : ℕ) (fun y => PiTower.tetration y h) x = Q.eval x) →
        (∀ j : Fin (r + 1), P j = 0) ∧ Q = 0 :=
  not_holonomic_real_tetration_all_heights_inhom_on_Ioi a

/-- Unconditional homogeneous non-holonomicity on any ray `Set.Ioi a` (`1 ≤ a`) for every `h ≥ 2`. -/
theorem not_holonomic_real_tetration_all_heights_on_ray (a : ℝ) (_ha : 1 ≤ a) :
    ∀ h ≥ 2, ∀ (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ),
      (∀ x ∈ Set.Ioi a, ∑ j : Fin (r + 1),
        (P j).eval x * iteratedDeriv (j : ℕ) (fun y => PiTower.tetration y h) x = 0) →
        ∀ j : Fin (r + 1), P j = 0 := by
  intro h hh r P hode
  exact (not_holonomic_real_tetration_all_heights_inhom_on_Ioi a h hh r P 0 (by simpa using hode)).1

/-- Existential non-holonomicity statement on `Set.Ioi (1 : ℝ)` for all heights `h ≥ 2`. -/
theorem no_nontrivial_linear_ode_real_tetration_all_heights :
    ∀ h ≥ 2, ∀ (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ),
      (∃ j : Fin (r + 1), P j ≠ 0) →
        ∃ x ∈ Set.Ioi (1 : ℝ), ∑ j : Fin (r + 1),
          (P j).eval x * iteratedDeriv (j : ℕ) (fun y => PiTower.tetration y h) x ≠ 0 := by
  intro h hh r P hne
  by_contra hall
  rcases hne with ⟨j, hj⟩
  exact hj (not_holonomic_real_tetration_all_heights h hh r P
    (fun x hx => not_ne_iff.mp (fun h0 => hall ⟨x, hx, h0⟩)) j)

/-- A function `f : ℝ → ℝ` is holonomic ($D$-finite) over `ℝ[X]` on `Set.Ioi (1 : ℝ)` if it
satisfies a nontrivial homogeneous linear ODE with polynomial coefficients on `(1, ∞)`. -/
def IsHolonomicOnIoi (f : ℝ → ℝ) : Prop :=
  ∃ (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ), (∃ j : Fin (r + 1), P j ≠ 0) ∧
    ∀ x ∈ Set.Ioi (1 : ℝ), ∑ j : Fin (r + 1), (P j).eval x * iteratedDeriv (j : ℕ) f x = 0

/-- A function `f : ℝ → ℝ` is holonomic ($D$-finite) over `ℝ[X]` on the ray `Set.Ioi a`. -/
def IsHolonomicOnRay (a : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ), (∃ j : Fin (r + 1), P j ≠ 0) ∧
    ∀ x ∈ Set.Ioi a, ∑ j : Fin (r + 1), (P j).eval x * iteratedDeriv (j : ℕ) f x = 0

/-- O3 Positive Control (`h = 0`): `x ↦ PiTower.tetration x 0 = 1` is holonomic (`y' = 0`). -/
theorem isHolonomicOnRay_tetration_zero (a : ℝ) :
    IsHolonomicOnRay a (fun x => PiTower.tetration x 0) := by
  refine ⟨1, ![0, 1], ⟨1, by simp⟩, fun x _ => ?_⟩
  rw [Fin.sum_univ_two]
  simp [iteratedDeriv_one]

theorem isHolonomicOn_Ioi_tetration_zero :
    IsHolonomicOnIoi (fun x => PiTower.tetration x 0) :=
  isHolonomicOnRay_tetration_zero 1

/-- O3 Positive Control (`h = 1`): `x ↦ PiTower.tetration x 1 = x` is holonomic (`x y' - y = 0`). -/
theorem isHolonomicOnRay_tetration_one (a : ℝ) :
    IsHolonomicOnRay a (fun x => PiTower.tetration x 1) := by
  refine ⟨1, ![-1, Polynomial.X], ⟨1, Polynomial.X_ne_zero⟩, fun x _ => ?_⟩
  rw [Fin.sum_univ_two]
  have h1 : (fun y : ℝ => PiTower.tetration y 1) = fun y => y := by
    funext y
    exact PiTower.tetration_one y
  rw [h1]
  simp only [Fin.val_zero, Fin.val_one, iteratedDeriv_zero, iteratedDeriv_one]
  have hderiv : deriv (fun y : ℝ => y) x = 1 := (hasDerivAt_id' x).deriv
  simp [hderiv]

theorem isHolonomicOn_Ioi_tetration_one :
    IsHolonomicOnIoi (fun x => PiTower.tetration x 1) :=
  isHolonomicOnRay_tetration_one 1

theorem not_isHolonomicOn_Ioi_tetration_of_two_le {h : ℕ} (hh : 2 ≤ h) :
    ¬ IsHolonomicOnIoi (fun x => PiTower.tetration x h) := by
  intro ⟨r, P, ⟨j, hj⟩, hode⟩
  exact hj (not_holonomic_real_tetration_all_heights h hh r P hode j)

theorem not_isHolonomicOnRay_tetration_of_two_le (a : ℝ) {h : ℕ} (hh : 2 ≤ h) :
    ¬ IsHolonomicOnRay a (fun x => PiTower.tetration x h) := by
  intro ⟨r, P, ⟨j, hj⟩, hode⟩
  exact hj ((not_holonomic_real_tetration_all_heights_inhom_on_Ioi a h hh r P 0
    (by simpa using hode)).1 j)

/-- **Exact Phase Transition Theorem (`isHolonomicOn_Ioi_tetration_iff`):**
For every tower height `h : ℕ`, `x ↦ PiTower.tetration x h` is holonomic on `Set.Ioi (1 : ℝ)`
if and only if `h ≤ 1`. -/
theorem isHolonomicOn_Ioi_tetration_iff :
    ∀ h : ℕ, IsHolonomicOnIoi (fun x => PiTower.tetration x h) ↔ h ≤ 1 := by
  intro h
  constructor
  · intro hhol
    by_contra hgt
    have hh : 2 ≤ h := by omega
    exact not_isHolonomicOn_Ioi_tetration_of_two_le hh hhol
  · intro hh
    by_cases h0 : h = 0
    · subst h0
      exact isHolonomicOn_Ioi_tetration_zero
    · have h1 : h = 1 := by omega
      subst h1
      exact isHolonomicOn_Ioi_tetration_one

/-- **Exact Phase Transition Theorem on any ray `Set.Ioi a` (`isHolonomicOnRay_tetration_iff`):**
For every `a : ℝ` and every tower height `h : ℕ`, `x ↦ PiTower.tetration x h` is holonomic on
`Set.Ioi a` if and only if `h ≤ 1`. -/
theorem isHolonomicOnRay_tetration_iff (a : ℝ) :
    ∀ h : ℕ, IsHolonomicOnRay a (fun x => PiTower.tetration x h) ↔ h ≤ 1 := by
  intro h
  constructor
  · intro hhol
    by_contra hgt
    have hh : 2 ≤ h := by omega
    exact not_isHolonomicOnRay_tetration_of_two_le a hh hhol
  · intro hh
    by_cases h0 : h = 0
    · subst h0
      exact isHolonomicOnRay_tetration_zero a
    · have h1 : h = 1 := by omega
      subst h1
      exact isHolonomicOnRay_tetration_one a

end PiTower.Staging.W8B3TetrationXNonHolonomic
