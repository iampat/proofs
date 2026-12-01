import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Localization.FractionRing
import PiTower.Verified.Defs

/-!
# Round 8 Wave 5 (`w5_a1_functional_ax_schanuel`): Unconditional Functional Algebraic Independence (`trdeg_ℂ = 6`) of the Full Coupled Euler–Tetration Tower

Track A (`tet4_pi`), Niche `N5_hybrid_transcendence`.

Proves unconditionally in Lean 4 (using elementary super-polynomial asymptotic dominance along
`s : ℝ → +∞` combined with `2π`-periodic sampling along `s_n = s₀ + 2π n`, without invoking
Ax–Schanuel as an external assumption) the functional algebraic independence of the coupled
Euler–tetration tower `(s, e^{is}, f_1(s), f_2(s), f_3(s), f_4(s))` (and general height `r`):

1. **Definitions & Real–Complex Tetration Bridge (`Section 1`):**
   - `towerGen : ℕ → ℂ → ℂ` (`0 ↦ 1`, `k + 1 ↦ Complex.exp (s * towerGen k s)`) and its real
     restriction `realTowerGen : ℕ → ℝ → ℝ`, bridged to `PiTower.tetration` via
     `realTowerGen_log_eq_tetration` and `realTowerGen_eq_tetration_exp`.
2. **General Asymptotic Dominance & Rung Limits (`Section 2`):**
   - General dominance lemmas `tendsto_rpow_div_next_of_growth` and `tendsto_pow_div_next_of_growth`
     proving `(g s)^M / h s → 0` whenever `g s → +∞` and `exp (g s) ≤ h s` eventually.
   - Explicit limits for every `M : ℕ`: `s^M / realTowerGen 1 s → 0`,
     `(realTowerGen 1 s)^M / realTowerGen 2 s → 0`, `(realTowerGen 2 s)^M / realTowerGen 3 s → 0`,
     `(realTowerGen 3 s)^M / realTowerGen 4 s → 0`, and general `k ≥ 1`.
3. **5-Tuple Real & Complex Tower Functional Algebraic Independence (`Section 3`):**
   - General chain elimination theorem `mvPoly_eq_zero_of_growth_chain_seq`.
   - `algIndep_real_towerGen_five`: `AlgebraicIndependent ℝ ![id, realTowerGen 1, ..., realTowerGen 4]`.
   - `algIndep_complex_towerGen_five`: `AlgebraicIndependent ℂ ![id, towerGen 1, ..., towerGen 4]`.
4. **Full 6-Tuple Coupled Euler–Tetration Functional Ax–Schanuel (`trdeg_ℂ = 6`) (`Section 4`):**
   - `algIndep_euler_and_towerGen_six`: algebraic independence over `ℂ` of
     `(s, e^{is}, f_1(s), f_2(s), f_3(s), f_4(s))` in `ℂ → ℂ`, plus general height `r`,
     conjugate/frequency variants `e^{i ω s}` (`ω ≠ 0`), real `(s, cos s, f_1..f_4)` in `ℝ → ℝ`,
     and exact transcendence degree `Algebra.trdeg ℂ = 6` on both the generated `ℂ`-subalgebra and
     its fraction field `EulerTowerField`.
5. **Transcendence of `f_4` & `^4 x` Over Lower Rungs and O3 Controls (`Section 5`):**
   - `transcendental_tet4_function_over_euler_and_lower` (over `Algebra.adjoin ℂ` in `ℂ → ℂ` and
     over `IntermediateField.adjoin ℂ` in `EulerTowerField`), plus transcendence of
     `x ↦ PiTower.tetration x 4` over `ℝ[x, x^x, ^3 x]` and `ℝ(x, x^x, ^3 x)` on `(1, ∞)`.
   - O3 negative controls (`¬ AlgebraicIndependent ℂ ![towerGen 1, (towerGen 1)^2]`,
     `¬ AlgebraicIndependent ℂ ![exp(I·), exp(-I·)]`) and pointwise specialization collapse at
     `s = 0` (`f_k(0) = 1`) and `s = i π` (`f_k(i π) = -1` for all `k ≥ 1`).
-/

namespace PiTower.Staging.W5A1FunctionalAxSchanuel

open Filter Topology
open scoped Polynomial Cardinal

/-! ## Section 1: Coupled Euler–Tetration Tower Generators & Real Bridge -/

/-- Complex entire tetration generator in logarithmic coordinate `s`:
`towerGen 0 s = 1` and `towerGen (k + 1) s = Complex.exp (s * towerGen k s)`. -/
noncomputable def towerGen : ℕ → ℂ → ℂ
  | 0, _ => 1
  | k + 1, s => Complex.exp (s * towerGen k s)

@[simp]
theorem towerGen_zero (s : ℂ) : towerGen 0 s = 1 := rfl

@[simp]
theorem towerGen_succ (k : ℕ) (s : ℂ) :
    towerGen (k + 1) s = Complex.exp (s * towerGen k s) := rfl

@[simp]
theorem towerGen_one (s : ℂ) : towerGen 1 s = Complex.exp s := by
  simp [towerGen]

theorem towerGen_two (s : ℂ) : towerGen 2 s = Complex.exp (s * Complex.exp s) := by
  simp [towerGen]

theorem towerGen_three (s : ℂ) : towerGen 3 s = Complex.exp (s * towerGen 2 s) := rfl

theorem towerGen_four (s : ℂ) : towerGen 4 s = Complex.exp (s * towerGen 3 s) := rfl

@[simp]
theorem towerGen_at_zero (k : ℕ) : towerGen k 0 = 1 := by
  cases k with
  | zero => rfl
  | succ k => simp [towerGen]

theorem towerGen_ne_zero (k : ℕ) (s : ℂ) : towerGen k s ≠ 0 := by
  cases k with
  | zero => simp [towerGen]
  | succ k => simp [towerGen, Complex.exp_ne_zero]

theorem differentiable_towerGen (k : ℕ) : Differentiable ℂ (towerGen k) := by
  induction k with
  | zero => exact differentiable_const 1
  | succ k ih => exact (differentiable_id.mul ih).cexp

/-- Real restriction of the logarithmic-coordinate tetration generator:
`realTowerGen 0 s = 1` and `realTowerGen (k + 1) s = Real.exp (s * realTowerGen k s)`. -/
noncomputable def realTowerGen : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, s => Real.exp (s * realTowerGen k s)

@[simp]
theorem realTowerGen_zero (s : ℝ) : realTowerGen 0 s = 1 := rfl

@[simp]
theorem realTowerGen_succ (k : ℕ) (s : ℝ) :
    realTowerGen (k + 1) s = Real.exp (s * realTowerGen k s) := rfl

@[simp]
theorem realTowerGen_one (s : ℝ) : realTowerGen 1 s = Real.exp s := by
  simp [realTowerGen]

theorem realTowerGen_two (s : ℝ) : realTowerGen 2 s = Real.exp (s * Real.exp s) := by
  simp [realTowerGen]

theorem realTowerGen_three (s : ℝ) : realTowerGen 3 s = Real.exp (s * realTowerGen 2 s) := rfl

theorem realTowerGen_four (s : ℝ) : realTowerGen 4 s = Real.exp (s * realTowerGen 3 s) := rfl

theorem realTowerGen_pos (k : ℕ) (s : ℝ) : 0 < realTowerGen k s := by
  cases k with
  | zero => norm_num [realTowerGen]
  | succ k => exact Real.exp_pos _

theorem realTowerGen_nonneg (k : ℕ) (s : ℝ) : 0 ≤ realTowerGen k s :=
  (realTowerGen_pos k s).le

/-- Complex `towerGen` restricts to `realTowerGen` along the real axis. -/
theorem towerGen_ofReal (k : ℕ) (s : ℝ) :
    towerGen k (s : ℂ) = (realTowerGen k s : ℂ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [towerGen_succ, ih, realTowerGen_succ, Complex.ofReal_exp, Complex.ofReal_mul]

/-- Real tetration bridge at `s = Real.log x` for `x > 0`. -/
theorem realTowerGen_log_eq_tetration {x : ℝ} (hx : 0 < x) (k : ℕ) :
    realTowerGen k (Real.log x) = PiTower.tetration x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [realTowerGen_succ, ih, PiTower.tetration_exp_log hx k, mul_comm]

/-- Complex tetration bridge at `s = Real.log x` for `x > 0`. -/
theorem towerGen_ofReal_log_eq_tetration {x : ℝ} (hx : 0 < x) (k : ℕ) :
    towerGen k (Real.log x : ℂ) = (PiTower.tetration x k : ℂ) := by
  rw [towerGen_ofReal, realTowerGen_log_eq_tetration hx]

/-- Equivalent identity `realTowerGen k s = PiTower.tetration (Real.exp s) k` for all `s : ℝ`. -/
theorem realTowerGen_eq_tetration_exp (k : ℕ) (s : ℝ) :
    realTowerGen k s = PiTower.tetration (Real.exp s) k := by
  have h := realTowerGen_log_eq_tetration (Real.exp_pos s) k
  rwa [Real.log_exp] at h

/-! ## Section 2: General Asymptotic Dominance (`tendsto_rpow_div_next_of_growth`) & Rung Limits -/

/-- For `s ≥ 0`, `1 ≤ realTowerGen k s` for every `k : ℕ`. -/
theorem one_le_realTowerGen_of_nonneg (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    1 ≤ realTowerGen k s := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    rw [realTowerGen_succ]
    exact Real.one_le_exp (mul_nonneg hs (realTowerGen_nonneg k s))

/-- For `s ≥ 1`, `Real.exp (realTowerGen k s) ≤ realTowerGen (k + 1) s` since
`realTowerGen k s ≤ s * realTowerGen k s`. -/
theorem exp_realTowerGen_le_succ (k : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    Real.exp (realTowerGen k s) ≤ realTowerGen (k + 1) s := by
  rw [realTowerGen_succ]
  exact Real.exp_le_exp.mpr (le_mul_of_one_le_left (realTowerGen_nonneg k s) hs)

/-- For `k ≥ 1` and `s ≥ 0`, `s < realTowerGen k s` (and in particular `s ≤ realTowerGen k s`). -/
theorem lt_realTowerGen_of_nonneg {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : 0 ≤ s) :
    s < realTowerGen k s := by
  cases k with
  | zero => omega
  | succ m =>
    rw [realTowerGen_succ]
    have h1 : 1 ≤ realTowerGen m s := one_le_realTowerGen_of_nonneg m hs
    have hmul : s ≤ s * realTowerGen m s := le_mul_of_one_le_right hs h1
    linarith [Real.add_one_le_exp (s * realTowerGen m s)]

/-- Every generator `realTowerGen k` with `k ≥ 1` tends to `+∞` as `s → +∞`. -/
theorem tendsto_realTowerGen_atTop {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (realTowerGen k) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  exact (lt_realTowerGen_of_nonneg hk hs).le

/-- **General Real-Power Asymptotic Dominance Lemma:**
Whenever `g(s) → +∞` as `s → +∞` and `exp(g(s)) ≤ h(s)` eventually, every real power `(g s)^M`
is asymptotically negligible compared to `h(s)`: `(g s)^M / h s → 0` as `s → +∞`. -/
theorem tendsto_rpow_div_next_of_growth {g h : ℝ → ℝ}
    (hg : Tendsto g atTop atTop)
    (hh : ∀ᶠ s in atTop, Real.exp (g s) ≤ h s)
    (M : ℝ) :
    Tendsto (fun s : ℝ => (g s) ^ M / h s) atTop (nhds 0) := by
  obtain ⟨n, hn⟩ := exists_nat_ge M
  have hcomp : Tendsto (fun s : ℝ => (g s) ^ n * Real.exp (-g s)) atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hg
  refine squeeze_zero' ?_ ?_ hcomp
  · filter_upwards [hg.eventually_ge_atTop 1, hh] with s hg1 hle
    have hg0 : 0 ≤ g s := by linarith
    have hh_pos : 0 < h s := lt_of_lt_of_le (Real.exp_pos (g s)) hle
    exact div_nonneg (Real.rpow_nonneg hg0 M) hh_pos.le
  · filter_upwards [hg.eventually_ge_atTop 1, hh] with s hg1 hle
    have hg0 : 0 ≤ g s := by linarith
    have hrpow : (g s) ^ M ≤ (g s) ^ n := by
      calc (g s) ^ M ≤ (g s) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hg1 hn
        _ = (g s) ^ n := Real.rpow_natCast (g s) n
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact le_trans
      (div_le_div_of_nonneg_left (Real.rpow_nonneg hg0 M) (Real.exp_pos (g s)) hle)
      (div_le_div_of_nonneg_right hrpow (Real.exp_pos (g s)).le)

/-- **General Natural-Power Asymptotic Dominance Lemma:**
Whenever `g(s) → +∞` as `s → +∞` and `exp(g(s)) ≤ h(s)` eventually, `(g s)^M / h s → 0`
for every `M : ℕ`. -/
theorem tendsto_pow_div_next_of_growth {g h : ℝ → ℝ}
    (hg : Tendsto g atTop atTop)
    (hh : ∀ᶠ s in atTop, Real.exp (g s) ≤ h s)
    (M : ℕ) :
    Tendsto (fun s : ℝ => (g s) ^ M / h s) atTop (nhds 0) := by
  refine (tendsto_rpow_div_next_of_growth hg hh (M : ℝ)).congr' ?_
  filter_upwards [hg.eventually_ge_atTop 0] with s _
  rw [Real.rpow_natCast]

/-- Rung `0 → 1`: for every `M : ℕ`, `s^M / realTowerGen 1 s → 0` as `s → +∞`. -/
theorem tendsto_pow_div_realTowerGen_one (M : ℕ) :
    Tendsto (fun s : ℝ => s ^ M / realTowerGen 1 s) atTop (nhds 0) :=
  tendsto_pow_div_next_of_growth tendsto_id
    (Eventually.of_forall fun s => by simp) M

/-- Uniform rung `k → k + 1` (`k ≥ 1`): for every `M : ℕ`,
`(realTowerGen k s)^M / realTowerGen (k + 1) s → 0` as `s → +∞`. -/
theorem tendsto_realTowerGen_pow_div_succ {k : ℕ} (hk : 1 ≤ k) (M : ℕ) :
    Tendsto (fun s : ℝ => (realTowerGen k s) ^ M / realTowerGen (k + 1) s) atTop (nhds 0) :=
  tendsto_pow_div_next_of_growth (tendsto_realTowerGen_atTop hk)
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
        exact exp_realTowerGen_le_succ k hs) M

/-- Uniform real-exponent rung `k → k + 1` (`k ≥ 1`): for every `M : ℝ`,
`(realTowerGen k s)^M / realTowerGen (k + 1) s → 0` as `s → +∞`. -/
theorem tendsto_realTowerGen_rpow_div_succ {k : ℕ} (hk : 1 ≤ k) (M : ℝ) :
    Tendsto (fun s : ℝ => (realTowerGen k s) ^ M / realTowerGen (k + 1) s) atTop (nhds 0) :=
  tendsto_rpow_div_next_of_growth (tendsto_realTowerGen_atTop hk)
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
        exact exp_realTowerGen_le_succ k hs) M

/-- Explicit rung `1 → 2`: `(realTowerGen 1 s)^M / realTowerGen 2 s → 0` as `s → +∞`. -/
theorem tendsto_realTowerGen_one_pow_div_two (M : ℕ) :
    Tendsto (fun s : ℝ => (realTowerGen 1 s) ^ M / realTowerGen 2 s) atTop (nhds 0) :=
  tendsto_realTowerGen_pow_div_succ (by decide) M

/-- Explicit rung `2 → 3`: `(realTowerGen 2 s)^M / realTowerGen 3 s → 0` as `s → +∞`. -/
theorem tendsto_realTowerGen_two_pow_div_three (M : ℕ) :
    Tendsto (fun s : ℝ => (realTowerGen 2 s) ^ M / realTowerGen 3 s) atTop (nhds 0) :=
  tendsto_realTowerGen_pow_div_succ (by decide) M

/-- Explicit rung `3 → 4`: `(realTowerGen 3 s)^M / realTowerGen 4 s → 0` as `s → +∞`. -/
theorem tendsto_realTowerGen_three_pow_div_four (M : ℕ) :
    Tendsto (fun s : ℝ => (realTowerGen 3 s) ^ M / realTowerGen 4 s) atTop (nhds 0) :=
  tendsto_realTowerGen_pow_div_succ (by decide) M

/-! ## Section 3: General Growth-Chain Elimination & 5-Tuple Functional Algebraic Independence -/

/-- Asymptotic polynomial non-degeneracy predicate for an `r`-tuple of complex sequences:
any `P : MvPolynomial (Fin r) ℂ` whose evaluation along `u` tends to `0` is identically `0`. -/
def SeqTendstoZeroImpliesZero {r : ℕ} (u : Fin r → ℕ → ℂ) : Prop :=
  ∀ P : MvPolynomial (Fin r) ℂ,
    Tendsto (fun n => MvPolynomial.eval (fun i => u i n) P) atTop (nhds 0) → P = 0

/-- Base case `r = 0` of `SeqTendstoZeroImpliesZero`. -/
theorem seqTendstoZeroImpliesZero_zero (u : Fin 0 → ℕ → ℂ) :
    SeqTendstoZeroImpliesZero u := by
  intro P hP
  have hPC : P = MvPolynomial.C (MvPolynomial.constantCoeff P) := by
    ext m
    rw [Subsingleton.elim m 0, MvPolynomial.coeff_C]
    simp [MvPolynomial.constantCoeff]
  rw [hPC] at hP ⊢
  simp only [MvPolynomial.eval_C] at hP
  have h0 : MvPolynomial.constantCoeff P = 0 := tendsto_nhds_unique tendsto_const_nhds hP
  simp [h0]

/-- Polynomial norm bound on bounded sequence tuples. -/
theorem mvPoly_eventually_norm_le_pow {r : ℕ} (u : Fin r → ℕ → ℂ) (B : ℕ → ℝ)
    (hB1 : ∀ᶠ n in atTop, 1 ≤ B n)
    (hu : ∀ i : Fin r, ∀ᶠ n in atTop, ‖u i n‖ ≤ B n)
    (P : MvPolynomial (Fin r) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ,
      ∀ᶠ n in atTop, ‖MvPolynomial.eval (fun i => u i n) P‖ ≤ C * (B n) ^ d := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    exact ⟨‖a‖, norm_nonneg a, 0, Eventually.of_forall fun _ => by simp⟩
  | add p q hp hq =>
    rcases hp with ⟨Cp, hCp, dp, hp⟩
    rcases hq with ⟨Cq, hCq, dq, hq⟩
    refine ⟨Cp + Cq, add_nonneg hCp hCq, dp + dq, ?_⟩
    filter_upwards [hB1, hp, hq] with n hn1 hpn hqn
    have hp_pow : (B n) ^ dp ≤ (B n) ^ (dp + dq) :=
      pow_le_pow_right₀ hn1 (Nat.le_add_right dp dq)
    have hq_pow : (B n) ^ dq ≤ (B n) ^ (dp + dq) :=
      pow_le_pow_right₀ hn1 (Nat.le_add_left dq dp)
    calc ‖MvPolynomial.eval (fun i => u i n) (p + q)‖
        ≤ ‖MvPolynomial.eval (fun i => u i n) p‖ +
            ‖MvPolynomial.eval (fun i => u i n) q‖ := by
          rw [map_add]; exact norm_add_le _ _
      _ ≤ Cp * (B n) ^ dp + Cq * (B n) ^ dq := add_le_add hpn hqn
      _ ≤ Cp * (B n) ^ (dp + dq) + Cq * (B n) ^ (dp + dq) :=
          add_le_add (mul_le_mul_of_nonneg_left hp_pow hCp)
            (mul_le_mul_of_nonneg_left hq_pow hCq)
      _ = (Cp + Cq) * (B n) ^ (dp + dq) := by ring
  | mul_X p i hp =>
    rcases hp with ⟨Cp, hCp, dp, hp⟩
    refine ⟨Cp, hCp, dp + 1, ?_⟩
    filter_upwards [hB1, hp, hu i] with n hn1 hpn huin
    have hB0 : 0 ≤ B n := by linarith
    calc ‖MvPolynomial.eval (fun i => u i n) (p * MvPolynomial.X i)‖
        = ‖MvPolynomial.eval (fun i => u i n) p‖ * ‖u i n‖ := by
          rw [map_mul, MvPolynomial.eval_X, norm_mul]
      _ ≤ (Cp * (B n) ^ dp) * B n :=
          mul_le_mul hpn huin (norm_nonneg _) (mul_nonneg hCp (pow_nonneg hB0 dp))
      _ = Cp * (B n) ^ (dp + 1) := by rw [pow_succ]; ring

/-- Finite sum of sequences tending to `0` in `ℂ` tends to `0`. -/
theorem tendsto_sum_nhds_zero {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ → ℂ)
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (nhds 0)) :
    Tendsto (fun n => ∑ a ∈ s, f a n) atTop (nhds 0) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Inductive step for `SeqTendstoZeroImpliesZero` when `y` dominates every polynomial in `u`. -/
theorem seqTendstoZeroImpliesZero_cons {r : ℕ} (y : ℕ → ℂ) (u : Fin r → ℕ → ℂ)
    (hu : SeqTendstoZeroImpliesZero u)
    (hy1 : ∀ᶠ n in atTop, 1 ≤ ‖y n‖)
    (hdom : ∀ q : MvPolynomial (Fin r) ℂ,
      Tendsto (fun n => MvPolynomial.eval (fun i => u i n) q / y n) atTop (nhds 0)) :
    SeqTendstoZeroImpliesZero (Fin.cons (α := fun _ => ℕ → ℂ) y u) := by
  intro P hP
  let yu : Fin (r + 1) → ℕ → ℂ := Fin.cons (α := fun _ => ℕ → ℂ) y u
  let Q : Polynomial (MvPolynomial (Fin r) ℂ) := MvPolynomial.finSuccEquiv ℂ r P
  let D : ℕ := Q.natDegree
  have hP_div : Tendsto (fun n => MvPolynomial.eval (fun i => yu i n) P / (y n) ^ D)
      atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp hP)
    filter_upwards [hy1] with n hn1
    rw [norm_div, norm_pow]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ hn1)
  have hlow : ∀ m ∈ Finset.range D,
      Tendsto (fun n => MvPolynomial.eval (fun i => u i n) (Q.coeff m) * (y n) ^ m / (y n) ^ D)
        atTop (nhds 0) := by
    intro m hm
    have hmD : m + 1 ≤ D := Finset.mem_range.mp hm
    refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp (hdom (Q.coeff m)))
    filter_upwards [hy1] with n hn1
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_div]
    have hypos : 0 < ‖y n‖ := by linarith
    have hpow_le : ‖y n‖ * ‖y n‖ ^ m ≤ ‖y n‖ ^ D := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hn1 hmD
    calc ‖MvPolynomial.eval (fun i => u i n) (Q.coeff m)‖ * ‖y n‖ ^ m / ‖y n‖ ^ D
        ≤ ‖MvPolynomial.eval (fun i => u i n) (Q.coeff m)‖ * ‖y n‖ ^ m / (‖y n‖ * ‖y n‖ ^ m) :=
          div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (pow_nonneg hypos.le m))
            (mul_pos hypos (pow_pos hypos m)) hpow_le
      _ = ‖MvPolynomial.eval (fun i => u i n) (Q.coeff m)‖ / ‖y n‖ :=
          mul_div_mul_right _ _ (ne_of_gt (pow_pos hypos m))
  have hsum_low :
      Tendsto (fun n => (∑ m ∈ Finset.range D,
        MvPolynomial.eval (fun i => u i n) (Q.coeff m) * (y n) ^ m) / (y n) ^ D)
        atTop (nhds 0) := by
    refine (tendsto_sum_nhds_zero (Finset.range D) _ hlow).congr' (Eventually.of_forall fun n => ?_)
    simp [div_eq_mul_inv, Finset.sum_mul]
  have hlead_tendsto :
      Tendsto (fun n => MvPolynomial.eval (fun i => u i n) (Q.coeff D)) atTop (nhds 0) := by
    have hsub := hP_div.sub hsum_low
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [hy1] with n hn1
    have hy_ne : y n ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hypow_ne : (y n) ^ D ≠ 0 := pow_ne_zero D hy_ne
    have hcons : (fun i => yu i n) = Fin.cons (y n) (fun i => u i n) := by
      ext i; refine Fin.cases rfl (fun _ => rfl) i
    have heval : MvPolynomial.eval (fun i => yu i n) P =
        (∑ m ∈ Finset.range D, MvPolynomial.eval (fun i => u i n) (Q.coeff m) * (y n) ^ m) +
          MvPolynomial.eval (fun i => u i n) (Q.coeff D) * (y n) ^ D := by
      rw [hcons, MvPolynomial.eval_eq_eval_mv_eval', Polynomial.eval_map,
        Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ]
    rw [heval, add_div, mul_div_cancel_right₀ _ hypow_ne, add_sub_cancel_left]
  have hlead_zero : Q.coeff D = 0 := hu (Q.coeff D) hlead_tendsto
  have hQ_zero : Q = 0 := Polynomial.leadingCoeff_eq_zero.mp hlead_zero
  exact (MvPolynomial.finSuccEquiv ℂ r).injective (by simpa [Q] using hQ_zero)

/-- A countable real growth chain `g : ℕ → ℝ → ℝ` where each `g m → +∞` and `(g m)^M / g (m + 1) → 0`. -/
structure IsSuperPolyGrowthChain (g : ℕ → ℝ → ℝ) : Prop where
  tendsto_atTop : ∀ m : ℕ, Tendsto (g m) atTop atTop
  pow_div_succ : ∀ m M : ℕ, Tendsto (fun s : ℝ => (g m s) ^ M / g (m + 1) s) atTop (nhds 0)

theorem IsSuperPolyGrowthChain.eventually_ge_one {g : ℕ → ℝ → ℝ} (hg : IsSuperPolyGrowthChain g)
    (m : ℕ) : ∀ᶠ s in atTop, 1 ≤ g m s :=
  (hg.tendsto_atTop m).eventually_ge_atTop 1

theorem IsSuperPolyGrowthChain.eventually_le_succ {g : ℕ → ℝ → ℝ} (hg : IsSuperPolyGrowthChain g)
    (m : ℕ) : ∀ᶠ s in atTop, g m s ≤ g (m + 1) s := by
  have hlt1 : ∀ᶠ s in atTop, (g m s) ^ 1 / g (m + 1) s < 1 :=
    (hg.pow_div_succ m 1).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hlt1, hg.eventually_ge_one (m + 1)] with s hdiv hg1
  have hpos : 0 < g (m + 1) s := by linarith
  have hle := (div_lt_one hpos).mp hdiv
  simpa using hle.le

theorem IsSuperPolyGrowthChain.eventually_le {g : ℕ → ℝ → ℝ} (hg : IsSuperPolyGrowthChain g)
    {i j : ℕ} (hij : i ≤ j) : ∀ᶠ s in atTop, g i s ≤ g j s := by
  induction hij with
  | refl => exact Eventually.of_forall fun _ => le_rfl
  | @step k _ ih =>
    filter_upwards [ih, hg.eventually_le_succ k] with s h1 h2
    exact le_trans h1 h2

/-- Descending `r`-tuple from a growth chain `g`, placing the fastest scale `g (r - 1)` at index `0`. -/
def chainDesc (g : ℕ → ℝ → ℝ) (r : ℕ) : Fin r → ℝ → ℂ :=
  fun i s => (g (r - 1 - i.1) s : ℂ)

/-- **General Growth-Chain Sequence Elimination Theorem:**
For any `IsSuperPolyGrowthChain g`, any `r : ℕ`, and any sequence `a : ℕ → ℝ` with `a_n → +∞`,
any `P : MvPolynomial (Fin r) ℂ` whose evaluation on `(g_0(a_n), ..., g_{r-1}(a_n))` tends to `0`
is identically `0`. -/
theorem seqTendstoZeroImpliesZero_chainDesc {g : ℕ → ℝ → ℝ} (hg : IsSuperPolyGrowthChain g)
    (r : ℕ) {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    SeqTendstoZeroImpliesZero (fun i n => chainDesc g r i (a n)) := by
  induction r with
  | zero => exact seqTendstoZeroImpliesZero_zero _
  | succ r ih =>
    have hcons_eq : (fun i n => chainDesc g (r + 1) i (a n)) =
        Fin.cons (α := fun _ => ℕ → ℂ)
          (fun n => (g r (a n) : ℂ))
          (fun i n => chainDesc g r i (a n)) := by
      ext i n
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [chainDesc]
      · simp only [Fin.cons_succ, chainDesc, Fin.val_succ]
        have hsub : r + 1 - 1 - (j.1 + 1) = r - 1 - j.1 := by omega
        rw [hsub]
    rw [hcons_eq]
    refine seqTendstoZeroImpliesZero_cons _ _ ih ?_ ?_
    · filter_upwards [ha.eventually (hg.eventually_ge_one r)] with n hn
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact hn
    · intro q
      cases r with
      | zero =>
        have hqC : q = MvPolynomial.C (MvPolynomial.constantCoeff q) := by
          ext m
          rw [Subsingleton.elim m 0, MvPolynomial.coeff_C]
          simp [MvPolynomial.constantCoeff]
        rw [hqC]
        simp only [MvPolynomial.eval_C]
        have hinv : Tendsto (fun n => (g 0 (a n))⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp ((hg.tendsto_atTop 0).comp ha)
        have h0 : Tendsto (fun n => ‖MvPolynomial.constantCoeff q‖ * (g 0 (a n))⁻¹)
            atTop (nhds 0) := by
          simpa using hinv.const_mul ‖MvPolynomial.constantCoeff q‖
        refine squeeze_zero_norm' ?_ h0
        filter_upwards [ha.eventually (hg.eventually_ge_one 0)] with n hn
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith), div_eq_mul_inv]
      | succ m =>
        obtain ⟨C, _, d, hbound⟩ := mvPoly_eventually_norm_le_pow
          (fun i n => chainDesc g (m + 1) i (a n))
          (fun n => g m (a n))
          (ha.eventually (hg.eventually_ge_one m))
          (fun i => by
            filter_upwards [ha.eventually (hg.eventually_ge_one (m - i.1)),
              ha.eventually (hg.eventually_le (Nat.sub_le m i.1))] with n hn1 hnle
            simp only [chainDesc, Nat.add_sub_cancel, Complex.norm_real]
            rw [Real.norm_of_nonneg (by linarith)]
            exact hnle)
          q
        have hdiv0 := ((hg.pow_div_succ m d).comp ha).const_mul C
        rw [mul_zero] at hdiv0
        refine squeeze_zero_norm' ?_ hdiv0
        filter_upwards [hbound, ha.eventually (hg.eventually_ge_one (m + 1))] with n hbn hn1
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        dsimp [Function.comp]
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hbn (by linarith)

/-- Ascending-order version of `seqTendstoZeroImpliesZero_chainDesc`. -/
theorem mvPoly_eq_zero_of_growth_chain_seq {g : ℕ → ℝ → ℝ} (hg : IsSuperPolyGrowthChain g)
    (r : ℕ) {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    SeqTendstoZeroImpliesZero (fun (i : Fin r) n => (g i.1 (a n) : ℂ)) := by
  intro P hP
  let P_rev : MvPolynomial (Fin r) ℂ := MvPolynomial.rename Fin.rev P
  have hPrev : P_rev = 0 := by
    apply seqTendstoZeroImpliesZero_chainDesc hg r ha P_rev
    refine hP.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [P_rev]
    rw [MvPolynomial.eval_rename]
    have hfun : (fun i : Fin r => (g i.1 (a n) : ℂ)) =
        (fun i : Fin r => chainDesc g r i (a n)) ∘ Fin.rev := by
      ext i
      dsimp only [Function.comp_apply, chainDesc]
      rw [Fin.val_rev]
      have hi : i.1 < r := i.2
      have hsub : r - 1 - (r - (i.1 + 1)) = i.1 := by omega
      rw [hsub]
    rw [hfun]
  exact MvPolynomial.rename_injective _ Fin.rev_injective (by simpa [P_rev] using hPrev)

/-- Pointwise evaluation of `MvPolynomial.aeval` in any function algebra `X → R`. -/
theorem aeval_fun_apply {ι X R : Type*} [CommRing R] (f : ι → X → R) (P : MvPolynomial ι R)
    (x : X) :
    (MvPolynomial.aeval f P) x = MvPolynomial.eval (fun i => f i x) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]
    rfl
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp [map_mul, hp]

/-- Commutation of `MvPolynomial.eval` with `algebraMap ℝ ℂ`. -/
theorem eval_map_ofReal {ι : Type*} (f : ι → ℝ) (P : MvPolynomial ι ℝ) :
    MvPolynomial.eval (fun i => (f i : ℂ)) (MvPolynomial.map (algebraMap ℝ ℂ) P) =
      ((MvPolynomial.eval f P : ℝ) : ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

/-- Any `r` rungs of an `IsSuperPolyGrowthChain` are algebraically independent over `ℝ` in `ℝ → ℝ`. -/
theorem algIndep_real_of_growth_chain {g : ℕ → ℝ → ℝ} (hg : IsSuperPolyGrowthChain g) (r : ℕ) :
    AlgebraicIndependent ℝ (fun (i : Fin r) => g i.1) := by
  rw [algebraicIndependent_iff]
  intro P hP
  let P_C : MvPolynomial (Fin r) ℂ := MvPolynomial.map (algebraMap ℝ ℂ) P
  have hPC : P_C = 0 := by
    apply mvPoly_eq_zero_of_growth_chain_seq hg r tendsto_natCast_atTop_atTop P_C
    have hzero : (fun n : ℕ => MvPolynomial.eval (fun i : Fin r => (g i.1 (n : ℝ) : ℂ)) P_C) =
        fun _ => 0 := by
      ext n
      have hn := congrFun hP (n : ℝ)
      rw [aeval_fun_apply, Pi.zero_apply] at hn
      dsimp only [P_C]
      rw [eval_map_ofReal, hn, Complex.ofReal_zero]
    rw [hzero]
    exact tendsto_const_nhds
  exact MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
    (by simpa [P_C] using hPC)

/-- The `s`-chart real scale hierarchy: `sScale 0 = id`, `sScale (k + 1) = realTowerGen (k + 1)`. -/
noncomputable def sScale : ℕ → ℝ → ℝ
  | 0 => id
  | k + 1 => realTowerGen (k + 1)

/-- The `s`-chart complex scale hierarchy: `complexSScale 0 = id`,
`complexSScale (k + 1) = towerGen (k + 1)`. -/
noncomputable def complexSScale : ℕ → ℂ → ℂ
  | 0 => id
  | k + 1 => towerGen (k + 1)

theorem complexSScale_ofReal (m : ℕ) (s : ℝ) :
    complexSScale m (s : ℂ) = (sScale m s : ℂ) := by
  cases m with
  | zero => rfl
  | succ k => exact towerGen_ofReal (k + 1) s

/-- `sScale` forms a verified super-polynomial growth chain on `ℝ`. -/
theorem isSuperPolyGrowthChain_sScale : IsSuperPolyGrowthChain sScale where
  tendsto_atTop m := by
    cases m with
    | zero => exact tendsto_id
    | succ k => exact tendsto_realTowerGen_atTop (Nat.succ_pos k)
  pow_div_succ m M := by
    cases m with
    | zero => exact tendsto_pow_div_realTowerGen_one M
    | succ k => exact tendsto_realTowerGen_pow_div_succ (Nat.succ_pos k) M

/-- Arbitrary-height real functional algebraic independence of `(id, realTowerGen 1, ..., realTowerGen r)`. -/
theorem algIndep_real_sScale (r : ℕ) :
    AlgebraicIndependent ℝ (fun (i : Fin r) => sScale i.1) :=
  algIndep_real_of_growth_chain isSuperPolyGrowthChain_sScale r

/-- **1a. Real 5-Tuple Functional Algebraic Independence (`algIndep_real_towerGen_five`):**
`(id, realTowerGen 1, realTowerGen 2, realTowerGen 3, realTowerGen 4)` are algebraically
independent over `ℝ` in the ring `ℝ → ℝ`. -/
theorem algIndep_real_towerGen_five :
    AlgebraicIndependent ℝ
      ![(id : ℝ → ℝ), realTowerGen 1, realTowerGen 2, realTowerGen 3, realTowerGen 4] := by
  have heq : ![(id : ℝ → ℝ), realTowerGen 1, realTowerGen 2, realTowerGen 3, realTowerGen 4] =
      (fun i : Fin 5 => sScale i.1) := by
    ext i s
    fin_cases i <;> rfl
  rw [heq]
  exact algIndep_real_sScale 5

/-- Arbitrary-height complex functional algebraic independence of
`(id, towerGen 1, ..., towerGen r)` over `ℂ` in `ℂ → ℂ`. -/
theorem algIndep_complex_sScale (r : ℕ) :
    AlgebraicIndependent ℂ (fun (i : Fin r) => complexSScale i.1) := by
  rw [algebraicIndependent_iff]
  intro P hP
  apply mvPoly_eq_zero_of_growth_chain_seq isSuperPolyGrowthChain_sScale r
    tendsto_natCast_atTop_atTop P
  have hzero : (fun n : ℕ => MvPolynomial.eval (fun i : Fin r => (sScale i.1 (n : ℝ) : ℂ)) P) =
      fun _ => 0 := by
    ext n
    have hn := congrFun hP ((n : ℝ) : ℂ)
    rw [aeval_fun_apply, Pi.zero_apply] at hn
    have hv : (fun i : Fin r => (sScale i.1 (n : ℝ) : ℂ)) =
        (fun i : Fin r => complexSScale i.1 ((n : ℝ) : ℂ)) := by
      ext i
      exact (complexSScale_ofReal i.1 (n : ℝ)).symm
    rwa [hv]
  rw [hzero]
  exact tendsto_const_nhds

/-- **1b. Complex 5-Tuple Functional Algebraic Independence (`algIndep_complex_towerGen_five`):**
`(id, towerGen 1, towerGen 2, towerGen 3, towerGen 4)` are algebraically independent over `ℂ`
in the ring `ℂ → ℂ`. -/
theorem algIndep_complex_towerGen_five :
    AlgebraicIndependent ℂ
      ![(id : ℂ → ℂ), towerGen 1, towerGen 2, towerGen 3, towerGen 4] := by
  have heq : ![(id : ℂ → ℂ), towerGen 1, towerGen 2, towerGen 3, towerGen 4] =
      (fun i : Fin 5 => complexSScale i.1) := by
    ext i s
    fin_cases i <;> rfl
  rw [heq]
  exact algIndep_complex_sScale 5

/-! ## Section 4: `2π`-Periodic Sampling & 6-Tuple Functional Ax–Schanuel (`trdeg_ℂ = 6`) -/

/-- Real part of `e^{ix}` for real `x` is `Real.cos x`. -/
theorem exp_I_mul_ofReal_re (x : ℝ) :
    (Complex.exp (Complex.I * (x : ℂ))).re = Real.cos x := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]

/-- `2π`-periodicity of `s ↦ exp(i ω s)` along `s_n = s₀ + (2π / |ω|) n` for any `ω ≠ 0`. -/
theorem exp_I_freq_periodic (ω s₀ : ℝ) (hω : ω ≠ 0) (n : ℕ) :
    Complex.exp (Complex.I * (ω : ℂ) * ((s₀ + 2 * Real.pi / |ω| * (n : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (ω : ℂ) * (s₀ : ℂ)) := by
  rcases lt_trichotomy ω 0 with hneg | rfl | hpos
  · have habs : |ω| = -ω := abs_of_neg hneg
    have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    have hsplit :
        Complex.I * (ω : ℂ) * ((s₀ + 2 * Real.pi / |ω| * (n : ℝ) : ℝ) : ℂ) =
          Complex.I * (ω : ℂ) * (s₀ : ℂ) - (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [habs]
      push_cast
      field_simp [hωC]
      ring
    rw [hsplit, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_nat_mul,
      Complex.exp_two_pi_mul_I, one_pow, inv_one, mul_one]
  · exact absurd rfl hω
  · have habs : |ω| = ω := abs_of_pos hpos
    have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    have hsplit :
        Complex.I * (ω : ℂ) * ((s₀ + 2 * Real.pi / |ω| * (n : ℝ) : ℝ) : ℂ) =
          Complex.I * (ω : ℂ) * (s₀ : ℂ) + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [habs]
      push_cast
      field_simp [hωC]
    rw [hsplit, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

/-- Exact `ω = 1` specialization: `exp(I * (s₀ + 2π n)) = exp(I * s₀)`. -/
theorem exp_I_add_two_pi_nat (s₀ : ℝ) (n : ℕ) :
    Complex.exp (Complex.I * ((s₀ + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (s₀ : ℂ)) := by
  have h := exp_I_freq_periodic 1 s₀ one_ne_zero n
  simpa using h

/-- For any `ω ≠ 0` and `s₀ : ℝ`, `s_n = s₀ + (2π / |ω|) n → +∞` as `n → ∞`. -/
theorem tendsto_periodic_seq_atTop (ω s₀ : ℝ) (hω : ω ≠ 0) :
    Tendsto (fun n : ℕ => s₀ + 2 * Real.pi / |ω| * (n : ℝ)) atTop atTop := by
  have hstep : 0 < 2 * Real.pi / |ω| := div_pos (by positivity) (abs_pos.mpr hω)
  exact tendsto_atTop_add_const_left atTop s₀
    (Tendsto.const_mul_atTop hstep tendsto_natCast_atTop_atTop)

/-- **General Periodic-Plus-Tower Functional Algebraic Independence (`r + 1` functions, any `ω ≠ 0`):**
For any nonzero real frequency `ω ≠ 0` and any `r : ℕ`, `exp(I * ω * s)` together with
`complexSScale 0, ..., complexSScale (r - 1)` is algebraically independent over `ℂ` in `ℂ → ℂ`. -/
theorem algIndep_expI_freq_cons_sScale (r : ℕ) {ω : ℝ} (hω : ω ≠ 0) :
    AlgebraicIndependent ℂ
      (Fin.cons (α := fun _ => ℂ → ℂ)
        (fun s : ℂ => Complex.exp (Complex.I * (ω : ℂ) * s))
        (fun i : Fin r => complexSScale i.1)) := by
  rw [algebraicIndependent_iff]
  intro P hP
  let Q : Polynomial (MvPolynomial (Fin r) ℂ) := MvPolynomial.finSuccEquiv ℂ r P
  have hQ_eval_zero : ∀ s₀ : ℝ,
      Polynomial.eval (MvPolynomial.C (Complex.exp (Complex.I * (ω : ℂ) * (s₀ : ℂ)))) Q = 0 := by
    intro s₀
    let ζ : ℂ := Complex.exp (Complex.I * (ω : ℂ) * (s₀ : ℂ))
    let sSeq : ℕ → ℝ := fun n => s₀ + 2 * Real.pi / |ω| * (n : ℝ)
    apply mvPoly_eq_zero_of_growth_chain_seq isSuperPolyGrowthChain_sScale r
      (tendsto_periodic_seq_atTop ω s₀ hω) (Polynomial.eval (MvPolynomial.C ζ) Q)
    have hzero : (fun n : ℕ =>
        MvPolynomial.eval (fun i : Fin r => (sScale i.1 (sSeq n) : ℂ))
          (Polynomial.eval (MvPolynomial.C ζ) Q)) = fun _ => 0 := by
      ext n
      have hhom := Polynomial.hom_eval₂ Q (RingHom.id (MvPolynomial (Fin r) ℂ))
        (MvPolynomial.eval (fun i : Fin r => (sScale i.1 (sSeq n) : ℂ))) (MvPolynomial.C ζ)
      simp only [RingHom.comp_id, MvPolynomial.eval_C] at hhom
      change (MvPolynomial.eval (fun i : Fin r => (sScale i.1 (sSeq n) : ℂ)))
        (Polynomial.eval₂ (RingHom.id _) (MvPolynomial.C ζ) Q) = 0
      rw [hhom, ← Polynomial.eval_map, ← MvPolynomial.eval_eq_eval_mv_eval']
      dsimp only [ζ, sSeq]
      rw [← exp_I_freq_periodic ω s₀ hω n]
      have hn := congrFun hP ((s₀ + 2 * Real.pi / |ω| * (n : ℝ) : ℝ) : ℂ)
      rw [aeval_fun_apply, Pi.zero_apply] at hn
      have hcons :
          Fin.cons
            (Complex.exp (Complex.I * (ω : ℂ) * ((s₀ + 2 * Real.pi / |ω| * (n : ℝ) : ℝ) : ℂ)))
            (fun i : Fin r => (sScale i.1 (s₀ + 2 * Real.pi / |ω| * (n : ℝ)) : ℂ)) =
          (fun j : Fin (r + 1) =>
            Fin.cons (α := fun _ => ℂ → ℂ)
              (fun s : ℂ => Complex.exp (Complex.I * (ω : ℂ) * s))
              (fun i : Fin r => complexSScale i.1) j
              ((s₀ + 2 * Real.pi / |ω| * (n : ℝ) : ℝ) : ℂ)) := by
        ext j
        refine Fin.cases rfl (fun i => ?_) j
        exact (complexSScale_ofReal i.1 (s₀ + 2 * Real.pi / |ω| * (n : ℝ))).symm
      rwa [hcons]
    rw [hzero]
    exact tendsto_const_nhds
  let samplePt : Fin (Q.natDegree + 1) → ℝ :=
    fun m => 1 / (|ω| * ((m.1 : ℝ) + 1))
  let pts : Fin (Q.natDegree + 1) → MvPolynomial (Fin r) ℂ :=
    fun m => MvPolynomial.C (Complex.exp (Complex.I * (ω : ℂ) * (samplePt m : ℂ)))
  have habs_pos : 0 < |ω| := abs_pos.mpr hω
  have harg_mem : ∀ m, |ω| * samplePt m ∈ Set.Icc (0 : ℝ) Real.pi := by
    intro m
    have hm_pos : 0 < (m.1 : ℝ) + 1 := by positivity
    have hval : |ω| * samplePt m = 1 / ((m.1 : ℝ) + 1) := by
      dsimp [samplePt]
      field_simp [habs_pos.ne']
    rw [hval]
    refine ⟨by positivity, ?_⟩
    have hle1 : 1 / ((m.1 : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m.1]) hm_pos.le
    linarith [Real.pi_gt_three]
  have hcos_eq : ∀ s : ℝ,
      (Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))).re = Real.cos (|ω| * s) := by
    intro s
    have hmul : Complex.I * (ω : ℂ) * (s : ℂ) = Complex.I * ((ω * s : ℝ) : ℂ) := by
      push_cast; ring
    rw [hmul, exp_I_mul_ofReal_re]
    rcases lt_or_gt_of_ne hω with hneg | hpos
    · rw [abs_of_neg hneg, neg_mul, Real.cos_neg]
    · rw [abs_of_pos hpos]
  have hpts_inj : Function.Injective pts := by
    intro a b hab
    have hC := MvPolynomial.C_injective (Fin r) ℂ hab
    have hcos : Real.cos (|ω| * samplePt a) = Real.cos (|ω| * samplePt b) := by
      have hre := congrArg Complex.re hC
      simpa [hcos_eq] using hre
    have harg_eq : |ω| * samplePt a = |ω| * samplePt b :=
      Real.strictAntiOn_cos.injOn (harg_mem a) (harg_mem b) hcos
    have hsa_eq : samplePt a = samplePt b := mul_left_cancel₀ habs_pos.ne' harg_eq
    have hinv_eq : (|ω| * ((a.1 : ℝ) + 1))⁻¹ = (|ω| * ((b.1 : ℝ) + 1))⁻¹ := by
      simpa [samplePt, one_div] using hsa_eq
    have hdenom_eq : |ω| * ((a.1 : ℝ) + 1) = |ω| * ((b.1 : ℝ) + 1) := inv_injective hinv_eq
    have hnat_eq : (a.1 : ℝ) + 1 = (b.1 : ℝ) + 1 := mul_left_cancel₀ habs_pos.ne' hdenom_eq
    ext
    exact_mod_cast (by linarith : (a.1 : ℝ) = (b.1 : ℝ))
  have hQ_zero : Q = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hpts_inj
      (fun m => hQ_eval_zero (samplePt m)) (by simp)
  exact (MvPolynomial.finSuccEquiv ℂ r).injective (by simpa [Q] using hQ_zero)

/-- The canonical 6-tuple `(s, e^{is}, f_1(s), f_2(s), f_3(s), f_4(s))` of entire functions on `ℂ`. -/
noncomputable def eulerTowerSix : Fin 6 → ℂ → ℂ :=
  ![(fun s : ℂ => s),
    (fun s : ℂ => Complex.exp (Complex.I * s)),
    towerGen 1,
    towerGen 2,
    towerGen 3,
    towerGen 4]

/-- **2. Full 6-Tuple Functional Ax–Schanuel (`algIndep_euler_and_towerGen_six`):**
The 6 entire functions `(s, e^{is}, towerGen 1, towerGen 2, towerGen 3, towerGen 4)` are
unconditionally algebraically independent over `ℂ` in `ℂ → ℂ`. -/
theorem algIndep_euler_and_towerGen_six :
    AlgebraicIndependent ℂ
      ![(fun s : ℂ => s),
        (fun s : ℂ => Complex.exp (Complex.I * s)),
        towerGen 1,
        towerGen 2,
        towerGen 3,
        towerGen 4] := by
  let τ : Fin 6 → Fin 6 := ![1, 0, 2, 3, 4, 5]
  have hτ_inj : Function.Injective τ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> revert hab <;> decide
  have hbase := (algIndep_expI_freq_cons_sScale 5 one_ne_zero).comp τ hτ_inj
  have heq :
      (Fin.cons (α := fun _ => ℂ → ℂ)
        (fun s : ℂ => Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * s))
        (fun i : Fin 5 => complexSScale i.1) ∘ τ) =
      ![(fun s : ℂ => s),
        (fun s : ℂ => Complex.exp (Complex.I * s)),
        towerGen 1,
        towerGen 2,
        towerGen 3,
        towerGen 4] := by
    ext i s
    fin_cases i
    · rfl
    · simp [τ]
    · rfl
    · rfl
    · rfl
    · rfl
  rwa [heq] at hbase

theorem algIndep_eulerTowerSix : AlgebraicIndependent ℂ eulerTowerSix :=
  algIndep_euler_and_towerGen_six

/-- Frequency/power generalization: for any nonzero real frequency `ω ≠ 0`,
`(s, e^{i ω s}, towerGen 1, towerGen 2, towerGen 3, towerGen 4)` is algebraically independent
over `ℂ`. -/
theorem algIndep_freq_euler_and_towerGen_six {ω : ℝ} (hω : ω ≠ 0) :
    AlgebraicIndependent ℂ
      ![(fun s : ℂ => s),
        (fun s : ℂ => Complex.exp (Complex.I * (ω : ℂ) * s)),
        towerGen 1,
        towerGen 2,
        towerGen 3,
        towerGen 4] := by
  let τ : Fin 6 → Fin 6 := ![1, 0, 2, 3, 4, 5]
  have hτ_inj : Function.Injective τ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> revert hab <;> decide
  have hbase := (algIndep_expI_freq_cons_sScale 5 hω).comp τ hτ_inj
  have heq :
      (Fin.cons (α := fun _ => ℂ → ℂ)
        (fun s : ℂ => Complex.exp (Complex.I * (ω : ℂ) * s))
        (fun i : Fin 5 => complexSScale i.1) ∘ τ) =
      ![(fun s : ℂ => s),
        (fun s : ℂ => Complex.exp (Complex.I * (ω : ℂ) * s)),
        towerGen 1,
        towerGen 2,
        towerGen 3,
        towerGen 4] := by
    ext i s
    fin_cases i <;> rfl
  rwa [heq] at hbase

/-- Conjugate Euler oscillator (`ω = -1`): `(s, e^{-is}, towerGen 1, ..., towerGen 4)` is
algebraically independent over `ℂ`. -/
theorem algIndep_conj_euler_and_towerGen_six :
    AlgebraicIndependent ℂ
      ![(fun s : ℂ => s),
        (fun s : ℂ => Complex.exp (-Complex.I * s)),
        towerGen 1,
        towerGen 2,
        towerGen 3,
        towerGen 4] := by
  simpa using algIndep_freq_euler_and_towerGen_six (ω := -1) (by norm_num)

/-- Real oscillatory 6-tuple `(id, cos, realTowerGen 1, ..., realTowerGen 4)` is algebraically
independent over `ℝ` in `ℝ → ℝ` (deduced from `2π`-periodicity of `cos` + `sScale` dominance). -/
theorem algIndep_cos_and_realTowerGen_six :
    AlgebraicIndependent ℝ
      ![(id : ℝ → ℝ), Real.cos, realTowerGen 1, realTowerGen 2, realTowerGen 3, realTowerGen 4] := by
  let v : Fin 6 → ℝ → ℝ :=
    ![Real.cos, (id : ℝ → ℝ), realTowerGen 1, realTowerGen 2, realTowerGen 3, realTowerGen 4]
  have hv : AlgebraicIndependent ℝ v := by
    rw [algebraicIndependent_iff]
    intro P hP
    let P_C : MvPolynomial (Fin 6) ℂ := MvPolynomial.map (algebraMap ℝ ℂ) P
    let Q : Polynomial (MvPolynomial (Fin 5) ℂ) := MvPolynomial.finSuccEquiv ℂ 5 P_C
    have hQ_zero_at : ∀ s₀ : ℝ,
        Polynomial.eval (MvPolynomial.C (Real.cos s₀ : ℂ)) Q = 0 := by
      intro s₀
      let c₀ : ℂ := (Real.cos s₀ : ℂ)
      let sSeq : ℕ → ℝ := fun n => s₀ + 2 * Real.pi * (n : ℝ)
      apply mvPoly_eq_zero_of_growth_chain_seq isSuperPolyGrowthChain_sScale 5
        (by simpa using tendsto_periodic_seq_atTop 1 s₀ one_ne_zero)
        (Polynomial.eval (MvPolynomial.C c₀) Q)
      have hzero : (fun n : ℕ =>
          MvPolynomial.eval (fun i : Fin 5 => (sScale i.1 (sSeq n) : ℂ))
            (Polynomial.eval (MvPolynomial.C c₀) Q)) = fun _ => 0 := by
        ext n
        have hhom := Polynomial.hom_eval₂ Q (RingHom.id (MvPolynomial (Fin 5) ℂ))
          (MvPolynomial.eval (fun i : Fin 5 => (sScale i.1 (sSeq n) : ℂ))) (MvPolynomial.C c₀)
        simp only [RingHom.comp_id, MvPolynomial.eval_C] at hhom
        change (MvPolynomial.eval (fun i : Fin 5 => (sScale i.1 (sSeq n) : ℂ)))
          (Polynomial.eval₂ (RingHom.id _) (MvPolynomial.C c₀) Q) = 0
        rw [hhom, ← Polynomial.eval_map, ← MvPolynomial.eval_eq_eval_mv_eval']
        have hcos_per : Real.cos (sSeq n) = Real.cos s₀ := by
          dsimp [sSeq]
          have : s₀ + 2 * Real.pi * (n : ℝ) = s₀ + (n : ℝ) * (2 * Real.pi) := by ring
          rw [this, Real.cos_add_nat_mul_two_pi]
        dsimp only [c₀]
        rw [← hcos_per]
        have hn := congrFun hP (sSeq n)
        rw [aeval_fun_apply, Pi.zero_apply] at hn
        have hmap := congrArg (algebraMap ℝ ℂ) hn
        simp only [map_zero] at hmap
        have heval_map :
            MvPolynomial.eval
              (Fin.cons (Real.cos (sSeq n) : ℂ)
                (fun i : Fin 5 => (sScale i.1 (sSeq n) : ℂ))) P_C =
            algebraMap ℝ ℂ (MvPolynomial.eval (fun j : Fin 6 => v j (sSeq n)) P) := by
          dsimp only [P_C]
          have hfun :
              Fin.cons (Real.cos (sSeq n) : ℂ) (fun i : Fin 5 => (sScale i.1 (sSeq n) : ℂ)) =
                (fun j : Fin 6 => (v j (sSeq n) : ℂ)) := by
            ext j
            fin_cases j <;> rfl
          rw [hfun, eval_map_ofReal]
          rfl
        rwa [heval_map]
      rw [hzero]
      exact tendsto_const_nhds
    let pts : Fin (Q.natDegree + 1) → MvPolynomial (Fin 5) ℂ :=
      fun m => MvPolynomial.C (Real.cos (1 / ((m.1 : ℝ) + 1)) : ℂ)
    have hpts_inj : Function.Injective pts := by
      intro a b hab
      have hC := MvPolynomial.C_injective (Fin 5) ℂ hab
      have hcos : Real.cos (1 / ((a.1 : ℝ) + 1)) = Real.cos (1 / ((b.1 : ℝ) + 1)) :=
        Complex.ofReal_injective hC
      have hmem : ∀ m : Fin (Q.natDegree + 1), 1 / ((m.1 : ℝ) + 1) ∈ Set.Icc (0 : ℝ) Real.pi := by
        intro m
        have hm_pos : 0 < (m.1 : ℝ) + 1 := by positivity
        refine ⟨by positivity, ?_⟩
        have hle1 : 1 / ((m.1 : ℝ) + 1) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m.1]) hm_pos.le
        linarith [Real.pi_gt_three]
      have harg := Real.strictAntiOn_cos.injOn (hmem a) (hmem b) hcos
      have hinv : (((a.1 : ℝ) + 1))⁻¹ = (((b.1 : ℝ) + 1))⁻¹ := by simpa [one_div] using harg
      have hden := inv_injective hinv
      ext
      exact_mod_cast (by linarith : (a.1 : ℝ) = (b.1 : ℝ))
    have hQ0 : Q = 0 :=
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hpts_inj
        (fun m => hQ_zero_at (1 / ((m.1 : ℝ) + 1))) (by simp)
    have hPC0 : P_C = 0 := (MvPolynomial.finSuccEquiv ℂ 5).injective (by simpa [Q] using hQ0)
    exact MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
      (by simpa [P_C] using hPC0)
  let τ : Fin 6 → Fin 6 := ![1, 0, 2, 3, 4, 5]
  have hτ_inj : Function.Injective τ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> revert hab <;> decide
  have hcomp := hv.comp τ hτ_inj
  have heq : v ∘ τ =
      ![(id : ℝ → ℝ), Real.cos, realTowerGen 1, realTowerGen 2, realTowerGen 3, realTowerGen 4] := by
    ext i s
    fin_cases i <;> rfl
  rwa [heq] at hcomp

/-- Any `R`-subalgebra generated by an algebraically independent family over an integral domain `R`
is itself an integral domain. -/
theorem isDomain_adjoin_of_algIndep {ι R A : Type*} [CommRing R] [IsDomain R]
    [CommRing A] [Algebra R A] {v : ι → A} (hv : AlgebraicIndependent R v) :
    IsDomain (Algebra.adjoin R (Set.range v)) := by
  let e := hv.aevalEquiv
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨⟨fun {a b} hab => ?_⟩, ?_⟩
  · have h0 : e.symm a * e.symm b = 0 := by rw [← map_mul, hab, map_zero]
    rcases mul_eq_zero.mp h0 with ha | hb
    · exact Or.inl (e.symm.injective (ha.trans (map_zero _).symm))
    · exact Or.inr (e.symm.injective (hb.trans (map_zero _).symm))
  · exact ⟨⟨e 0, e 1, fun h => zero_ne_one (e.injective h)⟩⟩

/-- Canonical generators inside `Algebra.adjoin R (Set.range v)` inherit algebraic independence. -/
theorem algIndep_adjoin_gen {ι R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {v : ι → A} (hv : AlgebraicIndependent R v) :
    AlgebraicIndependent R
      (fun i : ι => (⟨v i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin R (Set.range v))) := by
  have hmap : ∀ Q : MvPolynomial ι R,
      (Algebra.adjoin R (Set.range v)).val
        (MvPolynomial.aeval (fun i : ι => (⟨v i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ :
          Algebra.adjoin R (Set.range v))) Q) = MvPolynomial.aeval v Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq =>
      rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp]
      simp
  rw [algebraicIndependent_iff]
  intro P hP
  apply algebraicIndependent_iff.mp hv P
  have hP' := hmap P
  rw [hP, map_zero] at hP'
  exact hP'.symm

/-- Algebraic independence is preserved under embedding an integral domain into its `FractionRing`. -/
theorem algIndep_fractionRing {ι K D : Type*} [Field K] [CommRing D] [IsDomain D]
    [Algebra K D] {w : ι → D} (hw : AlgebraicIndependent K w) :
    AlgebraicIndependent K (fun i : ι => algebraMap D (FractionRing D) (w i)) := by
  have hmap : ∀ Q : MvPolynomial ι K,
      algebraMap D (FractionRing D) (MvPolynomial.aeval w Q) =
        MvPolynomial.aeval (fun i : ι => algebraMap D (FractionRing D) (w i)) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp [← IsScalarTower.algebraMap_apply]
    | add p q hp hq =>
      rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  rw [algebraicIndependent_iff]
  intro P hP
  apply algebraicIndependent_iff.mp hw P
  apply IsFractionRing.injective D (FractionRing D)
  rw [map_zero, hmap P, hP]

/-- Exact transcendence degree `trdeg_ℂ = 6` of the `ℂ`-subalgebra generated by
`(s, e^{is}, towerGen 1, towerGen 2, towerGen 3, towerGen 4)`. -/
theorem trdeg_adjoin_euler_and_towerGen_six :
    Algebra.trdeg ℂ (Algebra.adjoin ℂ (Set.range eulerTowerSix)) = 6 := by
  have heq := algIndep_eulerTowerSix.aevalEquiv.symm.trdeg_eq
  rw [heq, MvPolynomial.trdeg_of_isDomain]
  simp

/-- The `ℂ`-subalgebra generated by `(s, e^{is}, f_1, f_2, f_3, f_4)` inside `ℂ → ℂ`. -/
abbrev EulerTowerRing : Type := Algebra.adjoin ℂ (Set.range eulerTowerSix)

noncomputable instance : IsDomain EulerTowerRing :=
  isDomain_adjoin_of_algIndep algIndep_eulerTowerSix

/-- The genuine rational function field `ℂ(s, e^{is}, f_1, f_2, f_3, f_4)` constructed as the
fraction ring of `EulerTowerRing`. -/
abbrev EulerTowerField : Type := FractionRing EulerTowerRing

/-- The 6 canonical generators inside `EulerTowerField`. -/
noncomputable def eulerTowerFieldSix (i : Fin 6) : EulerTowerField :=
  algebraMap EulerTowerRing EulerTowerField ⟨eulerTowerSix i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

theorem algIndep_eulerTowerFieldSix :
    AlgebraicIndependent ℂ eulerTowerFieldSix :=
  algIndep_fractionRing (algIndep_adjoin_gen algIndep_eulerTowerSix)

/-- Exact transcendence degree `trdeg_ℂ = 6` of the rational function field `EulerTowerField`. -/
theorem trdeg_eulerTowerField_eq_six :
    Algebra.trdeg ℂ EulerTowerField = 6 := by
  have _ : FaithfulSMul ℂ EulerTowerRing :=
    (faithfulSMul_iff_algebraMap_injective ℂ EulerTowerRing).mpr (RingHom.injective _)
  have _ : FaithfulSMul EulerTowerRing EulerTowerField :=
    (faithfulSMul_iff_algebraMap_injective EulerTowerRing EulerTowerField).mpr
      (IsFractionRing.injective EulerTowerRing EulerTowerField)
  have _ : Algebra.IsAlgebraic EulerTowerRing EulerTowerField :=
    IsLocalization.isAlgebraic EulerTowerField (nonZeroDivisors EulerTowerRing)
  have hadd := trdeg_add_eq (A := EulerTowerField) ℂ EulerTowerRing
  rw [trdeg_eq_zero (R := EulerTowerRing) (A := EulerTowerField), add_zero] at hadd
  rw [← hadd]
  exact trdeg_adjoin_euler_and_towerGen_six

/-! ## Section 5: Transcendence of `towerGen 4` & `^4 x` Over Lower Rungs + O3 Controls -/

/-- General lemma: in any field extension `E / F`, an element transcendental over `Algebra.adjoin F S`
is also transcendental over `IntermediateField.adjoin F S`. -/
theorem transcendental_intermediateField_adjoin_of_algebra_adjoin {F E : Type*}
    [Field F] [Field E] [Algebra F E] (S : Set E) {y : E}
    (htr : Transcendental (Algebra.adjoin F S) y) :
    Transcendental (IntermediateField.adjoin F S) y := by
  let A := Algebra.adjoin F S
  let K := IntermediateField.adjoin F S
  let ιAK : A →ₐ[F] K := Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin F S)
  let _ : Algebra A K := ιAK.toRingHom.toAlgebra
  have _ : IsScalarTower A K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : Algebra.IsAlgebraic A K := by
    refine ⟨fun z => ?_⟩
    have hz := z.2
    rw [IntermediateField.mem_adjoin_iff_div] at hz
    rcases hz with ⟨a, ha, b, hb, hdiv⟩
    by_cases hb0 : b = 0
    · have hz0 : z = 0 := Subtype.ext (by simp [hdiv, hb0])
      rw [hz0]
      exact isAlgebraic_zero
    · refine ⟨Polynomial.C (⟨b, hb⟩ : A) * Polynomial.X - Polynomial.C (⟨a, ha⟩ : A), ?_, ?_⟩
      · intro hp0
        have hc1 := congrArg (fun q : Polynomial A => q.coeff 1) hp0
        simp at hc1
        exact hb0 (congrArg Subtype.val hc1)
      · apply Subtype.ext
        have heval :
            Polynomial.aeval z
              (Polynomial.C (⟨b, hb⟩ : A) * Polynomial.X - Polynomial.C (⟨a, ha⟩ : A)) =
            algebraMap A K ⟨b, hb⟩ * z - algebraMap A K ⟨a, ha⟩ := by
          simp
        rw [heval]
        change b * z.1 - a = 0
        rw [hdiv, mul_div_cancel₀ a hb0, sub_self]
  intro halg
  exact htr (halg.restrictScalars A)

/-- **3a. Functional Transcendence of `towerGen 4` Over `ℂ[s, e^{is}, f_1, f_2, f_3]`
(`transcendental_tet4_function_over_euler_and_lower`):**
`towerGen 4` is transcendental over `Algebra.adjoin ℂ {id, exp(I·), towerGen 1, towerGen 2, towerGen 3}`
in `ℂ → ℂ`. -/
theorem transcendental_tet4_function_over_euler_and_lower :
    Transcendental
      (Algebra.adjoin ℂ
        {(id : ℂ → ℂ),
         (fun s : ℂ => Complex.exp (Complex.I * s)),
         towerGen 1,
         towerGen 2,
         towerGen 3})
      (towerGen 4) := by
  let S_idx : Set (Fin 6) := {0, 1, 2, 3, 4}
  have h5 : (5 : Fin 6) ∉ S_idx := by decide
  have himg : eulerTowerSix '' S_idx =
      {(id : ℂ → ℂ),
       (fun s : ℂ => Complex.exp (Complex.I * s)),
       towerGen 1,
       towerGen 2,
       towerGen 3} := by
    ext f
    simp only [S_idx, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl | rfl | rfl | rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨1, by simp, rfl⟩
      · exact ⟨2, by simp, rfl⟩
      · exact ⟨3, by simp, rfl⟩
      · exact ⟨4, by simp, rfl⟩
  rw [← himg]
  exact algIndep_eulerTowerSix.transcendental_adjoin (s := S_idx) (i := 5) h5

/-- **3b. Field-Level Transcendence of `towerGen 4` Over `ℂ(s, e^{is}, f_1, f_2, f_3)`:**
In `EulerTowerField`, `f_4` is transcendental over the intermediate field generated by
`s, e^{is}, f_1, f_2, f_3`. -/
theorem transcendental_tet4_field_over_euler_and_lower :
    Transcendental
      (IntermediateField.adjoin ℂ
        {eulerTowerFieldSix 0,
         eulerTowerFieldSix 1,
         eulerTowerFieldSix 2,
         eulerTowerFieldSix 3,
         eulerTowerFieldSix 4})
      (eulerTowerFieldSix 5) := by
  apply transcendental_intermediateField_adjoin_of_algebra_adjoin
  let S_idx : Set (Fin 6) := {0, 1, 2, 3, 4}
  have h5 : (5 : Fin 6) ∉ S_idx := by decide
  have himg : eulerTowerFieldSix '' S_idx =
      {eulerTowerFieldSix 0,
       eulerTowerFieldSix 1,
       eulerTowerFieldSix 2,
       eulerTowerFieldSix 3,
       eulerTowerFieldSix 4} := by
    ext f
    simp only [S_idx, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl | rfl | rfl | rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨1, by simp, rfl⟩
      · exact ⟨2, by simp, rfl⟩
      · exact ⟨3, by simp, rfl⟩
      · exact ⟨4, by simp, rfl⟩
  rw [← himg]
  exact algIndep_eulerTowerFieldSix.transcendental_adjoin (s := S_idx) (i := 5) h5

/-- The 4 real tetration functions `(x, x^x, ^3 x, ^4 x)` restricted to `Set.Ioi (1 : ℝ)`. -/
noncomputable def realTetFourIoi : Fin 4 → Set.Ioi (1 : ℝ) → ℝ :=
  ![fun x => x.1,
    fun x => x.1 ^ x.1,
    fun x => PiTower.tetration x.1 3,
    fun x => PiTower.tetration x.1 4]

/-- `(x, x^x, ^3 x, ^4 x)` are algebraically independent over `ℝ` on `(1, ∞)`. -/
theorem algIndep_realTetFourIoi :
    AlgebraicIndependent ℝ realTetFourIoi := by
  rw [algebraicIndependent_iff]
  intro P hP
  let P_C : MvPolynomial (Fin 4) ℂ := MvPolynomial.map (algebraMap ℝ ℂ) P
  let g4 : ℕ → ℝ → ℝ := fun m => realTowerGen (m + 1)
  have hg4 : IsSuperPolyGrowthChain g4 := {
    tendsto_atTop := fun m => tendsto_realTowerGen_atTop (Nat.succ_pos m)
    pow_div_succ := fun m M => tendsto_realTowerGen_pow_div_succ (Nat.succ_pos m) M
  }
  have hPC : P_C = 0 := by
    apply mvPoly_eq_zero_of_growth_chain_seq hg4 4
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop) P_C
    have hzero : (fun n : ℕ => MvPolynomial.eval (fun i : Fin 4 => (g4 i.1 ((n : ℝ) + 1) : ℂ)) P_C) =
        fun _ => 0 := by
      ext n
      let x_n : Set.Ioi (1 : ℝ) :=
        ⟨Real.exp ((n : ℝ) + 1), Real.one_lt_exp_iff.mpr (by positivity)⟩
      have hxn := congrFun hP x_n
      rw [aeval_fun_apply, Pi.zero_apply] at hxn
      have hmap := congrArg (algebraMap ℝ ℂ) hxn
      simp only [map_zero] at hmap
      have heval :
          MvPolynomial.eval (fun i : Fin 4 => (g4 i.1 ((n : ℝ) + 1) : ℂ)) P_C =
            algebraMap ℝ ℂ (MvPolynomial.eval (fun i : Fin 4 => realTetFourIoi i x_n) P) := by
        dsimp only [P_C]
        have hfun :
            (fun i : Fin 4 => (g4 i.1 ((n : ℝ) + 1) : ℂ)) =
              (fun i : Fin 4 => (realTetFourIoi i x_n : ℂ)) := by
          ext i
          congr 1
          dsimp only [g4]
          rw [realTowerGen_eq_tetration_exp]
          fin_cases i
          · simp [realTetFourIoi, x_n]
          · simp [realTetFourIoi, x_n, PiTower.tetration_two]
          · rfl
          · rfl
        rw [hfun, eval_map_ofReal]
        rfl
      rwa [heval]
    rw [hzero]
    exact tendsto_const_nhds
  exact MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
    (by simpa [P_C] using hPC)

/-- **3c. Transcendence of `x ↦ PiTower.tetration x 4` on `(1, ∞)` Over `ℝ[x, x^x, ^3 x]`:**
`fun x : Set.Ioi (1 : ℝ) => PiTower.tetration x.1 4` is not algebraic over
`Algebra.adjoin ℝ {x, x^x, ^3 x}` on `(1, ∞)`. -/
theorem transcendental_tet4_on_Ioi_one :
    Transcendental
      (Algebra.adjoin ℝ
        {(fun x : Set.Ioi (1 : ℝ) => x.1),
         (fun x : Set.Ioi (1 : ℝ) => x.1 ^ x.1),
         (fun x : Set.Ioi (1 : ℝ) => PiTower.tetration x.1 3)})
      (fun x : Set.Ioi (1 : ℝ) => PiTower.tetration x.1 4) := by
  let S_idx : Set (Fin 4) := {0, 1, 2}
  have h3 : (3 : Fin 4) ∉ S_idx := by decide
  have himg : realTetFourIoi '' S_idx =
      {(fun x : Set.Ioi (1 : ℝ) => x.1),
       (fun x : Set.Ioi (1 : ℝ) => x.1 ^ x.1),
       (fun x : Set.Ioi (1 : ℝ) => PiTower.tetration x.1 3)} := by
    ext f
    simp only [S_idx, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl | rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨1, by simp, rfl⟩
      · exact ⟨2, by simp, rfl⟩
  rw [← himg]
  exact algIndep_realTetFourIoi.transcendental_adjoin (s := S_idx) (i := 3) h3

/-- The integral domain `ℝ[x, x^x, ^3 x, ^4 x]` of functions on `(1, ∞)`. -/
abbrev RealTetFourRingIoi : Type := Algebra.adjoin ℝ (Set.range realTetFourIoi)

noncomputable instance : IsDomain RealTetFourRingIoi :=
  isDomain_adjoin_of_algIndep algIndep_realTetFourIoi

/-- The rational function field `ℝ(x, x^x, ^3 x, ^4 x)` on `(1, ∞)`. -/
abbrev RealTetFourFieldIoi : Type := FractionRing RealTetFourRingIoi

/-- Canonical images of `(x, x^x, ^3 x, ^4 x)` on `(1, ∞)` inside `RealTetFourFieldIoi`. -/
noncomputable def realTetFourFieldElem (i : Fin 4) : RealTetFourFieldIoi :=
  algebraMap RealTetFourRingIoi RealTetFourFieldIoi
    ⟨realTetFourIoi i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

theorem algIndep_realTetFourFieldElem :
    AlgebraicIndependent ℝ realTetFourFieldElem :=
  algIndep_fractionRing (algIndep_adjoin_gen algIndep_realTetFourIoi)

/-- **3d. Transcendence of `x ↦ PiTower.tetration x 4` Over the Rational Function Field
`ℝ(x, x^x, ^3 x)` on `(1, ∞)`:**
`realTetFourFieldElem 3` (`^4 x` on `(1, ∞)`) is not algebraic over
`IntermediateField.adjoin ℝ {x, x^x, ^3 x}`. -/
theorem not_isAlgebraic_tet4_over_ratFunc_Ioi_one :
    ¬ IsAlgebraic
      (IntermediateField.adjoin ℝ
        {realTetFourFieldElem 0, realTetFourFieldElem 1, realTetFourFieldElem 2})
      (realTetFourFieldElem 3) := by
  change Transcendental _ _
  apply transcendental_intermediateField_adjoin_of_algebra_adjoin
  let S_idx : Set (Fin 4) := {0, 1, 2}
  have h3 : (3 : Fin 4) ∉ S_idx := by decide
  have himg : realTetFourFieldElem '' S_idx =
      {realTetFourFieldElem 0, realTetFourFieldElem 1, realTetFourFieldElem 2} := by
    ext f
    simp only [S_idx, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl | rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨1, by simp, rfl⟩
      · exact ⟨2, by simp, rfl⟩
  rw [← himg]
  exact algIndep_realTetFourFieldElem.transcendental_adjoin (s := S_idx) (i := 3) h3

/-- Also in the full real function algebra `ℝ → ℝ`, `fun x : ℝ => PiTower.tetration x 4` is not
algebraic over `Algebra.adjoin ℝ {x, x^x, ^3 x}`. -/
theorem not_isAlgebraic_tet4_real_fun :
    ¬ IsAlgebraic
      (Algebra.adjoin ℝ
        {(fun x : ℝ => x),
         (fun x : ℝ => x ^ x),
         (fun x : ℝ => PiTower.tetration x 3)})
      (fun x : ℝ => PiTower.tetration x 4) := by
  let S_full : Set (ℝ → ℝ) :=
    {(fun x : ℝ => x), (fun x : ℝ => x ^ x), (fun x : ℝ => PiTower.tetration x 3)}
  let v_full : Fin 4 → ℝ → ℝ :=
    ![(fun x : ℝ => x),
      (fun x : ℝ => x ^ x),
      (fun x : ℝ => PiTower.tetration x 3),
      (fun x : ℝ => PiTower.tetration x 4)]
  have hind_full : AlgebraicIndependent ℝ v_full := by
    rw [algebraicIndependent_iff]
    intro P hP
    apply (algebraicIndependent_iff.mp algIndep_realTetFourIoi) P
    ext x
    have hx := congrFun hP x.1
    rw [aeval_fun_apply, Pi.zero_apply] at hx ⊢
    have hv : (fun i : Fin 4 => realTetFourIoi i x) = (fun i : Fin 4 => v_full i x.1) := by
      ext i; fin_cases i <;> rfl
    rwa [hv]
  change Transcendental _ _
  let S_idx : Set (Fin 4) := {0, 1, 2}
  have h3 : (3 : Fin 4) ∉ S_idx := by decide
  have himg : v_full '' S_idx = S_full := by
    ext f
    simp only [S_idx, S_full, v_full, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl | rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨1, by simp, rfl⟩
      · exact ⟨2, by simp, rfl⟩
  change Transcendental (Algebra.adjoin ℝ S_full) (v_full 3)
  rw [← himg]
  exact hind_full.transcendental_adjoin (s := S_idx) (i := 3) h3

/-! ### O3 Negative Controls & Pointwise Specialization Collapse Witnesses -/

/-- **4. O3 Negative Control (`o3_not_algIndep_towerGen_one_and_sq`):**
`![towerGen 1, fun s => (towerGen 1 s) ^ 2]` is NOT algebraically independent over `ℂ`,
witnessed explicitly by `X 1 - (X 0)^2`. -/
theorem o3_not_algIndep_towerGen_one_and_sq :
    ¬ AlgebraicIndependent ℂ ![towerGen 1, fun s : ℂ => (towerGen 1 s) ^ 2] := by
  rw [algebraicIndependent_iff]
  intro h
  let P : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1 - (MvPolynomial.X 0) ^ 2
  have hP_eval : MvPolynomial.aeval (![towerGen 1, fun s : ℂ => (towerGen 1 s) ^ 2]) P = 0 := by
    ext s
    simp [P]
  have hP0 : P = 0 := h P hP_eval
  have h10 : MvPolynomial.eval ![(0 : ℂ), (1 : ℂ)] P = 0 := by rw [hP0, map_zero]
  norm_num [P] at h10

/-- **O3 Negative Control (Euler + Conjugate Oscillator Dependence):**
`exp(I * s)` and `exp(-I * s)` satisfy `X 0 * X 1 - 1 = 0`, so adjoining both drops rank. -/
theorem o3_not_algIndep_euler_and_conj :
    ¬ AlgebraicIndependent ℂ
      ![(fun s : ℂ => Complex.exp (Complex.I * s)),
        (fun s : ℂ => Complex.exp (-Complex.I * s))] := by
  rw [algebraicIndependent_iff]
  intro h
  let P : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 * MvPolynomial.X 1 - 1
  have hP_eval :
      MvPolynomial.aeval
        ![(fun s : ℂ => Complex.exp (Complex.I * s)),
          (fun s : ℂ => Complex.exp (-Complex.I * s))] P = 0 := by
    ext s
    simp only [P, map_sub, map_mul, map_one, Pi.sub_apply, Pi.mul_apply, Pi.one_apply,
      Pi.zero_apply, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← Complex.exp_add]
    have hadd : Complex.I * s + -Complex.I * s = 0 := by ring
    rw [hadd, Complex.exp_zero, sub_self]
  have hP0 : P = 0 := h P hP_eval
  have h00 : MvPolynomial.eval ![(0 : ℂ), (0 : ℂ)] P = 0 := by rw [hP0, map_zero]
  norm_num [P] at h00

/-- **Pointwise Specialization Collapse Witness at `s = Complex.I * Real.pi`:**
Although `(s, e^{is}, towerGen 1, ..., towerGen 4)` has functional transcendence degree `6` over `ℂ`,
at the special point `s = i π` EVERY tower rung collapses to `-1` (`towerGen k (i π) = -1` for all `k ≥ 1`),
demonstrating concretely why functional Ax–Schanuel does not specialize to arbitrary points without
arithmetic non-degeneracy hypotheses. -/
theorem o3_towerGen_at_I_mul_pi {k : ℕ} (hk : 1 ≤ k) :
    towerGen k (Complex.I * (Real.pi : ℂ)) = -1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [towerGen_one, mul_comm, Complex.exp_pi_mul_I]
    | succ m =>
      rw [towerGen_succ, ih (Nat.succ_pos m), mul_neg_one, Complex.exp_neg, mul_comm,
        Complex.exp_pi_mul_I]
      norm_num

end PiTower.Staging.W5A1FunctionalAxSchanuel
