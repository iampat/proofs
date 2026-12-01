import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Polynomial
import PiTower.Verified.Defs

/-!
# Round 8 Wave 5 (`w5_a3_non_holonomic_barrier`): Unconditional Non-Holonomicity (Non-D-Finiteness) Barrier for Tetration Generating Functions `f₂(s) = exp(s * exp s)` and `f₃(s) = exp(s * f₂(s))`

Track A (`tet4_pi`), Niche `N2_deriv_pinning`.

This module proves unconditionally in Lean 4 (zero `sorry`, zero custom axioms) that the real
tetration generating functions `f₂(s) = exp(s * exp s)` and `f₃(s) = exp(s * f₂(s))` are
**non-holonomic** (**non-$D$-finite**): neither satisfies any nontrivial homogeneous linear
ordinary differential equation
$$\sum_{j=0}^r P_j(s)\, y^{(j)}(s) = 0, \qquad P_j \in \mathbb{R}[X]$$
of any order `r : ℕ` and any polynomial degree. This formally rules out the entire classical
Siegel–Shidlovskii $E$-function / $D$-finite differential equation framework for tetration towers
at height `k ≥ 2`.

## Main Results

1. **Exact Jet Polynomial Expansion for `f₂(s) = exp(s * exp s)` (`Section 1`):**
   - Defines `f1`, `f2`, `f3` (`f₁`, `f₂`, `f₃`) and the explicit bivariate polynomial-exponential
     table `f2Coeff : ℕ → ℕ → Polynomial ℝ`.
   - Proves `f2Coeff_eq_zero_of_gt` (`f2Coeff n k = 0` for `n < k`) and `f2Coeff_diag`
     (`f2Coeff n n = (Polynomial.X + 1) ^ n`).
   - Proves `iteratedDeriv_f2_eq_sum`:
     `iteratedDeriv n f2 s = ∑ k ∈ Finset.range (n + 1), (f2Coeff n k).eval s * (Real.exp s) ^ k * f2 s`
   - Deduces `iteratedDeriv_f2_leading_decomp` and `iteratedDeriv_f2_leading_fin`:
     `iteratedDeriv n f2 s = ((s + 1) ^ n * (Real.exp s) ^ n + ∑ k ∈ Finset.range n, (Q k).eval s * (Real.exp s) ^ k) * f2 s`.

2. **Asymptotic Dominance & `not_holonomic_f2` (`Section 2`):**
   - Proves `tendsto_poly_div_exp_atTop`, `tendsto_poly_mul_exp_pow_div_exp_pow_atTop`, and
     `poly_eq_zero_of_tendsto_zero`.
   - Proves `last_coeff_eq_zero_of_f2_ode` and `not_holonomic_f2`:
     for every `r : ℕ` and `P : Fin (r + 1) → Polynomial ℝ`,
     `(∀ s : ℝ, ∑ j : Fin (r + 1), (P j).eval s * iteratedDeriv j f2 s = 0) → ∀ j, P j = 0`.

3. **Higher-Rung Extension to `f₃(s) = exp(s * f₂(s))` (`Section 3`):**
   - Defines `IsExpPoly : (ℝ → ℝ) → Prop` (finite `ℝ[s] Linear`-combinations of `(Real.exp s) ^ l`),
     proves closure under addition, polynomial multiplication, `Real.exp s`-multiplication, and
     differentiation (`IsExpPoly.hasDerivAt_and_deriv`), plus super-exponential decay against
     powers of `f₂` (`IsExpPoly.tendsto_mul_f2_pow_div_f2_pow_atTop`).
   - Defines `f3JetCoeff : ℕ → ℕ → (ℝ → ℝ)` with `f3JetCoeff n n s = (1 + s * (s + 1) * Real.exp s) ^ n`
     and proves `iteratedDeriv_f3_eq_sum`, `iteratedDeriv_f3_leading_decomp`, and
     `not_holonomic_f3`:
     for every `r : ℕ` and `P : Fin (r + 1) → Polynomial ℝ`,
     `(∀ s : ℝ, ∑ j : Fin (r + 1), (P j).eval s * iteratedDeriv j f3 s = 0) → ∀ j, P j = 0`.

4. **O3 Positive Control (`holonomic_f1`, `Section 4`):**
   - Proves `holonomic_f1` and `holonomic_f1_def`: the height-1 tower function `f₁(s) = Real.exp s`
     is holonomic of order `1` (`P 0 = -1, P 1 = 1`), showing that non-holonomicity begins sharply
     at tetration height `2`.
-/

namespace PiTower.Staging.W5A3NonHolonomic

open Filter Topology Polynomial

/-! ## Section 1: Exact Jet Polynomial Expansion for `f₂(s) = exp(s * exp s)` -/

/-- Height-1 tower generating function `f₁(s) = exp s`. -/
noncomputable def f1 (s : ℝ) : ℝ :=
  Real.exp s

/-- Height-2 tetration generating function `f₂(s) = exp(s * exp s)`. -/
noncomputable def f2 (s : ℝ) : ℝ :=
  Real.exp (s * Real.exp s)

/-- Height-3 tetration generating function `f₃(s) = exp(s * f₂(s))`. -/
noncomputable def f3 (s : ℝ) : ℝ :=
  Real.exp (s * f2 s)

/-- Unicode alias `f₁` for `f1`. -/
noncomputable abbrev f₁ : ℝ → ℝ := f1

/-- Unicode alias `f₂` for `f2`. -/
noncomputable abbrev f₂ : ℝ → ℝ := f2

/-- Unicode alias `f₃` for `f3`. -/
noncomputable abbrev f₃ : ℝ → ℝ := f3

theorem f2_pos (s : ℝ) : 0 < f2 s :=
  Real.exp_pos _

theorem f2_ne_zero (s : ℝ) : f2 s ≠ 0 :=
  (f2_pos s).ne'

theorem f3_pos (s : ℝ) : 0 < f3 s :=
  Real.exp_pos _

theorem f3_ne_zero (s : ℝ) : f3 s ≠ 0 :=
  (f3_pos s).ne'

/-- Exact derivative of `s ↦ (Real.exp s) ^ k`: `d/ds ((exp s)^k) = k * (exp s)^k`. -/
theorem hasDerivAt_exp_pow (k : ℕ) (s : ℝ) :
    HasDerivAt (fun w : ℝ => (Real.exp w) ^ k) ((k : ℝ) * (Real.exp s) ^ k) s := by
  have hlin : HasDerivAt (fun w : ℝ => (k : ℝ) * w) (k : ℝ) s := by
    simpa using (hasDerivAt_id s).const_mul (k : ℝ)
  have hexp : HasDerivAt (fun w : ℝ => Real.exp ((k : ℝ) * w))
      (Real.exp ((k : ℝ) * s) * (k : ℝ)) s := hlin.exp
  convert hexp using 1
  · funext w
    exact (Real.exp_nat_mul w k).symm
  · rw [Real.exp_nat_mul, mul_comm]

/-- Exact derivative of `f₂(s) = exp(s * exp s)`:
`f₂'(s) = (s + 1) * exp s * f₂(s)`. -/
theorem hasDerivAt_f2 (s : ℝ) :
    HasDerivAt f2 ((s + 1) * Real.exp s * f2 s) s := by
  have hmul : HasDerivAt (fun w : ℝ => w * Real.exp w) (1 * Real.exp s + s * Real.exp s) s :=
    (hasDerivAt_id s).mul (Real.hasDerivAt_exp s)
  have hexp : HasDerivAt f2 (Real.exp (s * Real.exp s) * (1 * Real.exp s + s * Real.exp s)) s :=
    hmul.exp
  convert hexp using 1
  unfold f2
  ring

/-- Product rule for a polynomial-exponential term `Q(s) * (exp s)^k`:
`d/ds (Q(s) (exp s)^k) = (Q'(s) + k Q(s)) (exp s)^k`. -/
theorem hasDerivAt_eval_mul_exp_pow (Q : Polynomial ℝ) (k : ℕ) (s : ℝ) :
    HasDerivAt (fun w : ℝ => Q.eval w * (Real.exp w) ^ k)
      ((Polynomial.derivative Q + Polynomial.C (k : ℝ) * Q).eval s * (Real.exp s) ^ k) s := by
  have hp : HasDerivAt (fun w : ℝ => Q.eval w) ((Polynomial.derivative Q).eval s) s :=
    Q.hasDerivAt s
  have he := hasDerivAt_exp_pow k s
  convert hp.mul he using 1
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  ring

/-- Product rule for a single `f₂`-jet term `Q(s) * (exp s)^k * f₂(s)`:
differentiating produces a degree-`k` term `(Q' + k Q)(s) (exp s)^k f₂(s)` and a degree-`(k+1)`
term `((X + 1) Q)(s) (exp s)^(k+1) f₂(s)`. -/
theorem hasDerivAt_eval_mul_exp_pow_mul_f2 (Q : Polynomial ℝ) (k : ℕ) (s : ℝ) :
    HasDerivAt (fun w : ℝ => Q.eval w * (Real.exp w) ^ k * f2 w)
      (((Polynomial.derivative Q + Polynomial.C (k : ℝ) * Q).eval s * (Real.exp s) ^ k +
        ((Polynomial.X + 1) * Q).eval s * (Real.exp s) ^ (k + 1)) * f2 s) s := by
  have h1 := (hasDerivAt_eval_mul_exp_pow Q k s).mul (hasDerivAt_f2 s)
  convert h1 using 1
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_C, pow_succ]
  ring

/-- Recursive polynomial coefficient table `f2Coeff n k ∈ ℝ[X]` such that
`iteratedDeriv n f2 s = ∑_{k=0}^n (f2Coeff n k)(s) (exp s)^k f₂(s)`. -/
noncomputable def f2Coeff : ℕ → ℕ → Polynomial ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => Polynomial.derivative (f2Coeff n 0)
  | n + 1, k + 1 =>
      Polynomial.derivative (f2Coeff n (k + 1)) +
        Polynomial.C ((k + 1 : ℕ) : ℝ) * f2Coeff n (k + 1) +
        (Polynomial.X + 1) * f2Coeff n k

/-- `f2Coeff n k = 0` whenever `n < k`. -/
theorem f2Coeff_eq_zero_of_gt : ∀ (n k : ℕ), n < k → f2Coeff n k = 0
  | 0, 0, h => (lt_irrefl 0 h).elim
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => (Nat.not_lt_zero (n + 1) h).elim
  | n + 1, k + 1, h => by
    have hnk : n < k := Nat.lt_of_succ_lt_succ h
    have hnk1 : n < k + 1 := Nat.lt_trans hnk (Nat.lt_succ_self k)
    simp [f2Coeff, f2Coeff_eq_zero_of_gt n (k + 1) hnk1, f2Coeff_eq_zero_of_gt n k hnk]

/-- On the diagonal `k = n`, the leading `(exp s)^n` coefficient polynomial is `(X + 1)^n`. -/
theorem f2Coeff_diag : ∀ n : ℕ, f2Coeff n n = (Polynomial.X + 1) ^ n
  | 0 => rfl
  | n + 1 => by
    have hgt : f2Coeff n (n + 1) = 0 := f2Coeff_eq_zero_of_gt n (n + 1) (Nat.lt_succ_self n)
    simp [f2Coeff, hgt, f2Coeff_diag n, pow_succ']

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

/-- Exact expansion of the `n`-th derivative of `f₂`:
`iteratedDeriv n f2 s = ∑_{k=0}^n (f2Coeff n k)(s) (exp s)^k f₂(s)`. -/
theorem iteratedDeriv_f2_eq_sum (n : ℕ) :
    iteratedDeriv n f2 =
      fun s : ℝ => ∑ k ∈ Finset.range (n + 1), (f2Coeff n k).eval s * (Real.exp s) ^ k * f2 s := by
  induction n with
  | zero =>
    funext s
    simp [iteratedDeriv_zero, f2Coeff]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    have hsum : HasDerivAt
        (fun w : ℝ => ∑ k ∈ Finset.range (n + 1), (f2Coeff n k).eval w * (Real.exp w) ^ k * f2 w)
        (∑ k ∈ Finset.range (n + 1),
          (((Polynomial.derivative (f2Coeff n k) + Polynomial.C (k : ℝ) * f2Coeff n k).eval s *
              (Real.exp s) ^ k +
            ((Polynomial.X + 1) * f2Coeff n k).eval s * (Real.exp s) ^ (k + 1)) * f2 s)) s :=
      HasDerivAt.fun_sum fun k _ => hasDerivAt_eval_mul_exp_pow_mul_f2 (f2Coeff n k) k s
    rw [hsum.deriv]
    let a : ℕ → ℝ := fun k =>
      (Polynomial.derivative (f2Coeff n k) + Polynomial.C (k : ℝ) * f2Coeff n k).eval s *
        (Real.exp s) ^ k * f2 s
    let b : ℕ → ℝ := fun k =>
      ((Polynomial.X + 1) * f2Coeff n k).eval s * (Real.exp s) ^ (k + 1) * f2 s
    have hsplit : (∑ k ∈ Finset.range (n + 1),
        (((Polynomial.derivative (f2Coeff n k) + Polynomial.C (k : ℝ) * f2Coeff n k).eval s *
            (Real.exp s) ^ k +
          ((Polynomial.X + 1) * f2Coeff n k).eval s * (Real.exp s) ^ (k + 1)) * f2 s)) =
        ∑ k ∈ Finset.range (n + 1), (a k + b k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [a, b]
      ring
    have ha_zero : a (n + 1) = 0 := by
      dsimp [a]
      rw [f2Coeff_eq_zero_of_gt n (n + 1) (Nat.lt_succ_self n)]
      simp
    rw [hsplit]
    refine sum_range_step_reindex n a b
      (fun k => (f2Coeff (n + 1) k).eval s * (Real.exp s) ^ k * f2 s) ha_zero ?_ (fun k => ?_)
    · dsimp [a, f2Coeff]
      simp
    · dsimp [a, b, f2Coeff]
      push_cast
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one]
      ring

/-- **Leading-Term Jet Decomposition for `f₂`:**
For every `n : ℕ`, `iteratedDeriv n f2 s` decomposes as the leading term
`(s + 1)^n * (exp s)^n * f₂(s)` plus lower powers `(exp s)^k` (`k < n`). -/
theorem iteratedDeriv_f2_eq_lead_add_lower (n : ℕ) (s : ℝ) :
    iteratedDeriv n f2 s =
      ((s + 1) ^ n * (Real.exp s) ^ n +
        ∑ k ∈ Finset.range n, (f2Coeff n k).eval s * (Real.exp s) ^ k) * f2 s := by
  rw [congrFun (iteratedDeriv_f2_eq_sum n) s, Finset.sum_range_succ, f2Coeff_diag]
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    ← Finset.sum_mul]
  ring

/-- Existential leading-term decomposition for `iteratedDeriv n f2` indexed by `ℕ`. -/
theorem iteratedDeriv_f2_leading_decomp (n : ℕ) :
    ∃ Q : ℕ → Polynomial ℝ, ∀ s : ℝ,
      iteratedDeriv n f2 s =
        ((s + 1) ^ n * (Real.exp s) ^ n +
          ∑ k ∈ Finset.range n, (Q k).eval s * (Real.exp s) ^ k) * f2 s :=
  ⟨f2Coeff n, iteratedDeriv_f2_eq_lead_add_lower n⟩

/-- Existential leading-term decomposition for `iteratedDeriv n f2` indexed by `Fin n`. -/
theorem iteratedDeriv_f2_leading_fin (n : ℕ) :
    ∃ Q : Fin n → Polynomial ℝ, ∀ s : ℝ,
      iteratedDeriv n f2 s =
        ((s + 1) ^ n * (Real.exp s) ^ n +
          ∑ k : Fin n, (Q k).eval s * (Real.exp s) ^ (k : ℕ)) * f2 s := by
  refine ⟨fun k => f2Coeff n k.1, fun s => ?_⟩
  rw [iteratedDeriv_f2_eq_lead_add_lower n s, Fin.sum_univ_eq_sum_range (fun k => (f2Coeff n k).eval s * (Real.exp s) ^ k) n]

/-! ## Section 2: Asymptotic Dominance Lemmas & `not_holonomic_f2` -/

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

/-- For every `m : ℕ`, `s^m / exp s → 0` as `s → +∞`. -/
theorem tendsto_pow_div_exp_atTop (m : ℕ) :
    Tendsto (fun s : ℝ => s ^ m / Real.exp s) atTop (nhds 0) := by
  refine (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).congr fun s => ?_
  rw [Real.exp_neg, div_eq_mul_inv]

/-- For every polynomial `P : Polynomial ℝ`, `P(s) / exp s → 0` as `s → +∞`. -/
theorem tendsto_poly_div_exp_atTop (P : Polynomial ℝ) :
    Tendsto (fun s : ℝ => P.eval s / Real.exp s) atTop (nhds 0) := by
  have hsum : Tendsto (fun s : ℝ =>
      ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (s ^ i / Real.exp s)) atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun i _ => ?_
    simpa using (tendsto_pow_div_exp_atTop i).const_mul (P.coeff i)
  refine hsum.congr fun s => ?_
  rw [Polynomial.eval_eq_sum_range, finset_sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- For every polynomial `P : Polynomial ℝ` and `k < m`,
`P(s) * (exp s)^k / (exp s)^m → 0` as `s → +∞`. -/
theorem tendsto_poly_mul_exp_pow_div_exp_pow_atTop (P : Polynomial ℝ) {k m : ℕ} (hkm : k < m) :
    Tendsto (fun s : ℝ => P.eval s * (Real.exp s) ^ k / (Real.exp s) ^ m) atTop (nhds 0) := by
  have hdom : Tendsto (fun s : ℝ => ‖P.eval s / Real.exp s‖) atTop (nhds 0) :=
    (tendsto_poly_div_exp_atTop P).norm
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  have hexp_pos : 0 < Real.exp s := Real.exp_pos s
  have hexp_ge_one : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hpow_le : Real.exp s * (Real.exp s) ^ k ≤ (Real.exp s) ^ m := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ hexp_ge_one hkm
  rw [norm_div, norm_mul, norm_div, Real.norm_of_nonneg (pow_nonneg hexp_pos.le k),
    Real.norm_of_nonneg (pow_nonneg hexp_pos.le m), Real.norm_of_nonneg hexp_pos.le]
  calc ‖P.eval s‖ * (Real.exp s) ^ k / (Real.exp s) ^ m
      ≤ ‖P.eval s‖ * (Real.exp s) ^ k / (Real.exp s * (Real.exp s) ^ k) :=
        div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (pow_nonneg hexp_pos.le k))
          (mul_pos hexp_pos (pow_pos hexp_pos k)) hpow_le
    _ = ‖P.eval s‖ / Real.exp s :=
        mul_div_mul_right _ _ (pow_pos hexp_pos k).ne'

/-- If a real polynomial `P : Polynomial ℝ` satisfies `P(s) → 0` as `s → +∞`, then `P = 0`. -/
theorem poly_eq_zero_of_tendsto_zero (P : Polynomial ℝ)
    (hP : Tendsto (fun s : ℝ => P.eval s) atTop (nhds 0)) : P = 0 := by
  let d := P.natDegree
  have hlhs : Tendsto (fun s : ℝ => P.eval s / s ^ d) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hP.norm
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hpow_ge : 1 ≤ s ^ d := one_le_pow₀ hs
    rw [norm_div, Real.norm_of_nonneg (pow_nonneg hs_pos.le d)]
    exact div_le_self (norm_nonneg _) hpow_ge
  have hlow : Tendsto (fun s : ℝ =>
      ∑ i ∈ Finset.range d, P.coeff i * (s ^ i / s ^ d)) atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun i hi => ?_
    have hid : i + 1 ≤ d := Finset.mem_range.mp hi
    have hpow0 : Tendsto (fun s : ℝ => s ^ i / s ^ d) atTop (nhds 0) := by
      refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
        have hs0 : 0 ≤ s := le_trans zero_le_one hs
        exact div_nonneg (pow_nonneg hs0 i) (pow_nonneg hs0 d)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
        have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
        have hle : s * s ^ i ≤ s ^ d := by
          rw [← pow_succ']
          exact pow_le_pow_right₀ hs hid
        calc s ^ i / s ^ d
            ≤ s ^ i / (s * s ^ i) :=
              div_le_div_of_nonneg_left (pow_nonneg hs_pos.le i)
                (mul_pos hs_pos (pow_pos hs_pos i)) hle
          _ = s⁻¹ := by
              have hne : s ^ i ≠ 0 := (pow_pos hs_pos i).ne'
              field_simp [hne, hs_pos.ne']
    simpa using hpow0.const_mul (P.coeff i)
  have hsub : Tendsto (fun s : ℝ =>
      P.eval s / s ^ d - ∑ i ∈ Finset.range d, P.coeff i * (s ^ i / s ^ d)) atTop (nhds 0) := by
    simpa using hlhs.sub hlow
  have hconst : Tendsto (fun _ : ℝ => P.leadingCoeff) atTop (nhds 0) := by
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hsd_ne : s ^ d ≠ 0 := (pow_pos hs_pos d).ne'
    have heval : P.eval s = (∑ i ∈ Finset.range d, P.coeff i * s ^ i) + P.leadingCoeff * s ^ d := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree]
    rw [heval, add_div, mul_div_cancel_right₀ _ hsd_ne, finset_sum_div]
    have hsum_eq : (∑ i ∈ Finset.range d, P.coeff i * s ^ i / s ^ d) =
        ∑ i ∈ Finset.range d, P.coeff i * (s ^ i / s ^ d) := by
      refine Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _
    rw [hsum_eq, add_sub_cancel_left]
  have hlc : P.leadingCoeff = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
  exact Polynomial.leadingCoeff_eq_zero.mp hlc

/-- For `n < m`, `Q(s) * f₂^{(n)}(s) / ((exp s)^m * f₂(s)) → 0` as `s → +∞`. -/
theorem tendsto_poly_mul_iteratedDeriv_f2_div_of_lt (Q : Polynomial ℝ) {n m : ℕ} (hnm : n < m) :
    Tendsto (fun s : ℝ => Q.eval s * iteratedDeriv n f2 s / ((Real.exp s) ^ m * f2 s))
      atTop (nhds 0) := by
  have hsum : Tendsto (fun s : ℝ =>
      ∑ k ∈ Finset.range (n + 1),
        (Q * f2Coeff n k).eval s * (Real.exp s) ^ k / (Real.exp s) ^ m) atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun k hk => ?_
    have hkm : k < m := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hnm
    exact tendsto_poly_mul_exp_pow_div_exp_pow_atTop (Q * f2Coeff n k) hkm
  refine hsum.congr fun s => ?_
  rw [congrFun (iteratedDeriv_f2_eq_sum n) s, ← Finset.sum_mul, ← mul_assoc,
    mul_div_mul_right _ _ (f2_ne_zero s), Finset.mul_sum, finset_sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_mul, mul_assoc]

/-- For `n = m`, subtracting the leading term `Q(s) * (s + 1)^m * (exp s)^m * f₂(s)` and dividing
by `(exp s)^m * f₂(s)` leaves lower terms tending to `0` as `s → +∞`. -/
theorem tendsto_poly_mul_iteratedDeriv_f2_sub_lead_div (Q : Polynomial ℝ) (m : ℕ) :
    Tendsto (fun s : ℝ =>
      Q.eval s * iteratedDeriv m f2 s / ((Real.exp s) ^ m * f2 s) -
        Q.eval s * (s + 1) ^ m) atTop (nhds 0) := by
  have hsum : Tendsto (fun s : ℝ =>
      ∑ k ∈ Finset.range m,
        (Q * f2Coeff m k).eval s * (Real.exp s) ^ k / (Real.exp s) ^ m) atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun k hk => ?_
    exact tendsto_poly_mul_exp_pow_div_exp_pow_atTop (Q * f2Coeff m k) (Finset.mem_range.mp hk)
  refine hsum.congr fun s => ?_
  have hexp_ne : (Real.exp s) ^ m ≠ 0 := (pow_pos (Real.exp_pos s) m).ne'
  rw [iteratedDeriv_f2_eq_lead_add_lower m s, ← mul_assoc,
    mul_div_mul_right _ _ (f2_ne_zero s), mul_add, add_div,
     ← mul_assoc, mul_div_cancel_right₀ _ hexp_ne, add_sub_cancel_left,
    Finset.mul_sum, finset_sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_mul, mul_assoc]

/-- In any homogeneous linear ODE `∑_{j=0}^m P_j(s) f₂^{(j)}(s) = 0`, the highest-order coefficient
polynomial `P (Fin.last m)` must vanish identically. -/
theorem last_coeff_eq_zero_of_f2_ode (m : ℕ) (P : Fin (m + 1) → Polynomial ℝ)
    (hode : ∀ s : ℝ, ∑ j : Fin (m + 1), (P j).eval s * iteratedDeriv (j : ℕ) f2 s = 0) :
    P (Fin.last m) = 0 := by
  have hlow_sum : Tendsto (fun s : ℝ =>
      ∑ j : Fin m, (P j.castSucc).eval s * iteratedDeriv (j : ℕ) f2 s /
        ((Real.exp s) ^ m * f2 s)) atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun j _ => ?_
    exact tendsto_poly_mul_iteratedDeriv_f2_div_of_lt (P j.castSucc) j.2
  have hlast_rem := tendsto_poly_mul_iteratedDeriv_f2_sub_lead_div (P (Fin.last m)) m
  have hcomb : Tendsto (fun s : ℝ =>
      (∑ j : Fin m, (P j.castSucc).eval s * iteratedDeriv (j : ℕ) f2 s /
        ((Real.exp s) ^ m * f2 s)) +
      ((P (Fin.last m)).eval s * iteratedDeriv m f2 s / ((Real.exp s) ^ m * f2 s) -
        (P (Fin.last m)).eval s * (s + 1) ^ m)) atTop (nhds 0) := by
    simpa using hlow_sum.add hlast_rem
  have hlead_tend : Tendsto (fun s : ℝ => (P (Fin.last m)).eval s * (s + 1) ^ m) atTop (nhds 0) := by
    have hneg := hcomb.neg
    rw [neg_zero] at hneg
    refine hneg.congr fun s => ?_
    have htot : (∑ j : Fin m, (P j.castSucc).eval s * iteratedDeriv (j : ℕ) f2 s /
          ((Real.exp s) ^ m * f2 s)) +
        (P (Fin.last m)).eval s * iteratedDeriv m f2 s / ((Real.exp s) ^ m * f2 s) = 0 := by
      rw [← finset_sum_div, ← add_div]
      have hsplit := Fin.sum_univ_castSucc
        (fun j : Fin (m + 1) => (P j).eval s * iteratedDeriv (j : ℕ) f2 s)
      simp only [Fin.val_castSucc, Fin.val_last] at hsplit
      rw [← hsplit, hode s, zero_div]
    linarith
  have hP_tend : Tendsto (fun s : ℝ => (P (Fin.last m)).eval s) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hlead_tend.norm
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    have hs1 : 1 ≤ (s + 1) ^ m := one_le_pow₀ (by linarith)
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (s + 1) ^ m)]
    exact le_mul_of_one_le_right (norm_nonneg _) hs1
  exact poly_eq_zero_of_tendsto_zero (P (Fin.last m)) hP_tend

/-- **Unconditional Non-Holonomicity of `f₂(s) = exp(s * exp s)` (`not_holonomic_f2`):**
For every differential order `r : ℕ` and every tuple of real polynomials
`P : Fin (r + 1) → Polynomial ℝ`, if `∑_{j=0}^r P_j(s) f₂^{(j)}(s) = 0` for all `s : ℝ`,
then `P_j = 0` for all `j : Fin (r + 1)`. -/
theorem not_holonomic_f2 (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ)
    (hode : ∀ s : ℝ, ∑ j : Fin (r + 1), (P j).eval s * iteratedDeriv (j : ℕ) f2 s = 0) :
    ∀ j : Fin (r + 1), P j = 0 := by
  induction r with
  | zero =>
    intro j
    have hj : j = Fin.last 0 := Fin.ext (by omega)
    rw [hj]
    exact last_coeff_eq_zero_of_f2_ode 0 P hode
  | succ r ih =>
    have hlast : P (Fin.last (r + 1)) = 0 := last_coeff_eq_zero_of_f2_ode (r + 1) P hode
    have hode' : ∀ s : ℝ, ∑ j : Fin (r + 1), (P j.castSucc).eval s * iteratedDeriv (j : ℕ) f2 s = 0 := by
      intro s
      have hsplit := hode s
      rw [Fin.sum_univ_castSucc] at hsplit
      simp only [Fin.val_castSucc, hlast, Polynomial.eval_zero, zero_mul, add_zero] at hsplit
      exact hsplit
    have hprev := ih (fun j => P j.castSucc) hode'
    intro j
    refine Fin.lastCases hlast hprev j

/-- Existential non-holonomicity corollary for `f₂`: no nonzero polynomial tuple `(P_0, ..., P_r)`
can annihilate `(f₂, f₂', ..., f₂^{(r)})`. -/
theorem no_nontrivial_linear_ode_f2 (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ)
    (hne : ∃ j : Fin (r + 1), P j ≠ 0) :
    ∃ s : ℝ, ∑ j : Fin (r + 1), (P j).eval s * iteratedDeriv (j : ℕ) f2 s ≠ 0 := by
  by_contra hall
  rcases hne with ⟨j, hj⟩
  exact hj (not_holonomic_f2 r P (fun s => not_ne_iff.mp (fun h => hall ⟨s, h⟩)) j)

/-! ## Section 3: Higher-Rung Extension to `f₃(s) = exp(s * f₂(s))` & `not_holonomic_f3` -/

/-- Logarithmic derivative factor `L₂(s) = 1 + s(s + 1)e^s` such that
`d/ds (s * f₂(s)) = L₂(s) * f₂(s)` and `f₃'(s) = L₂(s) * f₂(s) * f₃(s)`. -/
noncomputable def L2 (s : ℝ) : ℝ :=
  1 + s * (s + 1) * Real.exp s

theorem one_le_L2 {s : ℝ} (hs : 0 ≤ s) : 1 ≤ L2 s := by
  unfold L2
  have h : 0 ≤ s * (s + 1) * Real.exp s := by positivity
  linarith

/-- Exact derivative of `s ↦ (f₂(s)) ^ k`:
`d/ds ((f₂ s)^k) = k * (s + 1) * exp s * (f₂ s)^k`. -/
theorem hasDerivAt_f2_pow (k : ℕ) (s : ℝ) :
    HasDerivAt (fun w : ℝ => (f2 w) ^ k)
      ((k : ℝ) * (s + 1) * Real.exp s * (f2 s) ^ k) s := by
  have hmul : HasDerivAt (fun w : ℝ => w * Real.exp w) (1 * Real.exp s + s * Real.exp s) s :=
    (hasDerivAt_id s).mul (Real.hasDerivAt_exp s)
  have hlin : HasDerivAt (fun w : ℝ => (k : ℝ) * (w * Real.exp w))
      ((k : ℝ) * (1 * Real.exp s + s * Real.exp s)) s :=
    hmul.const_mul (k : ℝ)
  have hexp : HasDerivAt (fun w : ℝ => Real.exp ((k : ℝ) * (w * Real.exp w)))
      (Real.exp ((k : ℝ) * (s * Real.exp s)) * ((k : ℝ) * (1 * Real.exp s + s * Real.exp s))) s :=
    hlin.exp
  convert hexp using 1
  · funext w
    unfold f2
    exact (Real.exp_nat_mul (w * Real.exp w) k).symm
  · unfold f2
    rw [Real.exp_nat_mul]
    ring

/-- Exact derivative of `f₃(s) = exp(s * f₂(s))`:
`f₃'(s) = L₂(s) * f₂(s) * f₃(s)`. -/
theorem hasDerivAt_f3 (s : ℝ) :
    HasDerivAt f3 (L2 s * f2 s * f3 s) s := by
  have hmul : HasDerivAt (fun w : ℝ => w * f2 w)
      (1 * f2 s + s * ((s + 1) * Real.exp s * f2 s)) s :=
    (hasDerivAt_id s).mul (hasDerivAt_f2 s)
  have hexp : HasDerivAt f3
      (Real.exp (s * f2 s) * (1 * f2 s + s * ((s + 1) * Real.exp s * f2 s))) s :=
    hmul.exp
  convert hexp using 1
  unfold f3 L2
  ring

/-- A function `g : ℝ → ℝ` belongs to the differential subring `ℝ[s, exp s]` (`IsExpPoly g`) if it
is a finite sum `∑_{l < M} Q_l(s) (exp s)^l` with `Q_l ∈ ℝ[X]`. -/
def IsExpPoly (g : ℝ → ℝ) : Prop :=
  ∃ (M : ℕ) (Q : ℕ → Polynomial ℝ),
    ∀ s : ℝ, g s = ∑ l ∈ Finset.range M, (Q l).eval s * (Real.exp s) ^ l

theorem IsExpPoly.zero : IsExpPoly (fun _ => 0) :=
  ⟨0, fun _ => 0, fun _ => by simp⟩

theorem IsExpPoly.const (c : ℝ) : IsExpPoly (fun _ => c) :=
  ⟨1, fun _ => Polynomial.C c, fun s => by simp⟩

theorem isExpPoly_extend {M : ℕ} (Q : ℕ → Polynomial ℝ) (N : ℕ) (hMN : M ≤ N) (s : ℝ) :
    ∑ l ∈ Finset.range M, (Q l).eval s * (Real.exp s) ^ l =
      ∑ l ∈ Finset.range N, (if l < M then Q l else 0).eval s * (Real.exp s) ^ l := by
  rw [← Finset.sum_subset (Finset.range_mono hMN)]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have hlt : l < M := Finset.mem_range.mp hl
    simp [hlt]
  · intro l _ hl
    have hlt : ¬ l < M := by simpa [Finset.mem_range] using hl
    simp [hlt]

theorem IsExpPoly.add {g₁ g₂ : ℝ → ℝ} (h₁ : IsExpPoly g₁) (h₂ : IsExpPoly g₂) :
    IsExpPoly (fun s => g₁ s + g₂ s) := by
  rcases h₁ with ⟨M₁, Q₁, hQ₁⟩
  rcases h₂ with ⟨M₂, Q₂, hQ₂⟩
  refine ⟨max M₁ M₂, fun l => (if l < M₁ then Q₁ l else 0) + (if l < M₂ then Q₂ l else 0),
    fun s => ?_⟩
  dsimp only
  rw [hQ₁ s, hQ₂ s, isExpPoly_extend Q₁ (max M₁ M₂) (le_max_left _ _) s,
    isExpPoly_extend Q₂ (max M₁ M₂) (le_max_right _ _) s, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Polynomial.eval_add, add_mul]

theorem IsExpPoly.poly_mul (P : Polynomial ℝ) {g : ℝ → ℝ} (hg : IsExpPoly g) :
    IsExpPoly (fun s => P.eval s * g s) := by
  rcases hg with ⟨M, Q, hQ⟩
  refine ⟨M, fun l => P * Q l, fun s => ?_⟩
  dsimp only
  rw [hQ s, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Polynomial.eval_mul, mul_assoc]

theorem IsExpPoly.exp_mul {g : ℝ → ℝ} (hg : IsExpPoly g) :
    IsExpPoly (fun s => Real.exp s * g s) := by
  rcases hg with ⟨M, Q, hQ⟩
  refine ⟨M + 1, fun l => match l with | 0 => 0 | k + 1 => Q k, fun s => ?_⟩
  dsimp only
  rw [Finset.sum_range_succ', Polynomial.eval_zero, zero_mul, add_zero, hQ s, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  dsimp
  rw [pow_succ']
  ring

theorem IsExpPoly.L2_mul {g : ℝ → ℝ} (hg : IsExpPoly g) :
    IsExpPoly (fun s => L2 s * g s) := by
  have h1 : IsExpPoly (fun s => (Polynomial.X * (Polynomial.X + 1)).eval s * (Real.exp s * g s)) :=
    hg.exp_mul.poly_mul (Polynomial.X * (Polynomial.X + 1))
  rcases hg.add h1 with ⟨M, Q, hQ⟩
  refine ⟨M, Q, fun s => ?_⟩
  rw [← hQ s]
  unfold L2
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  ring

/-- `IsExpPoly` functions are everywhere differentiable and closed under `deriv`. -/
theorem IsExpPoly.hasDerivAt_and_deriv {g : ℝ → ℝ} (hg : IsExpPoly g) :
    (∀ s : ℝ, HasDerivAt g (deriv g s) s) ∧ IsExpPoly (deriv g) := by
  rcases hg with ⟨M, Q, hQ⟩
  have hhas : ∀ s : ℝ, HasDerivAt g
      (∑ l ∈ Finset.range M,
        (Polynomial.derivative (Q l) + Polynomial.C (l : ℝ) * Q l).eval s * (Real.exp s) ^ l) s := by
    intro s
    have hfun : g = fun w => ∑ l ∈ Finset.range M, (Q l).eval w * (Real.exp w) ^ l :=
      funext hQ
    rw [hfun]
    exact HasDerivAt.fun_sum fun l _ => hasDerivAt_eval_mul_exp_pow (Q l) l s
  refine ⟨fun s => ?_, ⟨M, fun l => Polynomial.derivative (Q l) + Polynomial.C (l : ℝ) * Q l,
    fun s => (hhas s).deriv⟩⟩
  rw [(hhas s).deriv]
  exact hhas s

/-- Double-exponential dominance: for every polynomial `Q : Polynomial ℝ`, `l : ℕ`, and `k < m`,
`Q(s) * (exp s)^l * (f₂ s)^k / (f₂ s)^m → 0` as `s → +∞`. -/
theorem tendsto_poly_exp_mul_f2_pow_div_f2_pow_atTop (Q : Polynomial ℝ) (l : ℕ) {k m : ℕ}
    (hkm : k < m) :
    Tendsto (fun s : ℝ => Q.eval s * (Real.exp s) ^ l * (f2 s) ^ k / (f2 s) ^ m)
      atTop (nhds 0) := by
  have hdom : Tendsto (fun s : ℝ => ‖Q.eval s / Real.exp s‖) atTop (nhds 0) :=
    (tendsto_poly_div_exp_atTop Q).norm
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop ((l + 1 : ℕ) : ℝ)] with s hs
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have hexp_pos : 0 < Real.exp s := Real.exp_pos s
  have hf2_pos : 0 < f2 s := f2_pos s
  have hf2_ge_one : 1 ≤ f2 s := Real.one_le_exp (mul_nonneg hs0 hexp_pos.le)
  have hl_le_exp : ((l + 1 : ℕ) : ℝ) ≤ Real.exp s := by
    have h1 := Real.add_one_le_exp s
    linarith
  have hexp_pow_le_f2 : Real.exp s * (Real.exp s) ^ l ≤ f2 s := by
    rw [← pow_succ', ← Real.exp_nat_mul]
    unfold f2
    apply Real.exp_le_exp.mpr
    calc ((l + 1 : ℕ) : ℝ) * s
        ≤ Real.exp s * s := mul_le_mul_of_nonneg_right hl_le_exp hs0
      _ = s * Real.exp s := mul_comm _ _
  have hden_le : Real.exp s * ((Real.exp s) ^ l * (f2 s) ^ k) ≤ (f2 s) ^ m := by
    calc Real.exp s * ((Real.exp s) ^ l * (f2 s) ^ k)
        = (Real.exp s * (Real.exp s) ^ l) * (f2 s) ^ k := by ring
      _ ≤ f2 s * (f2 s) ^ k := mul_le_mul_of_nonneg_right hexp_pow_le_f2 (pow_nonneg hf2_pos.le k)
      _ = (f2 s) ^ (k + 1) := (pow_succ' (f2 s) k).symm
      _ ≤ (f2 s) ^ m := pow_le_pow_right₀ hf2_ge_one hkm
  rw [mul_assoc, norm_div, norm_mul, norm_div,
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg hexp_pos.le l) (pow_nonneg hf2_pos.le k)),
    Real.norm_of_nonneg (pow_nonneg hf2_pos.le m), Real.norm_of_nonneg hexp_pos.le]
  have hnum_pos : 0 < (Real.exp s) ^ l * (f2 s) ^ k :=
    mul_pos (pow_pos hexp_pos l) (pow_pos hf2_pos k)
  calc ‖Q.eval s‖ * ((Real.exp s) ^ l * (f2 s) ^ k) / (f2 s) ^ m
      ≤ ‖Q.eval s‖ * ((Real.exp s) ^ l * (f2 s) ^ k) /
          (Real.exp s * ((Real.exp s) ^ l * (f2 s) ^ k)) :=
        div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) hnum_pos.le)
          (mul_pos hexp_pos hnum_pos) hden_le
    _ = ‖Q.eval s‖ / Real.exp s :=
        mul_div_mul_right _ _ hnum_pos.ne'

/-- Any `IsExpPoly` function multiplied by `(f₂ s)^k / (f₂ s)^m` (`k < m`) tends to `0` at `+∞`. -/
theorem IsExpPoly.tendsto_mul_f2_pow_div_f2_pow_atTop {g : ℝ → ℝ} (hg : IsExpPoly g)
    {k m : ℕ} (hkm : k < m) :
    Tendsto (fun s : ℝ => g s * (f2 s) ^ k / (f2 s) ^ m) atTop (nhds 0) := by
  rcases hg with ⟨M, Q, hQ⟩
  have hsum : Tendsto (fun s : ℝ =>
      ∑ l ∈ Finset.range M, (Q l).eval s * (Real.exp s) ^ l * (f2 s) ^ k / (f2 s) ^ m)
      atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun l _ => ?_
    exact tendsto_poly_exp_mul_f2_pow_div_f2_pow_atTop (Q l) l hkm
  refine hsum.congr fun s => ?_
  rw [hQ s, Finset.sum_mul, finset_sum_div]

/-- Recursive coefficient functions `f3JetCoeff n k : ℝ → ℝ` (`0 ≤ k ≤ n`) such that
`iteratedDeriv n f3 s = ∑_{k=0}^n f3JetCoeff n k s * (f₂ s)^k * f₃(s)`. -/
noncomputable def f3JetCoeff : ℕ → ℕ → (ℝ → ℝ)
  | 0, 0 => fun _ => 1
  | 0, _ + 1 => fun _ => 0
  | n + 1, 0 => deriv (f3JetCoeff n 0)
  | n + 1, k + 1 => fun s =>
      deriv (f3JetCoeff n (k + 1)) s +
        ((k + 1 : ℕ) : ℝ) * (s + 1) * Real.exp s * f3JetCoeff n (k + 1) s +
        L2 s * f3JetCoeff n k s

/-- `f3JetCoeff n k = 0` whenever `n < k`. -/
theorem f3JetCoeff_eq_zero_of_gt : ∀ (n k : ℕ), n < k → f3JetCoeff n k = fun _ => 0
  | 0, 0, h => (lt_irrefl 0 h).elim
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => (Nat.not_lt_zero (n + 1) h).elim
  | n + 1, k + 1, h => by
    have hnk : n < k := Nat.lt_of_succ_lt_succ h
    have hnk1 : n < k + 1 := Nat.lt_trans hnk (Nat.lt_succ_self k)
    funext s
    simp [f3JetCoeff, f3JetCoeff_eq_zero_of_gt n (k + 1) hnk1, f3JetCoeff_eq_zero_of_gt n k hnk]

/-- On the diagonal `k = n`, `f3JetCoeff n n s = (L₂(s))^n = (1 + s(s + 1)e^s)^n`. -/
theorem f3JetCoeff_diag : ∀ (n : ℕ) (s : ℝ), f3JetCoeff n n s = (L2 s) ^ n
  | 0, _ => rfl
  | n + 1, s => by
    have hgt : f3JetCoeff n (n + 1) = fun _ => 0 :=
      f3JetCoeff_eq_zero_of_gt n (n + 1) (Nat.lt_succ_self n)
    simp [f3JetCoeff, hgt, f3JetCoeff_diag n s, pow_succ']

/-- Every coefficient `f3JetCoeff n k` belongs to the differential subring `IsExpPoly` (`ℝ[s, exp s]`). -/
theorem isExpPoly_f3JetCoeff : ∀ (n k : ℕ), IsExpPoly (f3JetCoeff n k)
  | 0, 0 => IsExpPoly.const 1
  | 0, _ + 1 => IsExpPoly.zero
  | n + 1, 0 => (isExpPoly_f3JetCoeff n 0).hasDerivAt_and_deriv.2
  | n + 1, k + 1 => by
    have ih1 := isExpPoly_f3JetCoeff n (k + 1)
    have ih0 := isExpPoly_f3JetCoeff n k
    have hterm1 : IsExpPoly (deriv (f3JetCoeff n (k + 1))) := ih1.hasDerivAt_and_deriv.2
    have hterm2 : IsExpPoly (fun s =>
        (Polynomial.C ((k + 1 : ℕ) : ℝ) * (Polynomial.X + 1)).eval s *
          (Real.exp s * f3JetCoeff n (k + 1) s)) :=
      ih1.exp_mul.poly_mul (Polynomial.C ((k + 1 : ℕ) : ℝ) * (Polynomial.X + 1))
    have hterm3 : IsExpPoly (fun s => L2 s * f3JetCoeff n k s) := ih0.L2_mul
    rcases (hterm1.add hterm2).add hterm3 with ⟨M, Q, hQ⟩
    refine ⟨M, Q, fun s => ?_⟩
    rw [← hQ s]
    dsimp [f3JetCoeff]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    ring

/-- Every `f3JetCoeff n k` is differentiable with derivative `deriv (f3JetCoeff n k) s`. -/
theorem hasDerivAt_f3JetCoeff (n k : ℕ) (s : ℝ) :
    HasDerivAt (f3JetCoeff n k) (deriv (f3JetCoeff n k) s) s :=
  (isExpPoly_f3JetCoeff n k).hasDerivAt_and_deriv.1 s

/-- Product rule for a single `f₃`-jet term `f3JetCoeff n k s * (f₂ s)^k * f₃(s)`. -/
theorem hasDerivAt_f3JetCoeff_term (n k : ℕ) (s : ℝ) :
    HasDerivAt (fun w : ℝ => f3JetCoeff n k w * (f2 w) ^ k * f3 w)
      (((deriv (f3JetCoeff n k) s + ((k : ℕ) : ℝ) * (s + 1) * Real.exp s * f3JetCoeff n k s) *
          (f2 s) ^ k +
        (L2 s * f3JetCoeff n k s) * (f2 s) ^ (k + 1)) * f3 s) s := by
  have h1 := ((hasDerivAt_f3JetCoeff n k s).mul (hasDerivAt_f2_pow k s)).mul (hasDerivAt_f3 s)
  convert h1 using 1
  dsimp only [Pi.mul_apply]
  rw [pow_succ]
  ring

/-- Exact expansion of the `n`-th derivative of `f₃`:
`iteratedDeriv n f3 s = ∑_{k=0}^n f3JetCoeff n k s * (f₂ s)^k * f₃(s)`. -/
theorem iteratedDeriv_f3_eq_sum (n : ℕ) :
    iteratedDeriv n f3 =
      fun s : ℝ => ∑ k ∈ Finset.range (n + 1), f3JetCoeff n k s * (f2 s) ^ k * f3 s := by
  induction n with
  | zero =>
    funext s
    simp [iteratedDeriv_zero, f3JetCoeff]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    have hsum : HasDerivAt
        (fun w : ℝ => ∑ k ∈ Finset.range (n + 1), f3JetCoeff n k w * (f2 w) ^ k * f3 w)
        (∑ k ∈ Finset.range (n + 1),
          (((deriv (f3JetCoeff n k) s + ((k : ℕ) : ℝ) * (s + 1) * Real.exp s * f3JetCoeff n k s) *
              (f2 s) ^ k +
            (L2 s * f3JetCoeff n k s) * (f2 s) ^ (k + 1)) * f3 s)) s :=
      HasDerivAt.fun_sum fun k _ => hasDerivAt_f3JetCoeff_term n k s
    rw [hsum.deriv]
    let a : ℕ → ℝ := fun k =>
      (deriv (f3JetCoeff n k) s + ((k : ℕ) : ℝ) * (s + 1) * Real.exp s * f3JetCoeff n k s) *
        (f2 s) ^ k * f3 s
    let b : ℕ → ℝ := fun k =>
      (L2 s * f3JetCoeff n k s) * (f2 s) ^ (k + 1) * f3 s
    have hsplit : (∑ k ∈ Finset.range (n + 1),
        (((deriv (f3JetCoeff n k) s + ((k : ℕ) : ℝ) * (s + 1) * Real.exp s * f3JetCoeff n k s) *
            (f2 s) ^ k +
          (L2 s * f3JetCoeff n k s) * (f2 s) ^ (k + 1)) * f3 s)) =
        ∑ k ∈ Finset.range (n + 1), (a k + b k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [a, b]
      ring
    have ha_zero : a (n + 1) = 0 := by
      dsimp [a]
      rw [f3JetCoeff_eq_zero_of_gt n (n + 1) (Nat.lt_succ_self n)]
      simp
    rw [hsplit]
    refine sum_range_step_reindex n a b
      (fun k => f3JetCoeff (n + 1) k s * (f2 s) ^ k * f3 s) ha_zero ?_ (fun k => ?_)
    · dsimp [a, f3JetCoeff]
      simp
    · dsimp [a, b, f3JetCoeff]
      ring

/-- **Leading-Term Jet Decomposition for `f₃`:**
For every `n : ℕ`, `iteratedDeriv n f3 s` decomposes as the leading `(f₂ s)^n` term
`(L₂(s))^n * (f₂ s)^n * f₃(s)` plus lower powers `(f₂ s)^k` (`k < n`) with coefficients in
`IsExpPoly` (`ℝ[s, exp s]`). -/
theorem iteratedDeriv_f3_eq_lead_add_lower (n : ℕ) (s : ℝ) :
    iteratedDeriv n f3 s =
      ((L2 s) ^ n * (f2 s) ^ n +
        ∑ k ∈ Finset.range n, f3JetCoeff n k s * (f2 s) ^ k) * f3 s := by
  rw [congrFun (iteratedDeriv_f3_eq_sum n) s, Finset.sum_range_succ, f3JetCoeff_diag,
    ← Finset.sum_mul]
  ring

/-- Existential leading-term decomposition for `iteratedDeriv n f3` with lower coefficients in
`IsExpPoly`. -/
theorem iteratedDeriv_f3_leading_decomp (n : ℕ) :
    ∃ A : ℕ → (ℝ → ℝ), (∀ k, IsExpPoly (A k)) ∧ ∀ s : ℝ,
      iteratedDeriv n f3 s =
        ((1 + s * (s + 1) * Real.exp s) ^ n * (f2 s) ^ n +
          ∑ k ∈ Finset.range n, A k s * (f2 s) ^ k) * f3 s :=
  ⟨f3JetCoeff n, isExpPoly_f3JetCoeff n, fun s => by
    simpa [L2] using iteratedDeriv_f3_eq_lead_add_lower n s⟩

/-- For `n < m`, `Q(s) * f₃^{(n)}(s) / ((f₂ s)^m * f₃(s)) → 0` as `s → +∞`. -/
theorem tendsto_poly_mul_iteratedDeriv_f3_div_of_lt (Q : Polynomial ℝ) {n m : ℕ} (hnm : n < m) :
    Tendsto (fun s : ℝ => Q.eval s * iteratedDeriv n f3 s / ((f2 s) ^ m * f3 s))
      atTop (nhds 0) := by
  have hsum : Tendsto (fun s : ℝ =>
      ∑ k ∈ Finset.range (n + 1),
        (Q.eval s * f3JetCoeff n k s) * (f2 s) ^ k / (f2 s) ^ m) atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun k hk => ?_
    have hkm : k < m := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hnm
    exact ((isExpPoly_f3JetCoeff n k).poly_mul Q).tendsto_mul_f2_pow_div_f2_pow_atTop hkm
  refine hsum.congr fun s => ?_
  rw [congrFun (iteratedDeriv_f3_eq_sum n) s, ← Finset.sum_mul, ← mul_assoc,
    mul_div_mul_right _ _ (f3_ne_zero s), Finset.mul_sum, finset_sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- For `n = m`, subtracting the leading term `Q(s) * (L₂(s))^m * (f₂ s)^m * f₃(s)` and dividing
by `(f₂ s)^m * f₃(s)` leaves lower terms tending to `0` as `s → +∞`. -/
theorem tendsto_poly_mul_iteratedDeriv_f3_sub_lead_div (Q : Polynomial ℝ) (m : ℕ) :
    Tendsto (fun s : ℝ =>
      Q.eval s * iteratedDeriv m f3 s / ((f2 s) ^ m * f3 s) -
        Q.eval s * (L2 s) ^ m) atTop (nhds 0) := by
  have hsum : Tendsto (fun s : ℝ =>
      ∑ k ∈ Finset.range m,
        (Q.eval s * f3JetCoeff m k s) * (f2 s) ^ k / (f2 s) ^ m) atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun k hk => ?_
    exact ((isExpPoly_f3JetCoeff m k).poly_mul Q).tendsto_mul_f2_pow_div_f2_pow_atTop
      (Finset.mem_range.mp hk)
  refine hsum.congr fun s => ?_
  have hf2_ne : (f2 s) ^ m ≠ 0 := (pow_pos (f2_pos s) m).ne'
  rw [iteratedDeriv_f3_eq_lead_add_lower m s, ← mul_assoc,
    mul_div_mul_right _ _ (f3_ne_zero s), mul_add, add_div,
    ← mul_assoc, mul_div_cancel_right₀ _ hf2_ne, add_sub_cancel_left,
    Finset.mul_sum, finset_sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- In any homogeneous linear ODE `∑_{j=0}^m P_j(s) f₃^{(j)}(s) = 0`, the highest-order coefficient
polynomial `P (Fin.last m)` must vanish identically. -/
theorem last_coeff_eq_zero_of_f3_ode (m : ℕ) (P : Fin (m + 1) → Polynomial ℝ)
    (hode : ∀ s : ℝ, ∑ j : Fin (m + 1), (P j).eval s * iteratedDeriv (j : ℕ) f3 s = 0) :
    P (Fin.last m) = 0 := by
  have hlow_sum : Tendsto (fun s : ℝ =>
      ∑ j : Fin m, (P j.castSucc).eval s * iteratedDeriv (j : ℕ) f3 s /
        ((f2 s) ^ m * f3 s)) atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun j _ => ?_
    exact tendsto_poly_mul_iteratedDeriv_f3_div_of_lt (P j.castSucc) j.2
  have hlast_rem := tendsto_poly_mul_iteratedDeriv_f3_sub_lead_div (P (Fin.last m)) m
  have hcomb : Tendsto (fun s : ℝ =>
      (∑ j : Fin m, (P j.castSucc).eval s * iteratedDeriv (j : ℕ) f3 s /
        ((f2 s) ^ m * f3 s)) +
      ((P (Fin.last m)).eval s * iteratedDeriv m f3 s / ((f2 s) ^ m * f3 s) -
        (P (Fin.last m)).eval s * (L2 s) ^ m)) atTop (nhds 0) := by
    simpa using hlow_sum.add hlast_rem
  have hlead_tend : Tendsto (fun s : ℝ => (P (Fin.last m)).eval s * (L2 s) ^ m) atTop (nhds 0) := by
    have hneg := hcomb.neg
    rw [neg_zero] at hneg
    refine hneg.congr fun s => ?_
    have htot : (∑ j : Fin m, (P j.castSucc).eval s * iteratedDeriv (j : ℕ) f3 s /
          ((f2 s) ^ m * f3 s)) +
        (P (Fin.last m)).eval s * iteratedDeriv m f3 s / ((f2 s) ^ m * f3 s) = 0 := by
      rw [← finset_sum_div, ← add_div]
      have hsplit := Fin.sum_univ_castSucc
        (fun j : Fin (m + 1) => (P j).eval s * iteratedDeriv (j : ℕ) f3 s)
      simp only [Fin.val_castSucc, Fin.val_last] at hsplit
      rw [← hsplit, hode s, zero_div]
    linarith
  have hP_tend : Tendsto (fun s : ℝ => (P (Fin.last m)).eval s) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hlead_tend.norm
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    have hL : 1 ≤ (L2 s) ^ m := one_le_pow₀ (one_le_L2 hs)
    have hL0 : 0 ≤ (L2 s) ^ m := le_trans zero_le_one hL
    rw [norm_mul, Real.norm_of_nonneg hL0]
    exact le_mul_of_one_le_right (norm_nonneg _) hL
  exact poly_eq_zero_of_tendsto_zero (P (Fin.last m)) hP_tend

/-- **Unconditional Non-Holonomicity of `f₃(s) = exp(s * f₂(s))` (`not_holonomic_f3`):**
For every differential order `r : ℕ` and every tuple of real polynomials
`P : Fin (r + 1) → Polynomial ℝ`, if `∑_{j=0}^r P_j(s) f₃^{(j)}(s) = 0` for all `s : ℝ`,
then `P_j = 0` for all `j : Fin (r + 1)`. -/
theorem not_holonomic_f3 (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ)
    (hode : ∀ s : ℝ, ∑ j : Fin (r + 1), (P j).eval s * iteratedDeriv (j : ℕ) f3 s = 0) :
    ∀ j : Fin (r + 1), P j = 0 := by
  induction r with
  | zero =>
    intro j
    have hj : j = Fin.last 0 := Fin.ext (by omega)
    rw [hj]
    exact last_coeff_eq_zero_of_f3_ode 0 P hode
  | succ r ih =>
    have hlast : P (Fin.last (r + 1)) = 0 := last_coeff_eq_zero_of_f3_ode (r + 1) P hode
    have hode' : ∀ s : ℝ, ∑ j : Fin (r + 1), (P j.castSucc).eval s * iteratedDeriv (j : ℕ) f3 s = 0 := by
      intro s
      have hsplit := hode s
      rw [Fin.sum_univ_castSucc] at hsplit
      simp only [Fin.val_castSucc, hlast, Polynomial.eval_zero, zero_mul, add_zero] at hsplit
      exact hsplit
    have hprev := ih (fun j => P j.castSucc) hode'
    intro j
    refine Fin.lastCases hlast hprev j

/-- Existential non-holonomicity corollary for `f₃`: no nonzero polynomial tuple `(P_0, ..., P_r)`
can annihilate `(f₃, f₃', ..., f₃^{(r)})`. -/
theorem no_nontrivial_linear_ode_f3 (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ)
    (hne : ∃ j : Fin (r + 1), P j ≠ 0) :
    ∃ s : ℝ, ∑ j : Fin (r + 1), (P j).eval s * iteratedDeriv (j : ℕ) f3 s ≠ 0 := by
  by_contra hall
  rcases hne with ⟨j, hj⟩
  exact hj (not_holonomic_f3 r P (fun s => not_ne_iff.mp (fun h => hall ⟨s, h⟩)) j)

/-! ## Section 4: O3 Positive Control (Holonomic `f₁(s) = exp s`) -/

/-- **O3 Positive Control (`holonomic_f1`):**
Unlike `f₂` and `f₃`, the height-1 generating function `Real.exp` IS holonomic of order `1`,
satisfying `-Real.exp s + 1 * (Real.exp)'(s) = 0` (`P 0 = -1, P 1 = 1`). -/
theorem holonomic_f1 :
    ∃ P : Fin 2 → Polynomial ℝ, P 1 ≠ 0 ∧
      ∀ s : ℝ, ∑ j : Fin 2, (P j).eval s * iteratedDeriv (j : ℕ) Real.exp s = 0 := by
  refine ⟨![-1, 1], one_ne_zero, fun s => ?_⟩
  rw [Fin.sum_univ_two]
  simp [iteratedDeriv_zero, iteratedDeriv_one, Real.deriv_exp]

/-- O3 Positive Control formulated in terms of `f1`. -/
theorem holonomic_f1_def :
    ∃ P : Fin 2 → Polynomial ℝ, P 1 ≠ 0 ∧
      ∀ s : ℝ, ∑ j : Fin 2, (P j).eval s * iteratedDeriv (j : ℕ) f1 s = 0 :=
  holonomic_f1

end PiTower.Staging.W5A3NonHolonomic
