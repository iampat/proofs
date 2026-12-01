import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Polynomial
import PiTower.Verified.Defs

/-!
# Round 8 Wave 6 (`w6_a3_non_holonomic_f4`): Unconditional All-Order Non-Holonomicity of `f₄(s) = exp(s * f₃(s))` and Height `2, 3, 4` Tetration Generating Functions

Track A (`tet4_pi`), Niche `N2_deriv_pinning`.

This module extends Wave 5 (`PiTower.Staging.W5A3NonHolonomic`) to height-4 tetration generating
functions, proving unconditionally in Lean 4 (zero `sorry`, zero custom axioms) that
`f₄(s) = exp(s * f₃(s))` — whose value at `s = log π` is `PiTower.tetration Real.pi 4 = ^4 π` —
is **non-holonomic** (**non-$D$-finite**) of all orders: it satisfies no nontrivial homogeneous or
inhomogeneous linear ordinary differential equation with polynomial coefficients
$$\sum_{j=0}^r P_j(s)\, y^{(j)}(s) = Q(s), \qquad P_j, Q \in \mathbb{R}[X]$$
of any differential order `r : ℕ` and any polynomial degree. Combined with heights `2` and `3`,
this gives the unified theorem `not_holonomic_towerGen_two_three_four`, formally ruling out the
classical Siegel–Shidlovskii $E$-function / $D$-finite linear ODE framework at heights `2, 3, 4`.

## Main Results

1. **Tower Generating Functions & Tetration Specializations (`Section 1`):**
   - Defines `f1`, `f2`, `f3`, `f4` (`f₁`, `f₂`, `f₃`, `f₄`) and recursive `towerGen : ℕ → ℝ → ℝ`.
   - Proves `towerGen_log_eq_tetration`, `f4_log_eq_tetration_four`, and
     `f4_log_pi_eq_tetration_pi_four` (`f4 (Real.log Real.pi) = PiTower.tetration Real.pi 4`).

2. **Heights `2` and `3` Non-Holonomicity (`Section 2`):**
   - Self-contained differential subring `IsExpPoly` (`ℝ[s, f₁]`, closed under addition,
     multiplication, and differentiation), exact jet expansions for `f2` and `f3`, and
     `not_holonomic_f2`, `not_holonomic_f3`.

3. **Height-4 Subring `IsExpPoly_f2`, `IsTower3Poly`, Jet Leading-Term Decomposition, and `not_holonomic_f4` (`Section 3`):**
   - Defines `L3 (s : ℝ) : ℝ := 1 + s * L2 s * f2 s` (`1 ≤ L3 s` for `0 ≤ s`) with
     `f₄'(s) = L₃(s) * f₃(s) * f₄(s)`.
   - Defines `IsExpPoly_f2` (`ℝ[s, f₁, f₂]`) and `IsTower3Poly` (`ℝ[s, f₁, f₂, f₃]`, finite
     combinations of `P(s) * (f₁ s)^a * (f₂ s)^b * (f₃ s)^c`), proving closure under addition,
     multiplication, and differentiation, plus triple-exponential asymptotic dominance
     (`tendsto_isExpPoly_mul_f2_pow_mul_f3_pow_div_f3_pow_atTop`).
   - Proves `iteratedDeriv_f4_eq_sum` and `iteratedDeriv_f4_leading_decomp`: `f₄^{(n)}(s)` has
     `f₃`-degree `n` with exact leading term `(L₃ s)^n * (f₃ s)^n * f₄(s)`, while every lower
     term has `f₃`-degree `< n` and `IsExpPoly_f2` coefficients (`o(f₃ s)`).
   - Deduces `not_holonomic_f4`, `no_nontrivial_linear_ode_f4`, and `not_holonomic_f4_inhom`.

4. **Unified Barrier (`k = 2, 3, 4`) and O3 Positive Controls (`Section 4`):**
   - Proves `not_holonomic_towerGen_two_three_four`, `no_nontrivial_linear_ode_towerGen_two_three_four`,
     and `tetration_pi_four_generating_not_holonomic`.
   - Proves O3 positive controls: `holonomic_f1` (`f₁' - f₁ = 0`) and `f4_log_two_eq_65536`
     (`f4 (Real.log 2) = 65536`).
-/

namespace PiTower.Staging.W6A3NonHolonomicF4

open Filter Topology Polynomial

/-! ## Section 1: Tower Generating Functions & Exact Tetration Specializations -/

/-- Height-1 tower generating function `f₁(s) = exp s`. -/
noncomputable def f1 (s : ℝ) : ℝ :=
  Real.exp s

/-- Height-2 tetration generating function `f₂(s) = exp(s * f₁(s))`. -/
noncomputable def f2 (s : ℝ) : ℝ :=
  Real.exp (s * f1 s)

/-- Height-3 tetration generating function `f₃(s) = exp(s * f₂(s))`. -/
noncomputable def f3 (s : ℝ) : ℝ :=
  Real.exp (s * f2 s)

/-- Height-4 tetration generating function `f₄(s) = exp(s * f₃(s))`. -/
noncomputable def f4 (s : ℝ) : ℝ :=
  Real.exp (s * f3 s)

/-- Unicode alias `f₁` for `f1`. -/
noncomputable abbrev f₁ : ℝ → ℝ := f1

/-- Unicode alias `f₂` for `f2`. -/
noncomputable abbrev f₂ : ℝ → ℝ := f2

/-- Unicode alias `f₃` for `f3`. -/
noncomputable abbrev f₃ : ℝ → ℝ := f3

/-- Unicode alias `f₄` for `f4`. -/
noncomputable abbrev f₄ : ℝ → ℝ := f4

/-- Recursive height-`k` tetration generating function `towerGen k s`, satisfying
`towerGen 0 s = 1` and `towerGen (k + 1) s = exp (s * towerGen k s)`. -/
noncomputable def towerGen : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, s => Real.exp (s * towerGen k s)

@[simp]
theorem towerGen_zero (s : ℝ) : towerGen 0 s = 1 := rfl

@[simp]
theorem towerGen_succ (k : ℕ) (s : ℝ) : towerGen (k + 1) s = Real.exp (s * towerGen k s) := rfl

theorem towerGen_one_eq_f1 : towerGen 1 = f1 := by
  funext s
  simp [towerGen, f1]

theorem towerGen_two_eq_f2 : towerGen 2 = f2 := by
  funext s
  simp [towerGen, f2, f1]

theorem towerGen_three_eq_f3 : towerGen 3 = f3 := by
  funext s
  simp [towerGen, f3, f2, f1]

theorem towerGen_four_eq_f4 : towerGen 4 = f4 := by
  funext s
  simp [towerGen, f4, f3, f2, f1]

theorem f1_pos (s : ℝ) : 0 < f1 s :=
  Real.exp_pos s

theorem f1_ne_zero (s : ℝ) : f1 s ≠ 0 :=
  (f1_pos s).ne'

theorem f2_pos (s : ℝ) : 0 < f2 s :=
  Real.exp_pos _

theorem f2_ne_zero (s : ℝ) : f2 s ≠ 0 :=
  (f2_pos s).ne'

theorem f3_pos (s : ℝ) : 0 < f3 s :=
  Real.exp_pos _

theorem f3_ne_zero (s : ℝ) : f3 s ≠ 0 :=
  (f3_pos s).ne'

theorem f4_pos (s : ℝ) : 0 < f4 s :=
  Real.exp_pos _

theorem f4_ne_zero (s : ℝ) : f4 s ≠ 0 :=
  (f4_pos s).ne'

theorem towerGen_pos : ∀ (k : ℕ) (s : ℝ), 0 < towerGen k s
  | 0, _ => zero_lt_one
  | _ + 1, _ => Real.exp_pos _

/-- Exact bridge to `PiTower.tetration`: for every base `b > 0` and height `k : ℕ`,
`towerGen k (Real.log b) = PiTower.tetration b k`. -/
theorem towerGen_log_eq_tetration {b : ℝ} (hb : 0 < b) :
    ∀ k : ℕ, towerGen k (Real.log b) = PiTower.tetration b k
  | 0 => by simp
  | k + 1 => by
    rw [towerGen_succ, towerGen_log_eq_tetration hb k, mul_comm, PiTower.tetration_exp_log hb k]

theorem f1_log_eq_tetration_one {b : ℝ} (hb : 0 < b) :
    f1 (Real.log b) = PiTower.tetration b 1 := by
  rw [← towerGen_one_eq_f1]
  exact towerGen_log_eq_tetration hb 1

theorem f2_log_eq_tetration_two {b : ℝ} (hb : 0 < b) :
    f2 (Real.log b) = PiTower.tetration b 2 := by
  rw [← towerGen_two_eq_f2]
  exact towerGen_log_eq_tetration hb 2

theorem f3_log_eq_tetration_three {b : ℝ} (hb : 0 < b) :
    f3 (Real.log b) = PiTower.tetration b 3 := by
  rw [← towerGen_three_eq_f3]
  exact towerGen_log_eq_tetration hb 3

theorem f4_log_eq_tetration_four {b : ℝ} (hb : 0 < b) :
    f4 (Real.log b) = PiTower.tetration b 4 := by
  rw [← towerGen_four_eq_f4]
  exact towerGen_log_eq_tetration hb 4

theorem f4_log_pi_eq_tetration_pi_four :
    f4 (Real.log Real.pi) = PiTower.tetration Real.pi 4 :=
  f4_log_eq_tetration_four Real.pi_pos

/-! ## Section 2: Exact Jet Expansions & Non-Holonomicity for `f₂` and `f₃`, plus `IsExpPoly` Ring Closure -/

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
  unfold f2 f1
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

/-- Product rule for a single `f₂`-jet term `Q(s) * (exp s)^k * f₂(s)`. -/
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

/-- On the diagonal `k = n`, `f2Coeff n n = (X + 1)^n`. -/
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

/-- Exact expansion of the `n`-th derivative of `f₂`. -/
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

/-- Leading-term jet decomposition for `f₂`. -/
theorem iteratedDeriv_f2_eq_lead_add_lower (n : ℕ) (s : ℝ) :
    iteratedDeriv n f2 s =
      ((s + 1) ^ n * (Real.exp s) ^ n +
        ∑ k ∈ Finset.range n, (f2Coeff n k).eval s * (Real.exp s) ^ k) * f2 s := by
  rw [congrFun (iteratedDeriv_f2_eq_sum n) s, Finset.sum_range_succ, f2Coeff_diag]
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    ← Finset.sum_mul]
  ring

theorem iteratedDeriv_f2_leading_decomp (n : ℕ) :
    ∃ Q : ℕ → Polynomial ℝ, ∀ s : ℝ,
      iteratedDeriv n f2 s =
        ((s + 1) ^ n * (Real.exp s) ^ n +
          ∑ k ∈ Finset.range n, (Q k).eval s * (Real.exp s) ^ k) * f2 s :=
  ⟨f2Coeff n, iteratedDeriv_f2_eq_lead_add_lower n⟩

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
    Tendsto (fun s : ℝ => s ^ m / Real.exp s) atTop (nhds 0) := by
  refine (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).congr fun s => ?_
  rw [Real.exp_neg, div_eq_mul_inv]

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

/-- **Unconditional Non-Holonomicity of `f₂(s) = exp(s * exp s)` (`not_holonomic_f2`).** -/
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

theorem no_nontrivial_linear_ode_f2 (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ)
    (hne : ∃ j : Fin (r + 1), P j ≠ 0) :
    ∃ s : ℝ, ∑ j : Fin (r + 1), (P j).eval s * iteratedDeriv (j : ℕ) f2 s ≠ 0 := by
  by_contra hall
  rcases hne with ⟨j, hj⟩
  exact hj (not_holonomic_f2 r P (fun s => not_ne_iff.mp (fun h => hall ⟨s, h⟩)) j)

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
    unfold f2 f1
    exact (Real.exp_nat_mul (w * Real.exp w) k).symm
  · unfold f2 f1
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

theorem IsExpPoly.of_poly (P : Polynomial ℝ) : IsExpPoly (fun s => P.eval s) :=
  ⟨1, fun _ => P, fun s => by simp⟩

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

theorem IsExpPoly.finset_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ S, IsExpPoly (F i)) :
    IsExpPoly (fun s => ∑ i ∈ S, F i s) := by
  induction S using Finset.induction_on with
  | empty => simpa using IsExpPoly.zero
  | @insert a S ha ih =>
    have hrest : IsExpPoly (fun s => ∑ i ∈ S, F i s) :=
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have ha_mem : IsExpPoly (F a) := hF a (Finset.mem_insert_self a S)
    rcases ha_mem.add hrest with ⟨M, Q, hQ⟩
    refine ⟨M, Q, fun s => ?_⟩
    dsimp only at hQ ⊢
    rw [Finset.sum_insert ha, hQ s]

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

theorem IsExpPoly.exp_pow_mul : ∀ (l : ℕ) {g : ℝ → ℝ}, IsExpPoly g →
    IsExpPoly (fun s => (Real.exp s) ^ l * g s)
  | 0, _, hg => by simpa using hg
  | l + 1, g, hg => by
    have ih := (IsExpPoly.exp_pow_mul l hg).exp_mul
    rcases ih with ⟨M, Q, hQ⟩
    refine ⟨M, Q, fun s => ?_⟩
    dsimp only
    rw [← hQ s, pow_succ']
    ring

theorem IsExpPoly.mul {g₁ g₂ : ℝ → ℝ} (h₁ : IsExpPoly g₁) (h₂ : IsExpPoly g₂) :
    IsExpPoly (fun s => g₁ s * g₂ s) := by
  rcases h₁ with ⟨M₁, Q₁, hQ₁⟩
  have hsum : IsExpPoly (fun s => ∑ l ∈ Finset.range M₁,
      (Q₁ l).eval s * ((Real.exp s) ^ l * g₂ s)) :=
    IsExpPoly.finset_sum (Finset.range M₁)
      (fun l s => (Q₁ l).eval s * ((Real.exp s) ^ l * g₂ s))
      fun l _ => (h₂.exp_pow_mul l).poly_mul (Q₁ l)
  rcases hsum with ⟨M, Q, hQ⟩
  refine ⟨M, Q, fun s => ?_⟩
  dsimp only
  rw [← hQ s, hQ₁ s, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem IsExpPoly.f1_mem : IsExpPoly f1 := by
  unfold f1
  simpa using (IsExpPoly.const 1).exp_mul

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

theorem IsExpPoly.L2_mem : IsExpPoly L2 := by
  simpa using (IsExpPoly.const 1).L2_mul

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
    unfold f2 f1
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

theorem IsExpPoly.tendsto_div_f2_atTop {g : ℝ → ℝ} (hg : IsExpPoly g) :
    Tendsto (fun s : ℝ => g s / f2 s) atTop (nhds 0) := by
  simpa using hg.tendsto_mul_f2_pow_div_f2_pow_atTop (k := 0) (m := 1) Nat.zero_lt_one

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

theorem f3JetCoeff_eq_zero_of_gt : ∀ (n k : ℕ), n < k → f3JetCoeff n k = fun _ => 0
  | 0, 0, h => (lt_irrefl 0 h).elim
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => (Nat.not_lt_zero (n + 1) h).elim
  | n + 1, k + 1, h => by
    have hnk : n < k := Nat.lt_of_succ_lt_succ h
    have hnk1 : n < k + 1 := Nat.lt_trans hnk (Nat.lt_succ_self k)
    funext s
    simp [f3JetCoeff, f3JetCoeff_eq_zero_of_gt n (k + 1) hnk1, f3JetCoeff_eq_zero_of_gt n k hnk]

theorem f3JetCoeff_diag : ∀ (n : ℕ) (s : ℝ), f3JetCoeff n n s = (L2 s) ^ n
  | 0, _ => rfl
  | n + 1, s => by
    have hgt : f3JetCoeff n (n + 1) = fun _ => 0 :=
      f3JetCoeff_eq_zero_of_gt n (n + 1) (Nat.lt_succ_self n)
    simp [f3JetCoeff, hgt, f3JetCoeff_diag n s, pow_succ']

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

theorem hasDerivAt_f3JetCoeff (n k : ℕ) (s : ℝ) :
    HasDerivAt (f3JetCoeff n k) (deriv (f3JetCoeff n k) s) s :=
  (isExpPoly_f3JetCoeff n k).hasDerivAt_and_deriv.1 s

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

theorem iteratedDeriv_f3_eq_lead_add_lower (n : ℕ) (s : ℝ) :
    iteratedDeriv n f3 s =
      ((L2 s) ^ n * (f2 s) ^ n +
        ∑ k ∈ Finset.range n, f3JetCoeff n k s * (f2 s) ^ k) * f3 s := by
  rw [congrFun (iteratedDeriv_f3_eq_sum n) s, Finset.sum_range_succ, f3JetCoeff_diag,
    ← Finset.sum_mul]
  ring

theorem iteratedDeriv_f3_leading_decomp (n : ℕ) :
    ∃ A : ℕ → (ℝ → ℝ), (∀ k, IsExpPoly (A k)) ∧ ∀ s : ℝ,
      iteratedDeriv n f3 s =
        ((1 + s * (s + 1) * Real.exp s) ^ n * (f2 s) ^ n +
          ∑ k ∈ Finset.range n, A k s * (f2 s) ^ k) * f3 s :=
  ⟨f3JetCoeff n, isExpPoly_f3JetCoeff n, fun s => by
    simpa [L2] using iteratedDeriv_f3_eq_lead_add_lower n s⟩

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

/-- **Unconditional Non-Holonomicity of `f₃(s) = exp(s * f₂(s))` (`not_holonomic_f3`).** -/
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

theorem no_nontrivial_linear_ode_f3 (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ)
    (hne : ∃ j : Fin (r + 1), P j ≠ 0) :
    ∃ s : ℝ, ∑ j : Fin (r + 1), (P j).eval s * iteratedDeriv (j : ℕ) f3 s ≠ 0 := by
  by_contra hall
  rcases hne with ⟨j, hj⟩
  exact hj (not_holonomic_f3 r P (fun s => not_ne_iff.mp (fun h => hall ⟨s, h⟩)) j)

/-! ## Section 3: Differential Subrings `IsExpPoly_f2` and `IsTower3Poly`, `f₄` Jet Expansion, and `not_holonomic_f4` -/

/-- Logarithmic derivative factor `L₃(s) = 1 + s * L₂(s) * f₂(s)` such that
`d/ds (s * f₃(s)) = L₃(s) * f₃(s)` and `f₄'(s) = L₃(s) * f₃(s) * f₄(s)`. -/
noncomputable def L3 (s : ℝ) : ℝ :=
  1 + s * L2 s * f2 s

theorem one_le_L3 {s : ℝ} (hs : 0 ≤ s) : 1 ≤ L3 s := by
  have hL2 : 0 ≤ L2 s := le_trans zero_le_one (one_le_L2 hs)
  have hf2 : 0 ≤ f2 s := (f2_pos s).le
  have h : 0 ≤ s * L2 s * f2 s := by positivity
  unfold L3
  linarith

/-- Exact derivative of `s ↦ (f₃(s)) ^ k`:
`d/ds ((f₃ s)^k) = k * L₂(s) * f₂(s) * (f₃ s)^k`. -/
theorem hasDerivAt_f3_pow (k : ℕ) (s : ℝ) :
    HasDerivAt (fun w : ℝ => (f3 w) ^ k)
      ((k : ℝ) * L2 s * f2 s * (f3 s) ^ k) s := by
  have hmul : HasDerivAt (fun w : ℝ => w * f2 w)
      (1 * f2 s + s * ((s + 1) * Real.exp s * f2 s)) s :=
    (hasDerivAt_id s).mul (hasDerivAt_f2 s)
  have hlin : HasDerivAt (fun w : ℝ => (k : ℝ) * (w * f2 w))
      ((k : ℝ) * (1 * f2 s + s * ((s + 1) * Real.exp s * f2 s))) s :=
    hmul.const_mul (k : ℝ)
  have hexp : HasDerivAt (fun w : ℝ => Real.exp ((k : ℝ) * (w * f2 w)))
      (Real.exp ((k : ℝ) * (s * f2 s)) *
        ((k : ℝ) * (1 * f2 s + s * ((s + 1) * Real.exp s * f2 s)))) s :=
    hlin.exp
  convert hexp using 1
  · funext w
    unfold f3
    exact (Real.exp_nat_mul (w * f2 w) k).symm
  · unfold f3 L2
    rw [Real.exp_nat_mul]
    ring

/-- Exact derivative of `f₄(s) = exp(s * f₃(s))`:
`f₄'(s) = L₃(s) * f₃(s) * f₄(s)`. -/
theorem hasDerivAt_f4 (s : ℝ) :
    HasDerivAt f4 (L3 s * f3 s * f4 s) s := by
  have hmul : HasDerivAt (fun w : ℝ => w * f3 w)
      (1 * f3 s + s * (L2 s * f2 s * f3 s)) s :=
    (hasDerivAt_id s).mul (hasDerivAt_f3 s)
  have hexp : HasDerivAt f4
      (Real.exp (s * f3 s) * (1 * f3 s + s * (L2 s * f2 s * f3 s))) s :=
    hmul.exp
  convert hexp using 1
  unfold f4 L3
  ring

/-- A function `g : ℝ → ℝ` belongs to the height-2 differential subring `ℝ[s, f₁, f₂]`
(`IsExpPoly_f2 g`) if it is a finite sum `∑_{m < M} A_m(s) (f₂ s)^m` with `IsExpPoly (A_m)`. -/
def IsExpPoly_f2 (g : ℝ → ℝ) : Prop :=
  ∃ (M : ℕ) (A : ℕ → (ℝ → ℝ)), (∀ m, IsExpPoly (A m)) ∧
    ∀ s : ℝ, g s = ∑ m ∈ Finset.range M, A m s * (f2 s) ^ m

theorem IsExpPoly_f2.zero : IsExpPoly_f2 (fun _ => 0) :=
  ⟨0, fun _ _ => 0, fun _ => IsExpPoly.zero, fun _ => by simp⟩

theorem IsExpPoly_f2.const (c : ℝ) : IsExpPoly_f2 (fun _ => c) :=
  ⟨1, fun _ _ => c, fun _ => IsExpPoly.const c, fun s => by simp⟩

theorem IsExpPoly_f2.of_isExpPoly {A : ℝ → ℝ} (hA : IsExpPoly A) : IsExpPoly_f2 A :=
  ⟨1, fun _ => A, fun _ => hA, fun s => by simp⟩

theorem IsExpPoly_f2.of_poly (P : Polynomial ℝ) : IsExpPoly_f2 (fun s => P.eval s) :=
  IsExpPoly_f2.of_isExpPoly (IsExpPoly.of_poly P)

theorem isExpPoly_f2_extend {M : ℕ} (A : ℕ → (ℝ → ℝ)) (N : ℕ) (hMN : M ≤ N) (s : ℝ) :
    ∑ m ∈ Finset.range M, A m s * (f2 s) ^ m =
      ∑ m ∈ Finset.range N, (if m < M then A m s else 0) * (f2 s) ^ m := by
  rw [← Finset.sum_subset (Finset.range_mono hMN)]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hlt : m < M := Finset.mem_range.mp hm
    simp [hlt]
  · intro m _ hm
    have hlt : ¬ m < M := by simpa [Finset.mem_range] using hm
    simp [hlt]

theorem IsExpPoly_f2.add {g₁ g₂ : ℝ → ℝ} (h₁ : IsExpPoly_f2 g₁) (h₂ : IsExpPoly_f2 g₂) :
    IsExpPoly_f2 (fun s => g₁ s + g₂ s) := by
  rcases h₁ with ⟨M₁, A₁, hA₁, hg₁⟩
  rcases h₂ with ⟨M₂, A₂, hA₂, hg₂⟩
  let A : ℕ → (ℝ → ℝ) := fun m =>
    fun s => (if m < M₁ then A₁ m else fun _ => 0) s + (if m < M₂ then A₂ m else fun _ => 0) s
  have hA : ∀ m, IsExpPoly (A m) := by
    intro m
    have h1 : IsExpPoly (if m < M₁ then A₁ m else fun _ => 0) := by
      by_cases hm : m < M₁
      · simp [hm, hA₁ m]
      · simp [hm, IsExpPoly.zero]
    have h2 : IsExpPoly (if m < M₂ then A₂ m else fun _ => 0) := by
      by_cases hm : m < M₂
      · simp [hm, hA₂ m]
      · simp [hm, IsExpPoly.zero]
    exact h1.add h2
  refine ⟨max M₁ M₂, A, hA, fun s => ?_⟩
  dsimp only
  rw [hg₁ s, hg₂ s, isExpPoly_f2_extend A₁ (max M₁ M₂) (le_max_left _ _) s,
    isExpPoly_f2_extend A₂ (max M₁ M₂) (le_max_right _ _) s, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp [A]
  split_ifs <;> ring

theorem IsExpPoly_f2.finset_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ S, IsExpPoly_f2 (F i)) :
    IsExpPoly_f2 (fun s => ∑ i ∈ S, F i s) := by
  induction S using Finset.induction_on with
  | empty => simpa using IsExpPoly_f2.zero
  | @insert a S ha ih =>
    have hrest : IsExpPoly_f2 (fun s => ∑ i ∈ S, F i s) :=
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have ha_mem : IsExpPoly_f2 (F a) := hF a (Finset.mem_insert_self a S)
    rcases ha_mem.add hrest with ⟨M, A, hA, h_eq⟩
    refine ⟨M, A, hA, fun s => ?_⟩
    dsimp only at h_eq ⊢
    rw [Finset.sum_insert ha, h_eq s]

theorem IsExpPoly_f2.isExpPoly_mul {C : ℝ → ℝ} (hC : IsExpPoly C) {g : ℝ → ℝ}
    (hg : IsExpPoly_f2 g) :
    IsExpPoly_f2 (fun s => C s * g s) := by
  rcases hg with ⟨M, A, hA, hg_eq⟩
  refine ⟨M, fun m s => C s * A m s, fun m => hC.mul (hA m), fun s => ?_⟩
  dsimp only
  rw [hg_eq s, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

theorem IsExpPoly_f2.poly_mul (P : Polynomial ℝ) {g : ℝ → ℝ} (hg : IsExpPoly_f2 g) :
    IsExpPoly_f2 (fun s => P.eval s * g s) :=
  hg.isExpPoly_mul (IsExpPoly.of_poly P)

theorem IsExpPoly_f2.exp_mul {g : ℝ → ℝ} (hg : IsExpPoly_f2 g) :
    IsExpPoly_f2 (fun s => Real.exp s * g s) :=
  hg.isExpPoly_mul (by simpa using (IsExpPoly.const 1).exp_mul)

theorem IsExpPoly_f2.L2_mul {g : ℝ → ℝ} (hg : IsExpPoly_f2 g) :
    IsExpPoly_f2 (fun s => L2 s * g s) :=
  hg.isExpPoly_mul IsExpPoly.L2_mem

theorem IsExpPoly_f2.f2_mul {g : ℝ → ℝ} (hg : IsExpPoly_f2 g) :
    IsExpPoly_f2 (fun s => f2 s * g s) := by
  rcases hg with ⟨M, A, hA, hg_eq⟩
  let A' : ℕ → (ℝ → ℝ) := fun m => match m with | 0 => fun _ => 0 | k + 1 => A k
  have hA' : ∀ m, IsExpPoly (A' m) := by
    intro m
    cases m with
    | zero => exact IsExpPoly.zero
    | succ k => exact hA k
  refine ⟨M + 1, A', hA', fun s => ?_⟩
  dsimp only
  rw [Finset.sum_range_succ', zero_mul, add_zero, hg_eq s, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp [A']
  rw [pow_succ']
  ring

theorem IsExpPoly_f2.f2_pow_mul : ∀ (m : ℕ) {g : ℝ → ℝ}, IsExpPoly_f2 g →
    IsExpPoly_f2 (fun s => (f2 s) ^ m * g s)
  | 0, _, hg => by simpa using hg
  | m + 1, g, hg => by
    have ih := (IsExpPoly_f2.f2_pow_mul m hg).f2_mul
    rcases ih with ⟨M, A, hA, h_eq⟩
    refine ⟨M, A, hA, fun s => ?_⟩
    dsimp only
    rw [← h_eq s, pow_succ']
    ring

theorem IsExpPoly_f2.mul {g₁ g₂ : ℝ → ℝ} (h₁ : IsExpPoly_f2 g₁) (h₂ : IsExpPoly_f2 g₂) :
    IsExpPoly_f2 (fun s => g₁ s * g₂ s) := by
  rcases h₁ with ⟨M₁, A₁, hA₁, hg₁⟩
  have hsum : IsExpPoly_f2 (fun s => ∑ m ∈ Finset.range M₁,
      A₁ m s * ((f2 s) ^ m * g₂ s)) :=
    IsExpPoly_f2.finset_sum (Finset.range M₁)
      (fun m s => A₁ m s * ((f2 s) ^ m * g₂ s))
      fun m _ => (h₂.f2_pow_mul m).isExpPoly_mul (hA₁ m)
  rcases hsum with ⟨M, A, hA, h_eq⟩
  refine ⟨M, A, hA, fun s => ?_⟩
  dsimp only
  rw [← h_eq s, hg₁ s, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

theorem IsExpPoly_f2.f2_mem : IsExpPoly_f2 f2 := by
  simpa using (IsExpPoly_f2.const 1).f2_mul

theorem IsExpPoly_f2.L3_mem : IsExpPoly_f2 L3 := by
  have hL2X : IsExpPoly (fun s => s * L2 s) := by
    have h := (IsExpPoly.of_poly Polynomial.X).mul IsExpPoly.L2_mem
    simpa using h
  have hprod : IsExpPoly_f2 (fun s => s * L2 s * f2 s) := by
    have h := (IsExpPoly_f2.of_isExpPoly hL2X).f2_mul
    rcases h with ⟨M, A, hA, h_eq⟩
    refine ⟨M, A, hA, fun s => ?_⟩
    dsimp only
    rw [← h_eq s, mul_comm]
  rcases (IsExpPoly_f2.const 1).add hprod with ⟨M, A, hA, h_eq⟩
  refine ⟨M, A, hA, fun s => ?_⟩
  rw [← h_eq s]
  rfl

theorem IsExpPoly_f2.L3_mul {g : ℝ → ℝ} (hg : IsExpPoly_f2 g) :
    IsExpPoly_f2 (fun s => L3 s * g s) :=
  IsExpPoly_f2.L3_mem.mul hg

/-- `IsExpPoly_f2` functions are everywhere differentiable and closed under `deriv`. -/
theorem IsExpPoly_f2.hasDerivAt_and_deriv {g : ℝ → ℝ} (hg : IsExpPoly_f2 g) :
    (∀ s : ℝ, HasDerivAt g (deriv g s) s) ∧ IsExpPoly_f2 (deriv g) := by
  rcases hg with ⟨M, A, hA, hg_eq⟩
  let B : ℕ → (ℝ → ℝ) := fun m s =>
    deriv (A m) s + (m : ℝ) * (s + 1) * Real.exp s * A m s
  have hB : ∀ m, IsExpPoly (B m) := by
    intro m
    have hA_deriv := (hA m).hasDerivAt_and_deriv.2
    have hA_exp : IsExpPoly (fun s =>
        (Polynomial.C (m : ℝ) * (Polynomial.X + 1)).eval s * (Real.exp s * A m s)) :=
      (hA m).exp_mul.poly_mul (Polynomial.C (m : ℝ) * (Polynomial.X + 1))
    rcases hA_deriv.add hA_exp with ⟨N, Q, hQ⟩
    refine ⟨N, Q, fun s => ?_⟩
    rw [← hQ s]
    dsimp [B]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    ring
  have hhas : ∀ s : ℝ, HasDerivAt g (∑ m ∈ Finset.range M, B m s * (f2 s) ^ m) s := by
    intro s
    have hfun : g = fun w => ∑ m ∈ Finset.range M, A m w * (f2 w) ^ m := funext hg_eq
    rw [hfun]
    refine HasDerivAt.fun_sum fun m _ => ?_
    have hterm := ((hA m).hasDerivAt_and_deriv.1 s).mul (hasDerivAt_f2_pow m s)
    convert hterm using 1
    dsimp [B]
    ring
  refine ⟨fun s => ?_, ⟨M, B, hB, fun s => (hhas s).deriv⟩⟩
  rw [(hhas s).deriv]
  exact hhas s

/-- Triple-exponential dominance: for any `IsExpPoly A`, `m : ℕ`, and `k < n`,
`A(s) * (f₂ s)^m * (f₃ s)^k / (f₃ s)^n → 0` as `s → +∞`. -/
theorem tendsto_isExpPoly_mul_f2_pow_mul_f3_pow_div_f3_pow_atTop
    {A : ℝ → ℝ} (hA : IsExpPoly A) (m : ℕ) {k n : ℕ} (hkn : k < n) :
    Tendsto (fun s : ℝ => A s * (f2 s) ^ m * (f3 s) ^ k / (f3 s) ^ n) atTop (nhds 0) := by
  have hdom : Tendsto (fun s : ℝ => ‖A s / f2 s‖) atTop (nhds 0) :=
    hA.tendsto_div_f2_atTop.norm
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop ((m + 1 : ℕ) : ℝ)] with s hs
  have hm1_pos : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hs1 : 1 ≤ s := le_trans hm1_pos hs
  have hs0 : 0 ≤ s := le_trans zero_le_one hs1
  have hexp_pos : 0 < Real.exp s := Real.exp_pos s
  have hf2_pos : 0 < f2 s := f2_pos s
  have hf3_pos : 0 < f3 s := f3_pos s
  have hf3_ge_one : 1 ≤ f3 s := Real.one_le_exp (mul_nonneg hs0 hf2_pos.le)
  have hs_add_one : s + 1 ≤ Real.exp s := Real.add_one_le_exp s
  have hm1_le_exp : ((m + 1 : ℕ) : ℝ) ≤ Real.exp s := le_trans hs (by linarith)
  have htwo_le_exp : (2 : ℝ) ≤ Real.exp s := by linarith
  have hexp_prod_le_f2 : ((m + 1 : ℕ) : ℝ) * Real.exp s ≤ f2 s := by
    calc ((m + 1 : ℕ) : ℝ) * Real.exp s
        ≤ Real.exp s * Real.exp s := mul_le_mul_of_nonneg_right hm1_le_exp hexp_pos.le
      _ = Real.exp (s + s) := (Real.exp_add s s).symm
      _ ≤ Real.exp (s * Real.exp s) := by
        apply Real.exp_le_exp.mpr
        calc s + s = s * 2 := by ring
          _ ≤ s * Real.exp s := mul_le_mul_of_nonneg_left htwo_le_exp hs0
      _ = f2 s := rfl
  have hf2_pow_le_f3 : f2 s * (f2 s) ^ m ≤ f3 s := by
    rw [← pow_succ']
    unfold f2 f1 f3
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc ((m + 1 : ℕ) : ℝ) * (s * Real.exp s)
        = s * (((m + 1 : ℕ) : ℝ) * Real.exp s) := by ring
      _ ≤ s * Real.exp (s * Real.exp s) := mul_le_mul_of_nonneg_left hexp_prod_le_f2 hs0
  have hden_le : f2 s * ((f2 s) ^ m * (f3 s) ^ k) ≤ (f3 s) ^ n := by
    calc f2 s * ((f2 s) ^ m * (f3 s) ^ k)
        = (f2 s * (f2 s) ^ m) * (f3 s) ^ k := by ring
      _ ≤ f3 s * (f3 s) ^ k := mul_le_mul_of_nonneg_right hf2_pow_le_f3 (pow_nonneg hf3_pos.le k)
      _ = (f3 s) ^ (k + 1) := (pow_succ' (f3 s) k).symm
      _ ≤ (f3 s) ^ n := pow_le_pow_right₀ hf3_ge_one hkn
  have hnum_pos : 0 < (f2 s) ^ m * (f3 s) ^ k :=
    mul_pos (pow_pos hf2_pos m) (pow_pos hf3_pos k)
  rw [mul_assoc, norm_div, norm_mul, norm_div,
    Real.norm_of_nonneg hnum_pos.le,
    Real.norm_of_nonneg (pow_nonneg hf3_pos.le n),
    Real.norm_of_nonneg hf2_pos.le]
  calc ‖A s‖ * ((f2 s) ^ m * (f3 s) ^ k) / (f3 s) ^ n
      ≤ ‖A s‖ * ((f2 s) ^ m * (f3 s) ^ k) / (f2 s * ((f2 s) ^ m * (f3 s) ^ k)) :=
        div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) hnum_pos.le)
          (mul_pos hf2_pos hnum_pos) hden_le
    _ = ‖A s‖ / f2 s :=
        mul_div_mul_right _ _ hnum_pos.ne'

/-- Any `IsExpPoly_f2` function multiplied by `(f₃ s)^k / (f₃ s)^n` (`k < n`) tends to `0` at `+∞`. -/
theorem IsExpPoly_f2.tendsto_mul_f3_pow_div_f3_pow_atTop {g : ℝ → ℝ} (hg : IsExpPoly_f2 g)
    {k n : ℕ} (hkn : k < n) :
    Tendsto (fun s : ℝ => g s * (f3 s) ^ k / (f3 s) ^ n) atTop (nhds 0) := by
  rcases hg with ⟨M, A, hA, hg_eq⟩
  have hsum : Tendsto (fun s : ℝ =>
      ∑ m ∈ Finset.range M, A m s * (f2 s) ^ m * (f3 s) ^ k / (f3 s) ^ n)
      atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun m _ => ?_
    exact tendsto_isExpPoly_mul_f2_pow_mul_f3_pow_div_f3_pow_atTop (hA m) m hkn
  refine hsum.congr fun s => ?_
  rw [hg_eq s, Finset.sum_mul, finset_sum_div]

/-- A function `g : ℝ → ℝ` belongs to the height-3 differential subring `ℝ[s, f₁, f₂, f₃]`
(`IsTower3Poly g`) if it is a finite sum `∑_{c < C} B_c(s) (f₃ s)^c` with `IsExpPoly_f2 (B_c)`,
equivalently a finite combination of `P(s) * (f₁ s)^a * (f₂ s)^b * (f₃ s)^c`. -/
def IsTower3Poly (g : ℝ → ℝ) : Prop :=
  ∃ (C : ℕ) (B : ℕ → (ℝ → ℝ)), (∀ c, IsExpPoly_f2 (B c)) ∧
    ∀ s : ℝ, g s = ∑ c ∈ Finset.range C, B c s * (f3 s) ^ c

theorem IsTower3Poly.zero : IsTower3Poly (fun _ => 0) :=
  ⟨0, fun _ _ => 0, fun _ => IsExpPoly_f2.zero, fun _ => by simp⟩

theorem IsTower3Poly.const (c : ℝ) : IsTower3Poly (fun _ => c) :=
  ⟨1, fun _ _ => c, fun _ => IsExpPoly_f2.const c, fun s => by simp⟩

theorem IsTower3Poly.of_isExpPoly_f2 {B : ℝ → ℝ} (hB : IsExpPoly_f2 B) : IsTower3Poly B :=
  ⟨1, fun _ => B, fun _ => hB, fun s => by simp⟩

theorem IsTower3Poly.of_isExpPoly {A : ℝ → ℝ} (hA : IsExpPoly A) : IsTower3Poly A :=
  IsTower3Poly.of_isExpPoly_f2 (IsExpPoly_f2.of_isExpPoly hA)

theorem IsTower3Poly.of_poly (P : Polynomial ℝ) : IsTower3Poly (fun s => P.eval s) :=
  IsTower3Poly.of_isExpPoly (IsExpPoly.of_poly P)

theorem isTower3Poly_extend {C : ℕ} (B : ℕ → (ℝ → ℝ)) (N : ℕ) (hCN : C ≤ N) (s : ℝ) :
    ∑ c ∈ Finset.range C, B c s * (f3 s) ^ c =
      ∑ c ∈ Finset.range N, (if c < C then B c s else 0) * (f3 s) ^ c := by
  rw [← Finset.sum_subset (Finset.range_mono hCN)]
  · refine Finset.sum_congr rfl fun c hc => ?_
    have hlt : c < C := Finset.mem_range.mp hc
    simp [hlt]
  · intro c _ hc
    have hlt : ¬ c < C := by simpa [Finset.mem_range] using hc
    simp [hlt]

theorem IsTower3Poly.add {g₁ g₂ : ℝ → ℝ} (h₁ : IsTower3Poly g₁) (h₂ : IsTower3Poly g₂) :
    IsTower3Poly (fun s => g₁ s + g₂ s) := by
  rcases h₁ with ⟨C₁, B₁, hB₁, hg₁⟩
  rcases h₂ with ⟨C₂, B₂, hB₂, hg₂⟩
  let B : ℕ → (ℝ → ℝ) := fun c s =>
    (if c < C₁ then B₁ c else fun _ => 0) s + (if c < C₂ then B₂ c else fun _ => 0) s
  have hB : ∀ c, IsExpPoly_f2 (B c) := by
    intro c
    have h1 : IsExpPoly_f2 (if c < C₁ then B₁ c else fun _ => 0) := by
      by_cases hc : c < C₁
      · simp [hc, hB₁ c]
      · simp [hc, IsExpPoly_f2.zero]
    have h2 : IsExpPoly_f2 (if c < C₂ then B₂ c else fun _ => 0) := by
      by_cases hc : c < C₂
      · simp [hc, hB₂ c]
      · simp [hc, IsExpPoly_f2.zero]
    exact h1.add h2
  refine ⟨max C₁ C₂, B, hB, fun s => ?_⟩
  dsimp only
  rw [hg₁ s, hg₂ s, isTower3Poly_extend B₁ (max C₁ C₂) (le_max_left _ _) s,
    isTower3Poly_extend B₂ (max C₁ C₂) (le_max_right _ _) s, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  dsimp [B]
  split_ifs <;> ring

theorem IsTower3Poly.finset_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ S, IsTower3Poly (F i)) :
    IsTower3Poly (fun s => ∑ i ∈ S, F i s) := by
  induction S using Finset.induction_on with
  | empty => simpa using IsTower3Poly.zero
  | @insert a S ha ih =>
    have hrest : IsTower3Poly (fun s => ∑ i ∈ S, F i s) :=
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have ha_mem : IsTower3Poly (F a) := hF a (Finset.mem_insert_self a S)
    rcases ha_mem.add hrest with ⟨C, B, hB, h_eq⟩
    refine ⟨C, B, hB, fun s => ?_⟩
    dsimp only at h_eq ⊢
    rw [Finset.sum_insert ha, h_eq s]

theorem IsTower3Poly.isExpPoly_f2_mul {D : ℝ → ℝ} (hD : IsExpPoly_f2 D) {g : ℝ → ℝ}
    (hg : IsTower3Poly g) :
    IsTower3Poly (fun s => D s * g s) := by
  rcases hg with ⟨C, B, hB, hg_eq⟩
  refine ⟨C, fun c s => D s * B c s, fun c => hD.mul (hB c), fun s => ?_⟩
  dsimp only
  rw [hg_eq s, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

theorem IsTower3Poly.f3_mul {g : ℝ → ℝ} (hg : IsTower3Poly g) :
    IsTower3Poly (fun s => f3 s * g s) := by
  rcases hg with ⟨C, B, hB, hg_eq⟩
  let B' : ℕ → (ℝ → ℝ) := fun c => match c with | 0 => fun _ => 0 | k + 1 => B k
  have hB' : ∀ c, IsExpPoly_f2 (B' c) := by
    intro c
    cases c with
    | zero => exact IsExpPoly_f2.zero
    | succ k => exact hB k
  refine ⟨C + 1, B', hB', fun s => ?_⟩
  dsimp only
  rw [Finset.sum_range_succ', zero_mul, add_zero, hg_eq s, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  dsimp [B']
  rw [pow_succ']
  ring

theorem IsTower3Poly.f3_pow_mul : ∀ (c : ℕ) {g : ℝ → ℝ}, IsTower3Poly g →
    IsTower3Poly (fun s => (f3 s) ^ c * g s)
  | 0, _, hg => by simpa using hg
  | c + 1, g, hg => by
    have ih := (IsTower3Poly.f3_pow_mul c hg).f3_mul
    rcases ih with ⟨C, B, hB, h_eq⟩
    refine ⟨C, B, hB, fun s => ?_⟩
    dsimp only
    rw [← h_eq s, pow_succ']
    ring

theorem IsTower3Poly.mul {g₁ g₂ : ℝ → ℝ} (h₁ : IsTower3Poly g₁) (h₂ : IsTower3Poly g₂) :
    IsTower3Poly (fun s => g₁ s * g₂ s) := by
  rcases h₁ with ⟨C₁, B₁, hB₁, hg₁⟩
  have hsum : IsTower3Poly (fun s => ∑ c ∈ Finset.range C₁,
      B₁ c s * ((f3 s) ^ c * g₂ s)) :=
    IsTower3Poly.finset_sum (Finset.range C₁)
      (fun c s => B₁ c s * ((f3 s) ^ c * g₂ s))
      fun c _ => (h₂.f3_pow_mul c).isExpPoly_f2_mul (hB₁ c)
  rcases hsum with ⟨C, B, hB, h_eq⟩
  refine ⟨C, B, hB, fun s => ?_⟩
  dsimp only
  rw [← h_eq s, hg₁ s, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

theorem IsTower3Poly.f1_mem : IsTower3Poly f1 :=
  IsTower3Poly.of_isExpPoly IsExpPoly.f1_mem

theorem IsTower3Poly.f2_mem : IsTower3Poly f2 :=
  IsTower3Poly.of_isExpPoly_f2 IsExpPoly_f2.f2_mem

theorem IsTower3Poly.f3_mem : IsTower3Poly f3 := by
  simpa using (IsTower3Poly.const 1).f3_mul

theorem IsTower3Poly.of_monomial (P : Polynomial ℝ) (a b c : ℕ) :
    IsTower3Poly (fun s => P.eval s * (f1 s) ^ a * (f2 s) ^ b * (f3 s) ^ c) := by
  have hA : IsExpPoly (fun s => P.eval s * (f1 s) ^ a) := by
    have h1 := ((IsExpPoly.const 1).exp_pow_mul a).poly_mul P
    rcases h1 with ⟨M, Q, hQ⟩
    refine ⟨M, Q, fun s => ?_⟩
    rw [← hQ s]
    unfold f1
    ring
  have hB : IsExpPoly_f2 (fun s => (f2 s) ^ b * (P.eval s * (f1 s) ^ a)) :=
    (IsExpPoly_f2.of_isExpPoly hA).f2_pow_mul b
  have hC := (IsTower3Poly.of_isExpPoly_f2 hB).f3_pow_mul c
  rcases hC with ⟨C, B, hB_ok, h_eq⟩
  refine ⟨C, B, hB_ok, fun s => ?_⟩
  rw [← h_eq s]
  ring

/-- `IsTower3Poly` characterization as finite sums of monomials
`Q(s) * (f₁ s)^a * (f₂ s)^b * (f₃ s)^c`. -/
theorem isTower3Poly_iff_triple_sum (g : ℝ → ℝ) :
    IsTower3Poly g ↔
      ∃ (C : ℕ) (M : ℕ → ℕ) (L : ℕ → ℕ → ℕ) (Q : ℕ → ℕ → ℕ → Polynomial ℝ),
        ∀ s : ℝ, g s = ∑ c ∈ Finset.range C, ∑ b ∈ Finset.range (M c),
          ∑ a ∈ Finset.range (L c b),
            (Q c b a).eval s * (f1 s) ^ a * (f2 s) ^ b * (f3 s) ^ c := by
  constructor
  · intro hg
    rcases hg with ⟨C, B, hB, hg_eq⟩
    choose M A hA hB_eq using fun c => hB c
    choose L Q hA_eq using fun c b => hA c b
    refine ⟨C, M, L, Q, fun s => ?_⟩
    rw [hg_eq s]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hB_eq c s, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hA_eq c b s, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold f1
    ring
  · intro ⟨C, M, L, Q, hg_eq⟩
    have hsum : IsTower3Poly (fun s => ∑ c ∈ Finset.range C, ∑ b ∈ Finset.range (M c),
        ∑ a ∈ Finset.range (L c b),
          (Q c b a).eval s * (f1 s) ^ a * (f2 s) ^ b * (f3 s) ^ c) := by
      refine IsTower3Poly.finset_sum (Finset.range C) _ fun c _ => ?_
      refine IsTower3Poly.finset_sum (Finset.range (M c)) _ fun b _ => ?_
      refine IsTower3Poly.finset_sum (Finset.range (L c b)) _ fun a _ => ?_
      exact IsTower3Poly.of_monomial (Q c b a) a b c
    rcases hsum with ⟨C', B', hB', h_eq⟩
    refine ⟨C', B', hB', fun s => ?_⟩
    dsimp only at h_eq
    rw [hg_eq s, h_eq s]

/-- `IsTower3Poly` functions are everywhere differentiable and closed under `deriv`. -/
theorem IsTower3Poly.hasDerivAt_and_deriv {g : ℝ → ℝ} (hg : IsTower3Poly g) :
    (∀ s : ℝ, HasDerivAt g (deriv g s) s) ∧ IsTower3Poly (deriv g) := by
  rcases hg with ⟨C, B, hB, hg_eq⟩
  let D : ℕ → (ℝ → ℝ) := fun c s =>
    deriv (B c) s + (c : ℝ) * L2 s * f2 s * B c s
  have hD : ∀ c, IsExpPoly_f2 (D c) := by
    intro c
    have hB_deriv := (hB c).hasDerivAt_and_deriv.2
    have hB_mul : IsExpPoly_f2 (fun s => (Polynomial.C (c : ℝ)).eval s * (L2 s * (f2 s * B c s))) :=
      ((hB c).f2_mul.L2_mul).poly_mul (Polynomial.C (c : ℝ))
    rcases hB_deriv.add hB_mul with ⟨M, A, hA, h_eq⟩
    refine ⟨M, A, hA, fun s => ?_⟩
    rw [← h_eq s]
    dsimp [D]
    rw [Polynomial.eval_C]
    ring
  have hhas : ∀ s : ℝ, HasDerivAt g (∑ c ∈ Finset.range C, D c s * (f3 s) ^ c) s := by
    intro s
    have hfun : g = fun w => ∑ c ∈ Finset.range C, B c w * (f3 w) ^ c := funext hg_eq
    rw [hfun]
    refine HasDerivAt.fun_sum fun c _ => ?_
    have hterm := ((hB c).hasDerivAt_and_deriv.1 s).mul (hasDerivAt_f3_pow c s)
    convert hterm using 1
    dsimp [D]
    ring
  refine ⟨fun s => ?_, ⟨C, D, hD, fun s => (hhas s).deriv⟩⟩
  rw [(hhas s).deriv]
  exact hhas s

/-- Every `IsTower3Poly` function is `o((f₃ s)^C)` as `s → +∞`. -/
theorem IsTower3Poly.tendsto_div_f3_pow_atTop {g : ℝ → ℝ} (hg : IsTower3Poly g) :
    ∃ K : ℕ, Tendsto (fun s : ℝ => g s / (f3 s) ^ K) atTop (nhds 0) := by
  rcases hg with ⟨C, B, hB, hg_eq⟩
  refine ⟨C, ?_⟩
  have hsum : Tendsto (fun s : ℝ =>
      ∑ c ∈ Finset.range C, B c s * (f3 s) ^ c / (f3 s) ^ C) atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun c hc => ?_
    exact (hB c).tendsto_mul_f3_pow_div_f3_pow_atTop (Finset.mem_range.mp hc)
  refine hsum.congr fun s => ?_
  rw [hg_eq s, finset_sum_div]

/-- Recursive coefficient functions `f4JetCoeff n k : ℝ → ℝ` (`0 ≤ k ≤ n`) such that
`iteratedDeriv n f4 s = ∑_{k=0}^n f4JetCoeff n k s * (f₃ s)^k * f₄(s)`. -/
noncomputable def f4JetCoeff : ℕ → ℕ → (ℝ → ℝ)
  | 0, 0 => fun _ => 1
  | 0, _ + 1 => fun _ => 0
  | n + 1, 0 => deriv (f4JetCoeff n 0)
  | n + 1, k + 1 => fun s =>
      deriv (f4JetCoeff n (k + 1)) s +
        ((k + 1 : ℕ) : ℝ) * L2 s * f2 s * f4JetCoeff n (k + 1) s +
        L3 s * f4JetCoeff n k s

/-- `f4JetCoeff n k = 0` whenever `n < k`. -/
theorem f4JetCoeff_eq_zero_of_gt : ∀ (n k : ℕ), n < k → f4JetCoeff n k = fun _ => 0
  | 0, 0, h => (lt_irrefl 0 h).elim
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => (Nat.not_lt_zero (n + 1) h).elim
  | n + 1, k + 1, h => by
    have hnk : n < k := Nat.lt_of_succ_lt_succ h
    have hnk1 : n < k + 1 := Nat.lt_trans hnk (Nat.lt_succ_self k)
    funext s
    simp [f4JetCoeff, f4JetCoeff_eq_zero_of_gt n (k + 1) hnk1, f4JetCoeff_eq_zero_of_gt n k hnk]

/-- On the diagonal `k = n`, `f4JetCoeff n n s = (L₃ s)^n = (1 + s * L₂(s) * f₂(s))^n`. -/
theorem f4JetCoeff_diag : ∀ (n : ℕ) (s : ℝ), f4JetCoeff n n s = (L3 s) ^ n
  | 0, _ => rfl
  | n + 1, s => by
    have hgt : f4JetCoeff n (n + 1) = fun _ => 0 :=
      f4JetCoeff_eq_zero_of_gt n (n + 1) (Nat.lt_succ_self n)
    simp [f4JetCoeff, hgt, f4JetCoeff_diag n s, pow_succ']

/-- Every coefficient `f4JetCoeff n k` belongs to `IsExpPoly_f2` (`ℝ[s, f₁, f₂]`). -/
theorem isExpPoly_f2_f4JetCoeff : ∀ (n k : ℕ), IsExpPoly_f2 (f4JetCoeff n k)
  | 0, 0 => IsExpPoly_f2.const 1
  | 0, _ + 1 => IsExpPoly_f2.zero
  | n + 1, 0 => (isExpPoly_f2_f4JetCoeff n 0).hasDerivAt_and_deriv.2
  | n + 1, k + 1 => by
    have ih1 := isExpPoly_f2_f4JetCoeff n (k + 1)
    have ih0 := isExpPoly_f2_f4JetCoeff n k
    have hterm1 : IsExpPoly_f2 (deriv (f4JetCoeff n (k + 1))) := ih1.hasDerivAt_and_deriv.2
    have hterm2 : IsExpPoly_f2 (fun s =>
        (Polynomial.C ((k + 1 : ℕ) : ℝ)).eval s * (L2 s * (f2 s * f4JetCoeff n (k + 1) s))) :=
      (ih1.f2_mul.L2_mul).poly_mul (Polynomial.C ((k + 1 : ℕ) : ℝ))
    have hterm3 : IsExpPoly_f2 (fun s => L3 s * f4JetCoeff n k s) := ih0.L3_mul
    rcases (hterm1.add hterm2).add hterm3 with ⟨M, A, hA, h_eq⟩
    refine ⟨M, A, hA, fun s => ?_⟩
    rw [← h_eq s]
    dsimp [f4JetCoeff]
    rw [Polynomial.eval_C]
    ring

theorem hasDerivAt_f4JetCoeff (n k : ℕ) (s : ℝ) :
    HasDerivAt (f4JetCoeff n k) (deriv (f4JetCoeff n k) s) s :=
  (isExpPoly_f2_f4JetCoeff n k).hasDerivAt_and_deriv.1 s

theorem hasDerivAt_f4JetCoeff_term (n k : ℕ) (s : ℝ) :
    HasDerivAt (fun w : ℝ => f4JetCoeff n k w * (f3 w) ^ k * f4 w)
      (((deriv (f4JetCoeff n k) s + ((k : ℕ) : ℝ) * L2 s * f2 s * f4JetCoeff n k s) *
          (f3 s) ^ k +
        (L3 s * f4JetCoeff n k s) * (f3 s) ^ (k + 1)) * f4 s) s := by
  have h1 := ((hasDerivAt_f4JetCoeff n k s).mul (hasDerivAt_f3_pow k s)).mul (hasDerivAt_f4 s)
  convert h1 using 1
  dsimp only [Pi.mul_apply]
  rw [pow_succ]
  ring

/-- Exact expansion of the `n`-th derivative of `f₄`:
`iteratedDeriv n f4 s = ∑_{k=0}^n f4JetCoeff n k s * (f₃ s)^k * f₄(s)`. -/
theorem iteratedDeriv_f4_eq_sum (n : ℕ) :
    iteratedDeriv n f4 =
      fun s : ℝ => ∑ k ∈ Finset.range (n + 1), f4JetCoeff n k s * (f3 s) ^ k * f4 s := by
  induction n with
  | zero =>
    funext s
    simp [iteratedDeriv_zero, f4JetCoeff]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    have hsum : HasDerivAt
        (fun w : ℝ => ∑ k ∈ Finset.range (n + 1), f4JetCoeff n k w * (f3 w) ^ k * f4 w)
        (∑ k ∈ Finset.range (n + 1),
          (((deriv (f4JetCoeff n k) s + ((k : ℕ) : ℝ) * L2 s * f2 s * f4JetCoeff n k s) *
              (f3 s) ^ k +
            (L3 s * f4JetCoeff n k s) * (f3 s) ^ (k + 1)) * f4 s)) s :=
      HasDerivAt.fun_sum fun k _ => hasDerivAt_f4JetCoeff_term n k s
    rw [hsum.deriv]
    let a : ℕ → ℝ := fun k =>
      (deriv (f4JetCoeff n k) s + ((k : ℕ) : ℝ) * L2 s * f2 s * f4JetCoeff n k s) *
        (f3 s) ^ k * f4 s
    let b : ℕ → ℝ := fun k =>
      (L3 s * f4JetCoeff n k s) * (f3 s) ^ (k + 1) * f4 s
    have hsplit : (∑ k ∈ Finset.range (n + 1),
        (((deriv (f4JetCoeff n k) s + ((k : ℕ) : ℝ) * L2 s * f2 s * f4JetCoeff n k s) *
            (f3 s) ^ k +
          (L3 s * f4JetCoeff n k s) * (f3 s) ^ (k + 1)) * f4 s)) =
        ∑ k ∈ Finset.range (n + 1), (a k + b k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [a, b]
      ring
    have ha_zero : a (n + 1) = 0 := by
      dsimp [a]
      rw [f4JetCoeff_eq_zero_of_gt n (n + 1) (Nat.lt_succ_self n)]
      simp
    rw [hsplit]
    refine sum_range_step_reindex n a b
      (fun k => f4JetCoeff (n + 1) k s * (f3 s) ^ k * f4 s) ha_zero ?_ (fun k => ?_)
    · dsimp [a, f4JetCoeff]
      simp
    · dsimp [a, b, f4JetCoeff]
      ring

/-- Every `f4`-logarithmic derivative `iteratedDeriv n f4 / f4` belongs to `IsTower3Poly`. -/
theorem isTower3Poly_iteratedDeriv_f4_div (n : ℕ) :
    IsTower3Poly (fun s => iteratedDeriv n f4 s / f4 s) := by
  refine ⟨n + 1, f4JetCoeff n, isExpPoly_f2_f4JetCoeff n, fun s => ?_⟩
  dsimp only
  rw [congrFun (iteratedDeriv_f4_eq_sum n) s, ← Finset.sum_mul, mul_div_cancel_right₀ _ (f4_ne_zero s)]

/-- **Leading-Term Jet Decomposition for `f₄`:**
For every `n : ℕ`, `iteratedDeriv n f4 s` decomposes as the leading `(f₃ s)^n` term
`(L₃ s)^n * (f₃ s)^n * f₄(s)` plus lower powers `(f₃ s)^k` (`k < n`) with `IsExpPoly_f2`
coefficients. -/
theorem iteratedDeriv_f4_eq_lead_add_lower (n : ℕ) (s : ℝ) :
    iteratedDeriv n f4 s =
      ((L3 s) ^ n * (f3 s) ^ n +
        ∑ k ∈ Finset.range n, f4JetCoeff n k s * (f3 s) ^ k) * f4 s := by
  rw [congrFun (iteratedDeriv_f4_eq_sum n) s, Finset.sum_range_succ, f4JetCoeff_diag,
    ← Finset.sum_mul]
  ring

/-- Existential leading-term decomposition for `iteratedDeriv n f4` with lower coefficients in
`IsExpPoly_f2`. -/
theorem iteratedDeriv_f4_leading_decomp (n : ℕ) :
    ∃ B : ℕ → (ℝ → ℝ), (∀ k, IsExpPoly_f2 (B k)) ∧ ∀ s : ℝ,
      iteratedDeriv n f4 s =
        ((1 + s * L2 s * f2 s) ^ n * (f3 s) ^ n +
          ∑ k ∈ Finset.range n, B k s * (f3 s) ^ k) * f4 s :=
  ⟨f4JetCoeff n, isExpPoly_f2_f4JetCoeff n, fun s => by
    simpa [L3] using iteratedDeriv_f4_eq_lead_add_lower n s⟩

/-- For `n < m`, `Q(s) * f₄^{(n)}(s) / ((f₃ s)^m * f₄(s)) → 0` as `s → +∞`. -/
theorem tendsto_poly_mul_iteratedDeriv_f4_div_of_lt (Q : Polynomial ℝ) {n m : ℕ} (hnm : n < m) :
    Tendsto (fun s : ℝ => Q.eval s * iteratedDeriv n f4 s / ((f3 s) ^ m * f4 s))
      atTop (nhds 0) := by
  have hsum : Tendsto (fun s : ℝ =>
      ∑ k ∈ Finset.range (n + 1),
        (Q.eval s * f4JetCoeff n k s) * (f3 s) ^ k / (f3 s) ^ m) atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun k hk => ?_
    have hkm : k < m := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hnm
    exact ((isExpPoly_f2_f4JetCoeff n k).poly_mul Q).tendsto_mul_f3_pow_div_f3_pow_atTop hkm
  refine hsum.congr fun s => ?_
  rw [congrFun (iteratedDeriv_f4_eq_sum n) s, ← Finset.sum_mul, ← mul_assoc,
    mul_div_mul_right _ _ (f4_ne_zero s), Finset.mul_sum, finset_sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- For `n = m`, subtracting the leading term `Q(s) * (L₃(s))^m * (f₃ s)^m * f₄(s)` and dividing
by `(f₃ s)^m * f₄(s)` leaves lower terms tending to `0` as `s → +∞`. -/
theorem tendsto_poly_mul_iteratedDeriv_f4_sub_lead_div (Q : Polynomial ℝ) (m : ℕ) :
    Tendsto (fun s : ℝ =>
      Q.eval s * iteratedDeriv m f4 s / ((f3 s) ^ m * f4 s) -
        Q.eval s * (L3 s) ^ m) atTop (nhds 0) := by
  have hsum : Tendsto (fun s : ℝ =>
      ∑ k ∈ Finset.range m,
        (Q.eval s * f4JetCoeff m k s) * (f3 s) ^ k / (f3 s) ^ m) atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun k hk => ?_
    exact ((isExpPoly_f2_f4JetCoeff m k).poly_mul Q).tendsto_mul_f3_pow_div_f3_pow_atTop
      (Finset.mem_range.mp hk)
  refine hsum.congr fun s => ?_
  have hf3_ne : (f3 s) ^ m ≠ 0 := (pow_pos (f3_pos s) m).ne'
  rw [iteratedDeriv_f4_eq_lead_add_lower m s, ← mul_assoc,
    mul_div_mul_right _ _ (f4_ne_zero s), mul_add, add_div,
    ← mul_assoc, mul_div_cancel_right₀ _ hf3_ne, add_sub_cancel_left,
    Finset.mul_sum, finset_sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- For every polynomial `Q : Polynomial ℝ` and `m : ℕ`,
`Q(s) / ((f₃ s)^m * f₄(s)) → 0` as `s → +∞`. -/
theorem tendsto_poly_div_f3_pow_mul_f4_atTop (Q : Polynomial ℝ) (m : ℕ) :
    Tendsto (fun s : ℝ => Q.eval s / ((f3 s) ^ m * f4 s)) atTop (nhds 0) := by
  have hdom : Tendsto (fun s : ℝ => ‖Q.eval s / Real.exp s‖) atTop (nhds 0) :=
    (tendsto_poly_div_exp_atTop Q).norm
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  have hexp_pos : 0 < Real.exp s := Real.exp_pos s
  have hf2_ge_one : 1 ≤ f2 s := Real.one_le_exp (mul_nonneg hs hexp_pos.le)
  have hs_le_sf2 : s ≤ s * f2 s := le_mul_of_one_le_right hs hf2_ge_one
  have hf3_ge_one : 1 ≤ f3 s := Real.one_le_exp (le_trans hs hs_le_sf2)
  have hf3_pow_ge_one : 1 ≤ (f3 s) ^ m := one_le_pow₀ hf3_ge_one
  have hs_le_sf3 : s ≤ s * f3 s := le_mul_of_one_le_right hs hf3_ge_one
  have hexp_le_f4 : Real.exp s ≤ f4 s := Real.exp_le_exp.mpr hs_le_sf3
  have hexp_le_den : Real.exp s ≤ (f3 s) ^ m * f4 s :=
    le_trans hexp_le_f4 (le_mul_of_one_le_left (f4_pos s).le hf3_pow_ge_one)
  have hden_pos : 0 < (f3 s) ^ m * f4 s := mul_pos (pow_pos (f3_pos s) m) (f4_pos s)
  rw [norm_div, norm_div, Real.norm_of_nonneg hden_pos.le, Real.norm_of_nonneg hexp_pos.le]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hexp_pos hexp_le_den

/-- In any inhomogeneous linear ODE `∑_{j=0}^m P_j(s) f₄^{(j)}(s) = Q(s)` with polynomial
coefficients, the highest-order coefficient polynomial `P (Fin.last m)` must vanish identically. -/
theorem last_coeff_eq_zero_of_f4_inhom_ode (m : ℕ) (P : Fin (m + 1) → Polynomial ℝ)
    (Q : Polynomial ℝ)
    (hode : ∀ s : ℝ, ∑ j : Fin (m + 1), (P j).eval s * iteratedDeriv (j : ℕ) f4 s = Q.eval s) :
    P (Fin.last m) = 0 := by
  have hlow_sum : Tendsto (fun s : ℝ =>
      ∑ j : Fin m, (P j.castSucc).eval s * iteratedDeriv (j : ℕ) f4 s /
        ((f3 s) ^ m * f4 s)) atTop (nhds 0) := by
    refine tendsto_finset_sum_zero_atTop _ _ fun j _ => ?_
    exact tendsto_poly_mul_iteratedDeriv_f4_div_of_lt (P j.castSucc) j.2
  have hlast_rem := tendsto_poly_mul_iteratedDeriv_f4_sub_lead_div (P (Fin.last m)) m
  have hQ_tend := tendsto_poly_div_f3_pow_mul_f4_atTop Q m
  have hcomb : Tendsto (fun s : ℝ =>
      (∑ j : Fin m, (P j.castSucc).eval s * iteratedDeriv (j : ℕ) f4 s /
        ((f3 s) ^ m * f4 s)) +
      ((P (Fin.last m)).eval s * iteratedDeriv m f4 s / ((f3 s) ^ m * f4 s) -
        (P (Fin.last m)).eval s * (L3 s) ^ m) -
      Q.eval s / ((f3 s) ^ m * f4 s)) atTop (nhds 0) := by
    simpa using (hlow_sum.add hlast_rem).sub hQ_tend
  have hlead_tend : Tendsto (fun s : ℝ => (P (Fin.last m)).eval s * (L3 s) ^ m) atTop (nhds 0) := by
    have hneg := hcomb.neg
    rw [neg_zero] at hneg
    refine hneg.congr fun s => ?_
    have htot : (∑ j : Fin m, (P j.castSucc).eval s * iteratedDeriv (j : ℕ) f4 s /
          ((f3 s) ^ m * f4 s)) +
        (P (Fin.last m)).eval s * iteratedDeriv m f4 s / ((f3 s) ^ m * f4 s) =
        Q.eval s / ((f3 s) ^ m * f4 s) := by
      rw [← finset_sum_div, ← add_div]
      have hsplit := Fin.sum_univ_castSucc
        (fun j : Fin (m + 1) => (P j).eval s * iteratedDeriv (j : ℕ) f4 s)
      simp only [Fin.val_castSucc, Fin.val_last] at hsplit
      rw [← hsplit, hode s]
    linarith
  have hP_tend : Tendsto (fun s : ℝ => (P (Fin.last m)).eval s) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hlead_tend.norm
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    have hL : 1 ≤ (L3 s) ^ m := one_le_pow₀ (one_le_L3 hs)
    have hL0 : 0 ≤ (L3 s) ^ m := le_trans zero_le_one hL
    rw [norm_mul, Real.norm_of_nonneg hL0]
    exact le_mul_of_one_le_right (norm_nonneg _) hL
  exact poly_eq_zero_of_tendsto_zero (P (Fin.last m)) hP_tend

theorem last_coeff_eq_zero_of_f4_ode (m : ℕ) (P : Fin (m + 1) → Polynomial ℝ)
    (hode : ∀ s : ℝ, ∑ j : Fin (m + 1), (P j).eval s * iteratedDeriv (j : ℕ) f4 s = 0) :
    P (Fin.last m) = 0 :=
  last_coeff_eq_zero_of_f4_inhom_ode m P 0 (by simpa using hode)

/-- **Unconditional All-Order Inhomogeneous Linear ODE Failure for `f₄` (`not_holonomic_f4_inhom`):**
If `∑_{j=0}^r P_j(s) f₄^{(j)}(s) = Q(s)` for all `s : ℝ` with `P_j, Q ∈ ℝ[X]`, then `∀ j, P_j = 0`
and `Q = 0`. -/
theorem not_holonomic_f4_inhom (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ) (Q : Polynomial ℝ)
    (hode : ∀ s : ℝ, ∑ j : Fin (r + 1), (P j).eval s * iteratedDeriv (j : ℕ) f4 s = Q.eval s) :
    (∀ j : Fin (r + 1), P j = 0) ∧ Q = 0 := by
  have hP : ∀ j : Fin (r + 1), P j = 0 := by
    induction r with
    | zero =>
      intro j
      have hj : j = Fin.last 0 := Fin.ext (by omega)
      rw [hj]
      exact last_coeff_eq_zero_of_f4_inhom_ode 0 P Q hode
    | succ r ih =>
      have hlast : P (Fin.last (r + 1)) = 0 := last_coeff_eq_zero_of_f4_inhom_ode (r + 1) P Q hode
      have hode' : ∀ s : ℝ,
          ∑ j : Fin (r + 1), (P j.castSucc).eval s * iteratedDeriv (j : ℕ) f4 s = Q.eval s := by
        intro s
        have hsplit := hode s
        rw [Fin.sum_univ_castSucc] at hsplit
        simp only [Fin.val_castSucc, hlast, Polynomial.eval_zero, zero_mul, add_zero] at hsplit
        exact hsplit
      have hprev := ih (fun j => P j.castSucc) hode'
      intro j
      refine Fin.lastCases hlast hprev j
  refine ⟨hP, ?_⟩
  have hQ_zero : ∀ s : ℝ, Q.eval s = 0 := by
    intro s
    have h := hode s
    simp [hP] at h
    exact h.symm
  exact poly_eq_zero_of_tendsto_zero Q (tendsto_const_nhds.congr' (Eventually.of_forall fun s => (hQ_zero s).symm))

/-- **Unconditional All-Order Non-Holonomicity of `f₄(s) = exp(s * f₃(s))` (`not_holonomic_f4`):**
For every differential order `r : ℕ` and every tuple of real polynomials
`P : Fin (r + 1) → Polynomial ℝ`, if `∑_{j=0}^r P_j(s) f₄^{(j)}(s) = 0` for all `s : ℝ`,
then `P_j = 0` for all `j : Fin (r + 1)`. -/
theorem not_holonomic_f4 (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ)
    (hode : ∀ s : ℝ, ∑ j : Fin (r + 1), (P j).eval s * iteratedDeriv (j : ℕ) f4 s = 0) :
    ∀ j : Fin (r + 1), P j = 0 :=
  (not_holonomic_f4_inhom r P 0 (by simpa using hode)).1

/-- Existential non-holonomicity corollary for `f₄`: no nonzero polynomial tuple `(P_0, ..., P_r)`
can annihilate `(f₄, f₄', ..., f₄^{(r)})`. -/
theorem no_nontrivial_linear_ode_f4 (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ)
    (hne : ∃ j : Fin (r + 1), P j ≠ 0) :
    ∃ s : ℝ, ∑ j : Fin (r + 1), (P j).eval s * iteratedDeriv (j : ℕ) f4 s ≠ 0 := by
  by_contra hall
  rcases hne with ⟨j, hj⟩
  exact hj (not_holonomic_f4 r P (fun s => not_ne_iff.mp (fun h => hall ⟨s, h⟩)) j)

/-! ## Section 4: Unified Non-Holonomicity (`k = 2, 3, 4`) and O3 Positive Controls -/

/-- **Unified All-Order Non-Holonomicity of Tetration Generating Functions (`k = 2, 3, 4`):**
For every `k ∈ {2, 3, 4}`, every differential order `r : ℕ`, and every polynomial tuple
`P : Fin (r + 1) → Polynomial ℝ`, any homogeneous linear ODE `∑_{j=0}^r P_j(s) (towerGen k)^{(j)}(s) = 0`
must have all `P_j = 0`. This formally rules out the classical Siegel–Shidlovskii $E$-function /
$D$-finite differential equation framework for tetration towers at heights `2`, `3`, and `4`. -/
theorem not_holonomic_towerGen_two_three_four :
    ∀ k ∈ ({2, 3, 4} : Finset ℕ),
      ∀ (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ),
        (∀ s : ℝ, ∑ j : Fin (r + 1), (P j).eval s * iteratedDeriv (j : ℕ) (towerGen k) s = 0) →
          ∀ j : Fin (r + 1), P j = 0 := by
  intro k hk r P hode
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · rw [towerGen_two_eq_f2] at hode
    exact not_holonomic_f2 r P hode
  · rw [towerGen_three_eq_f3] at hode
    exact not_holonomic_f3 r P hode
  · rw [towerGen_four_eq_f4] at hode
    exact not_holonomic_f4 r P hode

/-- Bounded-interval variant of `not_holonomic_towerGen_two_three_four` for `2 ≤ k ≤ 4`. -/
theorem not_holonomic_towerGen_of_mem {k : ℕ} (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ)
    (hode : ∀ s : ℝ, ∑ j : Fin (r + 1), (P j).eval s * iteratedDeriv (j : ℕ) (towerGen k) s = 0) :
    ∀ j : Fin (r + 1), P j = 0 := by
  have hmem : k ∈ ({2, 3, 4} : Finset ℕ) := by
    have : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    simpa [Finset.mem_insert, Finset.mem_singleton] using this
  exact not_holonomic_towerGen_two_three_four k hmem r P hode

/-- Existential non-holonomicity statement unified over `k ∈ {2, 3, 4}`. -/
theorem no_nontrivial_linear_ode_towerGen_two_three_four :
    ∀ k ∈ ({2, 3, 4} : Finset ℕ),
      ∀ (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ),
        (∃ j : Fin (r + 1), P j ≠ 0) →
          ∃ s : ℝ, ∑ j : Fin (r + 1), (P j).eval s * iteratedDeriv (j : ℕ) (towerGen k) s ≠ 0 := by
  intro k hk r P hne
  by_contra hall
  rcases hne with ⟨j, hj⟩
  exact hj (not_holonomic_towerGen_two_three_four k hk r P
    (fun s => not_ne_iff.mp (fun h => hall ⟨s, h⟩)) j)

/-- Specialization to `π` at height `4`: `f₄(log π) = ^4 π` and `f₄` admits no nontrivial
polynomial-coefficient linear differential equation of any order. -/
theorem tetration_pi_four_generating_not_holonomic :
    f4 (Real.log Real.pi) = PiTower.tetration Real.pi 4 ∧
      ∀ (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ),
        (∀ s : ℝ, ∑ j : Fin (r + 1), (P j).eval s * iteratedDeriv (j : ℕ) f4 s = 0) →
          ∀ j : Fin (r + 1), P j = 0 :=
  ⟨f4_log_pi_eq_tetration_pi_four, not_holonomic_f4⟩

/-- Unified `π`-specialization across heights `k ∈ {2, 3, 4}` (`towerGen k (log π) = ^k π`). -/
theorem towerGen_log_pi_eq_tetration_and_not_holonomic :
    ∀ k ∈ ({2, 3, 4} : Finset ℕ),
      towerGen k (Real.log Real.pi) = PiTower.tetration Real.pi k ∧
        ∀ (r : ℕ) (P : Fin (r + 1) → Polynomial ℝ),
          (∀ s : ℝ, ∑ j : Fin (r + 1), (P j).eval s * iteratedDeriv (j : ℕ) (towerGen k) s = 0) →
            ∀ j : Fin (r + 1), P j = 0 :=
  fun k hk => ⟨towerGen_log_eq_tetration Real.pi_pos k,
    not_holonomic_towerGen_two_three_four k hk⟩

/-- **O3 Positive Control 1 (`holonomic_f1`):**
Unlike heights `2, 3, 4`, the height-1 generating function `Real.exp` IS holonomic of order `1`,
satisfying `-Real.exp s + 1 * (Real.exp)'(s) = 0` (`P 0 = -1, P 1 = 1`). -/
theorem holonomic_f1 :
    ∃ P : Fin 2 → Polynomial ℝ, P 1 ≠ 0 ∧
      ∀ s : ℝ, ∑ j : Fin 2, (P j).eval s * iteratedDeriv (j : ℕ) Real.exp s = 0 := by
  refine ⟨![-1, 1], one_ne_zero, fun s => ?_⟩
  rw [Fin.sum_univ_two]
  simp [iteratedDeriv_zero, iteratedDeriv_one, Real.deriv_exp]

/-- O3 Positive Control 1 formulated in terms of `f1` and `towerGen 1`. -/
theorem holonomic_f1_def :
    ∃ P : Fin 2 → Polynomial ℝ, P 1 ≠ 0 ∧
      ∀ s : ℝ, ∑ j : Fin 2, (P j).eval s * iteratedDeriv (j : ℕ) (towerGen 1) s = 0 := by
  rw [towerGen_one_eq_f1]
  exact holonomic_f1

/-- **O3 Positive Control 2 (`f4_log_two_eq_65536`):**
Exact sanity check evaluating `f₄(log 2) = ^4 2 = 2^(2^(2^2)) = 65536`. -/
theorem f4_log_two_eq_65536 : f4 (Real.log 2) = 65536 := by
  rw [f4_log_eq_tetration_four (by norm_num), PiTower.tetration_four]
  have h2 : (2 : ℝ) ^ (2 : ℝ) = 4 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h4 : (2 : ℝ) ^ (4 : ℝ) = 16 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h16 : (2 : ℝ) ^ (16 : ℝ) = 65536 := by
    rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h2, h4, h16]

/-- O3 Control 3: `f₄` DOES satisfy a 1st-order linear ODE with transcendental coefficient
`L₃(s) * f₃(s)`, pinpointing why polynomial-coefficient ODEs fail. -/
theorem f4_first_order_transcendental_ode (s : ℝ) :
    deriv f4 s - L3 s * f3 s * f4 s = 0 := by
  rw [(hasDerivAt_f4 s).deriv, sub_self]

end PiTower.Staging.W6A3NonHolonomicF4
