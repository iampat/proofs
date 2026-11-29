import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Nat.Choose.Sum
import PiTower.Verified.SchneiderEngine

/-!
# Tijdeman's Exponential-Polynomial Zero Estimate (`PiTower.Verified.TijdemanZeroEstimate`)

Unconditional clean-room Lean 4 formalization of Tijdeman's zero-count estimate for general
1-variable exponential polynomials `F(z) = ∑ j : Fin k, (P j).eval z * Complex.exp (ω j * z)`
via a pure Newton-ODE basis expansion and Pascal-identity `m!`-cancellation (zero Poisson–Jensen
formula, zero contour integrals, zero small-divisor singularities when frequencies coalesce).

## Architecture
1. **Exponential-Growth Power Series (`expSeriesFun`)**: termwise differentiation and
   `iteratedDeriv j (expSeriesFun c) 0 = c j` via `hasDerivAt_tsum_of_isPreconnected`.
2. **Constant-Coefficient Differential Operators (`diffShift`, `diffOp`, `diffList`)**:
   commutativity on entire functions, explicit `iteratedDeriv` expansion with binomial coefficient
   bounds `‖diffOpCoeff lam m s‖ ≤ C(m, s) * Ω ^ (m - s)`, homogeneous ODE uniqueness,
   exact annihilation of `expPoly P ω` by `∏_{j : Fin k} (D - ω j)^(d j + 1)` of order
   `N = ∑ j, (d j + 1)`, and full linear independence of complex exponential polynomials with
   distinct frequencies (`expPoly_eq_zero_forall_imp`, `expPoly_ne_zero_of_injective`).
3. **Newton ODE Basis (`newtonBasis`) & Turán–Tijdeman Growth Ratio**:
   recursive power series `K_m` satisfying `(D - λ_0) K_0 = 0`, `(D - λ_{m+1}) K_{m+1} = K_m`,
   `(L_k K_m)(0) = δ_{k, m}`, and Pascal bound `‖K_m(z)‖ ≤ (‖z‖ ^ m / m!) * exp (Ω * ‖z‖)`.
   Pairing Cauchy's derivative bound on `sphere 0 r` with `‖K_m(w)‖` cancels `m!` identically and
   yields the general growth ratio `‖F w‖ ≤ M * (R / r) ^ N * exp ((R + r) * Ω)` (`2 * r ≤ R`)
   and its `R = 5 * r` specialization `‖F w‖ ≤ M * 5 ^ N * exp (6 * r * Ω)`.
4. **Multiplicity Zero Factorization (`exists_entire_factor_of_mult_zeros`) & Multiplicity Schwarz
   Interpolation (`schwarz_interpolation_bound_mult`)**:
   entire factorization `F z = (∏ c ∈ Z, (z - c) ^ mult c) * g z` and maximum-modulus bound
   `‖F z₀‖ ≤ B * ((2 * r) / (R - r)) ^ (∑ c ∈ Z, mult c)`.
5. **Tijdeman Zero-Count Estimates (Simple & Multiplicity, Power, Log, & Explicit Rational Forms)**:
   for every nonzero entire solution of `diffOp lam N F = 0` (and in particular every nonzero
   exponential polynomial `F(z) = ∑ j : Fin k, (P j).eval z * Complex.exp (ω j * z)` with
   `∀ j, (P j).natDegree ≤ d j`, `N = ∑ j, (d j + 1)`, `∀ j, ‖ω j‖ ≤ Ω`):
   - `(2 : ℝ) ^ (∑ c ∈ Z, mult c) ≤ (5 : ℝ) ^ N * Real.exp (6 * r * Ω)`
   - `((∑ c ∈ Z, mult c : ℕ) : ℝ) ≤ (Real.log 5 / Real.log 2) * N + (6 / Real.log 2) * r * Ω`
   - `((∑ c ∈ Z, mult c : ℕ) : ℝ) ≤ (5 / 2 : ℝ) * N + 9 * r * Ω`
   plus simple-root, canonical `natDegree`, uniform degree `D`, and pure exponential-sum forms.
6. **O3 Hypothesis-Necessity & Wall-3 Iterated-Exponential Contrast Witnesses**:
   - `o3_iterated_exp_exponential_zero_count` & `o3_iterated_exp_beats_every_linear_bound`:
     `G(z) = exp(exp z) - 1` has `⌊exp(R - 2) / (2 π)⌋ = Ω(e^R)` distinct zeros in `‖z‖ ≤ R`,
     refuting any Tijdeman-shape linear-in-`R` zero estimate for the iterated-exponential tower.
   - `o3_nonzero_hypothesis_necessary`: dropping `F ≢ 0` allows arbitrarily many zeros in `‖z‖ ≤ r`.
   - `o3_omega_term_necessary` & `o3_no_omega_free_bound`: `exp(i Ω z) - exp(-i Ω z)` (`N = 2`)
     has `2 ⌊Ω r / π⌋ + 1` distinct zeros in `‖z‖ ≤ r`, proving necessity of the `r * Ω` term.
-/

namespace PiTower.TijdemanZeroEstimate

open scoped Polynomial
open Complex Filter Metric Set

/-! ## Section 1: Exponential-Growth Power Series `expSeriesFun` -/

/-- Entire power series `∑' n : ℕ, c n / n! * z ^ n` defined by an exponential-growth
Taylor-derivative sequence `c : ℕ → ℂ`. -/
noncomputable def expSeriesFun (c : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, c n / (n.factorial : ℂ) * z ^ n

/-- Termwise norm summability of `expSeriesFun c z` when `‖c n‖ ≤ A * B ^ n`. -/
theorem summable_expSeriesFun_norm {c : ℕ → ℂ} {A B : ℝ}
    (_hA : 0 ≤ A) (_hB : 0 ≤ B) (hc : ∀ n : ℕ, ‖c n‖ ≤ A * B ^ n) (z : ℂ) :
    Summable (fun n : ℕ => ‖c n / (n.factorial : ℂ) * z ^ n‖) := by
  have hdom : Summable (fun n : ℕ => A * ((B * ‖z‖) ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (B * ‖z‖)).mul_left A
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hdom
  rw [norm_mul, norm_div, Complex.norm_natCast, norm_pow, mul_pow]
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  calc ‖c n‖ / (n.factorial : ℝ) * ‖z‖ ^ n
      ≤ (A * B ^ n) / (n.factorial : ℝ) * ‖z‖ ^ n := by
        gcongr
        exact hc n
    _ = A * (B ^ n * ‖z‖ ^ n / (n.factorial : ℝ)) := by ring

/-- Summability of `expSeriesFun c z` when `‖c n‖ ≤ A * B ^ n`. -/
theorem summable_expSeriesFun {c : ℕ → ℂ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : ∀ n : ℕ, ‖c n‖ ≤ A * B ^ n) (z : ℂ) :
    Summable (fun n : ℕ => c n / (n.factorial : ℂ) * z ^ n) :=
  (summable_expSeriesFun_norm hA hB hc z).of_norm

/-- Evaluation of `expSeriesFun c` at `0` recovers `c 0`. -/
theorem expSeriesFun_zero (c : ℕ → ℂ) : expSeriesFun c 0 = c 0 := by
  unfold expSeriesFun
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-- Termwise derivative of `expSeriesFun c` shifts the sequence by `1`. -/
theorem hasDerivAt_expSeriesFun {c : ℕ → ℂ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : ∀ n : ℕ, ‖c n‖ ≤ A * B ^ n) (z : ℂ) :
    HasDerivAt (expSeriesFun c) (expSeriesFun (fun n => c (n + 1)) z) z := by
  let R : ℝ := ‖z‖ + 1
  have hR_pos : 0 < R := by positivity
  let g : ℕ → ℂ → ℂ := fun n w => c n / (n.factorial : ℂ) * w ^ n
  let g' : ℕ → ℂ → ℂ := fun n w =>
    match n with
    | 0 => 0
    | k + 1 => c (k + 1) / (k.factorial : ℂ) * w ^ k
  let u : ℕ → ℝ := fun n =>
    match n with
    | 0 => 0
    | k + 1 => (A * B) * ((B * R) ^ k / (k.factorial : ℝ))
  have hu : Summable u := by
    have hshift : Summable (fun k : ℕ => u (k + 1)) :=
      (Real.summable_pow_div_factorial (B * R)).mul_left (A * B)
    exact (summable_nat_add_iff 1).mp hshift
  have hg : ∀ n y, y ∈ Metric.ball (0 : ℂ) R → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    cases n with
    | zero =>
      simp only [g, g', pow_zero, mul_one]
      exact hasDerivAt_const y _
    | succ k =>
      have hpow : HasDerivAt (fun w : ℂ => w ^ (k + 1)) (((k + 1 : ℕ) : ℂ) * y ^ k) y := by
        simpa using hasDerivAt_pow (k + 1) y
      have hmul := hpow.const_mul (c (k + 1) / ((k + 1).factorial : ℂ))
      convert hmul using 1
      dsimp only [g']
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hfac : ((k + 1).factorial : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [hfac]
      field_simp [hk1, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  have hg' : ∀ n y, y ∈ Metric.ball (0 : ℂ) R → ‖g' n y‖ ≤ u n := by
    intro n y hy
    cases n with
    | zero => simp [g', u]
    | succ k =>
      have hy_lt : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
      dsimp only [g', u]
      rw [norm_mul, norm_div, Complex.norm_natCast, norm_pow, mul_pow]
      have hc1 : ‖c (k + 1)‖ ≤ A * B ^ (k + 1) := hc (k + 1)
      have hy_pow : ‖y‖ ^ k ≤ R ^ k := pow_le_pow_left₀ (norm_nonneg y) hy_lt.le k
      calc ‖c (k + 1)‖ / (k.factorial : ℝ) * ‖y‖ ^ k
          ≤ (A * B ^ (k + 1)) / (k.factorial : ℝ) * R ^ k := by
            gcongr
        _ = A * B * (B ^ k * R ^ k / (k.factorial : ℝ)) := by
            rw [pow_succ]; ring
  have hg0 : Summable (fun n : ℕ => g n 0) := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [g, zero_pow hn0]
  have hz_mem : z ∈ Metric.ball (0 : ℂ) R := by
    simp [Metric.mem_ball, dist_zero_right, R]
  have hderiv := hasDerivAt_tsum_of_isPreconnected (y := z) hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected hg hg' (Metric.mem_ball_self hR_pos) hg0 hz_mem
  have hsum_eq : (∑' n : ℕ, g' n z) = expSeriesFun (fun n => c (n + 1)) z := by
    have hsum_g' : Summable (fun n : ℕ => g' n z) :=
      Summable.of_norm_bounded hu fun n => hg' n z hz_mem
    rw [hsum_g'.tsum_eq_zero_add]
    simp [g', expSeriesFun]
  rwa [hsum_eq] at hderiv

/-- `expSeriesFun c` is entire whenever `‖c n‖ ≤ A * B ^ n`. -/
theorem differentiable_expSeriesFun {c : ℕ → ℂ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : ∀ n : ℕ, ‖c n‖ ≤ A * B ^ n) :
    Differentiable ℂ (expSeriesFun c) :=
  fun z => (hasDerivAt_expSeriesFun hA hB hc z).differentiableAt

/-- Derivative of `expSeriesFun c` equals `expSeriesFun (fun n => c (n + 1))`. -/
theorem deriv_expSeriesFun {c : ℕ → ℂ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : ∀ n : ℕ, ‖c n‖ ≤ A * B ^ n) :
    deriv (expSeriesFun c) = expSeriesFun (fun n => c (n + 1)) := by
  funext z
  exact (hasDerivAt_expSeriesFun hA hB hc z).deriv

/-- Iterated `j`-th derivative of `expSeriesFun c` equals `expSeriesFun (fun n => c (n + j))`. -/
theorem iteratedDeriv_expSeriesFun {c : ℕ → ℂ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : ∀ n : ℕ, ‖c n‖ ≤ A * B ^ n) :
    ∀ j : ℕ, iteratedDeriv j (expSeriesFun c) = expSeriesFun (fun n => c (n + j)) := by
  intro j
  induction j with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    have hc_shift : ∀ n : ℕ, ‖c (n + j)‖ ≤ (A * B ^ j) * B ^ n := by
      intro n
      calc ‖c (n + j)‖ ≤ A * B ^ (n + j) := hc (n + j)
        _ = (A * B ^ j) * B ^ n := by rw [pow_add]; ring
    rw [deriv_expSeriesFun (mul_nonneg hA (pow_nonneg hB j)) hB hc_shift]
    congr 1
    funext n
    congr 1
    omega

/-- The `j`-th derivative of `expSeriesFun c` at `0` equals `c j`. -/
theorem iteratedDeriv_expSeriesFun_zero {c : ℕ → ℂ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : ∀ n : ℕ, ‖c n‖ ≤ A * B ^ n) (j : ℕ) :
    iteratedDeriv j (expSeriesFun c) 0 = c j := by
  rw [iteratedDeriv_expSeriesFun hA hB hc j, expSeriesFun_zero, zero_add]

/-! ## Section 2: Constant-Coefficient Differential Operators & Exponential-Polynomial Annihilation -/

/-- The derivative of an entire function `ℂ → ℂ` is entire. -/
theorem differentiable_deriv_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (deriv f) := by
  have han : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  rw [← differentiableOn_univ]
  exact han.deriv.differentiableOn

/-- Every iterated derivative of an entire function `ℂ → ℂ` is entire. -/
theorem differentiable_iteratedDeriv_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ∀ n : ℕ, Differentiable ℂ (iteratedDeriv n f) := by
  intro n
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact differentiable_deriv_of_differentiable ih

/-- First-order constant-coefficient linear differential operator `(D - lam) f := f' - lam * f`. -/
noncomputable def diffShift (lam : ℂ) (f : ℂ → ℂ) : ℂ → ℂ :=
  fun z => deriv f z - lam * f z

theorem diffShift_differentiable {f : ℂ → ℂ} (lam : ℂ) (hf : Differentiable ℂ f) :
    Differentiable ℂ (diffShift lam f) :=
  (differentiable_deriv_of_differentiable hf).sub (hf.const_mul lam)

@[simp]
theorem diffShift_zero (lam : ℂ) : diffShift lam (0 : ℂ → ℂ) = 0 := by
  funext z
  simp [diffShift]

theorem diffShift_add {f g : ℂ → ℂ} (lam : ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    diffShift lam (fun z => f z + g z) = fun z => diffShift lam f z + diffShift lam g z := by
  funext z
  dsimp only [diffShift]
  rw [deriv_fun_add (hf z) (hg z)]
  ring

theorem diffShift_sub {f g : ℂ → ℂ} (lam : ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    diffShift lam (fun z => f z - g z) = fun z => diffShift lam f z - diffShift lam g z := by
  funext z
  dsimp only [diffShift]
  rw [deriv_fun_sub (hf z) (hg z)]
  ring

theorem diffShift_const_mul {f : ℂ → ℂ} (lam c : ℂ) (hf : Differentiable ℂ f) :
    diffShift lam (fun z => c * f z) = fun z => c * diffShift lam f z := by
  funext z
  dsimp only [diffShift]
  rw [deriv_const_mul c (hf z)]
  ring

theorem diffShift_finset_sum {ι : Type*} (s : Finset ι) (lam : ℂ)
    (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    diffShift lam (fun z => ∑ i ∈ s, f i z) = fun z => ∑ i ∈ s, diffShift lam (f i) z := by
  classical
  induction s using Finset.induction with
  | empty =>
    funext z
    simp [diffShift]
  | insert a t ha ih =>
    have hfa : Differentiable ℂ (f a) := hf a (Finset.mem_insert_self a t)
    have hft : Differentiable ℂ (fun z => ∑ i ∈ t, f i z) :=
      Differentiable.fun_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun z => ∑ i ∈ insert a t, f i z) = fun z => f a z + ∑ i ∈ t, f i z := by
      funext z; exact Finset.sum_insert ha
    rw [hfun, diffShift_add lam hfa hft, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    funext z
    exact (Finset.sum_insert ha).symm

/-- First-order operators `D - a` and `D - b` commute on entire functions. -/
theorem diffShift_comm {f : ℂ → ℂ} (a b : ℂ) (hf : Differentiable ℂ f) :
    diffShift a (diffShift b f) = diffShift b (diffShift a f) := by
  have hdf : Differentiable ℂ (deriv f) := differentiable_deriv_of_differentiable hf
  funext z
  unfold diffShift
  rw [deriv_fun_sub (hdf z) ((hf z).const_mul b),
    deriv_fun_sub (hdf z) ((hf z).const_mul a),
    deriv_const_mul b (hf z), deriv_const_mul a (hf z)]
  ring

/-- Iterated differential operator `L_m := (D - lam (m - 1)) ∘ ⋯ ∘ (D - lam 0)`. -/
noncomputable def diffOp (lam : ℕ → ℂ) : ℕ → (ℂ → ℂ) → (ℂ → ℂ)
  | 0, f => f
  | m + 1, f => diffShift (lam m) (diffOp lam m f)

theorem diffOp_differentiable (lam : ℕ → ℂ) (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (diffOp lam m f) := by
  induction m with
  | zero => exact hf
  | succ m ih => exact diffShift_differentiable (lam m) ih

@[simp]
theorem diffOp_zero (lam : ℕ → ℂ) (m : ℕ) : diffOp lam m (0 : ℂ → ℂ) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [diffOp, ih]

theorem diffOp_add (lam : ℕ → ℂ) (m : ℕ) {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    diffOp lam m (fun z => f z + g z) = fun z => diffOp lam m f z + diffOp lam m g z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [diffOp, ih]
    exact diffShift_add (lam m) (diffOp_differentiable lam m hf) (diffOp_differentiable lam m hg)

theorem diffOp_sub (lam : ℕ → ℂ) (m : ℕ) {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    diffOp lam m (fun z => f z - g z) = fun z => diffOp lam m f z - diffOp lam m g z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [diffOp, ih]
    exact diffShift_sub (lam m) (diffOp_differentiable lam m hf) (diffOp_differentiable lam m hg)

theorem diffOp_const_mul (lam : ℕ → ℂ) (m : ℕ) (c : ℂ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    diffOp lam m (fun z => c * f z) = fun z => c * diffOp lam m f z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [diffOp, ih]
    exact diffShift_const_mul (lam m) c (diffOp_differentiable lam m hf)

theorem diffOp_finset_sum {ι : Type*} (s : Finset ι) (lam : ℕ → ℂ) (m : ℕ)
    (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    diffOp lam m (fun z => ∑ i ∈ s, f i z) = fun z => ∑ i ∈ s, diffOp lam m (f i) z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [diffOp, ih]
    exact diffShift_finset_sum s (lam m) (fun i => diffOp lam m (f i))
      (fun i hi => diffOp_differentiable lam m (hf i hi))

theorem diffShift_diffOp_comm (lam : ℕ → ℂ) (m : ℕ) (a : ℂ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) :
    diffShift a (diffOp lam m f) = diffOp lam m (diffShift a f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [diffOp]
    rw [diffShift_comm a (lam m) (diffOp_differentiable lam m hf), ih]

theorem diffOp_eq_zero_of_le (lam : ℕ → ℂ) {m k : ℕ} {f : ℂ → ℂ}
    (hmk : m ≤ k) (h0 : diffOp lam m f = 0) : diffOp lam k f = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  induction d with
  | zero => simpa using h0
  | succ d ih =>
    rw [← Nat.add_assoc, diffOp, ih (Nat.le_add_right m d), diffShift_zero]

/-- Explicit derivative coefficients `diffOpCoeff lam m s` in
`diffOp lam m f z = ∑ s ∈ range (m + 1), diffOpCoeff lam m s * iteratedDeriv s f z`. -/
def diffOpCoeff (lam : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, 0 => -lam m * diffOpCoeff lam m 0
  | m + 1, s + 1 => diffOpCoeff lam m s - lam m * diffOpCoeff lam m (s + 1)

theorem diffOpCoeff_eq_zero_of_gt (lam : ℕ → ℂ) :
    ∀ m s : ℕ, m < s → diffOpCoeff lam m s = 0 := by
  intro m
  induction m with
  | zero =>
    intro s hs
    cases s with
    | zero => omega
    | succ s => rfl
  | succ m ih =>
    intro s hs
    cases s with
    | zero => omega
    | succ s =>
      simp only [diffOpCoeff]
      have h1 : diffOpCoeff lam m s = 0 := ih s (by omega)
      have h2 : diffOpCoeff lam m (s + 1) = 0 := ih (s + 1) (by omega)
      rw [h1, h2]
      ring

theorem diffOpCoeff_diag (lam : ℕ → ℂ) : ∀ m : ℕ, diffOpCoeff lam m m = 1 := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [diffOpCoeff, ih, diffOpCoeff_eq_zero_of_gt lam m (m + 1) (Nat.lt_succ_self m)]
    ring

/-- Expansion of `diffOp lam m f` in terms of `iteratedDeriv s f`. -/
theorem diffOp_eq_sum_iteratedDeriv (lam : ℕ → ℂ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ∀ (m : ℕ) (z : ℂ),
      diffOp lam m f z =
        ∑ s ∈ Finset.range (m + 1), diffOpCoeff lam m s * iteratedDeriv s f z := by
  intro m
  induction m with
  | zero =>
    intro z
    simp [diffOp, diffOpCoeff, iteratedDeriv_zero]
  | succ m ih =>
    intro z
    have hfun : diffOp lam m f = fun w =>
        ∑ s ∈ Finset.range (m + 1), diffOpCoeff lam m s * iteratedDeriv s f w :=
      funext ih
    have hderiv_sum : deriv (diffOp lam m f) z =
        ∑ s ∈ Finset.range (m + 1), diffOpCoeff lam m s * iteratedDeriv (s + 1) f z := by
      rw [hfun, deriv_fun_sum]
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [deriv_const_mul _ (differentiable_iteratedDeriv_of_differentiable hf s z),
          ← iteratedDeriv_succ]
      · intro s _
        exact (differentiable_iteratedDeriv_of_differentiable hf s z).const_mul _
    simp only [diffOp, diffShift, hderiv_sum, ih z, Finset.mul_sum]
    have hrhs : ∑ s ∈ Finset.range (m + 1 + 1), diffOpCoeff lam (m + 1) s * iteratedDeriv s f z =
        (∑ s ∈ Finset.range (m + 1),
          diffOpCoeff lam (m + 1) (s + 1) * iteratedDeriv (s + 1) f z) +
        diffOpCoeff lam (m + 1) 0 * iteratedDeriv 0 f z :=
      Finset.sum_range_succ' _ (m + 1)
    have htail : ∑ s ∈ Finset.range (m + 1),
        diffOpCoeff lam (m + 1) (s + 1) * iteratedDeriv (s + 1) f z =
        (∑ s ∈ Finset.range (m + 1), diffOpCoeff lam m s * iteratedDeriv (s + 1) f z) -
        (∑ s ∈ Finset.range (m + 1),
          lam m * (diffOpCoeff lam m (s + 1) * iteratedDeriv (s + 1) f z)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [diffOpCoeff]
      ring
    have hsplit : ∑ s ∈ Finset.range (m + 1),
        lam m * (diffOpCoeff lam m s * iteratedDeriv s f z) =
        (∑ s ∈ Finset.range m, lam m * (diffOpCoeff lam m (s + 1) * iteratedDeriv (s + 1) f z)) +
        lam m * (diffOpCoeff lam m 0 * iteratedDeriv 0 f z) := by
      rw [Finset.sum_range_succ']
    have hzero_top : lam m * (diffOpCoeff lam m (m + 1) * iteratedDeriv (m + 1) f z) = 0 := by
      rw [diffOpCoeff_eq_zero_of_gt lam m (m + 1) (Nat.lt_succ_self m)]
      ring
    have hdrop : ∑ s ∈ Finset.range (m + 1),
        lam m * (diffOpCoeff lam m (s + 1) * iteratedDeriv (s + 1) f z) =
        ∑ s ∈ Finset.range m,
          lam m * (diffOpCoeff lam m (s + 1) * iteratedDeriv (s + 1) f z) := by
      rw [Finset.sum_range_succ, hzero_top, add_zero]
    rw [hrhs, htail, hsplit, hdrop]
    simp only [diffOpCoeff]
    ring

/-- Binomial coefficient norm bound `‖diffOpCoeff lam m s‖ ≤ C(m, s) * Ω ^ (m - s)`. -/
theorem norm_diffOpCoeff_le (lam : ℕ → ℂ) {Ω : ℝ} (hΩ0 : 0 ≤ Ω) :
    ∀ m : ℕ, (∀ i < m, ‖lam i‖ ≤ Ω) →
      ∀ s : ℕ, ‖diffOpCoeff lam m s‖ ≤ (m.choose s : ℝ) * Ω ^ (m - s) := by
  intro m
  induction m with
  | zero =>
    intro _ s
    cases s with
    | zero => simp [diffOpCoeff]
    | succ s => simp [diffOpCoeff]
  | succ m ih =>
    intro hΩ s
    have hΩ_prev : ∀ i < m, ‖lam i‖ ≤ Ω := fun i hi => hΩ i (Nat.lt_succ_of_lt hi)
    have hΩ_m : ‖lam m‖ ≤ Ω := hΩ m (Nat.lt_succ_self m)
    cases s with
    | zero =>
      simp only [diffOpCoeff, norm_mul, norm_neg, Nat.choose_zero_right, Nat.cast_one, one_mul,
        Nat.sub_zero]
      have h0 := ih hΩ_prev 0
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at h0
      calc ‖lam m‖ * ‖diffOpCoeff lam m 0‖
          ≤ Ω * Ω ^ m := mul_le_mul hΩ_m h0 (norm_nonneg _) hΩ0
        _ = Ω ^ (m + 1) := by rw [pow_succ']
    | succ s =>
      by_cases hle : s + 1 ≤ m
      · simp only [diffOpCoeff]
        have h1 := ih hΩ_prev s
        have h2 := ih hΩ_prev (s + 1)
        have hexp : m - s = m - (s + 1) + 1 := by omega
        have hexp2 : m + 1 - (s + 1) = m - s := by omega
        calc ‖diffOpCoeff lam m s - lam m * diffOpCoeff lam m (s + 1)‖
            ≤ ‖diffOpCoeff lam m s‖ + ‖lam m * diffOpCoeff lam m (s + 1)‖ := norm_sub_le _ _
          _ = ‖diffOpCoeff lam m s‖ + ‖lam m‖ * ‖diffOpCoeff lam m (s + 1)‖ := by rw [norm_mul]
          _ ≤ (m.choose s : ℝ) * Ω ^ (m - s) +
              Ω * ((m.choose (s + 1) : ℝ) * Ω ^ (m - (s + 1))) := by
              gcongr
          _ = ((m.choose s : ℝ) + (m.choose (s + 1) : ℝ)) * Ω ^ (m - s) := by
              rw [hexp, pow_succ]; ring
          _ = (((m + 1).choose (s + 1) : ℕ) : ℝ) * Ω ^ (m + 1 - (s + 1)) := by
              rw [Nat.choose_succ_succ, Nat.cast_add, hexp2]
      · by_cases heq : s = m
        · subst heq
          rw [diffOpCoeff_diag, norm_one, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
            mul_one]
        · have hgt : m + 1 < s + 1 := by omega
          rw [diffOpCoeff_eq_zero_of_gt lam (m + 1) (s + 1) hgt, norm_zero]
          positivity

/-- First-order homogeneous ODE uniqueness on `ℂ`: `(D - lam) h = 0` and `h 0 = 0` imply `h = 0`. -/
theorem eq_zero_of_diffShift_eq_zero_and_zero {lam : ℂ} {h : ℂ → ℂ}
    (hh : Differentiable ℂ h) (hode : diffShift lam h = 0) (h0 : h 0 = 0) :
    ∀ z : ℂ, h z = 0 := by
  let u : ℂ → ℂ := fun z => Complex.exp (-lam * z) * h z
  have hu_diff : Differentiable ℂ u :=
    ((differentiable_id.const_mul (-lam)).cexp).mul hh
  have hu_deriv : ∀ z : ℂ, deriv u z = 0 := by
    intro z
    have hlin : HasDerivAt (fun w : ℂ => -lam * w) (-lam) z := by
      simpa using (hasDerivAt_id z).const_mul (-lam)
    have hexp : HasDerivAt (fun w : ℂ => Complex.exp (-lam * w))
        (Complex.exp (-lam * z) * (-lam)) z := hlin.cexp
    have hprod : HasDerivAt u (Complex.exp (-lam * z) * (-lam) * h z + Complex.exp (-lam * z) * deriv h z) z :=
      hexp.mul (hh z).hasDerivAt
    have hdz : deriv h z - lam * h z = 0 := congrFun hode z
    rw [hprod.deriv]
    calc Complex.exp (-lam * z) * (-lam) * h z + Complex.exp (-lam * z) * deriv h z
        = Complex.exp (-lam * z) * (deriv h z - lam * h z) := by ring
      _ = 0 := by rw [hdz, mul_zero]
  intro z
  have hconst : u z = u 0 := is_const_of_deriv_eq_zero hu_diff hu_deriv z 0
  have hu0 : u 0 = 0 := by simp [u, h0]
  rw [hu0] at hconst
  exact (mul_eq_zero.mp hconst).resolve_left (Complex.exp_ne_zero _)

/-- Order-`N` homogeneous ODE uniqueness: if `diffOp lam N h = 0` and `diffOp lam m h 0 = 0`
for all `m < N`, then `h` vanishes identically on `ℂ`. -/
theorem eq_zero_of_diffOp_eq_zero_and_init_zero (lam : ℕ → ℂ) :
    ∀ (N : ℕ) {h : ℂ → ℂ},
      Differentiable ℂ h → diffOp lam N h = 0 →
      (∀ m < N, diffOp lam m h 0 = 0) → ∀ z : ℂ, h z = 0 := by
  intro N
  induction N with
  | zero =>
    intro h _ hode _ z
    exact congrFun hode z
  | succ N ih =>
    intro h hh hode hinit z
    have hLN_diff : Differentiable ℂ (diffOp lam N h) := diffOp_differentiable lam N hh
    have hLN_zero : diffOp lam N h = 0 := by
      funext w
      exact eq_zero_of_diffShift_eq_zero_and_zero hLN_diff hode (hinit N (Nat.lt_succ_self N)) w
    exact ih hh hLN_zero (fun m hm => hinit m (Nat.lt_succ_of_lt hm)) z

/-- Derivative-jet form of homogeneous ODE uniqueness: if `diffOp lam N h = 0` and
`iteratedDeriv s h 0 = 0` for all `s < N`, then `h = 0` on `ℂ`. -/
theorem eq_zero_of_diffOp_eq_zero_and_iteratedDeriv_zero (lam : ℕ → ℂ) {N : ℕ} {h : ℂ → ℂ}
    (hh : Differentiable ℂ h) (hode : diffOp lam N h = 0)
    (hjet : ∀ s < N, iteratedDeriv s h 0 = 0) : ∀ z : ℂ, h z = 0 := by
  refine eq_zero_of_diffOp_eq_zero_and_init_zero lam N hh hode fun m hm => ?_
  rw [diffOp_eq_sum_iteratedDeriv lam hh m 0]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hs_lt : s < N := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) hm
  rw [hjet s hs_lt, mul_zero]

/-- Any nonzero entire solution of `diffOp lam N F = 0` attains a strictly positive maximum norm
on every closed disc `Metric.closedBall 0 r` of radius `r > 0`. -/
theorem exists_pos_max_on_closedBall_of_diffOp_eq_zero {lam : ℕ → ℂ} {N : ℕ} {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hode : diffOp lam N F = 0) (hne : ∃ z : ℂ, F z ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ zStar ∈ Metric.closedBall (0 : ℂ) r,
      (∀ z ∈ Metric.closedBall (0 : ℂ) r, ‖F z‖ ≤ ‖F zStar‖) ∧ 0 < ‖F zStar‖ := by
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) r) := isCompact_closedBall (0 : ℂ) r
  have hnonempty : (Metric.closedBall (0 : ℂ) r).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨zStar, hzStar_mem, hzStar_max⟩ :=
    hcomp.exists_isMaxOn hnonempty hF.continuous.norm.continuousOn
  refine ⟨zStar, hzStar_mem, fun z hz => hzStar_max hz, ?_⟩
  by_contra hle
  push Not at hle
  have hzStar_zero : ‖F zStar‖ = 0 := le_antisymm hle (norm_nonneg _)
  have hball_zero : F =ᶠ[nhds (0 : ℂ)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
    have hzm : z ∈ Metric.closedBall (0 : ℂ) r := Metric.ball_subset_closedBall hz
    have hnorm0 : ‖F z‖ ≤ 0 := by
      calc ‖F z‖ ≤ ‖F zStar‖ := hzStar_max hzm
        _ = 0 := hzStar_zero
    exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))
  have hjet : ∀ s < N, iteratedDeriv s F 0 = 0 := by
    intro s _
    rw [hball_zero.iteratedDeriv_eq s]
    simp
  obtain ⟨z0, hz0⟩ := hne
  exact hz0 (eq_zero_of_diffOp_eq_zero_and_iteratedDeriv_zero lam hF hode hjet z0)

/-- List-indexed constant-coefficient differential operator `diffList [a₀, ..., a_{N-1}]`. -/
noncomputable def diffList : List ℂ → (ℂ → ℂ) → (ℂ → ℂ)
  | [], f => f
  | a :: as, f => diffList as (diffShift a f)

theorem diffList_differentiable (ls : List ℂ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (diffList ls f) := by
  induction ls generalizing f with
  | nil => exact hf
  | cons a as ih => exact ih (diffShift_differentiable a hf)

@[simp]
theorem diffList_zero (ls : List ℂ) : diffList ls (0 : ℂ → ℂ) = 0 := by
  induction ls with
  | nil => rfl
  | cons a as ih => simp [diffList, ih]

theorem diffList_append (l₁ l₂ : List ℂ) (f : ℂ → ℂ) :
    diffList (l₁ ++ l₂) f = diffList l₂ (diffList l₁ f) := by
  induction l₁ generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (diffShift a f)

theorem diffList_finset_sum {ι : Type*} (s : Finset ι) (ls : List ℂ)
    (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    diffList ls (fun z => ∑ i ∈ s, f i z) = fun z => ∑ i ∈ s, diffList ls (f i) z := by
  induction ls generalizing f with
  | nil => rfl
  | cons a as ih =>
    simp only [diffList]
    rw [diffShift_finset_sum s a f hf]
    exact ih (fun i => diffShift a (f i)) (fun i hi => diffShift_differentiable a (hf i hi))

theorem diffList_comm_shift (ls : List ℂ) (a : ℂ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    diffShift a (diffList ls f) = diffList ls (diffShift a f) := by
  induction ls generalizing f with
  | nil => rfl
  | cons b bs ih =>
    simp only [diffList]
    rw [ih (diffShift_differentiable b hf), diffShift_comm a b hf]

/-- `diffList ls` agrees with `diffOp (fun i => ls.getD i 0) ls.length`. -/
theorem diffList_eq_diffOp (ls : List ℂ) (f : ℂ → ℂ) :
    diffList ls f = diffOp (fun i => ls.getD i 0) ls.length f := by
  induction ls using List.reverseRecOn generalizing f with
  | nil => rfl
  | append_singleton xs a ih =>
    rw [diffList_append, List.length_append, List.length_singleton]
    simp only [diffList, diffOp]
    have hget_last : (xs ++ [a]).getD xs.length 0 = a := by
      simp [List.getD]
    rw [hget_last]
    congr 1
    rw [ih f]
    have hcongr : ∀ m ≤ xs.length,
        diffOp (fun i => xs.getD i 0) m f = diffOp (fun i => (xs ++ [a]).getD i 0) m f := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ihm =>
        simp only [diffOp]
        rw [ihm (Nat.le_of_succ_le hm)]
        have hlt : m < xs.length := hm
        have hget : xs.getD m 0 = (xs ++ [a]).getD m 0 := by
          simp [List.getD, List.getElem?_append_left hlt]
        rw [hget]
    exact hcongr xs.length le_rfl

/-- `(D - ω) (P(z) e^{ω z}) = P'(z) e^{ω z}`. -/
theorem diffShift_poly_mul_exp (P : ℂ[X]) (ω : ℂ) :
    diffShift ω (fun z => P.eval z * Complex.exp (ω * z)) =
      fun z => (Polynomial.derivative P).eval z * Complex.exp (ω * z) := by
  funext z
  dsimp only [diffShift]
  have hp : HasDerivAt (fun w : ℂ => P.eval w) ((Polynomial.derivative P).eval z) z :=
    P.hasDerivAt z
  have hlin : HasDerivAt (fun w : ℂ => ω * w) ω z := by
    simpa using (hasDerivAt_id z).const_mul ω
  have hexp : HasDerivAt (fun w : ℂ => Complex.exp (ω * w)) (Complex.exp (ω * z) * ω) z :=
    hlin.cexp
  have hprod : HasDerivAt (fun w : ℂ => P.eval w * Complex.exp (ω * w))
      ((Polynomial.derivative P).eval z * Complex.exp (ω * z) +
        P.eval z * (Complex.exp (ω * z) * ω)) z := hp.mul hexp
  rw [hprod.deriv]
  ring

/-- Iterating `(D - ω)` `m` times differentiates the polynomial factor `m` times. -/
theorem diffList_replicate_poly_mul_exp (P : ℂ[X]) (ω : ℂ) :
    ∀ m : ℕ, diffList (List.replicate m ω) (fun z => P.eval z * Complex.exp (ω * z)) =
      fun z => (Polynomial.derivative^[m] P).eval z * Complex.exp (ω * z) := by
  intro m
  induction m generalizing P with
  | zero => simp [diffList]
  | succ m ih =>
    rw [List.replicate_succ, diffList, diffShift_poly_mul_exp, ih, Function.iterate_succ_apply]

/-- `(D - ω)^{d + 1}` annihilates `P(z) e^{ω z}` whenever `P.natDegree ≤ d`
(which automatically includes `P = 0`). -/
theorem diffList_replicate_poly_mul_exp_eq_zero {P : ℂ[X]} {d : ℕ} (hd : P.natDegree ≤ d)
    (ω : ℂ) :
    diffList (List.replicate (d + 1) ω) (fun z => P.eval z * Complex.exp (ω * z)) = 0 := by
  rw [diffList_replicate_poly_mul_exp,
    Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hd)]
  funext z
  simp

/-- General 1-variable exponential polynomial `∑ j : Fin k, (P j).eval z * exp (ω j * z)`. -/
noncomputable def expPoly {k : ℕ} (P : Fin k → ℂ[X]) (ω : Fin k → ℂ) (z : ℂ) : ℂ :=
  ∑ j : Fin k, (P j).eval z * Complex.exp (ω j * z)

theorem differentiable_expPoly {k : ℕ} (P : Fin k → ℂ[X]) (ω : Fin k → ℂ) :
    Differentiable ℂ (expPoly P ω) := by
  unfold expPoly
  refine Differentiable.fun_sum fun j _ => ?_
  exact (P j).differentiable.mul ((differentiable_id.const_mul (ω j)).cexp)

/-- Annihilating eigenvalue list `∏_{j : Fin k} (D - ω j)^{d j + 1}` of length `∑ j, (d j + 1)`. -/
def expPolyOpList {k : ℕ} (ω : Fin k → ℂ) (d : Fin k → ℕ) : List ℂ :=
  (List.finRange k).flatMap (fun j => List.replicate (d j + 1) (ω j))

theorem length_expPolyOpList {k : ℕ} (ω : Fin k → ℂ) (d : Fin k → ℕ) :
    (expPolyOpList ω d).length = ∑ j : Fin k, (d j + 1) := by
  unfold expPolyOpList
  rw [List.length_flatMap]
  simp only [List.length_replicate, ← Fin.sum_univ_def]

theorem norm_getD_expPolyOpList_le {k : ℕ} (ω : Fin k → ℂ) (d : Fin k → ℕ) {Ω : ℝ}
    (hΩ0 : 0 ≤ Ω) (hω : ∀ j : Fin k, ‖ω j‖ ≤ Ω) (i : ℕ) :
    ‖(expPolyOpList ω d).getD i 0‖ ≤ Ω := by
  by_cases hi : i < (expPolyOpList ω d).length
  · have hmem : (expPolyOpList ω d).getD i 0 ∈ expPolyOpList ω d := by
      simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    simp only [expPolyOpList, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_replicate] at hmem
    rcases hmem with ⟨j, -, hj⟩
    change (expPolyOpList ω d).getD i 0 = ω j at hj
    rw [hj]
    exact hω j
  · have hnone : (expPolyOpList ω d)[i]? = none := List.getElem?_eq_none (not_lt.mp hi)
    simp [List.getD, hnone, hΩ0]

/-- `diffList (expPolyOpList ω d)` annihilates `expPoly P ω` whenever `∀ j, (P j).natDegree ≤ d j`. -/
theorem diffList_expPolyOpList_eq_zero {k : ℕ} (P : Fin k → ℂ[X]) (ω : Fin k → ℂ)
    (d : Fin k → ℕ) (hd : ∀ j : Fin k, (P j).natDegree ≤ d j) :
    diffList (expPolyOpList ω d) (expPoly P ω) = 0 := by
  have hterm_diff : ∀ j : Fin k, Differentiable ℂ (fun z => (P j).eval z * Complex.exp (ω j * z)) :=
    fun j => (P j).differentiable.mul ((differentiable_id.const_mul (ω j)).cexp)
  unfold expPoly
  rw [diffList_finset_sum Finset.univ (expPolyOpList ω d) _ (fun j _ => hterm_diff j)]
  funext z
  refine Finset.sum_eq_zero fun j _ => ?_
  have hmem : j ∈ List.finRange k := List.mem_finRange j
  obtain ⟨l₁, l₂, hl⟩ := List.mem_iff_append.mp hmem
  have hsplit : expPolyOpList ω d =
      (l₁.flatMap fun i => List.replicate (d i + 1) (ω i)) ++
      List.replicate (d j + 1) (ω j) ++
      (l₂.flatMap fun i => List.replicate (d i + 1) (ω i)) := by
    unfold expPolyOpList
    rw [hl, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hcomm_list : ∀ (a b : List ℂ) (g : ℂ → ℂ), Differentiable ℂ g →
      diffList b (diffList a g) = diffList a (diffList b g) := by
    intro a b g hg
    induction a generalizing g with
    | nil => rfl
    | cons x xs iha =>
      simp only [diffList]
      rw [iha (diffShift x g) (diffShift_differentiable x hg), ← diffList_comm_shift b x hg]
  have hterm0 : diffList (expPolyOpList ω d) (fun w => (P j).eval w * Complex.exp (ω j * w)) = 0 := by
    rw [hsplit, diffList_append, diffList_append,
      hcomm_list _ _ _ (hterm_diff j),
      diffList_replicate_poly_mul_exp_eq_zero (hd j) (ω j),
      diffList_zero, diffList_zero]
  exact congrFun hterm0 z

/-- `diffOp`-form annihilation of `expPoly P ω` at exact order `N = ∑ j : Fin k, (d j + 1)`. -/
theorem diffOp_expPoly_eq_zero {k : ℕ} (P : Fin k → ℂ[X]) (ω : Fin k → ℂ)
    (d : Fin k → ℕ) (hd : ∀ j : Fin k, (P j).natDegree ≤ d j) :
    diffOp (fun i => (expPolyOpList ω d).getD i 0) (∑ j : Fin k, (d j + 1)) (expPoly P ω) = 0 := by
  rw [← length_expPolyOpList ω d, ← diffList_eq_diffOp]
  exact diffList_expPolyOpList_eq_zero P ω d hd

/-- Polynomial action `Q ↦ Q' + c * Q` induced by `(D - b)` on `Q(z) * exp (a * z)` with `c = a - b`. -/
noncomputable def polyDiffShift (c : ℂ) (Q : ℂ[X]) : ℂ[X] :=
  Polynomial.derivative Q + Polynomial.C c * Q

theorem diffShift_poly_mul_exp_general (Q : ℂ[X]) (a b : ℂ) :
    diffShift b (fun z => Q.eval z * Complex.exp (a * z)) =
      fun z => (polyDiffShift (a - b) Q).eval z * Complex.exp (a * z) := by
  funext z
  have h0 := congrFun (diffShift_poly_mul_exp Q a) z
  dsimp only [diffShift] at h0 ⊢
  simp only [polyDiffShift, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  linear_combination h0

theorem polyDiffShift_ne_zero {c : ℂ} (hc : c ≠ 0) {Q : ℂ[X]} (hQ : Q ≠ 0) :
    polyDiffShift c Q ≠ 0 := by
  intro h0
  have hcoeff := congrArg (fun p : ℂ[X] => p.coeff Q.natDegree) h0
  simp only [polyDiffShift, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_zero,
    Polynomial.coeff_derivative] at hcoeff
  have htop : Q.coeff (Q.natDegree + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self Q.natDegree)
  rw [htop, zero_mul, zero_add] at hcoeff
  exact mul_ne_zero hc (Polynomial.leadingCoeff_ne_zero.mpr hQ) hcoeff

theorem diffList_poly_mul_exp_exists_ne_zero (a : ℂ) :
    ∀ (ls : List ℂ), (∀ b ∈ ls, b ≠ a) →
      ∀ (Q : ℂ[X]), Q ≠ 0 →
        ∃ R : ℂ[X], R ≠ 0 ∧
          diffList ls (fun z => Q.eval z * Complex.exp (a * z)) =
            fun z => R.eval z * Complex.exp (a * z) := by
  intro ls
  induction ls with
  | nil =>
    intro _ Q hQ
    exact ⟨Q, hQ, rfl⟩
  | cons b bs ih =>
    intro hne Q hQ
    have hba : a - b ≠ 0 := sub_ne_zero.mpr (hne b (List.mem_cons_self ..)).symm
    have hbs : ∀ x ∈ bs, x ≠ a := fun x hx => hne x (List.mem_cons_of_mem b hx)
    simp only [diffList, diffShift_poly_mul_exp_general]
    exact ih hbs (polyDiffShift (a - b) Q) (polyDiffShift_ne_zero hba hQ)

/-- **Linear Independence of Complex Exponential Polynomials with Distinct Frequencies:**
if `ω` is injective on `S : Finset ι` and `∑ p ∈ S, (P p).eval z * exp (ω p * z) = 0` for all
`z : ℂ`, then `P p = 0` for every `p ∈ S`. -/
theorem expPoly_eq_zero_forall_imp {ι : Type*} [DecidableEq ι] :
    ∀ (S : Finset ι) (P : ι → ℂ[X]) (ω : ι → ℂ),
      (∀ a ∈ S, ∀ b ∈ S, ω a = ω b → a = b) →
      (∀ z : ℂ, ∑ p ∈ S, (P p).eval z * Complex.exp (ω p * z) = 0) →
      ∀ p ∈ S, P p = 0 := by
  intro S
  induction S using Finset.induction with
  | empty =>
    intro _ _ _ _ p hp
    exact absurd hp (Finset.notMem_empty p)
  | insert a T ha ih =>
    intro P ω hω hzero
    have hPa : P a = 0 := by
      by_contra hPa_ne
      let ls : List ℂ := T.toList.flatMap (fun q => List.replicate ((P q).natDegree + 1) (ω q))
      have hne_a : ∀ b ∈ ls, b ≠ ω a := by
        intro b hb
        simp only [ls, List.mem_flatMap, Finset.mem_toList, List.mem_replicate] at hb
        rcases hb with ⟨q, hqT, -, rfl⟩
        intro heq
        exact ha (hω q (Finset.mem_insert_of_mem hqT) a (Finset.mem_insert_self a T) heq ▸ hqT)
      have hterm_diff : ∀ p : ι, Differentiable ℂ (fun z => (P p).eval z * Complex.exp (ω p * z)) :=
        fun p => (P p).differentiable.mul ((differentiable_id.const_mul (ω p)).cexp)
      have hcomm_list : ∀ (u v : List ℂ) (g : ℂ → ℂ), Differentiable ℂ g →
          diffList v (diffList u g) = diffList u (diffList v g) := by
        intro u v g hg
        induction u generalizing g with
        | nil => rfl
        | cons x xs ihu =>
          simp only [diffList]
          rw [ihu (diffShift x g) (diffShift_differentiable x hg), ← diffList_comm_shift v x hg]
      have hT_ann : ∀ q ∈ T, diffList ls (fun z => (P q).eval z * Complex.exp (ω q * z)) = 0 := by
        intro q hqT
        have hmem : q ∈ T.toList := Finset.mem_toList.mpr hqT
        obtain ⟨l₁, l₂, hl⟩ := List.mem_iff_append.mp hmem
        have hsplit : ls =
            (l₁.flatMap fun i => List.replicate ((P i).natDegree + 1) (ω i)) ++
            List.replicate ((P q).natDegree + 1) (ω q) ++
            (l₂.flatMap fun i => List.replicate ((P i).natDegree + 1) (ω i)) := by
          dsimp only [ls]
          rw [hl, List.flatMap_append, List.flatMap_cons, List.append_assoc]
        rw [hsplit, diffList_append, diffList_append, hcomm_list _ _ _ (hterm_diff q),
          diffList_replicate_poly_mul_exp_eq_zero le_rfl (ω q), diffList_zero, diffList_zero]
      have hsum_zero : diffList ls
          (fun z => ∑ p ∈ insert a T, (P p).eval z * Complex.exp (ω p * z)) = 0 := by
        have hfun : (fun z => ∑ p ∈ insert a T, (P p).eval z * Complex.exp (ω p * z)) = 0 :=
          funext hzero
        rw [hfun, diffList_zero]
      rw [diffList_finset_sum (insert a T) ls _ (fun p _ => hterm_diff p)] at hsum_zero
      obtain ⟨R, hR_ne, hR_eq⟩ := diffList_poly_mul_exp_exists_ne_zero (ω a) ls hne_a (P a) hPa_ne
      have hR_zero : ∀ z : ℂ, R.eval z = 0 := by
        intro z
        have hz := congrFun hsum_zero z
        rw [Finset.sum_insert ha, hR_eq] at hz
        have hT0 : ∑ q ∈ T, diffList ls (fun w => (P q).eval w * Complex.exp (ω q * w)) z = 0 :=
          Finset.sum_eq_zero fun q hq => congrFun (hT_ann q hq) z
        rw [hT0, add_zero] at hz
        exact (mul_eq_zero.mp hz).resolve_right (Complex.exp_ne_zero _)
      exact hR_ne (Polynomial.funext fun z => by simp [hR_zero z])
    have hT_zero : ∀ z : ℂ, ∑ p ∈ T, (P p).eval z * Complex.exp (ω p * z) = 0 := by
      intro z
      have hz := hzero z
      rw [Finset.sum_insert ha, hPa, Polynomial.eval_zero, zero_mul, zero_add] at hz
      exact hz
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpT
    · exact hPa
    · exact ih P ω
        (fun x hx y hy => hω x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
        hT_zero p hpT

/-- Non-vanishing of `expPoly P ω`: if `ω : Fin k → ℂ` is injective and `∃ j, P j ≠ 0`,
then `∃ z : ℂ, expPoly P ω z ≠ 0`. -/
theorem expPoly_ne_zero_of_injective {k : ℕ} {P : Fin k → ℂ[X]} {ω : Fin k → ℂ}
    (hω_inj : Function.Injective ω) (hP_ne : ∃ j : Fin k, P j ≠ 0) :
    ∃ z : ℂ, expPoly P ω z ≠ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨j, hj⟩ := hP_ne
  exact hj (expPoly_eq_zero_forall_imp Finset.univ P ω (fun _ _ _ _ h => hω_inj h) hall j
    (Finset.mem_univ j))

/-! ## Section 3: Newton ODE Basis, Pascal Bound, & Turán–Tijdeman Growth Ratio -/

/-- Recursive Taylor-derivative coefficients `c_{m, n}` of the `m`-th Newton ODE basis function
`K_m(z) = ∑' n, (c_{m, n} / n!) z ^ n`. -/
def newtonCoeff (lam : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, n => (lam 0) ^ n
  | _ + 1, 0 => 0
  | m + 1, n + 1 => lam (m + 1) * newtonCoeff lam (m + 1) n + newtonCoeff lam m n

theorem newtonCoeff_eq_zero_of_lt (lam : ℕ → ℂ) :
    ∀ m n : ℕ, n < m → newtonCoeff lam m n = 0 := by
  intro m
  induction m with
  | zero => intro n hn; omega
  | succ m ih =>
    intro n hn
    induction n with
    | zero => rfl
    | succ n ihn =>
      simp only [newtonCoeff, ihn (by omega), ih n (by omega)]
      ring

theorem newtonCoeff_diag (lam : ℕ → ℂ) : ∀ m : ℕ, newtonCoeff lam m m = 1 := by
  intro m
  induction m with
  | zero => simp [newtonCoeff]
  | succ m ih =>
    simp only [newtonCoeff, newtonCoeff_eq_zero_of_lt lam (m + 1) m (Nat.lt_succ_self m), ih]
    ring

/-- **Pascal Identity Bound on Newton Basis Coefficients:**
`‖newtonCoeff lam m n‖ ≤ C(n, m) * Ω ^ (n - m)` whenever `∀ i ≤ m, ‖lam i‖ ≤ Ω`. -/
theorem norm_newtonCoeff_le (lam : ℕ → ℂ) {Ω : ℝ} (hΩ0 : 0 ≤ Ω) :
    ∀ m : ℕ, (∀ i ≤ m, ‖lam i‖ ≤ Ω) →
      ∀ n : ℕ, ‖newtonCoeff lam m n‖ ≤ (n.choose m : ℝ) * Ω ^ (n - m) := by
  intro m
  induction m with
  | zero =>
    intro hΩ n
    simp only [newtonCoeff, norm_pow, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) (hΩ 0 le_rfl) n
  | succ m ih =>
    intro hΩ n
    have hΩ_prev : ∀ i ≤ m, ‖lam i‖ ≤ Ω := fun i hi => hΩ i (Nat.le_succ_of_le hi)
    have hΩ_succ : ‖lam (m + 1)‖ ≤ Ω := hΩ (m + 1) le_rfl
    induction n with
    | zero =>
      simp [newtonCoeff]
    | succ n ihn =>
      by_cases hlt : n < m
      · rw [newtonCoeff_eq_zero_of_lt lam (m + 1) (n + 1) (by omega), norm_zero]
        positivity
      · by_cases heq : n = m
        · subst heq
          rw [newtonCoeff_diag, norm_one, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
            mul_one]
        · have hge : m + 1 ≤ n := by omega
          have hexp1 : n - (m + 1) + 1 = n + 1 - (m + 1) := by omega
          have hexp2 : n - m = n + 1 - (m + 1) := by omega
          simp only [newtonCoeff]
          calc ‖lam (m + 1) * newtonCoeff lam (m + 1) n + newtonCoeff lam m n‖
              ≤ ‖lam (m + 1) * newtonCoeff lam (m + 1) n‖ + ‖newtonCoeff lam m n‖ :=
                norm_add_le _ _
            _ = ‖lam (m + 1)‖ * ‖newtonCoeff lam (m + 1) n‖ + ‖newtonCoeff lam m n‖ := by
                rw [norm_mul]
            _ ≤ Ω * ((n.choose (m + 1) : ℝ) * Ω ^ (n - (m + 1))) +
                (n.choose m : ℝ) * Ω ^ (n - m) := by
                gcongr
                exact ih hΩ_prev n
            _ = ((n.choose m : ℝ) + (n.choose (m + 1) : ℝ)) * Ω ^ (n + 1 - (m + 1)) := by
                rw [hexp2]
                have hpow : Ω * Ω ^ (n - (m + 1)) = Ω ^ (n + 1 - (m + 1)) := by
                  rw [← pow_succ', hexp1]
                calc Ω * ((n.choose (m + 1) : ℝ) * Ω ^ (n - (m + 1))) +
                      (n.choose m : ℝ) * Ω ^ (n + 1 - (m + 1))
                    = (n.choose (m + 1) : ℝ) * (Ω * Ω ^ (n - (m + 1))) +
                      (n.choose m : ℝ) * Ω ^ (n + 1 - (m + 1)) := by ring
                  _ = ((n.choose m : ℝ) + (n.choose (m + 1) : ℝ)) * Ω ^ (n + 1 - (m + 1)) := by
                      rw [hpow]; ring
            _ = (((n + 1).choose (m + 1) : ℕ) : ℝ) * Ω ^ (n + 1 - (m + 1)) := by
                rw [Nat.choose_succ_succ, Nat.cast_add]

/-- Exponential upper bound `‖newtonCoeff lam m n‖ ≤ 1 * (2 * max 1 Ω) ^ n` for `expSeriesFun`. -/
theorem norm_newtonCoeff_exp_bound (lam : ℕ → ℂ) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖newtonCoeff lam m n‖ ≤ 1 * B ^ n := by
  let Ω : ℝ := ∑ i ∈ Finset.range (m + 1), ‖lam i‖
  have hΩ0 : 0 ≤ Ω := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hΩ : ∀ i ≤ m, ‖lam i‖ ≤ Ω := fun i hi =>
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  let M : ℝ := max 1 Ω
  have hM1 : 1 ≤ M := le_max_left 1 Ω
  have hMΩ : Ω ≤ M := le_max_right 1 Ω
  refine ⟨2 * M, by positivity, fun n => ?_⟩
  rw [one_mul, mul_pow]
  have hchoose : (n.choose m : ℝ) ≤ (2 : ℝ) ^ n := by
    have hnat : n.choose m ≤ 2 ^ n := by
      by_cases hmn : m ≤ n
      · calc n.choose m ≤ ∑ k ∈ Finset.range (n + 1), n.choose k :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn))
          _ = 2 ^ n := Nat.sum_range_choose n
      · rw [Nat.choose_eq_zero_of_lt (not_le.mp hmn)]
        exact Nat.zero_le _
    exact_mod_cast hnat
  have hpow : Ω ^ (n - m) ≤ M ^ n := by
    calc Ω ^ (n - m) ≤ M ^ (n - m) := pow_le_pow_left₀ hΩ0 hMΩ _
      _ ≤ M ^ n := pow_le_pow_right₀ hM1 (Nat.sub_le n m)
  calc ‖newtonCoeff lam m n‖
      ≤ (n.choose m : ℝ) * Ω ^ (n - m) := norm_newtonCoeff_le lam hΩ0 m hΩ n
    _ ≤ (2 : ℝ) ^ n * M ^ n := mul_le_mul hchoose hpow (pow_nonneg hΩ0 _) (by positivity)

/-- The `m`-th Newton ODE basis function `K_m(z) = ∑' n, newtonCoeff lam m n / n! * z ^ n`. -/
noncomputable def newtonBasis (lam : ℕ → ℂ) (m : ℕ) : ℂ → ℂ :=
  expSeriesFun (newtonCoeff lam m)

theorem differentiable_newtonBasis (lam : ℕ → ℂ) (m : ℕ) :
    Differentiable ℂ (newtonBasis lam m) := by
  obtain ⟨B, hB, hc⟩ := norm_newtonCoeff_exp_bound lam m
  exact differentiable_expSeriesFun zero_le_one hB hc

theorem iteratedDeriv_newtonBasis_zero (lam : ℕ → ℂ) (m j : ℕ) :
    iteratedDeriv j (newtonBasis lam m) 0 = newtonCoeff lam m j := by
  obtain ⟨B, hB, hc⟩ := norm_newtonCoeff_exp_bound lam m
  exact iteratedDeriv_expSeriesFun_zero zero_le_one hB hc j

/-- `(D - lam 0) K_0 = 0`. -/
theorem diffShift_newtonBasis_zero (lam : ℕ → ℂ) :
    diffShift (lam 0) (newtonBasis lam 0) = 0 := by
  obtain ⟨B, hB, hc⟩ := norm_newtonCoeff_exp_bound lam 0
  funext z
  dsimp only [diffShift, newtonBasis]
  rw [deriv_expSeriesFun zero_le_one hB hc]
  unfold expSeriesFun
  rw [← tsum_mul_left]
  have hterm : ∀ n : ℕ,
      newtonCoeff lam 0 (n + 1) / (n.factorial : ℂ) * z ^ n =
        lam 0 * (newtonCoeff lam 0 n / (n.factorial : ℂ) * z ^ n) := by
    intro n
    simp only [newtonCoeff, pow_succ']
    ring
  simp_rw [hterm]
  exact sub_self _

/-- `(D - lam (m + 1)) K_{m + 1} = K_m`. -/
theorem diffShift_newtonBasis_succ (lam : ℕ → ℂ) (m : ℕ) :
    diffShift (lam (m + 1)) (newtonBasis lam (m + 1)) = newtonBasis lam m := by
  obtain ⟨B1, hB1, hc1⟩ := norm_newtonCoeff_exp_bound lam (m + 1)
  obtain ⟨B0, hB0, hc0⟩ := norm_newtonCoeff_exp_bound lam m
  funext z
  dsimp only [diffShift, newtonBasis]
  rw [deriv_expSeriesFun zero_le_one hB1 hc1]
  unfold expSeriesFun
  have hs1 : Summable (fun n : ℕ => newtonCoeff lam (m + 1) n / (n.factorial : ℂ) * z ^ n) :=
    summable_expSeriesFun zero_le_one hB1 hc1 z
  have hs1_shift : Summable (fun n : ℕ => newtonCoeff lam (m + 1) (n + 1) / (n.factorial : ℂ) * z ^ n) :=
    summable_expSeriesFun (mul_nonneg zero_le_one hB1) hB1
      (fun n => by
        calc ‖newtonCoeff lam (m + 1) (n + 1)‖ ≤ 1 * B1 ^ (n + 1) := hc1 (n + 1)
          _ = 1 * B1 * B1 ^ n := by rw [pow_succ']; ring) z
  rw [← tsum_mul_left, ← Summable.tsum_sub hs1_shift (hs1.mul_left (lam (m + 1)))]
  congr 1
  funext n
  simp only [newtonCoeff]
  ring

/-- `diffOp lam (m + 1) (newtonBasis lam m) = 0`. -/
theorem diffOp_newtonBasis_succ_eq_zero (lam : ℕ → ℂ) :
    ∀ m : ℕ, diffOp lam (m + 1) (newtonBasis lam m) = 0 := by
  intro m
  induction m with
  | zero =>
    simpa [diffOp] using diffShift_newtonBasis_zero lam
  | succ m ih =>
    rw [diffOp, diffShift_diffOp_comm lam (m + 1) (lam (m + 1))
      (differentiable_newtonBasis lam (m + 1)), diffShift_newtonBasis_succ, ih]

/-- `diffOp lam k (newtonBasis lam m) = 0` for all `m < k`. -/
theorem diffOp_newtonBasis_eq_zero_of_lt (lam : ℕ → ℂ) {m k : ℕ} (hmk : m < k) :
    diffOp lam k (newtonBasis lam m) = 0 :=
  diffOp_eq_zero_of_le lam (Nat.succ_le_of_lt hmk) (diffOp_newtonBasis_succ_eq_zero lam m)

/-- **Biorthogonality of the Newton ODE Basis:**
`diffOp lam k (newtonBasis lam m) 0 = if k = m then 1 else 0`. -/
theorem diffOp_newtonBasis_zero (lam : ℕ → ℂ) (k m : ℕ) :
    diffOp lam k (newtonBasis lam m) 0 = if k = m then 1 else 0 := by
  rcases lt_trichotomy k m with hlt | rfl | hgt
  · simp only [hlt.ne, ↓reduceIte]
    rw [diffOp_eq_sum_iteratedDeriv lam (differentiable_newtonBasis lam m) k 0]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [iteratedDeriv_newtonBasis_zero]
    have hs_lt : s < m := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) hlt
    rw [newtonCoeff_eq_zero_of_lt lam m s hs_lt, mul_zero]
  · simp only [↓reduceIte]
    rw [diffOp_eq_sum_iteratedDeriv lam (differentiable_newtonBasis lam k) k 0,
      Finset.sum_range_succ, iteratedDeriv_newtonBasis_zero, diffOpCoeff_diag, newtonCoeff_diag,
      one_mul]
    have hprev : ∑ s ∈ Finset.range k,
        diffOpCoeff lam k s * iteratedDeriv s (newtonBasis lam k) 0 = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [iteratedDeriv_newtonBasis_zero,
        newtonCoeff_eq_zero_of_lt lam k s (Finset.mem_range.mp hs), mul_zero]
    rw [hprev, zero_add]
  · simp only [hgt.ne', ↓reduceIte]
    rw [diffOp_newtonBasis_eq_zero_of_lt lam hgt]
    rfl

/-- **Exact Newton ODE Basis Expansion:**
Every entire solution `F` of `diffOp lam N F = 0` expands identically on `ℂ` as
`F z = ∑ m ∈ Finset.range N, diffOp lam m F 0 * newtonBasis lam m z`. -/
theorem newton_ode_expansion (lam : ℕ → ℂ) {N : ℕ} {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hode : diffOp lam N F = 0) (z : ℂ) :
    F z = ∑ m ∈ Finset.range N, diffOp lam m F 0 * newtonBasis lam m z := by
  let G : ℂ → ℂ := fun w => F w - ∑ m ∈ Finset.range N, diffOp lam m F 0 * newtonBasis lam m w
  have hsum_diff : Differentiable ℂ
      (fun w => ∑ m ∈ Finset.range N, diffOp lam m F 0 * newtonBasis lam m w) :=
    Differentiable.fun_sum fun m _ => (differentiable_newtonBasis lam m).const_mul _
  have hG_diff : Differentiable ℂ G := hF.sub hsum_diff
  have hG_ode : diffOp lam N G = 0 := by
    dsimp only [G]
    rw [diffOp_sub lam N hF hsum_diff, hode,
      diffOp_finset_sum (Finset.range N) lam N _
        (fun m _ => (differentiable_newtonBasis lam m).const_mul _)]
    funext w
    have h0 : ∑ m ∈ Finset.range N,
        diffOp lam N (fun u => diffOp lam m F 0 * newtonBasis lam m u) w = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [diffOp_const_mul lam N _ (differentiable_newtonBasis lam m),
        diffOp_newtonBasis_eq_zero_of_lt lam (Finset.mem_range.mp hm)]
      simp
    simp [h0]
  have hG_init : ∀ k < N, diffOp lam k G 0 = 0 := by
    intro k hk
    dsimp only [G]
    rw [diffOp_sub lam k hF hsum_diff,
      diffOp_finset_sum (Finset.range N) lam k _
        (fun m _ => (differentiable_newtonBasis lam m).const_mul _)]
    have hsum_val : ∑ m ∈ Finset.range N,
        diffOp lam k (fun u => diffOp lam m F 0 * newtonBasis lam m u) 0 =
        diffOp lam k F 0 := by
      have hterm : ∀ m ∈ Finset.range N,
          diffOp lam k (fun u => diffOp lam m F 0 * newtonBasis lam m u) 0 =
            if k = m then diffOp lam m F 0 else 0 := by
        intro m _
        rw [diffOp_const_mul lam k _ (differentiable_newtonBasis lam m)]
        dsimp only
        rw [diffOp_newtonBasis_zero lam k m]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm]
      simp [Finset.mem_range.mpr hk]
    dsimp only
    rw [hsum_val, sub_self]
  have hGz : G z = 0 := eq_zero_of_diffOp_eq_zero_and_init_zero lam N hG_diff hG_ode hG_init z
  exact sub_eq_zero.mp hGz

/-- **Sharp Exponential Bound on the Newton ODE Basis:**
`‖newtonBasis lam m z‖ ≤ (‖z‖ ^ m / m!) * Real.exp (Ω * ‖z‖)`. -/
theorem norm_newtonBasis_le (lam : ℕ → ℂ) {Ω : ℝ} (hΩ0 : 0 ≤ Ω) {m : ℕ}
    (hΩ : ∀ i ≤ m, ‖lam i‖ ≤ Ω) (z : ℂ) :
    ‖newtonBasis lam m z‖ ≤ (‖z‖ ^ m / (m.factorial : ℝ)) * Real.exp (Ω * ‖z‖) := by
  obtain ⟨B, hB, hc⟩ := norm_newtonCoeff_exp_bound lam m
  have hs_norm : Summable (fun n : ℕ => ‖newtonCoeff lam m n / (n.factorial : ℂ) * z ^ n‖) :=
    summable_expSeriesFun_norm zero_le_one hB hc z
  have hnorm_le : ‖newtonBasis lam m z‖ ≤
      ∑' n : ℕ, ‖newtonCoeff lam m n / (n.factorial : ℂ) * z ^ n‖ :=
    norm_tsum_le_tsum_norm hs_norm
  have hshift : (∑' n : ℕ, ‖newtonCoeff lam m n / (n.factorial : ℂ) * z ^ n‖) =
      ∑' k : ℕ, ‖newtonCoeff lam m (k + m) / ((k + m).factorial : ℂ) * z ^ (k + m)‖ := by
    have hsplit := hs_norm.sum_add_tsum_nat_add m
    have hhead : ∑ n ∈ Finset.range m, ‖newtonCoeff lam m n / (n.factorial : ℂ) * z ^ n‖ = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [newtonCoeff_eq_zero_of_lt lam m n (Finset.mem_range.mp hn)]
      simp
    rw [hhead, zero_add] at hsplit
    exact hsplit.symm
  have hs_shift : Summable (fun k : ℕ =>
      ‖newtonCoeff lam m (k + m) / ((k + m).factorial : ℂ) * z ^ (k + m)‖) :=
    (summable_nat_add_iff m).mpr hs_norm
  have hs_rhs : Summable (fun k : ℕ =>
      (‖z‖ ^ m / (m.factorial : ℝ)) * ((Ω * ‖z‖) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (Ω * ‖z‖)).mul_left (‖z‖ ^ m / (m.factorial : ℝ))
  have hterm_le : ∀ k : ℕ,
      ‖newtonCoeff lam m (k + m) / ((k + m).factorial : ℂ) * z ^ (k + m)‖ ≤
        (‖z‖ ^ m / (m.factorial : ℝ)) * ((Ω * ‖z‖) ^ k / (k.factorial : ℝ)) := by
    intro k
    rw [norm_mul, norm_div, Complex.norm_natCast, norm_pow, pow_add, mul_pow]
    have hc_le : ‖newtonCoeff lam m (k + m)‖ ≤ ((k + m).choose m : ℝ) * Ω ^ k := by
      simpa [Nat.add_sub_cancel] using norm_newtonCoeff_le lam hΩ0 m hΩ (k + m)
    have hchoose_fac :
        ((k + m).choose m : ℝ) / ((k + m).factorial : ℝ) =
          1 / ((m.factorial : ℝ) * (k.factorial : ℝ)) := by
      have hnat : (k + m).choose m * m.factorial * k.factorial = (k + m).factorial := by
        simpa [Nat.add_sub_cancel] using
          Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m k)
      have hcast : ((k + m).choose m : ℝ) * (m.factorial : ℝ) * (k.factorial : ℝ) =
          ((k + m).factorial : ℝ) := by
        exact_mod_cast hnat
      have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hkm_ne : ((k + m).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + m))
      rw [div_eq_div_iff hkm_ne (mul_ne_zero hm_ne hk_ne), one_mul, ← hcast]
      ring
    calc ‖newtonCoeff lam m (k + m)‖ / ((k + m).factorial : ℝ) * (‖z‖ ^ k * ‖z‖ ^ m)
        ≤ (((k + m).choose m : ℝ) * Ω ^ k) / ((k + m).factorial : ℝ) * (‖z‖ ^ k * ‖z‖ ^ m) := by
          gcongr
      _ = (((k + m).choose m : ℝ) / ((k + m).factorial : ℝ)) * (Ω ^ k * ‖z‖ ^ k * ‖z‖ ^ m) := by
          ring
      _ = (1 / ((m.factorial : ℝ) * (k.factorial : ℝ))) * (Ω ^ k * ‖z‖ ^ k * ‖z‖ ^ m) := by
          rw [hchoose_fac]
      _ = (‖z‖ ^ m / (m.factorial : ℝ)) * (Ω ^ k * ‖z‖ ^ k / (k.factorial : ℝ)) := by
          ring
  have htsum_exp : (∑' k : ℕ, (Ω * ‖z‖) ^ k / (k.factorial : ℝ)) = Real.exp (Ω * ‖z‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (Ω * ‖z‖)).tsum_eq
  calc ‖newtonBasis lam m z‖
      ≤ ∑' k : ℕ, ‖newtonCoeff lam m (k + m) / ((k + m).factorial : ℂ) * z ^ (k + m)‖ := by
        rw [← hshift]; exact hnorm_le
    _ ≤ ∑' k : ℕ, (‖z‖ ^ m / (m.factorial : ℝ)) * ((Ω * ‖z‖) ^ k / (k.factorial : ℝ)) :=
        hs_shift.tsum_le_tsum hterm_le hs_rhs
    _ = (‖z‖ ^ m / (m.factorial : ℝ)) * (∑' k : ℕ, (Ω * ‖z‖) ^ k / (k.factorial : ℝ)) :=
        tsum_mul_left
    _ = (‖z‖ ^ m / (m.factorial : ℝ)) * Real.exp (Ω * ‖z‖) := by rw [htsum_exp]

/-- **Exact `m!`-Cancellation Term Bound:**
combining Cauchy's derivative bound on `sphere 0 r` with `norm_newtonBasis_le` on `‖w‖ ≤ R`
cancels `m!` identically and yields `‖(L_m F)(0) * K_m(w)‖ ≤ M * (R / r) ^ m * exp ((R + r) * Ω)`. -/
theorem norm_diffOp_zero_mul_newtonBasis_le (lam : ℕ → ℂ) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {Ω r R M : ℝ} (hΩ0 : 0 ≤ Ω) (hr : 0 < r) (hR : 0 ≤ R) (hM : 0 ≤ M)
    {m : ℕ} (hΩ : ∀ i ≤ m, ‖lam i‖ ≤ Ω)
    (hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖F z‖ ≤ M)
    {w : ℂ} (hw : ‖w‖ ≤ R) :
    ‖diffOp lam m F 0 * newtonBasis lam m w‖ ≤ M * (R / r) ^ m * Real.exp ((R + r) * Ω) := by
  have hbm_le : ‖diffOp lam m F 0‖ ≤
      ∑ s ∈ Finset.range (m + 1),
        (m.choose s : ℝ) * Ω ^ (m - s) * ((s.factorial : ℝ) * M / r ^ s) := by
    rw [diffOp_eq_sum_iteratedDeriv lam hF m 0]
    calc ‖∑ s ∈ Finset.range (m + 1), diffOpCoeff lam m s * iteratedDeriv s F 0‖
        ≤ ∑ s ∈ Finset.range (m + 1), ‖diffOpCoeff lam m s * iteratedDeriv s F 0‖ :=
          norm_sum_le _ _
      _ = ∑ s ∈ Finset.range (m + 1), ‖diffOpCoeff lam m s‖ * ‖iteratedDeriv s F 0‖ := by
          refine Finset.sum_congr rfl fun _ _ => norm_mul _ _
      _ ≤ ∑ s ∈ Finset.range (m + 1),
            (m.choose s : ℝ) * Ω ^ (m - s) * ((s.factorial : ℝ) * M / r ^ s) := by
          refine Finset.sum_le_sum fun s _ => ?_
          have hcoeff := norm_diffOpCoeff_le lam hΩ0 m (fun i hi => hΩ i hi.le) s
          have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le s hr
            hF.diffContOnCl hsphere
          exact mul_le_mul hcoeff hcauchy (norm_nonneg _) (by positivity)
  have hKm_le : ‖newtonBasis lam m w‖ ≤ (R ^ m / (m.factorial : ℝ)) * Real.exp (Ω * R) := by
    calc ‖newtonBasis lam m w‖
        ≤ (‖w‖ ^ m / (m.factorial : ℝ)) * Real.exp (Ω * ‖w‖) :=
          norm_newtonBasis_le lam hΩ0 hΩ w
      _ ≤ (R ^ m / (m.factorial : ℝ)) * Real.exp (Ω * R) := by
          gcongr
  have hterm_cancel : ∀ s ∈ Finset.range (m + 1),
      (m.choose s : ℝ) * Ω ^ (m - s) * ((s.factorial : ℝ) * M / r ^ s) *
          (R ^ m / (m.factorial : ℝ)) =
        M * (R / r) ^ m * ((r * Ω) ^ (m - s) / ((m - s).factorial : ℝ)) := by
    intro s hs
    have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hchoose_fac :
        (m.choose s : ℝ) * (s.factorial : ℝ) / (m.factorial : ℝ) =
          1 / ((m - s).factorial : ℝ) := by
      have hnat : m.choose s * s.factorial * (m - s).factorial = m.factorial :=
        Nat.choose_mul_factorial_mul_factorial hsm
      have hcast : (m.choose s : ℝ) * (s.factorial : ℝ) * ((m - s).factorial : ℝ) =
          (m.factorial : ℝ) := by
        exact_mod_cast hnat
      have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hms_ne : ((m - s).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - s))
      rw [div_eq_div_iff hm_ne hms_ne, one_mul, hcast]
    have hr_split : r ^ m = r ^ s * r ^ (m - s) := by
      rw [← pow_add, Nat.add_sub_of_le hsm]
    have hr_pow_ne : r ^ s ≠ 0 := pow_ne_zero s hr.ne'
    have hrm_ne : r ^ m ≠ 0 := pow_ne_zero m hr.ne'
    have hRr : R ^ m / r ^ s = (R / r) ^ m * r ^ (m - s) := by
      rw [div_pow, hr_split]
      field_simp [hr.ne']
    rw [mul_pow]
    calc (m.choose s : ℝ) * Ω ^ (m - s) * ((s.factorial : ℝ) * M / r ^ s) *
            (R ^ m / (m.factorial : ℝ))
        = M * ((m.choose s : ℝ) * (s.factorial : ℝ) / (m.factorial : ℝ)) *
            (R ^ m / r ^ s) * Ω ^ (m - s) := by ring
      _ = M * (1 / ((m - s).factorial : ℝ)) * ((R / r) ^ m * r ^ (m - s)) * Ω ^ (m - s) := by
          rw [hchoose_fac, hRr]
      _ = M * (R / r) ^ m * (r ^ (m - s) * Ω ^ (m - s) / ((m - s).factorial : ℝ)) := by ring
  have hsum_exp : ∑ s ∈ Finset.range (m + 1),
      (r * Ω) ^ (m - s) / ((m - s).factorial : ℝ) ≤ Real.exp (r * Ω) := by
    have hreflect := Finset.sum_range_reflect
      (fun j => (r * Ω) ^ j / (j.factorial : ℝ)) (m + 1)
    simp only [Nat.add_sub_cancel] at hreflect
    rw [hreflect]
    exact Real.sum_le_exp_of_nonneg (mul_nonneg hr.le hΩ0) (m + 1)
  rw [norm_mul]
  calc ‖diffOp lam m F 0‖ * ‖newtonBasis lam m w‖
      ≤ (∑ s ∈ Finset.range (m + 1),
          (m.choose s : ℝ) * Ω ^ (m - s) * ((s.factorial : ℝ) * M / r ^ s)) *
          ((R ^ m / (m.factorial : ℝ)) * Real.exp (Ω * R)) :=
        mul_le_mul hbm_le hKm_le (norm_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)
    _ = (∑ s ∈ Finset.range (m + 1),
          (m.choose s : ℝ) * Ω ^ (m - s) * ((s.factorial : ℝ) * M / r ^ s) *
            (R ^ m / (m.factorial : ℝ))) * Real.exp (Ω * R) := by
        rw [← mul_assoc, Finset.sum_mul]
    _ = (∑ s ∈ Finset.range (m + 1),
          M * (R / r) ^ m * ((r * Ω) ^ (m - s) / ((m - s).factorial : ℝ))) *
          Real.exp (Ω * R) := by
        rw [Finset.sum_congr rfl hterm_cancel]
    _ = M * (R / r) ^ m *
          (∑ s ∈ Finset.range (m + 1), (r * Ω) ^ (m - s) / ((m - s).factorial : ℝ)) *
          Real.exp (Ω * R) := by
        rw [← Finset.mul_sum]
    _ ≤ M * (R / r) ^ m * Real.exp (r * Ω) * Real.exp (Ω * R) := by
        gcongr
    _ = M * (R / r) ^ m * Real.exp ((R + r) * Ω) := by
        rw [mul_assoc (M * (R / r) ^ m), ← Real.exp_add]
        congr 2
        ring

/-- Elementary geometric-series domination: `∑ m < N, q ^ m ≤ q ^ N` whenever `2 ≤ q`. -/
theorem sum_range_pow_le_pow {q : ℝ} (hq : 2 ≤ q) :
    ∀ N : ℕ, ∑ m ∈ Finset.range N, q ^ m ≤ q ^ N := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hqN : 0 ≤ q ^ N := pow_nonneg (by linarith) N
    nlinarith

/-- **General Turán–Tijdeman Growth Ratio Inequality (`2 * r ≤ R`):**
if `F` is entire, `diffOp lam N F = 0`, `∀ i < N, ‖lam i‖ ≤ Ω`, and `‖F‖ ≤ M` on `sphere 0 r`,
then for every `w` with `‖w‖ ≤ R`, `‖F w‖ ≤ M * (R / r) ^ N * Real.exp ((R + r) * Ω)`. -/
theorem turan_tijdeman_growth_bound_general {lam : ℕ → ℂ} {N : ℕ} {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hode : diffOp lam N F = 0)
    {Ω r R M : ℝ} (hΩ0 : 0 ≤ Ω) (hr : 0 < r) (h2rR : 2 * r ≤ R) (hM : 0 ≤ M)
    (hΩ : ∀ i < N, ‖lam i‖ ≤ Ω)
    (hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖F z‖ ≤ M)
    {w : ℂ} (hw : ‖w‖ ≤ R) :
    ‖F w‖ ≤ M * (R / r) ^ N * Real.exp ((R + r) * Ω) := by
  have hR0 : 0 ≤ R := by linarith
  have hq : 2 ≤ R / r := (le_div_iff₀ hr).mpr h2rR
  rw [newton_ode_expansion lam hF hode w]
  calc ‖∑ m ∈ Finset.range N, diffOp lam m F 0 * newtonBasis lam m w‖
      ≤ ∑ m ∈ Finset.range N, ‖diffOp lam m F 0 * newtonBasis lam m w‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range N, M * (R / r) ^ m * Real.exp ((R + r) * Ω) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hmN : m < N := Finset.mem_range.mp hm
        exact norm_diffOp_zero_mul_newtonBasis_le lam hF hΩ0 hr hR0 hM
          (fun i hi => hΩ i (lt_of_le_of_lt hi hmN)) hsphere hw
    _ = M * Real.exp ((R + r) * Ω) * ∑ m ∈ Finset.range N, (R / r) ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ M * Real.exp ((R + r) * Ω) * (R / r) ^ N := by
        gcongr
        exact sum_range_pow_le_pow hq N
    _ = M * (R / r) ^ N * Real.exp ((R + r) * Ω) := by ring

/-- **`R = 5 * r` Turán–Tijdeman Growth Ratio Inequality:**
`‖F w‖ ≤ M * 5 ^ N * Real.exp (6 * r * Ω)` for all `‖w‖ ≤ 5 * r`. -/
theorem turan_tijdeman_growth_bound {lam : ℕ → ℂ} {N : ℕ} {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hode : diffOp lam N F = 0)
    {Ω r M : ℝ} (hΩ0 : 0 ≤ Ω) (hr : 0 < r) (hM : 0 ≤ M)
    (hΩ : ∀ i < N, ‖lam i‖ ≤ Ω)
    (hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖F z‖ ≤ M)
    {w : ℂ} (hw : ‖w‖ ≤ 5 * r) :
    ‖F w‖ ≤ M * (5 : ℝ) ^ N * Real.exp (6 * r * Ω) := by
  have hgen := turan_tijdeman_growth_bound_general hF hode hΩ0 hr (by linarith) hM hΩ hsphere hw
  have h5 : (5 * r) / r = 5 := mul_div_cancel_right₀ 5 hr.ne'
  have h6 : (5 * r + r) * Ω = 6 * r * Ω := by ring
  rwa [h5, h6] at hgen

/-! ## Section 4: Multiplicity Zero Factorization & Schwarz Multiplicity Bound -/

/-- Single-point multiplicity factorization for entire functions: if `iteratedDeriv j f c = 0`
for all `j < m`, then `f z = (z - c) ^ m * g z` for an entire `g : ℂ → ℂ`. -/
theorem exists_entire_factor_of_pow_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℂ) (m : ℕ)
    (hvan : ∀ j < m, iteratedDeriv j f c = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z : ℂ, f z = (z - c) ^ m * g z := by
  let fShift : ℂ → ℂ := fun w => f (w + c)
  have hfShift_diff : Differentiable ℂ fShift := hf.comp (differentiable_id.add (differentiable_const c))
  have hfShift_an : AnalyticAt ℂ fShift 0 := hfShift_diff.analyticAt 0
  obtain ⟨G, hG_an, hG_eq⟩ := hfShift_an.exists_eq_sum_add_pow_mul m
  have hG_simp : ∀ w : ℂ, f (w + c) = w ^ m * G w := by
    intro w
    have hsum0 : ∑ i ∈ Finset.range m, (w ^ i / (i.factorial : ℂ)) • iteratedDeriv i fShift 0 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hderiv_eq : iteratedDeriv i fShift 0 = iteratedDeriv i f c := by
        simpa [fShift] using congrFun (iteratedDeriv_comp_add_const i f c) 0
      rw [hderiv_eq, hvan i (Finset.mem_range.mp hi), smul_zero]
    have hEq := hG_eq w
    rw [hsum0, zero_add, smul_eq_mul] at hEq
    exact hEq
  let g : ℂ → ℂ := fun z => G (z - c)
  have hg_eq : ∀ z : ℂ, f z = (z - c) ^ m * g z := by
    intro z
    simpa [g, sub_add_cancel] using hG_simp (z - c)
  have hg_diff : Differentiable ℂ g := by
    intro z
    by_cases hzc : z = c
    · subst hzc
      have hsub : DifferentiableAt ℂ (fun w : ℂ => w - z) z :=
        (differentiableAt_id).sub (differentiableAt_const z)
      have hG0 : DifferentiableAt ℂ G (z - z) := by
        simpa [sub_self] using hG_an.differentiableAt
      exact DifferentiableAt.comp (f := fun w : ℂ => w - z) (g := G) z hG0 hsub
    · have hne : z - c ≠ 0 := sub_ne_zero.mpr hzc
      have hloc : g =ᶠ[nhds z] fun w => f w / (w - c) ^ m := by
        filter_upwards [eventually_ne_nhds hzc] with w hw
        have hwm : (w - c) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr hw)
        rw [hg_eq w, mul_div_cancel_left₀ _ hwm]
      have hq : DifferentiableAt ℂ (fun w => f w / (w - c) ^ m) z :=
        (hf z).div (((differentiableAt_id).sub (differentiableAt_const c)).pow m)
          (pow_ne_zero m hne)
      exact hq.congr_of_eventuallyEq hloc
  exact ⟨g, hg_diff, hg_eq⟩

/-- Multi-point multiplicity factorization for entire functions: if `iteratedDeriv j f c = 0`
for all `c ∈ Z` and `j < mult c`, then `f z = (∏ c ∈ Z, (z - c) ^ mult c) * g z` for an entire `g`. -/
theorem exists_entire_factor_of_mult_zeros {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (mult : ℂ → ℕ) :
    ∀ (Z : Finset ℂ), (∀ c ∈ Z, ∀ j < mult c, iteratedDeriv j f c = 0) →
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
        ∀ z : ℂ, f z = (∏ c ∈ Z, (z - c) ^ mult c) * g z := by
  classical
  intro Z
  induction Z using Finset.induction with
  | empty =>
    intro _
    exact ⟨f, hf, fun z => by simp⟩
  | insert a t ha ih =>
    intro hzero
    obtain ⟨g₀, hg₀_diff, hg₀_eq⟩ :=
      ih (fun c hc j hj => hzero c (Finset.mem_insert_of_mem hc) j hj)
    let P : ℂ → ℂ := fun z => ∏ c ∈ t, (z - c) ^ mult c
    have hP_diff : Differentiable ℂ P := by
      unfold P
      fun_prop
    have hPa_ne : P a ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun c hc => ?_
      exact pow_ne_zero _ (sub_ne_zero.mpr fun h => ha (h ▸ hc))
    have hfun_eq : f = P * g₀ := funext hg₀_eq
    have hg₀_van : ∀ j < mult a, iteratedDeriv j g₀ a = 0 := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ihj =>
        intro hj
        have hfj : iteratedDeriv j f a = 0 := hzero a (Finset.mem_insert_self a t) j hj
        have hP_cd : ContDiffAt ℂ (j : WithTop ℕ∞) P a := (hP_diff.analyticAt a).contDiffAt.of_le le_top
        have hg₀_cd : ContDiffAt ℂ (j : WithTop ℕ∞) g₀ a := (hg₀_diff.analyticAt a).contDiffAt.of_le le_top
        rw [hfun_eq, iteratedDeriv_mul hP_cd hg₀_cd, Finset.sum_range_succ'] at hfj
        have htail0 : ∑ k ∈ Finset.range j,
            (j.choose (k + 1) : ℂ) * iteratedDeriv (k + 1) P a *
              iteratedDeriv (j - (k + 1)) g₀ a = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkj : k < j := Finset.mem_range.mp hk
          have hlt : j - (k + 1) < j := Nat.sub_lt (by omega) (Nat.succ_pos k)
          rw [ihj (j - (k + 1)) hlt (lt_trans hlt hj), mul_zero]
        rw [htail0, zero_add] at hfj
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero,
          Nat.sub_zero] at hfj
        exact (mul_eq_zero.mp hfj).resolve_left hPa_ne
    obtain ⟨g, hg_diff, hg_eq⟩ := exists_entire_factor_of_pow_zero hg₀_diff a (mult a) hg₀_van
    refine ⟨g, hg_diff, fun z => ?_⟩
    rw [hg₀_eq z, hg_eq z, Finset.prod_insert ha]
    ring

/-- **Multiplicity Schwarz Interpolation Bound:**
if `f` is entire, vanishes at each `c ∈ Z` to order `≥ mult c`, `∀ c ∈ Z, ‖c‖ ≤ r`, `‖z₀‖ ≤ r`,
and `‖f w‖ ≤ B` on the circle `‖w‖ = R` (`r < R`), then
`‖f z₀‖ ≤ B * ((2 * r) / (R - r)) ^ (∑ c ∈ Z, mult c)`. -/
theorem schwarz_interpolation_bound_mult {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (Z : Finset ℂ) (mult : ℂ → ℕ)
    (hzero : ∀ c ∈ Z, ∀ j < mult c, iteratedDeriv j f c = 0)
    {r R B : ℝ} (hr : 0 ≤ r) (hrR : r < R) (_hB : 0 ≤ B)
    (hZ : ∀ c ∈ Z, ‖c‖ ≤ r) {z₀ : ℂ} (hz₀ : ‖z₀‖ ≤ r)
    (hcircle : ∀ w : ℂ, ‖w‖ = R → ‖f w‖ ≤ B) :
    ‖f z₀‖ ≤ B * ((2 * r) / (R - r)) ^ (∑ c ∈ Z, mult c) := by
  obtain ⟨g, hg_diff, hg_eq⟩ := exists_entire_factor_of_mult_zeros hf mult Z hzero
  have hR_pos : 0 < R := lt_of_le_of_lt hr hrR
  have hsub_pos : 0 < R - r := sub_pos.mpr hrR
  let M : ℕ := ∑ c ∈ Z, mult c
  have hU_bdd : Bornology.IsBounded (Metric.ball (0 : ℂ) R) := Metric.isBounded_ball
  have hg_cont : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) R) := hg_diff.diffContOnCl
  have hfront : ∀ w ∈ frontier (Metric.ball (0 : ℂ) R), ‖g w‖ ≤ B / (R - r) ^ M := by
    intro w hw
    have hw_sph : w ∈ Metric.sphere (0 : ℂ) R := Metric.frontier_ball_subset_sphere hw
    have hw_norm : ‖w‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hw_sph
    have hprod_low : (R - r) ^ M ≤ ‖∏ c ∈ Z, (w - c) ^ mult c‖ := by
      rw [norm_prod, show (R - r) ^ M = ∏ c ∈ Z, (R - r) ^ mult c by
        simpa [M] using (Finset.prod_pow_eq_pow_sum Z mult (R - r)).symm]
      refine Finset.prod_le_prod₀ (fun _ _ => pow_nonneg hsub_pos.le _) fun c hc => ?_
      rw [norm_pow]
      have h1 : ‖w‖ - ‖c‖ ≤ ‖w - c‖ := norm_sub_norm_le w c
      have hc_le : ‖c‖ ≤ r := hZ c hc
      exact pow_le_pow_left₀ hsub_pos.le (by linarith) (mult c)
    have hfw : ‖f w‖ ≤ B := hcircle w hw_norm
    have hfeq : ‖f w‖ = ‖∏ c ∈ Z, (w - c) ^ mult c‖ * ‖g w‖ := by
      rw [hg_eq w, norm_mul]
    rw [le_div_iff₀ (pow_pos hsub_pos M)]
    calc ‖g w‖ * (R - r) ^ M
        ≤ ‖g w‖ * ‖∏ c ∈ Z, (w - c) ^ mult c‖ := mul_le_mul_of_nonneg_left hprod_low (norm_nonneg _)
      _ = ‖f w‖ := by rw [hfeq, mul_comm]
      _ ≤ B := hfw
  have hz₀_cl : z₀ ∈ closure (Metric.ball (0 : ℂ) R) := by
    rw [closure_ball (0 : ℂ) hR_pos.ne', Metric.mem_closedBall, dist_zero_right]
    exact hrR.le.trans' hz₀
  have hg_z₀ : ‖g z₀‖ ≤ B / (R - r) ^ M :=
    Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hg_cont hfront hz₀_cl
  have hprod_z₀ : ‖∏ c ∈ Z, (z₀ - c) ^ mult c‖ ≤ (2 * r) ^ M := by
    rw [norm_prod, show (2 * r) ^ M = ∏ c ∈ Z, (2 * r) ^ mult c by
      simpa [M] using (Finset.prod_pow_eq_pow_sum Z mult (2 * r)).symm]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c hc => ?_
    rw [norm_pow]
    have h1 : ‖z₀ - c‖ ≤ ‖z₀‖ + ‖c‖ := norm_sub_le z₀ c
    have hc_le : ‖c‖ ≤ r := hZ c hc
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) (mult c)
  rw [hg_eq z₀, norm_mul, div_pow]
  calc ‖∏ c ∈ Z, (z₀ - c) ^ mult c‖ * ‖g z₀‖
      ≤ (2 * r) ^ M * (B / (R - r) ^ M) :=
        mul_le_mul hprod_z₀ hg_z₀ (norm_nonneg _) (by positivity)
    _ = B * ((2 * r) ^ M / (R - r) ^ M) := by ring

/-! ## Section 5: Tijdeman Exponential-Polynomial Zero-Count Bounds -/

/-- Auxiliary conversion from `(2 : ℝ) ^ M ≤ (5 : ℝ) ^ N * exp (6 * r * Ω)` to the logarithmic
zero-count bound `(M : ℝ) ≤ (log 5 / log 2) * N + (6 / log 2) * r * Ω`. -/
theorem nat_le_log_bound_of_two_pow_le {M N : ℕ} {r Ω : ℝ}
    (hpow : (2 : ℝ) ^ M ≤ (5 : ℝ) ^ N * Real.exp (6 * r * Ω)) :
    (M : ℝ) ≤ (Real.log 5 / Real.log 2) * (N : ℝ) + (6 / Real.log 2) * r * Ω := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlhs_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hlog := Real.log_le_log hlhs_pos hpow
  rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_pow, Real.log_exp] at hlog
  rw [show (Real.log 5 / Real.log 2) * (N : ℝ) + (6 / Real.log 2) * r * Ω =
      ((N : ℝ) * Real.log 5 + 6 * r * Ω) / Real.log 2 by ring,
    le_div_iff₀ hlog2_pos]
  exact hlog

/-- Explicit rational upper bound `(Real.log 5 / Real.log 2) ≤ 5 / 2` (since `5^2 = 25 ≤ 32 = 2^5`). -/
theorem log_five_div_log_two_le : Real.log 5 / Real.log 2 ≤ (5 / 2 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hlog2_pos]
  have h25 : Real.log ((5 : ℝ) ^ (2 : ℕ)) ≤ Real.log ((2 : ℝ) ^ (5 : ℕ)) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h25
  push_cast at h25
  linarith

/-- Explicit rational upper bound `6 / Real.log 2 ≤ 9` (from `Real.log_two_gt_d9`). -/
theorem six_div_log_two_le : (6 : ℝ) / Real.log 2 ≤ 9 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hlog2_pos]
  linarith [Real.log_two_gt_d9]

/-- Explicit rational bound from the logarithmic bound when `0 ≤ r` and `0 ≤ Ω`. -/
theorem rat_bound_of_log_bound {M N : ℕ} {r Ω : ℝ} (hr : 0 ≤ r) (hΩ : 0 ≤ Ω)
    (hlog : (M : ℝ) ≤ (Real.log 5 / Real.log 2) * (N : ℝ) + (6 / Real.log 2) * r * Ω) :
    (M : ℝ) ≤ (5 / 2 : ℝ) * (N : ℝ) + 9 * r * Ω := by
  have h1 : (Real.log 5 / Real.log 2) * (N : ℝ) ≤ (5 / 2 : ℝ) * (N : ℝ) :=
    mul_le_mul_of_nonneg_right log_five_div_log_two_le (Nat.cast_nonneg N)
  have h2 : (6 / Real.log 2) * r * Ω ≤ 9 * r * Ω := by
    have hmul : (6 / Real.log 2) * (r * Ω) ≤ 9 * (r * Ω) :=
      mul_le_mul_of_nonneg_right six_div_log_two_le (mul_nonneg hr hΩ)
    linarith
  linarith

/-- **General Linear-ODE Multiplicity Power Bound:**
for any nonzero entire solution `F` of `diffOp lam N F = 0` (`∀ i < N, ‖lam i‖ ≤ Ω`, `0 ≤ Ω`),
and any `Z : Finset ℂ` in `‖c‖ ≤ r` (`0 ≤ r`) with vanishing orders `mult`,
`(2 : ℝ) ^ (∑ c ∈ Z, mult c) ≤ (5 : ℝ) ^ N * Real.exp (6 * r * Ω)`. -/
theorem ode_mult_zero_count_pow_bound {lam : ℕ → ℂ} {N : ℕ} {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hode : diffOp lam N F = 0) (hne : ∃ z : ℂ, F z ≠ 0)
    {Ω r : ℝ} (hΩ0 : 0 ≤ Ω) (hr : 0 ≤ r)
    (hΩ : ∀ i < N, ‖lam i‖ ≤ Ω)
    (Z : Finset ℂ) (mult : ℂ → ℕ)
    (hZ : ∀ c ∈ Z, ‖c‖ ≤ r)
    (hzero : ∀ c ∈ Z, ∀ j < mult c, iteratedDeriv j F c = 0) :
    (2 : ℝ) ^ (∑ c ∈ Z, mult c) ≤ (5 : ℝ) ^ N * Real.exp (6 * r * Ω) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · -- Degenerate radius `r = 0`: every `c ∈ Z` equals `0`, and `mult 0 < N` by ODE uniqueness.
    have hsum_le_N : ∑ c ∈ Z, mult c ≤ N := by
      by_cases h0Z : (0 : ℂ) ∈ Z
      · have hZ_eq : Z = {0} := by
          ext c
          simp only [Finset.mem_singleton]
          constructor
          · intro hc
            exact norm_eq_zero.mp (le_antisymm (hZ c hc) (norm_nonneg _))
          · rintro rfl; exact h0Z
        rw [hZ_eq, Finset.sum_singleton]
        by_contra hgt
        have hN_le : N ≤ mult 0 := by omega
        have hjet : ∀ s < N, iteratedDeriv s F 0 = 0 :=
          fun s hs => hzero 0 h0Z s (lt_of_lt_of_le hs hN_le)
        obtain ⟨z0, hz0⟩ := hne
        exact hz0 (eq_zero_of_diffOp_eq_zero_and_iteratedDeriv_zero lam hF hode hjet z0)
      · have hZ_empty : Z = ∅ := by
          ext c
          simp only [Finset.notMem_empty, iff_false]
          intro hc
          have hc0 : c = 0 := norm_eq_zero.mp (le_antisymm (hZ c hc) (norm_nonneg _))
          exact h0Z (hc0 ▸ hc)
        rw [hZ_empty, Finset.sum_empty]
        exact Nat.zero_le N
    simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
    calc (2 : ℝ) ^ (∑ c ∈ Z, mult c)
        ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hsum_le_N
      _ ≤ (5 : ℝ) ^ N := pow_le_pow_left₀ (by norm_num) (by norm_num) N
  · -- Non-degenerate radius `r > 0`: combine Turán–Tijdeman growth at `5 * r` with Schwarz bound.
    obtain ⟨zStar, hzStar_mem, hzStar_max, hzStar_pos⟩ :=
      exists_pos_max_on_closedBall_of_diffOp_eq_zero hF hode hne hr_pos
    have hzStar_norm : ‖zStar‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hzStar_mem
    have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖F z‖ ≤ ‖F zStar‖ :=
      fun z hz => hzStar_max z (Metric.sphere_subset_closedBall hz)
    let B : ℝ := ‖F zStar‖ * (5 : ℝ) ^ N * Real.exp (6 * r * Ω)
    have hcircle : ∀ w : ℂ, ‖w‖ = 5 * r → ‖F w‖ ≤ B := fun w hw =>
      turan_tijdeman_growth_bound hF hode hΩ0 hr_pos (norm_nonneg _) hΩ hsphere hw.le
    have hschwarz := schwarz_interpolation_bound_mult hF Z mult hzero hr_pos.le
      (by linarith : r < 5 * r) (by positivity) hZ hzStar_norm hcircle
    have hratio : (2 * r) / (5 * r - r) = (1 / 2 : ℝ) := by
      have hsub : 5 * r - r = 4 * r := by ring
      rw [hsub]
      field_simp [hr_pos.ne']
      norm_num
    rw [hratio] at hschwarz
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (∑ c ∈ Z, mult c) := by positivity
    have hmul : ‖F zStar‖ * (2 : ℝ) ^ (∑ c ∈ Z, mult c) ≤
        ‖F zStar‖ * ((5 : ℝ) ^ N * Real.exp (6 * r * Ω)) := by
      have h1 : ‖F zStar‖ * (2 : ℝ) ^ (∑ c ∈ Z, mult c) ≤
          B * (1 / 2 : ℝ) ^ (∑ c ∈ Z, mult c) * (2 : ℝ) ^ (∑ c ∈ Z, mult c) :=
        mul_le_mul_of_nonneg_right hschwarz hpow_pos.le
      have hcancel : (1 / 2 : ℝ) ^ (∑ c ∈ Z, mult c) * (2 : ℝ) ^ (∑ c ∈ Z, mult c) = 1 := by
        rw [← mul_pow]; norm_num
      have hrhs : B * (1 / 2 : ℝ) ^ (∑ c ∈ Z, mult c) * (2 : ℝ) ^ (∑ c ∈ Z, mult c) =
          ‖F zStar‖ * ((5 : ℝ) ^ N * Real.exp (6 * r * Ω)) := by
        rw [mul_assoc, hcancel, mul_one]
        dsimp only [B]; ring
      rwa [hrhs] at h1
    exact le_of_mul_le_mul_left hmul hzStar_pos

/-- **General Linear-ODE Simple-Root Power Bound** (directly via `SchneiderEngine.schwarz_interpolation_bound`). -/
theorem ode_simple_zero_count_pow_bound {lam : ℕ → ℂ} {N : ℕ} {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hode : diffOp lam N F = 0) (hne : ∃ z : ℂ, F z ≠ 0)
    {Ω r : ℝ} (hΩ0 : 0 ≤ Ω) (hr : 0 ≤ r)
    (hΩ : ∀ i < N, ‖lam i‖ ≤ Ω)
    (S : Finset ℂ) (hS : ∀ c ∈ S, ‖c‖ ≤ r) (hzero : ∀ c ∈ S, F c = 0) :
    (2 : ℝ) ^ S.card ≤ (5 : ℝ) ^ N * Real.exp (6 * r * Ω) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hN1 : 1 ≤ N := by
      by_contra hN0
      have hNeq : N = 0 := by omega
      subst hNeq
      obtain ⟨z0, hz0⟩ := hne
      exact hz0 (congrFun hode z0)
    have hcard_le : S.card ≤ 1 := by
      have hsub : S ⊆ {0} := fun c hc =>
        Finset.mem_singleton.mpr (norm_eq_zero.mp (le_antisymm (hS c hc) (norm_nonneg _)))
      exact (Finset.card_le_card hsub).trans (by simp)
    simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
    calc (2 : ℝ) ^ S.card ≤ (2 : ℝ) ^ (1 : ℕ) := pow_le_pow_right₀ (by norm_num) hcard_le
      _ ≤ (5 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ (5 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hN1
  · obtain ⟨zStar, hzStar_mem, hzStar_max, hzStar_pos⟩ :=
      exists_pos_max_on_closedBall_of_diffOp_eq_zero hF hode hne hr_pos
    have hzStar_norm : ‖zStar‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hzStar_mem
    have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖F z‖ ≤ ‖F zStar‖ :=
      fun z hz => hzStar_max z (Metric.sphere_subset_closedBall hz)
    let B : ℝ := ‖F zStar‖ * (5 : ℝ) ^ N * Real.exp (6 * r * Ω)
    have hcircle : ∀ w : ℂ, ‖w‖ = 5 * r → ‖F w‖ ≤ B := fun w hw =>
      turan_tijdeman_growth_bound hF hode hΩ0 hr_pos (norm_nonneg _) hΩ hsphere hw.le
    have hschwarz := PiTower.SchneiderEngine.schwarz_interpolation_bound hF S hzero hr_pos.le
      (by linarith : r < 5 * r) (by positivity) hS hzStar_norm hcircle
    have hratio : (2 * r) / (5 * r - r) = (1 / 2 : ℝ) := by
      have hsub : 5 * r - r = 4 * r := by ring
      rw [hsub]
      field_simp [hr_pos.ne']
      norm_num
    rw [hratio] at hschwarz
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ S.card := by positivity
    have hmul : ‖F zStar‖ * (2 : ℝ) ^ S.card ≤
        ‖F zStar‖ * ((5 : ℝ) ^ N * Real.exp (6 * r * Ω)) := by
      have h1 : ‖F zStar‖ * (2 : ℝ) ^ S.card ≤
          B * (1 / 2 : ℝ) ^ S.card * (2 : ℝ) ^ S.card :=
        mul_le_mul_of_nonneg_right hschwarz hpow_pos.le
      have hcancel : (1 / 2 : ℝ) ^ S.card * (2 : ℝ) ^ S.card = 1 := by
        rw [← mul_pow]; norm_num
      have hrhs : B * (1 / 2 : ℝ) ^ S.card * (2 : ℝ) ^ S.card =
          ‖F zStar‖ * ((5 : ℝ) ^ N * Real.exp (6 * r * Ω)) := by
        rw [mul_assoc, hcancel, mul_one]
        dsimp only [B]; ring
      rwa [hrhs] at h1
    exact le_of_mul_le_mul_left hmul hzStar_pos

/-- General linear-ODE multiplicity zero-count logarithmic bound. -/
theorem ode_mult_zero_count_log_bound {lam : ℕ → ℂ} {N : ℕ} {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hode : diffOp lam N F = 0) (hne : ∃ z : ℂ, F z ≠ 0)
    {Ω r : ℝ} (hΩ0 : 0 ≤ Ω) (hr : 0 ≤ r)
    (hΩ : ∀ i < N, ‖lam i‖ ≤ Ω)
    (Z : Finset ℂ) (mult : ℂ → ℕ)
    (hZ : ∀ c ∈ Z, ‖c‖ ≤ r)
    (hzero : ∀ c ∈ Z, ∀ j < mult c, iteratedDeriv j F c = 0) :
    ((∑ c ∈ Z, mult c : ℕ) : ℝ) ≤
      (Real.log 5 / Real.log 2) * (N : ℝ) + (6 / Real.log 2) * r * Ω :=
  nat_le_log_bound_of_two_pow_le
    (ode_mult_zero_count_pow_bound hF hode hne hΩ0 hr hΩ Z mult hZ hzero)

/-- General linear-ODE simple-root zero-count logarithmic bound. -/
theorem ode_simple_zero_count_log_bound {lam : ℕ → ℂ} {N : ℕ} {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hode : diffOp lam N F = 0) (hne : ∃ z : ℂ, F z ≠ 0)
    {Ω r : ℝ} (hΩ0 : 0 ≤ Ω) (hr : 0 ≤ r)
    (hΩ : ∀ i < N, ‖lam i‖ ≤ Ω)
    (S : Finset ℂ) (hS : ∀ c ∈ S, ‖c‖ ≤ r) (hzero : ∀ c ∈ S, F c = 0) :
    (S.card : ℝ) ≤ (Real.log 5 / Real.log 2) * (N : ℝ) + (6 / Real.log 2) * r * Ω :=
  nat_le_log_bound_of_two_pow_le
    (ode_simple_zero_count_pow_bound hF hode hne hΩ0 hr hΩ S hS hzero)

/-- General linear-ODE multiplicity zero-count explicit rational bound `(5/2) N + 9 r Ω`. -/
theorem ode_mult_zero_count_rat_bound {lam : ℕ → ℂ} {N : ℕ} {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hode : diffOp lam N F = 0) (hne : ∃ z : ℂ, F z ≠ 0)
    {Ω r : ℝ} (hΩ0 : 0 ≤ Ω) (hr : 0 ≤ r)
    (hΩ : ∀ i < N, ‖lam i‖ ≤ Ω)
    (Z : Finset ℂ) (mult : ℂ → ℕ)
    (hZ : ∀ c ∈ Z, ‖c‖ ≤ r)
    (hzero : ∀ c ∈ Z, ∀ j < mult c, iteratedDeriv j F c = 0) :
    ((∑ c ∈ Z, mult c : ℕ) : ℝ) ≤ (5 / 2 : ℝ) * (N : ℝ) + 9 * r * Ω :=
  rat_bound_of_log_bound hr hΩ0
    (ode_mult_zero_count_log_bound hF hode hne hΩ0 hr hΩ Z mult hZ hzero)

/-- General linear-ODE simple-root zero-count explicit rational bound `(5/2) N + 9 r Ω`. -/
theorem ode_simple_zero_count_rat_bound {lam : ℕ → ℂ} {N : ℕ} {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hode : diffOp lam N F = 0) (hne : ∃ z : ℂ, F z ≠ 0)
    {Ω r : ℝ} (hΩ0 : 0 ≤ Ω) (hr : 0 ≤ r)
    (hΩ : ∀ i < N, ‖lam i‖ ≤ Ω)
    (S : Finset ℂ) (hS : ∀ c ∈ S, ‖c‖ ≤ r) (hzero : ∀ c ∈ S, F c = 0) :
    (S.card : ℝ) ≤ (5 / 2 : ℝ) * (N : ℝ) + 9 * r * Ω :=
  rat_bound_of_log_bound hr hΩ0
    (ode_simple_zero_count_log_bound hF hode hne hΩ0 hr hΩ S hS hzero)

/-- Helper: if `expPoly P ω` is nonzero somewhere and `∀ j, ‖ω j‖ ≤ Ω`, then `0 ≤ Ω`. -/
theorem nonneg_of_expPoly_ne_zero {k : ℕ} {P : Fin k → ℂ[X]} {ω : Fin k → ℂ} {Ω : ℝ}
    (hne : ∃ z : ℂ, expPoly P ω z ≠ 0) (hω : ∀ j : Fin k, ‖ω j‖ ≤ Ω) : 0 ≤ Ω := by
  have hk : 0 < k := by
    by_contra hk0
    have hkeq : k = 0 := by omega
    subst hkeq
    obtain ⟨z0, hz0⟩ := hne
    exact hz0 (by simp [expPoly])
  exact (norm_nonneg _).trans (hω ⟨0, hk⟩)

/-- **Tijdeman Multiplicity Zero-Count Power Bound (Exponential Polynomials):**
for `F(z) = ∑ j : Fin k, (P j).eval z * exp (ω j * z)` nonzero somewhere, with `(P j).natDegree ≤ d j`
and `‖ω j‖ ≤ Ω`, `(2 : ℝ) ^ (∑ c ∈ Z, mult c) ≤ (5 : ℝ) ^ (∑ j, (d j + 1)) * Real.exp (6 * r * Ω)`. -/
theorem tijdeman_mult_zero_count_pow_bound {k : ℕ} {P : Fin k → ℂ[X]} {ω : Fin k → ℂ}
    (d : Fin k → ℕ) (hd : ∀ j : Fin k, (P j).natDegree ≤ d j)
    (hne : ∃ z : ℂ, expPoly P ω z ≠ 0)
    {Ω r : ℝ} (hr : 0 ≤ r) (hω : ∀ j : Fin k, ‖ω j‖ ≤ Ω)
    (Z : Finset ℂ) (mult : ℂ → ℕ)
    (hZ : ∀ c ∈ Z, ‖c‖ ≤ r)
    (hzero : ∀ c ∈ Z, ∀ j < mult c, iteratedDeriv j (expPoly P ω) c = 0) :
    (2 : ℝ) ^ (∑ c ∈ Z, mult c) ≤
      (5 : ℝ) ^ (∑ j : Fin k, (d j + 1)) * Real.exp (6 * r * Ω) := by
  have hΩ0 : 0 ≤ Ω := nonneg_of_expPoly_ne_zero hne hω
  exact ode_mult_zero_count_pow_bound (differentiable_expPoly P ω)
    (diffOp_expPoly_eq_zero P ω d hd) hne hΩ0 hr
    (fun i _ => norm_getD_expPolyOpList_le ω d hΩ0 hω i) Z mult hZ hzero

/-- **Tijdeman Multiplicity Zero-Count Bound (Headline Logarithmic Form):**
`∑ c ∈ Z, mult c ≤ (log 5 / log 2) * (∑ j, (d j + 1)) + (6 / log 2) * r * Ω`. -/
theorem tijdeman_mult_zero_count_bound {k : ℕ} {P : Fin k → ℂ[X]} {ω : Fin k → ℂ}
    (d : Fin k → ℕ) (hd : ∀ j : Fin k, (P j).natDegree ≤ d j)
    (hne : ∃ z : ℂ, expPoly P ω z ≠ 0)
    {Ω r : ℝ} (hr : 0 ≤ r) (hω : ∀ j : Fin k, ‖ω j‖ ≤ Ω)
    (Z : Finset ℂ) (mult : ℂ → ℕ)
    (hZ : ∀ c ∈ Z, ‖c‖ ≤ r)
    (hzero : ∀ c ∈ Z, ∀ j < mult c, iteratedDeriv j (expPoly P ω) c = 0) :
    ((∑ c ∈ Z, mult c : ℕ) : ℝ) ≤
      (Real.log 5 / Real.log 2) * ((∑ j : Fin k, (d j + 1) : ℕ) : ℝ) +
        (6 / Real.log 2) * r * Ω :=
  nat_le_log_bound_of_two_pow_le
    (tijdeman_mult_zero_count_pow_bound d hd hne hr hω Z mult hZ hzero)

/-- **Tijdeman Multiplicity Zero-Count Explicit Rational Bound:**
`∑ c ∈ Z, mult c ≤ (5 / 2) * (∑ j, (d j + 1)) + 9 * r * Ω`. -/
theorem tijdeman_mult_zero_count_rat_bound {k : ℕ} {P : Fin k → ℂ[X]} {ω : Fin k → ℂ}
    (d : Fin k → ℕ) (hd : ∀ j : Fin k, (P j).natDegree ≤ d j)
    (hne : ∃ z : ℂ, expPoly P ω z ≠ 0)
    {Ω r : ℝ} (hr : 0 ≤ r) (hω : ∀ j : Fin k, ‖ω j‖ ≤ Ω)
    (Z : Finset ℂ) (mult : ℂ → ℕ)
    (hZ : ∀ c ∈ Z, ‖c‖ ≤ r)
    (hzero : ∀ c ∈ Z, ∀ j < mult c, iteratedDeriv j (expPoly P ω) c = 0) :
    ((∑ c ∈ Z, mult c : ℕ) : ℝ) ≤
      (5 / 2 : ℝ) * ((∑ j : Fin k, (d j + 1) : ℕ) : ℝ) + 9 * r * Ω :=
  rat_bound_of_log_bound hr (nonneg_of_expPoly_ne_zero hne hω)
    (tijdeman_mult_zero_count_bound d hd hne hr hω Z mult hZ hzero)

/-- **Tijdeman Simple-Root Zero-Count Power Bound (Exponential Polynomials):**
`(2 : ℝ) ^ S.card ≤ (5 : ℝ) ^ (∑ j, (d j + 1)) * Real.exp (6 * r * Ω)`. -/
theorem tijdeman_simple_zero_count_pow_bound {k : ℕ} {P : Fin k → ℂ[X]} {ω : Fin k → ℂ}
    (d : Fin k → ℕ) (hd : ∀ j : Fin k, (P j).natDegree ≤ d j)
    (hne : ∃ z : ℂ, expPoly P ω z ≠ 0)
    {Ω r : ℝ} (hr : 0 ≤ r) (hω : ∀ j : Fin k, ‖ω j‖ ≤ Ω)
    (S : Finset ℂ) (hS : ∀ c ∈ S, ‖c‖ ≤ r) (hzero : ∀ c ∈ S, expPoly P ω c = 0) :
    (2 : ℝ) ^ S.card ≤ (5 : ℝ) ^ (∑ j : Fin k, (d j + 1)) * Real.exp (6 * r * Ω) := by
  have hΩ0 : 0 ≤ Ω := nonneg_of_expPoly_ne_zero hne hω
  exact ode_simple_zero_count_pow_bound (differentiable_expPoly P ω)
    (diffOp_expPoly_eq_zero P ω d hd) hne hΩ0 hr
    (fun i _ => norm_getD_expPolyOpList_le ω d hΩ0 hω i) S hS hzero

/-- **Tijdeman Simple-Root Zero-Count Bound (Headline Logarithmic Form):**
`S.card ≤ (log 5 / log 2) * (∑ j, (d j + 1)) + (6 / log 2) * r * Ω`. -/
theorem tijdeman_simple_zero_count_bound {k : ℕ} {P : Fin k → ℂ[X]} {ω : Fin k → ℂ}
    (d : Fin k → ℕ) (hd : ∀ j : Fin k, (P j).natDegree ≤ d j)
    (hne : ∃ z : ℂ, expPoly P ω z ≠ 0)
    {Ω r : ℝ} (hr : 0 ≤ r) (hω : ∀ j : Fin k, ‖ω j‖ ≤ Ω)
    (S : Finset ℂ) (hS : ∀ c ∈ S, ‖c‖ ≤ r) (hzero : ∀ c ∈ S, expPoly P ω c = 0) :
    (S.card : ℝ) ≤
      (Real.log 5 / Real.log 2) * ((∑ j : Fin k, (d j + 1) : ℕ) : ℝ) +
        (6 / Real.log 2) * r * Ω :=
  nat_le_log_bound_of_two_pow_le
    (tijdeman_simple_zero_count_pow_bound d hd hne hr hω S hS hzero)

/-- **Tijdeman Simple-Root Zero-Count Explicit Rational Bound:**
`S.card ≤ (5 / 2) * (∑ j, (d j + 1)) + 9 * r * Ω`. -/
theorem tijdeman_simple_zero_count_rat_bound {k : ℕ} {P : Fin k → ℂ[X]} {ω : Fin k → ℂ}
    (d : Fin k → ℕ) (hd : ∀ j : Fin k, (P j).natDegree ≤ d j)
    (hne : ∃ z : ℂ, expPoly P ω z ≠ 0)
    {Ω r : ℝ} (hr : 0 ≤ r) (hω : ∀ j : Fin k, ‖ω j‖ ≤ Ω)
    (S : Finset ℂ) (hS : ∀ c ∈ S, ‖c‖ ≤ r) (hzero : ∀ c ∈ S, expPoly P ω c = 0) :
    (S.card : ℝ) ≤
      (5 / 2 : ℝ) * ((∑ j : Fin k, (d j + 1) : ℕ) : ℝ) + 9 * r * Ω :=
  rat_bound_of_log_bound hr (nonneg_of_expPoly_ne_zero hne hω)
    (tijdeman_simple_zero_count_bound d hd hne hr hω S hS hzero)

/-- Canonical `natDegree` specialization of Tijdeman's simple-root zero estimate
(`N = ∑ j, ((P j).natDegree + 1)`). -/
theorem tijdeman_simple_zero_count_natDegree_bound {k : ℕ} {P : Fin k → ℂ[X]} {ω : Fin k → ℂ}
    (hne : ∃ z : ℂ, expPoly P ω z ≠ 0)
    {Ω r : ℝ} (hr : 0 ≤ r) (hω : ∀ j : Fin k, ‖ω j‖ ≤ Ω)
    (S : Finset ℂ) (hS : ∀ c ∈ S, ‖c‖ ≤ r) (hzero : ∀ c ∈ S, expPoly P ω c = 0) :
    (S.card : ℝ) ≤
      (Real.log 5 / Real.log 2) * ((∑ j : Fin k, ((P j).natDegree + 1) : ℕ) : ℝ) +
        (6 / Real.log 2) * r * Ω :=
  tijdeman_simple_zero_count_bound (fun j => (P j).natDegree) (fun _ => le_rfl) hne hr hω S hS hzero

/-- Canonical `natDegree` specialization of Tijdeman's multiplicity zero estimate
(`N = ∑ j, ((P j).natDegree + 1)`). -/
theorem tijdeman_mult_zero_count_natDegree_bound {k : ℕ} {P : Fin k → ℂ[X]} {ω : Fin k → ℂ}
    (hne : ∃ z : ℂ, expPoly P ω z ≠ 0)
    {Ω r : ℝ} (hr : 0 ≤ r) (hω : ∀ j : Fin k, ‖ω j‖ ≤ Ω)
    (Z : Finset ℂ) (mult : ℂ → ℕ)
    (hZ : ∀ c ∈ Z, ‖c‖ ≤ r)
    (hzero : ∀ c ∈ Z, ∀ j < mult c, iteratedDeriv j (expPoly P ω) c = 0) :
    ((∑ c ∈ Z, mult c : ℕ) : ℝ) ≤
      (Real.log 5 / Real.log 2) * ((∑ j : Fin k, ((P j).natDegree + 1) : ℕ) : ℝ) +
        (6 / Real.log 2) * r * Ω :=
  tijdeman_mult_zero_count_bound (fun j => (P j).natDegree) (fun _ => le_rfl) hne hr hω Z mult hZ hzero

/-- Uniform degree-bound specialization (`∀ j, (P j).natDegree ≤ D`, so `N = k * (D + 1)`),
tailored for small transcendence degree (`trdeg ≥ 2`) and Five Exponentials applications. -/
theorem tijdeman_mult_zero_count_uniform_bound {k D : ℕ} {P : Fin k → ℂ[X]} {ω : Fin k → ℂ}
    (hD : ∀ j : Fin k, (P j).natDegree ≤ D) (hne : ∃ z : ℂ, expPoly P ω z ≠ 0)
    {Ω r : ℝ} (hr : 0 ≤ r) (hω : ∀ j : Fin k, ‖ω j‖ ≤ Ω)
    (Z : Finset ℂ) (mult : ℂ → ℕ)
    (hZ : ∀ c ∈ Z, ‖c‖ ≤ r)
    (hzero : ∀ c ∈ Z, ∀ j < mult c, iteratedDeriv j (expPoly P ω) c = 0) :
    ((∑ c ∈ Z, mult c : ℕ) : ℝ) ≤
      (5 / 2 : ℝ) * ((k * (D + 1) : ℕ) : ℝ) + 9 * r * Ω := by
  have h := tijdeman_mult_zero_count_rat_bound (fun _ => D) hD hne hr hω Z mult hZ hzero
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h

/-- Uniform degree-bound simple-root specialization (`N = k * (D + 1)`). -/
theorem tijdeman_simple_zero_count_uniform_bound {k D : ℕ} {P : Fin k → ℂ[X]} {ω : Fin k → ℂ}
    (hD : ∀ j : Fin k, (P j).natDegree ≤ D) (hne : ∃ z : ℂ, expPoly P ω z ≠ 0)
    {Ω r : ℝ} (hr : 0 ≤ r) (hω : ∀ j : Fin k, ‖ω j‖ ≤ Ω)
    (S : Finset ℂ) (hS : ∀ c ∈ S, ‖c‖ ≤ r) (hzero : ∀ c ∈ S, expPoly P ω c = 0) :
    (S.card : ℝ) ≤ (5 / 2 : ℝ) * ((k * (D + 1) : ℕ) : ℝ) + 9 * r * Ω := by
  have h := tijdeman_simple_zero_count_rat_bound (fun _ => D) hD hne hr hω S hS hzero
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h

/-- Pure exponential-sum specialization `∑ j : Fin k, c j * exp (ω j * z)` (`D = 0, N = k`). -/
theorem tijdeman_pure_exp_sum_zero_count_bound {k : ℕ} {c ω : Fin k → ℂ}
    (hne : ∃ z : ℂ, (∑ j : Fin k, c j * Complex.exp (ω j * z)) ≠ 0)
    {Ω r : ℝ} (hr : 0 ≤ r) (hω : ∀ j : Fin k, ‖ω j‖ ≤ Ω)
    (S : Finset ℂ) (hS : ∀ z ∈ S, ‖z‖ ≤ r)
    (hzero : ∀ z ∈ S, (∑ j : Fin k, c j * Complex.exp (ω j * z)) = 0) :
    (S.card : ℝ) ≤ (5 / 2 : ℝ) * (k : ℝ) + 9 * r * Ω := by
  have heq : expPoly (fun j => Polynomial.C (c j)) ω =
      fun z => ∑ j : Fin k, c j * Complex.exp (ω j * z) := by
    funext z; simp [expPoly]
  have h := tijdeman_simple_zero_count_uniform_bound (D := 0)
    (P := fun j => Polynomial.C (c j)) (ω := ω)
    (fun j => by simp) (by simpa [heq] using hne) hr hω S hS (by simpa [heq] using hzero)
  simpa using h

/-- Injective-frequency multiplicity Tijdeman bound: automatically discharges `F ≢ 0` from
`Function.Injective ω` and `∃ j, P j ≠ 0`. -/
theorem tijdeman_mult_zero_count_of_injective {k : ℕ} {P : Fin k → ℂ[X]} {ω : Fin k → ℂ}
    (d : Fin k → ℕ) (hd : ∀ j : Fin k, (P j).natDegree ≤ d j)
    (hω_inj : Function.Injective ω) (hP_ne : ∃ j : Fin k, P j ≠ 0)
    {Ω r : ℝ} (hr : 0 ≤ r) (hω : ∀ j : Fin k, ‖ω j‖ ≤ Ω)
    (Z : Finset ℂ) (mult : ℂ → ℕ)
    (hZ : ∀ c ∈ Z, ‖c‖ ≤ r)
    (hzero : ∀ c ∈ Z, ∀ j < mult c, iteratedDeriv j (expPoly P ω) c = 0) :
    ((∑ c ∈ Z, mult c : ℕ) : ℝ) ≤
      (Real.log 5 / Real.log 2) * ((∑ j : Fin k, (d j + 1) : ℕ) : ℝ) +
        (6 / Real.log 2) * r * Ω :=
  tijdeman_mult_zero_count_bound d hd (expPoly_ne_zero_of_injective hω_inj hP_ne) hr hω Z mult
    hZ hzero

/-- Injective-frequency simple-root Tijdeman bound. -/
theorem tijdeman_simple_zero_count_of_injective {k : ℕ} {P : Fin k → ℂ[X]} {ω : Fin k → ℂ}
    (d : Fin k → ℕ) (hd : ∀ j : Fin k, (P j).natDegree ≤ d j)
    (hω_inj : Function.Injective ω) (hP_ne : ∃ j : Fin k, P j ≠ 0)
    {Ω r : ℝ} (hr : 0 ≤ r) (hω : ∀ j : Fin k, ‖ω j‖ ≤ Ω)
    (S : Finset ℂ) (hS : ∀ c ∈ S, ‖c‖ ≤ r) (hzero : ∀ c ∈ S, expPoly P ω c = 0) :
    (S.card : ℝ) ≤
      (Real.log 5 / Real.log 2) * ((∑ j : Fin k, (d j + 1) : ℕ) : ℝ) +
        (6 / Real.log 2) * r * Ω :=
  tijdeman_simple_zero_count_bound d hd (expPoly_ne_zero_of_injective hω_inj hP_ne) hr hω S hS hzero

/-- Arbitrary `[Fintype ι]` multiplicity Tijdeman bound (directly usable on product grids
`Fin L₀ × Fin L₁` without reindexing). -/
theorem tijdeman_fintype_mult_zero_count_bound {ι : Type*} [Fintype ι]
    (P : ι → ℂ[X]) (ω : ι → ℂ) (d : ι → ℕ) (hd : ∀ i : ι, (P i).natDegree ≤ d i)
    (hne : ∃ z : ℂ, (∑ i : ι, (P i).eval z * Complex.exp (ω i * z)) ≠ 0)
    {Ω r : ℝ} (hr : 0 ≤ r) (hω : ∀ i : ι, ‖ω i‖ ≤ Ω)
    (Z : Finset ℂ) (mult : ℂ → ℕ)
    (hZ : ∀ c ∈ Z, ‖c‖ ≤ r)
    (hzero : ∀ c ∈ Z, ∀ j < mult c,
      iteratedDeriv j (fun z => ∑ i : ι, (P i).eval z * Complex.exp (ω i * z)) c = 0) :
    ((∑ c ∈ Z, mult c : ℕ) : ℝ) ≤
      (Real.log 5 / Real.log 2) * ((∑ i : ι, (d i + 1) : ℕ) : ℝ) +
        (6 / Real.log 2) * r * Ω := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hfun : expPoly (P ∘ e) (ω ∘ e) = fun z => ∑ i : ι, (P i).eval z * Complex.exp (ω i * z) := by
    funext z
    unfold expPoly
    exact Equiv.sum_comp e (fun i => (P i).eval z * Complex.exp (ω i * z))
  have hsum_d : ∑ j : Fin (Fintype.card ι), ((d ∘ e) j + 1) = ∑ i : ι, (d i + 1) :=
    Equiv.sum_comp e (fun i => d i + 1)
  have h := tijdeman_mult_zero_count_bound (P := P ∘ e) (ω := ω ∘ e) (d ∘ e)
    (fun j => hd (e j)) (by simpa [hfun] using hne) hr (fun j => hω (e j))
    Z mult hZ (by simpa [hfun] using hzero)
  rwa [hsum_d] at h

/-- Arbitrary `[Fintype ι]` simple-root Tijdeman bound. -/
theorem tijdeman_fintype_simple_zero_count_bound {ι : Type*} [Fintype ι]
    (P : ι → ℂ[X]) (ω : ι → ℂ) (d : ι → ℕ) (hd : ∀ i : ι, (P i).natDegree ≤ d i)
    (hne : ∃ z : ℂ, (∑ i : ι, (P i).eval z * Complex.exp (ω i * z)) ≠ 0)
    {Ω r : ℝ} (hr : 0 ≤ r) (hω : ∀ i : ι, ‖ω i‖ ≤ Ω)
    (S : Finset ℂ) (hS : ∀ c ∈ S, ‖c‖ ≤ r)
    (hzero : ∀ c ∈ S, (∑ i : ι, (P i).eval c * Complex.exp (ω i * c)) = 0) :
    (S.card : ℝ) ≤
      (Real.log 5 / Real.log 2) * ((∑ i : ι, (d i + 1) : ℕ) : ℝ) +
        (6 / Real.log 2) * r * Ω := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hfun : expPoly (P ∘ e) (ω ∘ e) = fun z => ∑ i : ι, (P i).eval z * Complex.exp (ω i * z) := by
    funext z
    unfold expPoly
    exact Equiv.sum_comp e (fun i => (P i).eval z * Complex.exp (ω i * z))
  have hsum_d : ∑ j : Fin (Fintype.card ι), ((d ∘ e) j + 1) = ∑ i : ι, (d i + 1) :=
    Equiv.sum_comp e (fun i => d i + 1)
  have h := tijdeman_simple_zero_count_bound (P := P ∘ e) (ω := ω ∘ e) (d ∘ e)
    (fun j => hd (e j)) (by simpa [hfun] using hne) hr (fun j => hω (e j))
    S hS (by simpa [hfun] using hzero)
  rwa [hsum_d] at h

/-! ## Section 6: Concrete Checks & O3 Necessity / Wall-3 Contrast Witnesses -/

/-- Concrete Tijdeman zero-count sanity check for `F(z) = exp z - 1` (`N = 2, r = 1, Ω = 1`). -/
theorem concrete_tijdeman_exp_sub_one_bound (S : Finset ℂ)
    (hS : ∀ c ∈ S, ‖c‖ ≤ 1) (hzero : ∀ c ∈ S, Complex.exp c - 1 = 0) :
    (S.card : ℝ) ≤ 14 := by
  let P : Fin 2 → ℂ[X] := ![1, -1]
  let ω : Fin 2 → ℂ := ![1, 0]
  have hF : ∀ z : ℂ, expPoly P ω z = Complex.exp z - 1 := by
    intro z
    simp [expPoly, P, ω, Fin.sum_univ_two, sub_eq_add_neg]
  have hne : ∃ z : ℂ, expPoly P ω z ≠ 0 := by
    refine ⟨1, ?_⟩
    rw [hF]
    intro h0
    have h1 : Complex.exp 1 = 1 := sub_eq_zero.mp h0
    have hre : Real.exp 1 = 1 := by
      have h1' : ((Real.exp 1 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
        simpa [Complex.ofReal_exp] using h1
      exact Complex.ofReal_injective h1'
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have h := tijdeman_simple_zero_count_uniform_bound (D := 0) (P := P) (ω := ω)
    (fun j => by fin_cases j <;> simp [P])
    hne (r := 1) (Ω := 1) zero_le_one
    (fun j => by fin_cases j <;> simp [ω])
    S hS (fun c hc => by rw [hF]; exact hzero c hc)
  norm_num at h ⊢
  linarith

/-- Iterated exponential test function `G(z) = exp(exp z) - 1` illustrating Wall 3. -/
noncomputable def iterExpMinusOne (z : ℂ) : ℂ :=
  Complex.exp (Complex.exp z) - 1

/-- Explicit family of zeros `z_m = log (2 π m) + (π / 2) i` (`m ≥ 1`) of `exp(exp z) - 1`. -/
noncomputable def iterExpZero (m : ℕ) : ℂ :=
  ((Real.log (2 * Real.pi * (m : ℝ)) : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I

theorem iterExpMinusOne_ne_zero_at_zero : iterExpMinusOne 0 ≠ 0 := by
  unfold iterExpMinusOne
  intro h0
  have h1 : Complex.exp (Complex.exp 0) = 1 := sub_eq_zero.mp h0
  rw [Complex.exp_zero] at h1
  have hre : Real.exp 1 = 1 := by
    have h1' : ((Real.exp 1 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      simpa [Complex.ofReal_exp] using h1
    exact Complex.ofReal_injective h1'
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

theorem iterExpMinusOne_apply_iterExpZero {m : ℕ} (hm : 1 ≤ m) :
    iterExpMinusOne (iterExpZero m) = 0 := by
  unfold iterExpMinusOne iterExpZero
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2pm_pos : 0 < 2 * Real.pi * (m : ℝ) := by positivity [Real.pi_pos]
  have hinner : Complex.exp (((Real.log (2 * Real.pi * (m : ℝ)) : ℝ) : ℂ) +
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
      ((m : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log h2pm_pos]
    have hpi : ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) / 2 * Complex.I := by
      push_cast; ring
    rw [hpi, Complex.exp_pi_div_two_mul_I]
    push_cast
    ring
  rw [hinner, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, sub_self]

theorem iterExpZero_injOn : Set.InjOn iterExpZero {m : ℕ | 1 ≤ m} := by
  intro m₁ hm₁ m₂ hm₂ heq
  have hre := congrArg Complex.re heq
  simp only [iterExpZero, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at hre
  have hpos₁ : 0 < 2 * Real.pi * (m₁ : ℝ) := by
    have hm₁' : 1 ≤ m₁ := hm₁
    have : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity [Real.pi_pos]
  have hpos₂ : 0 < 2 * Real.pi * (m₂ : ℝ) := by
    have hm₂' : 1 ≤ m₂ := hm₂
    have : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity [Real.pi_pos]
  have hexp := congrArg Real.exp hre
  rw [Real.exp_log hpos₁, Real.exp_log hpos₂] at hexp
  have hm_eq : (m₁ : ℝ) = (m₂ : ℝ) :=
    mul_left_cancel₀ (mul_pos two_pos Real.pi_pos).ne' hexp
  exact Nat.cast_injective hm_eq

/-- **O3 Wall-3 Contrast Witness (`exp(exp z) - 1` Has Exponentially Many Zeros in `‖z‖ ≤ R`):**
for every radius `R : ℝ`, `exp(exp z) - 1` admits `⌊exp (R - 2) / (2 π)⌋` distinct zeros inside
the closed disc `‖z‖ ≤ R`. -/
theorem o3_iterated_exp_exponential_zero_count (R : ℝ) :
    ∃ S : Finset ℂ,
      S.card = Nat.floor (Real.exp (R - 2) / (2 * Real.pi)) ∧
      (∀ z ∈ S, ‖z‖ ≤ R ∧ iterExpMinusOne z = 0) := by
  classical
  let M : ℕ := Nat.floor (Real.exp (R - 2) / (2 * Real.pi))
  let S : Finset ℂ := (Finset.Icc 1 M).image iterExpZero
  refine ⟨S, ?_, ?_⟩
  · have hinj : Set.InjOn iterExpZero (Finset.Icc 1 M : Set ℕ) :=
      iterExpZero_injOn.mono fun m hm => (Finset.mem_Icc.mp hm).1
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  · intro z hz
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
    refine ⟨?_, iterExpMinusOne_apply_iterExpZero hm1⟩
    have h2pm_ge1 : (1 : ℝ) ≤ 2 * Real.pi * (m : ℝ) := by
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      nlinarith [Real.pi_gt_three]
    have hlog_nonneg : 0 ≤ Real.log (2 * Real.pi * (m : ℝ)) := Real.log_nonneg h2pm_ge1
    have h2pm_le : 2 * Real.pi * (m : ℝ) ≤ Real.exp (R - 2) := by
      have hm_le : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmM
      have hM_le : (M : ℝ) ≤ Real.exp (R - 2) / (2 * Real.pi) :=
        Nat.floor_le (by positivity [Real.pi_pos])
      have h1 : (m : ℝ) ≤ Real.exp (R - 2) / (2 * Real.pi) := hm_le.trans hM_le
      have h2 := (le_div_iff₀ (mul_pos two_pos Real.pi_pos)).mp h1
      linarith
    have hlog_le : Real.log (2 * Real.pi * (m : ℝ)) ≤ R - 2 := by
      have hpos : 0 < 2 * Real.pi * (m : ℝ) := by linarith
      calc Real.log (2 * Real.pi * (m : ℝ))
          ≤ Real.log (Real.exp (R - 2)) := Real.log_le_log hpos h2pm_le
        _ = R - 2 := Real.log_exp (R - 2)
    have hnorm_le : ‖iterExpZero m‖ ≤ Real.log (2 * Real.pi * (m : ℝ)) + Real.pi / 2 := by
      unfold iterExpZero
      calc ‖((Real.log (2 * Real.pi * (m : ℝ)) : ℝ) : ℂ) +
              ((Real.pi / 2 : ℝ) : ℂ) * Complex.I‖
          ≤ ‖((Real.log (2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)‖ +
              ‖((Real.pi / 2 : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = Real.log (2 * Real.pi * (m : ℝ)) + Real.pi / 2 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nonneg,
              norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
              abs_of_nonneg (by positivity [Real.pi_pos])]
    linarith [Real.pi_lt_four]

/-- **O3 Wall-3 No Linear-in-`R` Zero Estimate for `exp(exp z) - 1`:**
for EVERY linear bound `A + B * R`, there exists `R ≥ 4` and a `Finset ℂ` of distinct zeros of
`exp(exp z) - 1` in `‖z‖ ≤ R` whose cardinality strictly exceeds `A + B * R`. -/
theorem o3_iterated_exp_beats_every_linear_bound (A B : ℝ) :
    ∃ R : ℝ, 4 ≤ R ∧ ∃ S : Finset ℂ,
      (∀ z ∈ S, ‖z‖ ≤ R ∧ iterExpMinusOne z = 0) ∧ A + B * R < (S.card : ℝ) := by
  let x : ℝ := max 2 (2 * (8 * (|A| + 2 * |B| + 2) + 8 * |B| + 1))
  have hx2 : 2 ≤ x := le_max_left _ _
  have hx0 : 0 ≤ x := by linarith
  let R : ℝ := x + 2
  have hR4 : 4 ≤ R := by dsimp only [R]; linarith
  obtain ⟨S, hScard, hSzeros⟩ := o3_iterated_exp_exponential_zero_count R
  refine ⟨R, hR4, S, hSzeros, ?_⟩
  have hfloor : Real.exp x / (2 * Real.pi) - 1 < (S.card : ℝ) := by
    rw [hScard]
    have hRx : R - 2 = x := by dsimp only [R]; ring
    rw [hRx]
    exact Nat.sub_one_lt_floor _
  have hexp_sq : x ^ 2 / 2 ≤ Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg hx0 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_one, Nat.cast_mul, pow_zero, pow_one,
      div_one] at hsum
    linarith
  have h2pi_lt : 2 * Real.pi < 8 := by linarith [Real.pi_lt_four]
  have hdiv : x ^ 2 / 16 < Real.exp x / (2 * Real.pi) := by
    have hpos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    have h1 : x ^ 2 / 16 < (x ^ 2 / 2) / (2 * Real.pi) := by
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 16) hpos]
      have hx_pos : 0 < x ^ 2 := by positivity
      nlinarith
    exact lt_of_lt_of_le h1 (div_le_div_of_nonneg_right hexp_sq hpos.le)
  have hAB_le : A + B * R + 1 ≤ (|A| + 2 * |B| + 2) + |B| * x := by
    have hA : A ≤ |A| := le_abs_self A
    have hB : B * R ≤ |B| * R := by
      calc B * R ≤ |B * R| := le_abs_self _
        _ = |B| * |R| := abs_mul B R
        _ = |B| * R := by rw [abs_of_pos (by linarith : 0 < R)]
    dsimp only [R] at hB ⊢
    linarith
  have hx_big : 2 * (8 * (|A| + 2 * |B| + 2) + 8 * |B| + 1) ≤ x := le_max_right _ _
  have hquad : (|A| + 2 * |B| + 2) + |B| * x ≤ x ^ 2 / 16 := by
    have hlin : 16 * ((|A| + 2 * |B| + 2) + |B| * x) ≤ x * x := by
      have h1 : 16 * (|A| + 2 * |B| + 2) + 16 * |B| ≤ x := by linarith
      have h2 : |A| + 2 * |B| + 2 ≥ 0 := by positivity
      have h3 : |B| ≥ 0 := abs_nonneg B
      nlinarith
    nlinarith
  linarith

/-- **O3 Hypothesis Necessity (`F ≢ 0`):**
without the non-vanishing hypothesis `∃ z, expPoly P ω z ≠ 0`, the zero exponential polynomial
(`k = 1, P = 0, ω = 0`) vanishes on arbitrarily large finite sets in `‖z‖ ≤ r` for any `r > 0`. -/
theorem o3_nonzero_hypothesis_necessary {r : ℝ} (hr : 0 < r) (B : ℝ) :
    ∃ (P : Fin 1 → ℂ[X]) (ω : Fin 1 → ℂ) (S : Finset ℂ),
      (∀ j : Fin 1, (P j).natDegree ≤ 0) ∧
      (∀ j : Fin 1, ‖ω j‖ ≤ (0 : ℝ)) ∧
      (∀ c ∈ S, ‖c‖ ≤ r ∧ expPoly P ω c = 0) ∧
      B < (S.card : ℝ) := by
  classical
  let K : ℕ := Nat.floor (max 0 B) + 1
  let f : ℕ → ℂ := fun n => (((n : ℝ) / (K : ℝ) * r : ℝ) : ℂ)
  let S : Finset ℂ := (Finset.range K).image f
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hinj : Function.Injective f := by
    intro a b hab
    have hre := congrArg Complex.re hab
    simp only [f, Complex.ofReal_re] at hre
    have h1 : (a : ℝ) / (K : ℝ) = (b : ℝ) / (K : ℝ) := mul_right_cancel₀ hr.ne' hre
    have h2 : (a : ℝ) = (b : ℝ) := (div_left_inj₀ hK_pos.ne').mp h1
    exact Nat.cast_injective h2
  refine ⟨fun _ => 0, fun _ => 0, S, fun _ => by simp, fun _ => by simp, ?_, ?_⟩
  · intro c hc
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hc
    have hn_le : (n : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_range.mp hn).le
    have hnonneg : 0 ≤ (n : ℝ) / (K : ℝ) * r := by positivity
    refine ⟨?_, by simp [expPoly]⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hdiv_le : (n : ℝ) / (K : ℝ) ≤ 1 := (div_le_one hK_pos).mpr hn_le
    nlinarith
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hfloor := Nat.lt_floor_add_one (max 0 B)
    have hB : B ≤ max 0 B := le_max_right 0 B
    have hK_cast : (K : ℝ) = (Nat.floor (max 0 B) : ℝ) + 1 := by
      dsimp only [K]; push_cast; rfl
    linarith

/-- **O3 Hypothesis Necessity (`r * Ω` Term):**
for every `Ω > 0` and `r ≥ 0`, the nonzero exponential polynomial
`F(z) = exp(i Ω z) - exp(-i Ω z) = 2 i sin(Ω z)` has `k = 2, N = 2, ∀ j, ‖ω j‖ ≤ Ω`, and
admits `2 * ⌊Ω * r / π⌋ + 1` distinct zeros inside `‖z‖ ≤ r`. -/
theorem o3_omega_term_necessary {Ω r : ℝ} (hΩ : 0 < Ω) (hr : 0 ≤ r) :
    ∃ (P : Fin 2 → ℂ[X]) (ω : Fin 2 → ℂ) (S : Finset ℂ),
      (∀ j : Fin 2, (P j).natDegree ≤ 0) ∧
      (∀ j : Fin 2, ‖ω j‖ ≤ Ω) ∧
      (∃ z : ℂ, expPoly P ω z ≠ 0) ∧
      S.card = 2 * Nat.floor (Ω * r / Real.pi) + 1 ∧
      (∀ c ∈ S, ‖c‖ ≤ r ∧ expPoly P ω c = 0) := by
  classical
  let P : Fin 2 → ℂ[X] := ![1, -1]
  let ω : Fin 2 → ℂ := ![(Ω : ℂ) * Complex.I, -((Ω : ℂ) * Complex.I)]
  let K : ℕ := Nat.floor (Ω * r / Real.pi)
  let pts : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let phi : ℤ → ℂ := fun m => (((m : ℝ) * Real.pi / Ω : ℝ) : ℂ)
  let S : Finset ℂ := pts.image phi
  have hF : ∀ z : ℂ, expPoly P ω z =
      Complex.exp ((Ω : ℂ) * Complex.I * z) - Complex.exp (-((Ω : ℂ) * Complex.I) * z) := by
    intro z
    simp [expPoly, P, ω, Fin.sum_univ_two, sub_eq_add_neg]
  have hinj : Function.Injective phi := by
    intro a b hab
    have hre := congrArg Complex.re hab
    simp only [phi, Complex.ofReal_re] at hre
    have h1 : (a : ℝ) * Real.pi = (b : ℝ) * Real.pi := (div_left_inj₀ hΩ.ne').mp hre
    have h2 : (a : ℝ) = (b : ℝ) := mul_right_cancel₀ Real.pi_pos.ne' h1
    exact Int.cast_injective h2
  refine ⟨P, ω, S, fun j => by fin_cases j <;> simp [P], ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;>
      simp [ω, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, abs_of_pos hΩ]
  · refine ⟨((Real.pi / (2 * Ω) : ℝ) : ℂ), ?_⟩
    rw [hF]
    have hpos_arg : (Ω : ℂ) * Complex.I * ((Real.pi / (2 * Ω) : ℝ) : ℂ) =
        (Real.pi : ℂ) / 2 * Complex.I := by
      push_cast
      field_simp [show (Ω : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr hΩ.ne']
    have hneg_arg : -((Ω : ℂ) * Complex.I) * ((Real.pi / (2 * Ω) : ℝ) : ℂ) =
        -((Real.pi : ℂ) / 2 * Complex.I) := by
      rw [neg_mul, hpos_arg]
    rw [hpos_arg, hneg_arg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
    intro h0
    have h2I : (2 : ℂ) * Complex.I = 0 := by
      calc (2 : ℂ) * Complex.I = Complex.I - Complex.I⁻¹ := by
            rw [Complex.inv_I]; ring
        _ = 0 := h0
    have := congrArg Complex.im h2I
    norm_num at this
  · rw [Finset.card_image_of_injective _ hinj, Int.card_Icc]
    omega
  · intro c hc
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hc
    have hm_bounds := Finset.mem_Icc.mp hm
    have habs_m : |(m : ℝ)| ≤ (K : ℝ) := by
      rw [abs_le]
      exact ⟨by exact_mod_cast hm_bounds.1, by exact_mod_cast hm_bounds.2⟩
    have hK_le : (K : ℝ) ≤ Ω * r / Real.pi := Nat.floor_le (by positivity [Real.pi_pos])
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos Real.pi_pos,
        abs_of_pos hΩ, div_le_iff₀ hΩ]
      have h1 : |(m : ℝ)| ≤ Ω * r / Real.pi := habs_m.trans hK_le
      have h2 := (le_div_iff₀ Real.pi_pos).mp h1
      linarith
    · rw [hF]
      have harg : (Ω : ℂ) * Complex.I * phi m = ((m : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
        dsimp only [phi]
        push_cast
        field_simp [show (Ω : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr hΩ.ne']
      have hneg_arg : -((Ω : ℂ) * Complex.I) * phi m =
          -(((m : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I)) := by
        rw [neg_mul, harg]
      rw [harg, hneg_arg, sub_eq_zero]
      have hdiff : Complex.exp (((m : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I)) *
          Complex.exp (((m : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I)) = 1 := by
        rw [← Complex.exp_add]
        have h2 : ((m : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) +
            ((m : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) =
            ((m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
        rw [h2, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
      rw [Complex.exp_neg]
      exact eq_inv_of_mul_eq_one_left hdiff

/-- **O3 Corollary (`r * Ω` Term Cannot Be Dropped):**
no bound depending only on `N` can hold for nonzero exponential polynomials even at fixed `N = 2`. -/
theorem o3_no_omega_free_bound (C : ℝ) :
    ∃ (Ω r : ℝ) (P : Fin 2 → ℂ[X]) (ω : Fin 2 → ℂ) (S : Finset ℂ),
      0 < Ω ∧ 0 < r ∧
      (∀ j : Fin 2, (P j).natDegree ≤ 0) ∧
      (∀ j : Fin 2, ‖ω j‖ ≤ Ω) ∧
      (∃ z : ℂ, expPoly P ω z ≠ 0) ∧
      (∀ c ∈ S, ‖c‖ ≤ r ∧ expPoly P ω c = 0) ∧
      C < (S.card : ℝ) := by
  let Ω : ℝ := max 1 (Real.pi * (max 0 C + 1))
  have hΩ_pos : 0 < Ω := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨P, ω, S, hdeg, hω, hne, hcard, hzeros⟩ := o3_omega_term_necessary hΩ_pos zero_le_one
  refine ⟨Ω, 1, P, ω, S, hΩ_pos, zero_lt_one, hdeg, hω, hne, hzeros, ?_⟩
  have hdiv : max 0 C + 1 ≤ Ω * 1 / Real.pi := by
    rw [mul_one, le_div_iff₀ Real.pi_pos]
    calc (max 0 C + 1) * Real.pi = Real.pi * (max 0 C + 1) := mul_comm _ _
      _ ≤ Ω := le_max_right _ _
  have hfloor : max 0 C < (Nat.floor (Ω * 1 / Real.pi) : ℝ) := by
    have := Nat.lt_floor_add_one (Ω * 1 / Real.pi)
    linarith
  have hC : C ≤ max 0 C := le_max_right 0 C
  have hcard_cast : (S.card : ℝ) = 2 * (Nat.floor (Ω * 1 / Real.pi) : ℝ) + 1 := by
    rw [hcard]; push_cast; rfl
  have h0 : 0 ≤ max 0 C := le_max_left 0 C
  linarith

end PiTower.TijdemanZeroEstimate
