import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8NfEFunAlgebra
import PiTower.Verified.Round8NfMonomialAndBaseChange
import PiTower.Verified.Round8ShidlovskiiLemma

/-
# Wave 38, leaf A1: analytic bridges for strict `E`-functions over a number field

- `entire_quotient_algebraic_rational` (port of the Strike 8 Gate 1 probe `AlgMero.lean`): a
  quotient of entire functions that is algebraic over `ℂ[z]` is a rational function. Removable
  singularities at the zeros of the denominator, then Liouville with polynomial growth.
- `differentiable_evalK`: the complex function of a strict `E`-function is entire.
- `eq_zero_of_evalK_eq_zero`: complex evaluation of strict `E`-functions is injective.
- `efun_ratio_algebraic_rational`: a quotient `P / Q` of strict `E`-functions over `K` that is
  algebraic over `K[X]` is a rational function over `K`. The relation is evaluated through an
  embedding `K →+* ℂ`, the complex polynomial comes from `entire_quotient_algebraic_rational`,
  uniqueness of power series coefficients turns the identity of functions into an identity in
  `ℂ⟦X⟧`, and `linear_independence_base_change_field` brings the relation down to `K[X]`.
-/

namespace PiTower.Staging.W38A1AnalyticBridges

noncomputable section

open scoped Polynomial PowerSeries Topology
open Filter Bornology
open PiTower.Round8ShidlovskiiLemma (Rform)
open PiTower.Round8NfEFunAlgebra (IsEFunK evalK isEFunK_one evalK_one evalK_mul evalK_Rform)
open PiTower.Round8NfMonomialAndBaseChange (linear_independence_base_change_field)

/- ### Probe 1: a quotient of entire functions algebraic over `ℂ[z]` is rational -/

/-- Cauchy's root bound for a monic equation. -/
private lemma norm_le_of_monic_root (n : ℕ) (b : ℕ → ℂ) (w : ℂ)
    (h : w ^ n + ∑ i ∈ Finset.range n, b i * w ^ i = 0) :
    ‖w‖ ≤ 1 + ∑ i ∈ Finset.range n, ‖b i‖ := by
  by_contra hcon
  push Not at hcon
  have hS : 0 ≤ ∑ i ∈ Finset.range n, ‖b i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hw1 : 1 < ‖w‖ := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at h
  have h1 : ‖w‖ ^ n ≤ (∑ i ∈ Finset.range n, ‖b i‖) * ‖w‖ ^ (n - 1) := by
    have h2 : w ^ n = -∑ i ∈ Finset.range n, b i * w ^ i := eq_neg_of_add_eq_zero_left h
    calc ‖w‖ ^ n = ‖w ^ n‖ := (norm_pow _ _).symm
      _ = ‖∑ i ∈ Finset.range n, b i * w ^ i‖ := by rw [h2, norm_neg]
      _ ≤ ∑ i ∈ Finset.range n, ‖b i * w ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range n, ‖b i‖ * ‖w‖ ^ (n - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [norm_mul, norm_pow]
          have hi' := Finset.mem_range.mp hi
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw1.le (by omega)) (norm_nonneg _)
      _ = _ := (Finset.sum_mul _ _ _).symm
  have h3 : ‖w‖ ^ n = ‖w‖ * ‖w‖ ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [h3] at h1
  have h4 : ‖w‖ ≤ ∑ i ∈ Finset.range n, ‖b i‖ :=
    le_of_mul_le_mul_right h1 (pow_pos (by linarith) _)
  linarith

/-- A polynomial is bounded by a multiple of `|z|^N` outside the unit disc. -/
private lemma norm_eval_le (P : ℂ[X]) (N : ℕ) (hN : P.natDegree ≤ N) (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ‖P.eval z‖ ≤ (∑ k ∈ Finset.range (N + 1), ‖P.coeff k‖) * ‖z‖ ^ N := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hN), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hz (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (norm_nonneg _)

/-- **A quotient of entire functions that is algebraic over `ℂ[z]` is rational.** Let `p, q` be
entire with `q` not identically zero, and suppose `∑_{i ≤ n} a_i p^i q^(n-i) = 0` identically for
polynomials `a_0, …, a_n` with `a_n ≠ 0`. Then `a_n p = W q` for some polynomial `W`. No growth
hypothesis on `p` or `q` is needed. -/
theorem entire_quotient_algebraic_rational (p q : ℂ → ℂ) (hp : Differentiable ℂ p)
    (hq : Differentiable ℂ q) (hq0 : ∃ z, q z ≠ 0) (n : ℕ) (a : ℕ → ℂ[X]) (han : a n ≠ 0)
    (halg : ∀ z, ∑ i ∈ Finset.range (n + 1), (a i).eval z * p z ^ i * q z ^ (n - i) = 0) :
    ∃ W : ℂ[X], ∀ z, (a n).eval z * p z = W.eval z * q z := by
  classical
  have hn : 0 < n := by
    by_contra h0
    have h1 : n = 0 := by omega
    subst h1
    apply han
    apply Polynomial.funext
    intro z
    have h2 := halg z
    simpa using h2
  -- zeros of `q` are isolated
  have hqan : AnalyticOnNhd ℂ q Set.univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hq
  have hqne : ∀ z₀, ∀ᶠ z in 𝓝[≠] z₀, q z ≠ 0 := by
    intro z₀
    rcases (hqan z₀ (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      obtain ⟨z₁, hz₁⟩ := hq0
      exact hz₁ (hqan.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ z₀) h (Set.mem_univ z₁))
    · exact h
  -- the bounding function
  let Bp : ℕ → ℂ[X] := fun i => a i * a n ^ (n - 1 - i)
  let M : ℂ → ℝ := fun z => 1 + ∑ i ∈ Finset.range n, ‖(Bp i).eval z‖
  have hsum : Continuous fun z : ℂ => ∑ i ∈ Finset.range n, ‖(Bp i).eval z‖ :=
    continuous_finsetSum _ fun i _ => (Polynomial.continuous (Bp i)).norm
  have hMcont : Continuous M := continuous_const.add hsum
  let F : ℂ → ℂ := fun z => (a n).eval z * p z / q z
  have hFq : ∀ z, q z ≠ 0 → (a n).eval z * p z = F z * q z :=
    fun z hz => (div_mul_cancel₀ _ hz).symm
  -- the bound where `q ≠ 0`
  have hFM : ∀ z, q z ≠ 0 → ‖F z‖ ≤ M z := by
    intro z hz
    apply norm_le_of_monic_root n (fun i => (Bp i).eval z) (F z)
    have h1 := halg z
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at h1
    have h2 : F z ^ n + ∑ i ∈ Finset.range n, (Bp i).eval z * F z ^ i =
        (a n).eval z ^ (n - 1) / q z ^ n *
          (∑ i ∈ Finset.range n, (a i).eval z * p z ^ i * q z ^ (n - i) +
            (a n).eval z * p z ^ n) := by
      rw [mul_add, Finset.mul_sum, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        have e1 : (a n).eval z ^ (n - 1) = (a n).eval z ^ (n - 1 - i) * (a n).eval z ^ i := by
          rw [← pow_add]
          congr 1
          omega
        have e2 : q z ^ n = q z ^ (n - i) * q z ^ i := by
          rw [← pow_add]
          congr 1
          omega
        simp only [Bp, F, Polynomial.eval_mul, Polynomial.eval_pow]
        rw [e1, e2, div_pow, mul_pow]
        field_simp
      · have e3 : (a n).eval z ^ n = (a n).eval z ^ (n - 1) * (a n).eval z := by
          rw [← pow_succ]
          congr 1
          omega
        simp only [F]
        rw [div_pow, mul_pow, e3]
        field_simp
    rw [h2, h1, mul_zero]
  have hFcont : ∀ z, q z ≠ 0 → ContinuousAt F z := fun z hz =>
    ((Polynomial.continuous (a n)).continuousAt.mul hp.continuous.continuousAt).div
      hq.continuous.continuousAt hz
  have hFdiff : ∀ z, q z ≠ 0 → DifferentiableAt ℂ F z := fun z hz =>
    (((a n).differentiable.differentiableAt).mul hp.differentiableAt).div hq.differentiableAt hz
  -- the extension through the zeros of `q`
  let W : ℂ → ℂ := fun z => limUnder (𝓝[≠] z) F
  have hWF : ∀ z, q z ≠ 0 → W z = F z := fun z hz =>
    ((hFcont z hz).tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  have hWdiff : Differentiable ℂ W := by
    intro z₀
    have h1 : ∀ᶠ z in 𝓝 z₀, z ∈ ({z₀}ᶜ : Set ℂ) → q z ≠ 0 :=
      eventually_nhdsWithin_iff.mp (hqne z₀)
    have h2 : ∀ᶠ z in 𝓝 z₀, M z < M z₀ + 1 :=
      hMcont.continuousAt.eventually (gt_mem_nhds (lt_add_one (M z₀)))
    let s : Set ℂ := {z | (z ∈ ({z₀}ᶜ : Set ℂ) → q z ≠ 0) ∧ M z < M z₀ + 1}
    have hs : s ∈ 𝓝 z₀ := h1.and h2
    have hsq : ∀ z ∈ s \ {z₀}, q z ≠ 0 := fun z hz => hz.1.1 hz.2
    have hd : DifferentiableOn ℂ F (s \ {z₀}) := fun z hz =>
      (hFdiff z (hsq z hz)).differentiableWithinAt
    have hb : BddAbove (norm ∘ F '' (s \ {z₀})) := by
      refine ⟨M z₀ + 1, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact (hFM z (hsq z hz)).trans hz.1.2.le
    have h3 := (Complex.differentiableOn_update_limUnder_of_bddAbove hs hd hb).differentiableAt hs
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [hs] with z hz
    by_cases hzz : z = z₀
    · subst hzz
      rw [Function.update_self]
    · rw [Function.update_of_ne hzz]
      exact hWF z (hz.1 hzz)
  have hbound : ∀ z, ‖(a n).eval z * p z‖ ≤ M z * ‖q z‖ := by
    intro z₀
    have hev : ∀ᶠ z in 𝓝[≠] z₀, ‖(a n).eval z * p z‖ ≤ M z * ‖q z‖ := by
      filter_upwards [hqne z₀] with z hz
      rw [hFq z hz, norm_mul]
      exact mul_le_mul_of_nonneg_right (hFM z hz) (norm_nonneg _)
    have hc1 : Continuous fun z => ‖(a n).eval z * p z‖ :=
      ((Polynomial.continuous (a n)).mul hp.continuous).norm
    have hc2 : Continuous fun z => M z * ‖q z‖ := hMcont.mul hq.continuous.norm
    exact le_of_tendsto_of_tendsto (hc1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hc2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
  have hWq : ∀ z, (a n).eval z * p z = W z * q z := by
    intro z
    by_cases hz : q z = 0
    · have h1 := hbound z
      rw [hz, norm_zero, mul_zero] at h1
      rw [hz, mul_zero]
      exact norm_le_zero_iff.mp h1
    · rw [hWF z hz]
      exact hFq z hz
  have hWM : ∀ z, ‖W z‖ ≤ M z := by
    intro z₀
    have hev : ∀ᶠ z in 𝓝[≠] z₀, ‖W z‖ ≤ M z := by
      filter_upwards [hqne z₀] with z hz
      rw [hWF z hz]
      exact hFM z hz
    exact le_of_tendsto_of_tendsto
      (hWdiff.continuous.norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hMcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
  -- polynomial growth
  let N : ℕ := (Finset.range n).sup fun i => (Bp i).natDegree
  let Cst : ℝ := 1 + ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range (N + 1), ‖(Bp i).coeff k‖
  have hO : W =O[cobounded ℂ] (· ^ N) := by
    refine Asymptotics.IsBigO.of_bound Cst ?_
    filter_upwards [eventually_cobounded_le_norm (1 : ℝ)] with z hz
    rw [norm_pow]
    refine (hWM z).trans ?_
    have h1 : (1 : ℝ) ≤ ‖z‖ ^ N := one_le_pow₀ hz
    have h2 : ∑ i ∈ Finset.range n, ‖(Bp i).eval z‖ ≤
        (∑ i ∈ Finset.range n, ∑ k ∈ Finset.range (N + 1), ‖(Bp i).coeff k‖) * ‖z‖ ^ N := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi =>
        norm_eval_le (Bp i) N (Finset.le_sup (f := fun i => (Bp i).natDegree) hi) z hz
    calc M z = 1 + ∑ i ∈ Finset.range n, ‖(Bp i).eval z‖ := rfl
      _ ≤ ‖z‖ ^ N +
          (∑ i ∈ Finset.range n, ∑ k ∈ Finset.range (N + 1), ‖(Bp i).coeff k‖) * ‖z‖ ^ N :=
        add_le_add h1 h2
      _ = Cst * ‖z‖ ^ N := by ring
  obtain ⟨Wp, -, hWp⟩ := hWdiff.exists_eq_polynomial_eval_of_isBigO_pow hO
  exact ⟨Wp, fun z => by rw [hWq z, hWp]⟩

/-- Positive control (from the probe): the conclusion is sharp for `p = z q`, with `n = 1`,
`a_1 = 1`, `a_0 = -z` and `W = z`. -/
example (q : ℂ → ℂ) (hq : Differentiable ℂ q) (hq0 : ∃ z, q z ≠ 0) :
    ∃ W : ℂ[X], ∀ z, (1 : ℂ[X]).eval z * (z * q z) = W.eval z * q z :=
  entire_quotient_algebraic_rational (fun z => z * q z) q (differentiable_id.mul hq) hq hq0 1
    (fun i => if i = 1 then 1 else -Polynomial.X) (by simp) (fun z => by
      simp [Finset.sum_range_succ])

/- ### Power series with everywhere absolutely convergent complex values -/

/-- A power series `∑ c_k z^k` that converges absolutely at every `z` has `c` as its expansion
at `0`. -/
private lemma hasFPowerSeriesAt_tsum {c : ℕ → ℂ}
    (hc : ∀ z : ℂ, Summable fun k => ‖c k * z ^ k‖) :
    HasFPowerSeriesAt (fun z => ∑' k, c k * z ^ k) (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
  rw [hasFPowerSeriesAt_iff]
  refine Filter.Eventually.of_forall fun z => ?_
  simp only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add]
  have e : (fun k : ℕ => z ^ k * c k) = fun k => c k * z ^ k := funext fun k => mul_comm _ _
  rw [e]
  exact (hc z).of_norm.hasSum

/-- Uniqueness of the coefficients of everywhere absolutely convergent power series. -/
private lemma eq_of_tsum_eq {c d : ℕ → ℂ} (hc : ∀ z : ℂ, Summable fun k => ‖c k * z ^ k‖)
    (hd : ∀ z : ℂ, Summable fun k => ‖d k * z ^ k‖)
    (h : ∀ z : ℂ, ∑' k, c k * z ^ k = ∑' k, d k * z ^ k) : c = d := by
  have h1 := hasFPowerSeriesAt_tsum hc
  rw [show (fun z : ℂ => ∑' k, c k * z ^ k) = fun z => ∑' k, d k * z ^ k from funext h] at h1
  have h2 := h1.eq_formalMultilinearSeries (hasFPowerSeriesAt_tsum hd)
  rwa [FormalMultilinearSeries.ofScalars_series_eq_iff] at h2

/-- An everywhere absolutely convergent power series defines an entire function. -/
private lemma differentiable_tsum {c : ℕ → ℂ} (hc : ∀ z : ℂ, Summable fun k => ‖c k * z ^ k‖) :
    Differentiable ℂ fun z => ∑' k, c k * z ^ k := by
  intro z₀
  have hR0 : (0 : ℝ) ≤ ‖z₀‖ + 1 := by positivity
  have hU : IsOpen (Metric.ball (0 : ℂ) (‖z₀‖ + 1)) := Metric.isOpen_ball
  have hz₀ : z₀ ∈ Metric.ball (0 : ℂ) (‖z₀‖ + 1) := by
    rw [mem_ball_zero_iff]
    linarith
  have hu : Summable fun k => ‖c k‖ * (‖z₀‖ + 1) ^ k := by
    refine (hc ((‖z₀‖ + 1 : ℝ) : ℂ)).congr fun k => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR0]
  have hd : DifferentiableOn ℂ (fun w : ℂ => ∑' k, c k * w ^ k) (Metric.ball 0 (‖z₀‖ + 1)) :=
    Complex.differentiableOn_tsum_of_summable_norm hu
      (fun k => ((differentiable_const (c k)).mul (differentiable_pow k)).differentiableOn) hU
      (fun k w hw => by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw).le k) (norm_nonneg _))
  exact hd.differentiableAt (hU.mem_nhds hz₀)

/-- Polynomials have finitely many nonzero terms. -/
private lemma summable_coe (A : ℂ[X]) (z : ℂ) :
    Summable fun k => ‖PowerSeries.coeff k (A : ℂ⟦X⟧) * z ^ k‖ := by
  refine summable_of_ne_finset_zero (s := Finset.range (A.natDegree + 1)) fun k hk => ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hk),
    zero_mul, norm_zero]

/-- The value of a polynomial seen as a power series. -/
private lemma tsum_coe (A : ℂ[X]) (z : ℂ) :
    ∑' k, PowerSeries.coeff k (A : ℂ⟦X⟧) * z ^ k = A.eval z := by
  rw [tsum_eq_sum (s := Finset.range (A.natDegree + 1)), Polynomial.eval_eq_sum_range]
  · exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_coe]
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hk),
      zero_mul]

/-- A polynomial times an everywhere absolutely convergent series converges absolutely. -/
private lemma summable_coe_mul (A : ℂ[X]) {S : ℂ⟦X⟧}
    (hS : ∀ z : ℂ, Summable fun k => ‖PowerSeries.coeff k S * z ^ k‖) (z : ℂ) :
    Summable fun k => ‖PowerSeries.coeff k ((A : ℂ⟦X⟧) * S) * z ^ k‖ := by
  refine (summable_norm_sum_mul_antidiagonal_of_summable_norm (summable_coe A z) (hS z)).congr
    fun n => ?_
  congr 1
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [← Finset.mem_antidiagonal.mp hkl, pow_add]
  ring

/-- The value of a polynomial times an everywhere absolutely convergent series. -/
private lemma tsum_coe_mul (A : ℂ[X]) {S : ℂ⟦X⟧}
    (hS : ∀ z : ℂ, Summable fun k => ‖PowerSeries.coeff k S * z ^ k‖) (z : ℂ) :
    ∑' k, PowerSeries.coeff k ((A : ℂ⟦X⟧) * S) * z ^ k =
      A.eval z * ∑' k, PowerSeries.coeff k S * z ^ k := by
  rw [← tsum_coe A z, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_coe A z)
    (hS z)]
  refine tsum_congr fun n => ?_
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [← Finset.mem_antidiagonal.mp hkl, pow_add]
  ring

/- ### Strict `E`-functions over a number field -/

/-- The series of a strict `E`-function converges absolutely everywhere. -/
private lemma summable_norm_evalK {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ)
    {f : K⟦X⟧} (hf : IsEFunK f) (z : ℂ) :
    Summable fun k => ‖φ (PowerSeries.coeff k f) * z ^ k‖ :=
  summable_norm_iff.mpr (hf.summable φ z)

/-- The complex function of a strict `E`-function over a number field is entire. -/
theorem differentiable_evalK {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) {f : K⟦X⟧}
    (hf : IsEFunK f) : Differentiable ℂ (evalK φ f) :=
  differentiable_tsum (summable_norm_evalK φ hf)

/-- A strict `E`-function over a number field whose complex function vanishes identically is
zero: complex evaluation is injective on strict `E`-functions. -/
theorem eq_zero_of_evalK_eq_zero {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) {f : K⟦X⟧}
    (hf : IsEFunK f) (h : ∀ z, evalK φ f z = 0) : f = 0 := by
  have h0 : (fun k => φ (PowerSeries.coeff k f)) = fun _ => (0 : ℂ) := by
    refine eq_of_tsum_eq (summable_norm_evalK φ hf) (fun z => by simp) fun z => ?_
    simp only [zero_mul, tsum_zero]
    exact h z
  ext k
  have hk := congrFun h0 k
  simpa using hk

/-- Powers of strict `E`-functions are strict `E`-functions. -/
private lemma isEFunK_pow' {K : Type*} [Field K] [NumberField K] {f : K⟦X⟧} (hf : IsEFunK f)
    (k : ℕ) : IsEFunK (f ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact isEFunK_one
  | succ k ih => rw [pow_succ]; exact ih.mul hf

/-- Evaluation of powers of strict `E`-functions. -/
private lemma evalK_pow' {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) {f : K⟦X⟧}
    (hf : IsEFunK f) (k : ℕ) (z : ℂ) : evalK φ (f ^ k) z = evalK φ f z ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, evalK_one]
  | succ k ih => rw [pow_succ, pow_succ, evalK_mul φ (isEFunK_pow' hf k) hf z, ih]

/-- Coercion of polynomials to power series commutes with negation. -/
private lemma coe_neg_poly {R : Type*} [CommRing R] (p : R[X]) :
    ((-p : R[X]) : R⟦X⟧) = -(p : R⟦X⟧) := by
  ext k
  simp

/-- **`K(z)` is algebraically closed in the field generated by strict `E`-functions.** A quotient
`P / Q` of strict `E`-functions over a number field `K` that is algebraic over `K[X]`, through
`∑_{i ≤ n} a_i P^i Q^(n-i) = 0` with `a_n ≠ 0`, is a rational function over `K`:
`D P = W Q` with `D ≠ 0`. The complex polynomial given by `entire_quotient_algebraic_rational`
comes down to `K` through `linear_independence_base_change_field`. -/
theorem efun_ratio_algebraic_rational {K : Type*} [Field K] [NumberField K] (P Q : K⟦X⟧)
    (hP : IsEFunK P) (hQ : IsEFunK Q) (hQ0 : Q ≠ 0) (n : ℕ) (a : ℕ → K[X]) (han : a n ≠ 0)
    (halg : ∑ i ∈ Finset.range (n + 1), (a i : K⟦X⟧) * P ^ i * Q ^ (n - i) = 0) :
    ∃ D W : K[X], D ≠ 0 ∧ (D : K⟦X⟧) * P = (W : K⟦X⟧) * Q := by
  classical
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  -- the relation evaluated at every complex point
  have hterm : ∀ i : Fin (n + 1), IsEFunK (P ^ (i : ℕ) * Q ^ (n - (i : ℕ))) :=
    fun i => (isEFunK_pow' hP i).mul (isEFunK_pow' hQ (n - i))
  have hval : ∀ z, ∑ i ∈ Finset.range (n + 1),
      ((a i).map φ).eval z * evalK φ P z ^ i * evalK φ Q z ^ (n - i) = 0 := by
    intro z
    have h1 : ∑ i ∈ Finset.range (n + 1), (a i : K⟦X⟧) * P ^ i * Q ^ (n - i) =
        Rform (fun i : Fin (n + 1) => P ^ (i : ℕ) * Q ^ (n - (i : ℕ))) (fun i => a i) := by
      rw [Rform, ← Fin.sum_univ_eq_sum_range (fun i => (a i : K⟦X⟧) * P ^ i * Q ^ (n - i))]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    have h2 := evalK_Rform φ hterm (fun i => a i) z
    rw [← h1, halg] at h2
    have h3 : evalK φ (0 : K⟦X⟧) z = 0 := by simp [evalK]
    rw [h3] at h2
    rw [← Fin.sum_univ_eq_sum_range
      (fun i => ((a i).map φ).eval z * evalK φ P z ^ i * evalK φ Q z ^ (n - i))]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h2.symm
    rw [evalK_mul φ (isEFunK_pow' hP i) (isEFunK_pow' hQ (n - i)) z, evalK_pow' φ hP,
      evalK_pow' φ hQ, mul_assoc]
  -- the complex polynomial
  have hq0 : ∃ z, evalK φ Q z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hQ0 (eq_zero_of_evalK_eq_zero φ hQ hcon)
  have han' : (a n).map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).mpr han
  obtain ⟨W, hW⟩ := entire_quotient_algebraic_rational (evalK φ P) (evalK φ Q)
    (differentiable_evalK φ hP) (differentiable_evalK φ hQ) hq0 n (fun i => (a i).map φ) han' hval
  -- the identity of functions is an identity of complex power series
  have hPm : ∀ z : ℂ, Summable fun k => ‖PowerSeries.coeff k (PowerSeries.map φ P) * z ^ k‖ :=
    fun z => by simpa only [PowerSeries.coeff_map] using summable_norm_evalK φ hP z
  have hQm : ∀ z : ℂ, Summable fun k => ‖PowerSeries.coeff k (PowerSeries.map φ Q) * z ^ k‖ :=
    fun z => by simpa only [PowerSeries.coeff_map] using summable_norm_evalK φ hQ z
  have htP : ∀ z, ∑' k, PowerSeries.coeff k (PowerSeries.map φ P) * z ^ k = evalK φ P z :=
    fun z => by simp only [PowerSeries.coeff_map]; rfl
  have htQ : ∀ z, ∑' k, PowerSeries.coeff k (PowerSeries.map φ Q) * z ^ k = evalK φ Q z :=
    fun z => by simp only [PowerSeries.coeff_map]; rfl
  have hid : (((a n).map φ : ℂ[X]) : ℂ⟦X⟧) * PowerSeries.map φ P =
      (W : ℂ⟦X⟧) * PowerSeries.map φ Q := by
    have h := eq_of_tsum_eq (summable_coe_mul ((a n).map φ) hPm) (summable_coe_mul W hQm)
      fun z => by rw [tsum_coe_mul _ hPm, tsum_coe_mul _ hQm, htP, htQ, hW z]
    ext k
    exact congrFun h k
  -- descent from `ℂ[X]` to `K[X]`
  by_contra hne
  push Not at hne
  have hli : ∀ g : Fin 2 → K[X], Rform (fun j : Fin 2 => if j = 0 then P else Q) g = 0 → g = 0 := by
    intro g hg
    have hg' : (g 0 : K⟦X⟧) * P + (g 1 : K⟦X⟧) * Q = 0 := by
      simpa [Rform, Fin.sum_univ_two] using hg
    have h0 : g 0 = 0 := by
      by_contra h0
      apply hne (g 0) (-(g 1)) h0
      rw [coe_neg_poly, neg_mul, eq_neg_iff_add_eq_zero]
      exact hg'
    have h1 : g 1 = 0 := by
      rw [h0, Polynomial.coe_zero, zero_mul, zero_add] at hg'
      rcases mul_eq_zero.mp hg' with h | h
      · exact Polynomial.coe_eq_zero_iff.mp h
      · exact absurd h hQ0
    funext j
    fin_cases j
    · exact h0
    · exact h1
  have hz := linear_independence_base_change_field φ (fun j : Fin 2 => if j = 0 then P else Q) hli
    (fun j => if j = 0 then (a n).map φ else -W) (by
      rw [Rform, Fin.sum_univ_two]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [coe_neg_poly, neg_mul, hid, add_neg_cancel])
  have h0 := congrFun hz 0
  simp only [Fin.isValue, ↓reduceIte, Pi.zero_apply] at h0
  exact han' h0

end

end PiTower.Staging.W38A1AnalyticBridges
