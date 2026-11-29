import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import PiTower.Verified.HolonomyPullbackEngine
import PiTower.Verified.CalegariDimitrovTangPi
import PiTower.Verified.ArcsinDenominatorAndS6

/-!
# Cauchy-Sphere Pullback Vanishing, Roots-of-Unity Vandermonde & CDT §3.3 Conditional Bridge
(`PiTower.Verified.HolonomyCauchyAndVandermonde`)

Clean-room Lean 4 module building on `HolonomyPullbackEngine` (`S4-Pullback`),
`CalegariDimitrovTangPi` (CDT `arXiv:2510.04156` §3.3) and `ArcsinDenominatorAndS6` (`S6`).

1. **Sphere-only Cauchy packaging of the pullback engine.**
   `HolonomyPullbackEngine.pullback_overconvergent_vanishing` already applies Cauchy's estimate
   internally, but asks for the bound `‖G z‖ ≤ M` on the whole closed disc. Here the bound is
   asked only on `Metric.sphere 0 R` and the closed-disc bound is recovered by the maximum
   modulus principle (`norm_le_of_sphere_bound`). Also `taylor_coeff_norm_le_of_sphere_bound`
   (`‖G⁽ⁿ⁾(0) / n!‖ ≤ M / Rⁿ`), the exponential-denominator slope lemma `slope_of_exp_denom`, and
   `cauchy_sphere_pullback_overconvergent_vanishing`, `cauchy_sphere_holonomy_linear_relation`
   (on a preconnected `U ∋ 0`) and its `_direct` form (extension = literal pullback).
2. **`S5` analytic and algebraic spine.**
   - `schwarz_pow_bound_of_iteratedDeriv_eq_zero`: if `G` is `DiffContOnCl` on `ball 0 R`,
     bounded by `M` on the sphere, and vanishes at `0` to order `N`, then `‖G z‖ ≤ M (r/R)^N` on
     `closedBall 0 r` (`r ≤ R`), via the factorisation `G = z^N · H` and maximum modulus for `H`.
   - `vandermonde_roots_of_unity_norm_sq`: for a primitive `N`-th root of unity `ζ` and `r > 0`,
     `∏_{i<j} ‖r ζ^i - r ζ^j‖² = r^(N(N-1)) · N^N` (from the derivative of
     `X^N - 1 = ∏ (X - ζ^j)`), and the determinant form `vandermonde_det_scaled_roots_norm_sq`.
   - `norm_det_le_factorial_mul_pow` (Leibniz bound `‖det A‖ ≤ m! Bᵐ`),
     `det_eq_zero_of_int_clear_lt_one`, and the evaluation-matrix criteria
     `holonomy_eval_matrix_det_lt_one`, `holonomy_eval_matrix_det_eq_zero`,
     `S5_evaluation_determinant_contradiction`, `holonomy_eval_roots_of_unity_det_eq_zero`.
3. **CDT §3.3 conditional bridge (`restatement (conditional)`, no unconditional credit).**
   - `cdt_rank7_S6_uniform_denominator`: one denominator `∏_{i<6} lcm[1..⌊n/(i+1)⌋]` clears the
     `n`-th coefficient of every `Bser^j`, `j ≤ 6` (from `S6`).
   - `holonomy_irrational_of_cauchy_sphere_pullback`: for any real `c` and analytic `H`,
     linear independence of `1, H, …, H^6` over `ℂ[w]` plus, for every denominator `q`, an
     auxiliary combination with the Cauchy-sphere pullback data (Siegel / CDT Thm 2.1 output)
     whose Taylor coefficients are `d n`-integral whenever `c = p/q`, gives `Irrational c`.
     Only that integrality clause depends on `c = p/q`.
   - `cdt_pi_holonomy_contradiction_of_pullback_integrality`: a parameter instantiation at CDT's
     uniformizer `ψ = psiPi` (`ψ 0 = 0`, `ψ' 0 = 1`), radius `7²`, denominator rate `exp(τ₆)`
     with `τ₆ = 283/140`; overconvergence `exp(τ₆) < 8 < 49` is discharged from
     `CalegariDimitrovTangPi`. The independence and auxiliary-function hypotheses are explicit
     `Prop` parameters (not proved here), and these parameters are not validated against CDT
     Thm 2.1 (see the docstring).
   - O3: `O3_overconvergence_hypothesis_necessary` (`<` weakened to `≤`, degenerate cutoff at
     `R = D = 1`) and `O3_overconvergence_hypothesis_necessary_strict` (hypothesis dropped,
     `R = 1/2`, `D = 1`) show the linear-relation theorem fails without strict overconvergence.
-/

namespace PiTower.HolonomyCauchyAndVandermonde

open Complex Metric Finset Filter
open scoped Polynomial
open PiTower.HolonomyPullbackEngine PiTower.BorelDworkRationality

/-! ## Section 1: Sphere-Only Cauchy Bounds & Pullback Vanishing -/

/-- Maximum modulus on a disc: a `DiffContOnCl` function on `ball 0 R` bounded by `M` on `sphere 0 R` is bounded by `M` on `closedBall 0 R`. -/
theorem norm_le_of_sphere_bound {G : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hG : DiffContOnCl ℂ G (Metric.ball (0 : ℂ) R))
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖G z‖ ≤ M) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖G z‖ ≤ M := by
  intro z hz
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hG ?_ ?_
  · rw [frontier_ball (0 : ℂ) hR.ne']; exact hM
  · rw [closure_ball (0 : ℂ) hR.ne']; exact hz

/-- Cauchy coefficient bound from a sphere bound: `‖iteratedDeriv n G 0 / n!‖ ≤ M / R ^ n`. -/
theorem taylor_coeff_norm_le_of_sphere_bound {G : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hG : DiffContOnCl ℂ G (Metric.ball (0 : ℂ) R))
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖G z‖ ≤ M) (n : ℕ) :
    ‖iteratedDeriv n G 0 / (n.factorial : ℂ)‖ ≤ M / R ^ n := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hG hM
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hfac]
  calc ‖iteratedDeriv n G 0‖ ≤ (n.factorial : ℝ) * M / R ^ n := h
    _ = M / R ^ n * (n.factorial : ℝ) := by ring

/-- Higher-order Schwarz bound: if `G` vanishes at `0` to order `N` and `‖G‖ ≤ M` on `sphere 0 R`, then `‖G z‖ ≤ M * (r / R) ^ N` on `closedBall 0 r` for `r ≤ R`. -/
theorem schwarz_pow_bound_of_iteratedDeriv_eq_zero {G : ℂ → ℂ} {R M r : ℝ} {N : ℕ}
    (hR : 0 < R) (hG : DiffContOnCl ℂ G (Metric.ball (0 : ℂ) R))
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖G z‖ ≤ M)
    (hvan : ∀ m : ℕ, m < N → iteratedDeriv m G 0 = 0) (hrR : r ≤ R) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r, ‖G z‖ ≤ M * (r / R) ^ N := by
  have hG0 : AnalyticAt ℂ G 0 :=
    hG.differentiableOn.analyticAt (Metric.ball_mem_nhds 0 hR)
  obtain ⟨H, hH0, hGH, -⟩ :=
    PiTower.HolonomyPullbackEngine.analyticAt_eq_pow_mul_of_iteratedDeriv_eq_zero hG0 hvan
  have hloc : ∀ w : ℂ, w ≠ 0 → H =ᶠ[nhds w] fun u => G u / u ^ N := by
    intro w hw
    filter_upwards [eventually_ne_nhds hw] with u hu
    rw [hGH u, mul_div_cancel_left₀ _ (pow_ne_zero N hu)]
  have hHdiff : DiffContOnCl ℂ H (Metric.ball (0 : ℂ) R) := by
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · by_cases hw0 : w = 0
      · subst hw0; exact hH0.differentiableAt.differentiableWithinAt
      · have hGw : DifferentiableAt ℂ G w :=
          (hG.differentiableOn w hw).differentiableAt (Metric.isOpen_ball.mem_nhds hw)
        have hq : DifferentiableAt ℂ (fun u => G u / u ^ N) w :=
          hGw.div (differentiableAt_pow N) (pow_ne_zero N hw0)
        exact (hq.congr_of_eventuallyEq (hloc w hw0)).differentiableWithinAt
    · by_cases hw0 : w = 0
      · subst hw0; exact hH0.continuousAt.continuousWithinAt
      · have hq : ContinuousWithinAt (fun u => G u / u ^ N)
            (closure (Metric.ball (0 : ℂ) R)) w :=
          (hG.continuousOn w hw).div (continuous_pow N).continuousWithinAt (pow_ne_zero N hw0)
        exact hq.congr_of_eventuallyEq (nhdsWithin_le_nhds (hloc w hw0))
          (hloc w hw0).eq_of_nhds
  have hRN : (0 : ℝ) < R ^ N := pow_pos hR N
  have hHsphere : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖H z‖ ≤ M / R ^ N := by
    intro z hz
    have hzR : ‖z‖ = R := by simpa using hz
    have h1 := hM z hz
    rw [hGH z, norm_mul, norm_pow, hzR] at h1
    rw [le_div_iff₀ hRN]; linarith
  have hHball := norm_le_of_sphere_bound hR hHdiff hHsphere
  intro z hz
  have hzr : ‖z‖ ≤ r := by simpa using hz
  have hzR : z ∈ Metric.closedBall (0 : ℂ) R := by
    simpa using hzr.trans hrR
  have hHz := hHball z hzR
  rw [hGH z, norm_mul, norm_pow]
  calc ‖z‖ ^ N * ‖H z‖ ≤ r ^ N * ‖H z‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hzr N) (norm_nonneg _)
    _ ≤ r ^ N * (M / R ^ N) :=
        mul_le_mul_of_nonneg_left hHz (pow_nonneg ((norm_nonneg z).trans hzr) N)
    _ = M * (r / R) ^ N := by rw [div_pow]; ring


/-- Exponential-denominator slope lemma: `d n ≤ C * D ^ n` with `0 < D < Reff` and `n ≥ denomCutoff Reff D C (M / c0) 0` give `d n * M < c0 * Reff ^ n`. -/
theorem slope_of_exp_denom {d : ℕ → ℕ} {Reff D C M c0 : ℝ} {K₀ : ℕ}
    (hD : 0 < D) (hDR : D < Reff) (hC : 0 < C) (hM : 0 < M) (hc0 : 0 < c0)
    (hK₀ : denomCutoff Reff D C (M / c0) 0 ≤ K₀)
    (hd_growth : ∀ n : ℕ, K₀ ≤ n → (d n : ℝ) ≤ C * D ^ n) :
    ∀ n : ℕ, K₀ ≤ n → (d n : ℝ) * M < c0 * Reff ^ n := by
  intro n hn
  have hfloor : Nat.floor (Real.log (C * (M / c0)) / Real.log (Reff / D)) + 1 ≤ n :=
    le_trans (le_max_right 0 _) (le_trans hK₀ hn)
  have hlt := denom_mul_lt_pow hD hDR hC (div_pos hM hc0) (hd_growth n hn) hfloor
  have hmul : ((d n : ℝ) * (M / c0)) * c0 < Reff ^ n * c0 := mul_lt_mul_of_pos_right hlt hc0
  have hsimp : ((d n : ℝ) * (M / c0)) * c0 = (d n : ℝ) * M := by field_simp
  linarith

/-- Pullback overconvergent vanishing with the bound on the sphere only (closed-disc bound recovered by maximum modulus) and exponential denominators `d n ≤ C * D ^ n`, `D < ‖φ' 0‖ * R`. -/
theorem cauchy_sphere_pullback_overconvergent_vanishing {F φ Φ G_ext : ℂ → ℂ} {d : ℕ → ℕ}
    {R D C M : ℝ} {K₀ : ℕ}
    (hF : AnalyticAt ℂ F 0) (hφ : AnalyticAt ℂ φ 0) (hΦ : AnalyticAt ℂ Φ 0)
    (hφ0 : φ 0 = 0) (hΦ0 : Φ 0 ≠ 0) (hdφ0 : deriv φ 0 ≠ 0)
    (hR : 0 < R) (hD : 0 < D) (hDR : D < ‖deriv φ 0‖ * R) (hC : 0 < C) (hM : 0 < M)
    (hK₀ : denomCutoff (‖deriv φ 0‖ * R) D C (M / ‖Φ 0‖) 0 ≤ K₀)
    (hG_eq : G_ext =ᶠ[nhds (0 : ℂ)] (fun z : ℂ => Φ z * F (φ z)))
    (hG_diff : DiffContOnCl ℂ G_ext (Metric.ball (0 : ℂ) R))
    (hG_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖G_ext z‖ ≤ M)
    (hd_pos : ∀ n : ℕ, K₀ ≤ n → 1 ≤ d n)
    (hd_growth : ∀ n : ℕ, K₀ ≤ n → (d n : ℝ) ≤ C * D ^ n)
    (hF_int : ∀ n : ℕ, ∃ z : ℤ,
      (d n : ℂ) * (iteratedDeriv n F 0 / (n.factorial : ℂ)) = (z : ℂ))
    (hjet : ∀ n : ℕ, n < K₀ → iteratedDeriv n F 0 = 0) :
    (∀ n : ℕ, iteratedDeriv n F 0 = 0) ∧ (F =ᶠ[nhds (0 : ℂ)] 0) :=
  pullback_overconvergent_vanishing_exp_denom hF hφ hΦ hφ0 hΦ0 hdφ0 hR hD hDR hC hM hK₀
    hG_eq hG_diff (norm_le_of_sphere_bound hR hG_diff hG_sphere) hd_pos hd_growth hF_int hjet

/-- Holonomy linear relation from a sphere bound: if the extension `G_ext` of `Φ * (∑ P_j f_j) ∘ φ` is `DiffContOnCl` on `ball 0 R`, bounded by `M` on the sphere, and the Taylor denominators of `∑ P_j f_j` grow like `C * D ^ n` with `D < ‖φ' 0‖ * R`, then `∑ P_j f_j = 0` on the preconnected set `U`. -/
theorem cauchy_sphere_holonomy_linear_relation {m K₀ : ℕ}
    {P : Fin m → Polynomial ℂ} {f : Fin m → ℂ → ℂ} {φ Φ G_ext : ℂ → ℂ}
    {d : ℕ → ℕ} {R D C M : ℝ} {U : Set ℂ}
    (hfU : ∀ j : Fin m, AnalyticOnNhd ℂ (f j) U)
    (hU_conn : IsPreconnected U) (h0U : (0 : ℂ) ∈ U)
    (hφ : AnalyticAt ℂ φ 0) (hΦ : AnalyticAt ℂ Φ 0)
    (hφ0 : φ 0 = 0) (hΦ0 : Φ 0 ≠ 0) (hdφ0 : deriv φ 0 ≠ 0)
    (hR : 0 < R) (hD : 0 < D) (hDR : D < ‖deriv φ 0‖ * R) (hC : 0 < C) (hM : 0 < M)
    (hK₀ : denomCutoff (‖deriv φ 0‖ * R) D C (M / ‖Φ 0‖) 0 ≤ K₀)
    (hG_eq : G_ext =ᶠ[nhds (0 : ℂ)]
      (fun z : ℂ => Φ z * ∑ j : Fin m, (P j).eval (φ z) * f j (φ z)))
    (hG_diff : DiffContOnCl ℂ G_ext (Metric.ball (0 : ℂ) R))
    (hG_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖G_ext z‖ ≤ M)
    (hd_pos : ∀ n : ℕ, K₀ ≤ n → 1 ≤ d n)
    (hd_growth : ∀ n : ℕ, K₀ ≤ n → (d n : ℝ) ≤ C * D ^ n)
    (hF_int : ∀ n : ℕ, ∃ z : ℤ,
      (d n : ℂ) * (iteratedDeriv n (fun w : ℂ => ∑ j : Fin m, (P j).eval w * f j w) 0 /
        (n.factorial : ℂ)) = (z : ℂ))
    (hjet : ∀ n : ℕ, n < K₀ →
      iteratedDeriv n (fun w : ℂ => ∑ j : Fin m, (P j).eval w * f j w) 0 = 0) :
    ∀ w ∈ U, ∑ j : Fin m, (P j).eval w * f j w = 0 := by
  have hdR : 0 < ‖deriv φ 0‖ * R := hD.trans hDR
  have hslope := slope_of_exp_denom hD hDR hC hM (norm_pos_iff.mpr hΦ0) hK₀ hd_growth
  refine pullback_holonomy_linear_relation_on_connected hfU hU_conn h0U hφ hΦ hφ0 hΦ0 hdφ0
    hR hM.le hG_eq hG_diff (norm_le_of_sphere_bound hR hG_diff hG_sphere) hd_pos hF_int hjet ?_
  intro n hn
  have := hslope n hn
  linarith [hdR]

/-- Variant of `cauchy_sphere_holonomy_linear_relation` where the extension is the literal pullback `Φ * (∑ P_j f_j) ∘ φ`. -/
theorem cauchy_sphere_holonomy_linear_relation_direct {m K₀ : ℕ}
    {P : Fin m → Polynomial ℂ} {f : Fin m → ℂ → ℂ} {φ Φ : ℂ → ℂ}
    {d : ℕ → ℕ} {R D C M : ℝ} {U : Set ℂ}
    (hfU : ∀ j : Fin m, AnalyticOnNhd ℂ (f j) U)
    (hU_conn : IsPreconnected U) (h0U : (0 : ℂ) ∈ U)
    (hφ : AnalyticAt ℂ φ 0) (hΦ : AnalyticAt ℂ Φ 0)
    (hφ0 : φ 0 = 0) (hΦ0 : Φ 0 ≠ 0) (hdφ0 : deriv φ 0 ≠ 0)
    (hR : 0 < R) (hD : 0 < D) (hDR : D < ‖deriv φ 0‖ * R) (hC : 0 < C) (hM : 0 < M)
    (hK₀ : denomCutoff (‖deriv φ 0‖ * R) D C (M / ‖Φ 0‖) 0 ≤ K₀)
    (hG_diff : DiffContOnCl ℂ
      (fun z : ℂ => Φ z * ∑ j : Fin m, (P j).eval (φ z) * f j (φ z)) (Metric.ball (0 : ℂ) R))
    (hG_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) R,
      ‖Φ z * ∑ j : Fin m, (P j).eval (φ z) * f j (φ z)‖ ≤ M)
    (hd_pos : ∀ n : ℕ, K₀ ≤ n → 1 ≤ d n)
    (hd_growth : ∀ n : ℕ, K₀ ≤ n → (d n : ℝ) ≤ C * D ^ n)
    (hF_int : ∀ n : ℕ, ∃ z : ℤ,
      (d n : ℂ) * (iteratedDeriv n (fun w : ℂ => ∑ j : Fin m, (P j).eval w * f j w) 0 /
        (n.factorial : ℂ)) = (z : ℂ))
    (hjet : ∀ n : ℕ, n < K₀ →
      iteratedDeriv n (fun w : ℂ => ∑ j : Fin m, (P j).eval w * f j w) 0 = 0) :
    ∀ w ∈ U, ∑ j : Fin m, (P j).eval w * f j w = 0 :=
  cauchy_sphere_holonomy_linear_relation hfU hU_conn h0U hφ hΦ hφ0 hΦ0 hdφ0 hR hD hDR hC hM hK₀
    Filter.EventuallyEq.rfl hG_diff hG_sphere hd_pos hd_growth hF_int hjet

/-! ## Section 2: Roots-of-Unity Vandermonde Identity & Leibniz Determinant Bound -/

section Vandermonde
open Polynomial

/-- `X ^ N - 1 = ∏ j : Fin N, (X - C (ζ ^ j))` for a primitive `N`-th root of unity `ζ`. -/
theorem X_pow_sub_one_eq_prod_fin {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) :
    (X ^ N - 1 : ℂ[X]) = ∏ j : Fin N, (X - C (ζ ^ (j : ℕ))) := by
  classical
  have hinj : Function.Injective fun j : Fin N => ζ ^ (j : ℕ) := fun a b hab =>
    Fin.ext (hζ.pow_inj a.isLt b.isLt hab)
  have himage : Finset.univ.image (fun j : Fin N => ζ ^ (j : ℕ)) = nthRootsFinset N (1 : ℂ) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      rw [mem_nthRootsFinset hN, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · rw [hζ.card_nthRootsFinset, Finset.card_image_of_injective _ hinj, Finset.card_univ,
        Fintype.card_fin]
  rw [X_pow_sub_one_eq_prod hN hζ, ← himage, Finset.prod_image fun a _ b _ h => hinj h]

/-- `∏_{j ≠ i} (ζ^i - ζ^j) = N * (ζ^i)^(N-1)`: the derivative of `X^N - 1` at `ζ^i`. -/
theorem prod_erase_sub_roots_of_unity {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (i : Fin N) :
    ∏ j ∈ Finset.univ.erase i, (ζ ^ (i : ℕ) - ζ ^ (j : ℕ)) = (N : ℂ) * (ζ ^ (i : ℕ)) ^ (N - 1) := by
  classical
  have hder := congrArg (fun p : ℂ[X] => (derivative p).eval (ζ ^ (i : ℕ)))
    (X_pow_sub_one_eq_prod_fin hN hζ)
  simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero,
    derivative_prod_finset, derivative_sub, derivative_X, derivative_C, mul_one] at hder
  rw [Polynomial.eval_finsetSum, Finset.sum_eq_single i] at hder
  · rw [eval_prod] at hder
    simp only [eval_sub, eval_X, eval_C, eval_mul, eval_pow] at hder
    exact hder.symm
  · intro b _ hb
    rw [eval_prod]
    refine Finset.prod_eq_zero (i := i) (Finset.mem_erase.mpr ⟨fun h => hb h.symm, mem_univ _⟩) ?_
    simp
  · intro h; exact absurd (mem_univ i) h


/-- `univ.erase i = Ioi i ∪ Iio i` in `Fin N`. -/
theorem erase_eq_Ioi_union_Iio {N : ℕ} (i : Fin N) :
    Finset.univ.erase i = Finset.Ioi i ∪ Finset.Iio i := by
  ext j
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Ioi,
    Finset.mem_Iio]
  constructor
  · intro h; rcases lt_or_gt_of_ne h with h | h
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · exact ne_of_gt h
    · exact ne_of_lt h

/-- For symmetric `f`, `∏_{i<j} f i j ^ 2 = ∏_i ∏_{j ≠ i} f i j`. -/
theorem prod_Ioi_sq_eq_prod_erase {N : ℕ} (f : Fin N → Fin N → ℝ) (hf : ∀ i j, f i j = f j i) :
    ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, f i j ^ 2 = ∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, f i j := by
  have hdisj : ∀ i : Fin N, Disjoint (Finset.Ioi i) (Finset.Iio i) := fun i =>
    Finset.disjoint_left.mpr fun j hj1 hj2 =>
      lt_asymm (Finset.mem_Ioi.mp hj1) (Finset.mem_Iio.mp hj2)
  have hswap : ∏ i : Fin N, ∏ j ∈ Finset.Iio i, f i j = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, f i j := by
    rw [Finset.prod_comm' (t' := Finset.univ) (s' := fun j => Finset.Ioi j)]
    · exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => hf j i
    · intro x y
      simp [Finset.mem_Iio, Finset.mem_Ioi]
  simp_rw [erase_eq_Ioi_union_Iio, Finset.prod_union (hdisj _), Finset.prod_mul_distrib, hswap,
    sq, Finset.prod_mul_distrib]

/-- Powers of a primitive `N`-th root of unity have norm `1`. -/
theorem norm_root_of_unity_pow {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (k : ℕ) :
    ‖ζ ^ k‖ = 1 := by
  rw [norm_pow, hζ.norm'_eq_one hN.ne', one_pow]

/-- Discrete roots-of-unity Vandermonde modulus identity: `∏_{i<j} ‖r ζ^i - r ζ^j‖^2 = r^(N(N-1)) * N^N`. -/
theorem vandermonde_roots_of_unity_norm_sq {N : ℕ} (hN : 1 ≤ N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    {r : ℝ} (hr : 0 < r) :
    ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ‖(r : ℂ) * ζ ^ (i : ℕ) - (r : ℂ) * ζ ^ (j : ℕ)‖ ^ 2 =
      r ^ (N * (N - 1)) * (N : ℝ) ^ N := by
  have hN0 : 0 < N := hN
  rw [prod_Ioi_sq_eq_prod_erase _ fun i j => norm_sub_rev _ _]
  have hrow : ∀ i : Fin N, ∏ j ∈ Finset.univ.erase i, ‖(r : ℂ) * ζ ^ (i : ℕ) - (r : ℂ) * ζ ^ (j : ℕ)‖
      = r ^ (N - 1) * N := by
    intro i
    have hscale : ∀ j : Fin N, ‖(r : ℂ) * ζ ^ (i : ℕ) - (r : ℂ) * ζ ^ (j : ℕ)‖ =
        r * ‖ζ ^ (i : ℕ) - ζ ^ (j : ℕ)‖ := by
      intro j
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    rw [Finset.prod_congr rfl fun j _ => hscale j, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      ← norm_prod, prod_erase_sub_roots_of_unity hN0 hζ i, norm_mul, Complex.norm_natCast,
      norm_pow, norm_root_of_unity_pow hN0 hζ, one_pow, mul_one]
  rw [Finset.prod_congr rfl fun i _ => hrow i, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, mul_pow, ← pow_mul, mul_comm (N - 1) N]

/-- Determinant form: `‖det (vandermonde (k ↦ r ζ^k))‖^2 = r^(N(N-1)) * N^N`. -/
theorem vandermonde_det_scaled_roots_norm_sq {N : ℕ} (hN : 1 ≤ N) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) {r : ℝ} (hr : 0 < r) :
    ‖(Matrix.vandermonde fun k : Fin N => (r : ℂ) * ζ ^ (k : ℕ)).det‖ ^ 2 =
      r ^ (N * (N - 1)) * (N : ℝ) ^ N := by
  rw [Matrix.det_vandermonde, norm_prod, ← Finset.prod_pow]
  simp_rw [norm_prod, ← Finset.prod_pow]
  rw [← vandermonde_roots_of_unity_norm_sq hN hζ hr]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by rw [norm_sub_rev]

end Vandermonde

/-- Leibniz determinant bound: entries bounded by `B` give `‖det A‖ ≤ m! * B ^ m`. -/
theorem norm_det_le_factorial_mul_pow {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) {B : ℝ}
    (hB : ∀ i j, ‖A i j‖ ≤ B) : ‖A.det‖ ≤ (m.factorial : ℝ) * B ^ m := by
  have hB0 : ∀ i j, 0 ≤ ‖A i j‖ := fun _ _ => norm_nonneg _
  rw [Matrix.det_apply]
  calc ‖∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i, A (σ i) i‖
      ≤ ∑ σ : Equiv.Perm (Fin m), ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ = ∑ σ : Equiv.Perm (Fin m), ∏ i, ‖A (σ i) i‖ := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← norm_prod]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), B ^ m := by
        refine Finset.sum_le_sum fun σ _ => ?_
        calc ∏ i, ‖A (σ i) i‖ ≤ ∏ _i : Fin m, B :=
              Finset.prod_le_prod₀ (fun i _ => hB0 _ _) fun i _ => hB _ _
          _ = B ^ m := by simp
    _ = (m.factorial : ℝ) * B ^ m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Integer-clearing criterion: if `Dc * det A ∈ ℤ` (`Dc ≥ 1`) and `Dc * m! * B^m < 1`, then `det A = 0`. -/
theorem det_eq_zero_of_int_clear_lt_one {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) {Dc : ℕ} {B : ℝ}
    (hDc : 0 < Dc) (hB : ∀ i j, ‖A i j‖ ≤ B) (hint : ∃ a : ℤ, (Dc : ℂ) * A.det = (a : ℂ))
    (hsmall : (Dc : ℝ) * ((m.factorial : ℝ) * B ^ m) < 1) : A.det = 0 := by
  obtain ⟨a, ha⟩ := hint
  have hnorm : |(a : ℝ)| = (Dc : ℝ) * ‖A.det‖ := by
    have h := congrArg norm ha
    simpa [norm_mul, Complex.norm_natCast, Complex.norm_intCast] using h.symm
  have hle : |(a : ℝ)| < 1 := by
    rw [hnorm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (norm_det_le_factorial_mul_pow A hB)
      (Nat.cast_nonneg _)) hsmall
  have ha0 : a = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    linarith
  rw [ha0, Int.cast_zero] at ha
  exact (mul_eq_zero.mp ha).resolve_left (Nat.cast_ne_zero.mpr hDc.ne')

/-! ## Section 3: Evaluation-Matrix Determinant Vanishing Criterion (`S5` Assembly) -/

/-- Entries `G i (z k)` of the evaluation matrix at points of `closedBall 0 r` obey the Schwarz bound `M * (r / R) ^ N`. -/
theorem holonomy_eval_matrix_entry_bound {m N : ℕ} {G : Fin m → ℂ → ℂ} {z : Fin m → ℂ}
    {R M r : ℝ} (hR : 0 < R) (hG : ∀ i, DiffContOnCl ℂ (G i) (Metric.ball (0 : ℂ) R))
    (hM : ∀ i, ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖G i w‖ ≤ M)
    (hvan : ∀ i, ∀ k : ℕ, k < N → iteratedDeriv k (G i) 0 = 0) (hrR : r ≤ R)
    (hz : ∀ k, z k ∈ Metric.closedBall (0 : ℂ) r) (i k : Fin m) :
    ‖(Matrix.of fun i k => G i (z k)) i k‖ ≤ M * (r / R) ^ N := by
  rw [Matrix.of_apply]
  exact schwarz_pow_bound_of_iteratedDeriv_eq_zero hR (hG i) (hM i) (hvan i) hrR (z k) (hz k)

/-- Under the smallness condition `Dc * m! * (M (r/R)^N)^m < 1`, the cleared evaluation determinant has norm `< 1`. -/
theorem holonomy_eval_matrix_det_lt_one {m N : ℕ} {G : Fin m → ℂ → ℂ} {z : Fin m → ℂ}
    {R M r : ℝ} {Dc : ℕ} (hR : 0 < R) (hG : ∀ i, DiffContOnCl ℂ (G i) (Metric.ball (0 : ℂ) R))
    (hM : ∀ i, ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖G i w‖ ≤ M)
    (hvan : ∀ i, ∀ k : ℕ, k < N → iteratedDeriv k (G i) 0 = 0) (hrR : r ≤ R)
    (hz : ∀ k, z k ∈ Metric.closedBall (0 : ℂ) r)
    (hsmall : (Dc : ℝ) * ((m.factorial : ℝ) * (M * (r / R) ^ N) ^ m) < 1) :
    ‖(Dc : ℂ) * (Matrix.of fun i k => G i (z k)).det‖ < 1 := by
  rw [norm_mul, Complex.norm_natCast]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (norm_det_le_factorial_mul_pow _ (holonomy_eval_matrix_entry_bound hR hG hM hvan hrR hz))
    (Nat.cast_nonneg _)) hsmall

/-- Evaluation-determinant vanishing criterion: integral cleared determinant plus the smallness condition force `det = 0`. -/
theorem holonomy_eval_matrix_det_eq_zero {m N : ℕ} {G : Fin m → ℂ → ℂ} {z : Fin m → ℂ}
    {R M r : ℝ} {Dc : ℕ} (hR : 0 < R) (hG : ∀ i, DiffContOnCl ℂ (G i) (Metric.ball (0 : ℂ) R))
    (hM : ∀ i, ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖G i w‖ ≤ M)
    (hvan : ∀ i, ∀ k : ℕ, k < N → iteratedDeriv k (G i) 0 = 0) (hrR : r ≤ R)
    (hz : ∀ k, z k ∈ Metric.closedBall (0 : ℂ) r) (hDc : 0 < Dc)
    (hint : ∃ a : ℤ, (Dc : ℂ) * (Matrix.of fun i k => G i (z k)).det = (a : ℂ))
    (hsmall : (Dc : ℝ) * ((m.factorial : ℝ) * (M * (r / R) ^ N) ^ m) < 1) :
    (Matrix.of fun i k => G i (z k)).det = 0 :=
  det_eq_zero_of_int_clear_lt_one _ hDc (holonomy_eval_matrix_entry_bound hR hG hM hvan hrR hz)
    hint hsmall

/-- Contrapositive form: a nonzero integral-cleared evaluation determinant forces `1 ≤ Dc * m! * (M (r/R)^N)^m`. -/
theorem S5_evaluation_determinant_contradiction {m N : ℕ} {G : Fin m → ℂ → ℂ} {z : Fin m → ℂ}
    {R M r : ℝ} {Dc : ℕ} (hR : 0 < R) (hG : ∀ i, DiffContOnCl ℂ (G i) (Metric.ball (0 : ℂ) R))
    (hM : ∀ i, ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖G i w‖ ≤ M)
    (hvan : ∀ i, ∀ k : ℕ, k < N → iteratedDeriv k (G i) 0 = 0) (hrR : r ≤ R)
    (hz : ∀ k, z k ∈ Metric.closedBall (0 : ℂ) r) (hDc : 0 < Dc)
    (hint : ∃ a : ℤ, (Dc : ℂ) * (Matrix.of fun i k => G i (z k)).det = (a : ℂ))
    (hdet : (Matrix.of fun i k => G i (z k)).det ≠ 0) :
    1 ≤ (Dc : ℝ) * ((m.factorial : ℝ) * (M * (r / R) ^ N) ^ m) := by
  by_contra hlt
  exact hdet (holonomy_eval_matrix_det_eq_zero hR hG hM hvan hrR hz hDc hint (not_le.mp hlt))

/-- Evaluation criterion at the scaled roots of unity `r ζ^k`, `k : Fin m`. -/
theorem holonomy_eval_roots_of_unity_det_eq_zero {m N : ℕ} {G : Fin m → ℂ → ℂ} {ζ : ℂ}
    {R M r : ℝ} {Dc : ℕ} (hm : 1 ≤ m) (hζ : IsPrimitiveRoot ζ m) (hr : 0 ≤ r)
    (hR : 0 < R) (hG : ∀ i, DiffContOnCl ℂ (G i) (Metric.ball (0 : ℂ) R))
    (hM : ∀ i, ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖G i w‖ ≤ M)
    (hvan : ∀ i, ∀ k : ℕ, k < N → iteratedDeriv k (G i) 0 = 0) (hrR : r ≤ R) (hDc : 0 < Dc)
    (hint : ∃ a : ℤ,
      (Dc : ℂ) * (Matrix.of fun i (k : Fin m) => G i ((r : ℂ) * ζ ^ (k : ℕ))).det = (a : ℂ))
    (hsmall : (Dc : ℝ) * ((m.factorial : ℝ) * (M * (r / R) ^ N) ^ m) < 1) :
    (Matrix.of fun i (k : Fin m) => G i ((r : ℂ) * ζ ^ (k : ℕ))).det = 0 := by
  refine holonomy_eval_matrix_det_eq_zero hR hG hM hvan hrR (fun k => ?_) hDc hint hsmall
  rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr, norm_root_of_unity_pow hm hζ, mul_one]

/-! ## Section 4: `S6` Rank-7 Uniform Denominator & CDT Uniformizer Facts -/

/-- The rank-7 (`j ≤ 6`) `S6` denominator `∏_{i<6} lcm[1..⌊n/(i+1)⌋]`. -/
def cdtRank7Denom (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range 6, PiTower.ArcsinDenominatorAndS6.lcmUpto (n / (i + 1))

/-- `lcm[1..n] > 0`. -/
theorem lcmUpto_pos (n : ℕ) : 0 < PiTower.ArcsinDenominatorAndS6.lcmUpto n := by
  unfold PiTower.ArcsinDenominatorAndS6.lcmUpto
  refine Nat.pos_of_ne_zero fun h => ?_
  rw [Finset.lcm_eq_zero_iff] at h
  obtain ⟨k, hk, hk0⟩ := h
  simp only [id] at hk0
  subst hk0
  simp at hk

/-- The rank-7 `S6` denominator is positive. -/
theorem cdtRank7Denom_pos (n : ℕ) : 0 < cdtRank7Denom n :=
  Finset.prod_pos fun _ _ => lcmUpto_pos _

/-- One denominator for all seven powers: `cdtRank7Denom n * coeff n (Bser ^ j) ∈ ℤ` for every `j ≤ 6`. -/
theorem cdt_rank7_S6_uniform_denominator (j : Fin 7) (n : ℕ) : ∃ z : ℤ,
    (cdtRank7Denom n : ℚ) * PowerSeries.coeff n (PiTower.ArcsinDenominatorAndS6.Bser ^ (j : ℕ)) =
      (z : ℚ) := by
  have hdvd : (∏ i ∈ Finset.range (j : ℕ), PiTower.ArcsinDenominatorAndS6.lcmUpto (n / (i + 1)))
      ∣ cdtRank7Denom n :=
    Finset.prod_dvd_prod_of_subset _ _ _
      (Finset.range_subset_range.mpr (Nat.le_of_lt_succ j.isLt))
  exact PiTower.ArcsinDenominatorAndS6.exists_int_of_dvd hdvd
    (PiTower.ArcsinDenominatorAndS6.lcm_pow_denominator_type
      PiTower.ArcsinDenominatorAndS6.coeff_Bser_denom j n)

/-- CDT's uniformizer `ψ(z) = sin(2z)/2` is analytic at `0`. -/
theorem psiPi_analyticAt : AnalyticAt ℂ PiTower.CalegariDimitrovTangPi.psiPi 0 := by
  have hd : Differentiable ℂ PiTower.CalegariDimitrovTangPi.psiPi := by
    unfold PiTower.CalegariDimitrovTangPi.psiPi; fun_prop
  exact hd.analyticAt 0

/-- CDT §3.3 overconvergence at `ψ`: `exp(τ₆) < ‖ψ' 0‖ * 7^2` (`7.55 < 49`). -/
theorem cdt_overconvergence_psi :
    Real.exp (PiTower.CalegariDimitrovTangPi.sharpenedCap 6 : ℝ) <
      ‖deriv PiTower.CalegariDimitrovTangPi.psiPi 0‖ * (7 : ℝ) ^ (2 : ℕ) := by
  rw [PiTower.CalegariDimitrovTangPi.deriv_psiPi_zero, norm_one, one_mul]
  have h := PiTower.CalegariDimitrovTangPi.exp_sharpenedCap_six_lt_eight
  norm_num at h ⊢
  linarith

/-! ## Section 5: CDT §3.3 Conditional Assembly -/

/-- Conditional holonomy irrationality bridge for a general real `c` (tag:
`restatement (conditional)`, zero unconditional credit). Explicit hypotheses:
(i) `hindep`: `1, H, …, H^6` are linearly independent over `ℂ[w]` on `U`;
(ii) `haux`: for every denominator `q ≥ 1` there is a nonzero auxiliary combination
`∑ P_j H^j` whose jets vanish below the cutoff, with denominators `d n ≤ C * D ^ n` and a
`DiffContOnCl` pullback extension bounded by `M` on the sphere. Only the integrality of the
`d n`-cleared Taylor coefficients is conditional on `c = p / q`, so `haux` is an analytic claim
that is not vacuous for irrational `c`. Integrality is on the Taylor coefficients of
`∑ P_j H^j` at `0`, not of the pullback. The proof runs `cauchy_sphere_holonomy_linear_relation`
and contradicts (i). -/
theorem holonomy_irrational_of_cauchy_sphere_pullback {c : ℝ} {U : Set ℂ} {H φ Φ : ℂ → ℂ}
    {R D : ℝ}
    (hHU : AnalyticOnNhd ℂ H U) (hU_conn : IsPreconnected U) (h0U : (0 : ℂ) ∈ U)
    (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = 0) (hdφ0 : deriv φ 0 ≠ 0)
    (hΦ : AnalyticAt ℂ Φ 0) (hΦ0 : Φ 0 ≠ 0)
    (hR : 0 < R) (hD : 0 < D) (hDR : D < ‖deriv φ 0‖ * R)
    (hindep : ∀ P : Fin 7 → ℂ[X],
      (∀ w ∈ U, ∑ j : Fin 7, (P j).eval w * H w ^ (j : ℕ) = 0) → ∀ j, P j = 0)
    (haux : ∀ q : ℕ, 0 < q →
      ∃ (P : Fin 7 → ℂ[X]) (G : ℂ → ℂ) (d : ℕ → ℕ) (C M : ℝ) (K₀ : ℕ),
        (∃ j, P j ≠ 0) ∧ 0 < C ∧ 0 < M ∧
        denomCutoff (‖deriv φ 0‖ * R) D C (M / ‖Φ 0‖) 0 ≤ K₀ ∧
        G =ᶠ[nhds (0 : ℂ)]
          (fun z : ℂ => Φ z * ∑ j : Fin 7, (P j).eval (φ z) * H (φ z) ^ (j : ℕ)) ∧
        DiffContOnCl ℂ G (Metric.ball (0 : ℂ) R) ∧
        (∀ z ∈ Metric.sphere (0 : ℂ) R, ‖G z‖ ≤ M) ∧
        (∀ n : ℕ, K₀ ≤ n → 1 ≤ d n) ∧
        (∀ n : ℕ, K₀ ≤ n → (d n : ℝ) ≤ C * D ^ n) ∧
        (∀ n : ℕ, n < K₀ → iteratedDeriv n
            (fun w : ℂ => ∑ j : Fin 7, (P j).eval w * H w ^ (j : ℕ)) 0 = 0) ∧
        (∀ p : ℤ, c = (p : ℝ) / (q : ℝ) → ∀ n : ℕ, ∃ a : ℤ,
          (d n : ℂ) * (iteratedDeriv n
            (fun w : ℂ => ∑ j : Fin 7, (P j).eval w * H w ^ (j : ℕ)) 0 /
              (n.factorial : ℂ)) = (a : ℂ))) :
    Irrational c := by
  rintro ⟨x, hx⟩
  have hq : 0 < x.den := x.den_pos
  have hc : c = (x.num : ℝ) / (x.den : ℝ) := by rw [← hx, Rat.cast_def]
  obtain ⟨P, G, d, C, M, K₀, hPne, hC, hM, hK₀, hG_eq, hG_diff, hG_sphere, hd_pos, hd_growth,
    hjet, hF_int⟩ := haux x.den hq
  have hF_int := hF_int x.num hc
  have hfU : ∀ j : Fin 7, AnalyticOnNhd ℂ (fun w => H w ^ (j : ℕ)) U := fun j => hHU.pow _
  have hrel := cauchy_sphere_holonomy_linear_relation (f := fun j w => H w ^ (j : ℕ)) hfU
    hU_conn h0U hφ hΦ hφ0 hΦ0 hdφ0 hR hD hDR hC hM hK₀ hG_eq hG_diff hG_sphere hd_pos hd_growth
    hF_int hjet
  obtain ⟨j, hj⟩ := hPne
  exact hj (hindep P hrel j)

/-- Parameter instantiation of `holonomy_irrational_of_cauchy_sphere_pullback` at `c = π`
(tag: `restatement (conditional)`, zero unconditional credit): uniformizer `ψ = psiPi`
(`ψ 0 = 0`, `ψ' 0 = 1`), radius `7^2` on the `z`-disc, denominator rate `exp(τ₆)`,
`τ₆ = 283/140`, following the `(R = 7, R_eff = 7^2, D = 8)` convention of
`CalegariDimitrovTangPi.cdt_pi_rank7_witness_collapse`. Overconvergence `exp(τ₆) < 49` is
discharged from `CalegariDimitrovTangPi`; `hindep` and `haux` stay explicit hypotheses, and
Mathlib's irrationality of `π` is not used.

Caveat: these parameters are NOT validated against CDT Thm 2.1. A rough count suggests that a
single auxiliary function cannot meet `haux` here: on `|z| = 49`, `|ψ z|` reaches about
`e^98 / 4`, so degree-`L` coefficients force `M ≈ e^(97 L)` and a cutoff `K₀ ≈ 52 L`, while
seven degree-`L` polynomials give only `7 (L + 1)` unknowns. -/
theorem cdt_pi_holonomy_contradiction_of_pullback_integrality {U : Set ℂ} {H Φ : ℂ → ℂ}
    (hHU : AnalyticOnNhd ℂ H U) (hU_conn : IsPreconnected U) (h0U : (0 : ℂ) ∈ U)
    (hΦ : AnalyticAt ℂ Φ 0) (hΦ0 : Φ 0 ≠ 0)
    (hindep : ∀ P : Fin 7 → ℂ[X],
      (∀ w ∈ U, ∑ j : Fin 7, (P j).eval w * H w ^ (j : ℕ) = 0) → ∀ j, P j = 0)
    (haux : ∀ q : ℕ, 0 < q →
      ∃ (P : Fin 7 → ℂ[X]) (G : ℂ → ℂ) (d : ℕ → ℕ) (C M : ℝ) (K₀ : ℕ),
        (∃ j, P j ≠ 0) ∧ 0 < C ∧ 0 < M ∧
        denomCutoff ((7 : ℝ) ^ (2 : ℕ)) (Real.exp (PiTower.CalegariDimitrovTangPi.sharpenedCap 6))
          C (M / ‖Φ 0‖) 0 ≤ K₀ ∧
        G =ᶠ[nhds (0 : ℂ)]
          (fun z : ℂ => Φ z * ∑ j : Fin 7,
            (P j).eval (PiTower.CalegariDimitrovTangPi.psiPi z) *
              H (PiTower.CalegariDimitrovTangPi.psiPi z) ^ (j : ℕ)) ∧
        DiffContOnCl ℂ G (Metric.ball (0 : ℂ) ((7 : ℝ) ^ (2 : ℕ))) ∧
        (∀ z ∈ Metric.sphere (0 : ℂ) ((7 : ℝ) ^ (2 : ℕ)), ‖G z‖ ≤ M) ∧
        (∀ n : ℕ, K₀ ≤ n → 1 ≤ d n) ∧
        (∀ n : ℕ, K₀ ≤ n → (d n : ℝ) ≤
          C * Real.exp (PiTower.CalegariDimitrovTangPi.sharpenedCap 6) ^ n) ∧
        (∀ n : ℕ, n < K₀ → iteratedDeriv n
            (fun w : ℂ => ∑ j : Fin 7, (P j).eval w * H w ^ (j : ℕ)) 0 = 0) ∧
        (∀ p : ℤ, Real.pi = (p : ℝ) / (q : ℝ) → ∀ n : ℕ, ∃ a : ℤ,
          (d n : ℂ) * (iteratedDeriv n
            (fun w : ℂ => ∑ j : Fin 7, (P j).eval w * H w ^ (j : ℕ)) 0 /
              (n.factorial : ℂ)) = (a : ℂ))) :
    Irrational Real.pi := by
  have hReff : ‖deriv PiTower.CalegariDimitrovTangPi.psiPi 0‖ * (7 : ℝ) ^ (2 : ℕ) =
      (7 : ℝ) ^ (2 : ℕ) := by
    rw [PiTower.CalegariDimitrovTangPi.deriv_psiPi_zero, norm_one, one_mul]
  refine holonomy_irrational_of_cauchy_sphere_pullback (R := (7 : ℝ) ^ (2 : ℕ))
    (D := Real.exp (PiTower.CalegariDimitrovTangPi.sharpenedCap 6)) hHU hU_conn h0U
    psiPi_analyticAt PiTower.CalegariDimitrovTangPi.psiPi_zero
    (by rw [PiTower.CalegariDimitrovTangPi.deriv_psiPi_zero]; exact one_ne_zero)
    hΦ hΦ0 (by positivity) (Real.exp_pos _) cdt_overconvergence_psi hindep ?_
  intro q hq
  obtain ⟨P, G, d, C, M, K₀, hPne, hC, hM, hK₀, hrest⟩ := haux q hq
  exact ⟨P, G, d, C, M, K₀, hPne, hC, hM, by rwa [hReff], hrest⟩

/-! ## Section 6: O3 Hypothesis-Necessity Witness for Overconvergence -/

/-- The statement of `cauchy_sphere_holonomy_linear_relation` with `D < ‖φ' 0‖ * R` weakened to `D ≤ ‖φ' 0‖ * R`. -/
def CauchySphereRelationWeakOverconvergence : Prop :=
  ∀ (m K₀ : ℕ) (P : Fin m → ℂ[X]) (f : Fin m → ℂ → ℂ) (φ Φ G_ext : ℂ → ℂ) (d : ℕ → ℕ)
    (R D C M : ℝ) (U : Set ℂ),
    (∀ j : Fin m, AnalyticOnNhd ℂ (f j) U) → IsPreconnected U → (0 : ℂ) ∈ U →
    AnalyticAt ℂ φ 0 → AnalyticAt ℂ Φ 0 → φ 0 = 0 → Φ 0 ≠ 0 → deriv φ 0 ≠ 0 →
    0 < R → 0 < D → D ≤ ‖deriv φ 0‖ * R → 0 < C → 0 < M →
    denomCutoff (‖deriv φ 0‖ * R) D C (M / ‖Φ 0‖) 0 ≤ K₀ →
    G_ext =ᶠ[nhds (0 : ℂ)] (fun z : ℂ => Φ z * ∑ j : Fin m, (P j).eval (φ z) * f j (φ z)) →
    DiffContOnCl ℂ G_ext (Metric.ball (0 : ℂ) R) →
    (∀ z ∈ Metric.sphere (0 : ℂ) R, ‖G_ext z‖ ≤ M) →
    (∀ n : ℕ, K₀ ≤ n → 1 ≤ d n) →
    (∀ n : ℕ, K₀ ≤ n → (d n : ℝ) ≤ C * D ^ n) →
    (∀ n : ℕ, ∃ z : ℤ,
      (d n : ℂ) * (iteratedDeriv n (fun w : ℂ => ∑ j : Fin m, (P j).eval w * f j w) 0 /
        (n.factorial : ℂ)) = (z : ℂ)) →
    (∀ n : ℕ, n < K₀ →
      iteratedDeriv n (fun w : ℂ => ∑ j : Fin m, (P j).eval w * f j w) 0 = 0) →
    ∀ w ∈ U, ∑ j : Fin m, (P j).eval w * f j w = 0

/-- O3 hypothesis-necessity witness: the weakened statement is false (take `m = 1`, `P = 1`, `f w = w`, `φ = id`, `Φ = 1`, `d = 1`, `R = D = C = M = 1`, `K₀ = 1`; every other hypothesis holds but `f 1 = 1 ≠ 0`). Strict `<` cannot be relaxed to `≤`. At this point `‖φ' 0‖ * R = D = 1`, so `denomCutoff` divides by `log 1 = 0` and the cutoff hypothesis holds through Lean's `x / 0 = 0`; see `O3_overconvergence_hypothesis_necessary_strict` for a witness with a genuine division. -/
theorem O3_overconvergence_hypothesis_necessary : ¬ CauchySphereRelationWeakOverconvergence := by
  intro h
  have hid : (fun w : ℂ => ∑ _j : Fin 1, (1 : ℂ[X]).eval w * w) =
      fun w : ℂ => (Polynomial.X : ℂ[X]).eval w := by
    funext w; simp
  have hderiv : deriv (fun z : ℂ => z) 0 = 1 := by simp
  have hcut : denomCutoff (‖deriv (fun z : ℂ => z) 0‖ * 1) 1 1 (1 / ‖(1 : ℂ)‖) 0 ≤ 1 := by
    rw [hderiv]; unfold denomCutoff; simp
  have key := h 1 1 (fun _ => 1) (fun _ w => w) (fun z => z) (fun _ => 1)
    (fun z : ℂ => (fun _ : ℂ => (1 : ℂ)) z *
      ∑ j : Fin 1, ((fun _ : Fin 1 => (1 : ℂ[X])) j).eval ((fun z : ℂ => z) z) *
        (fun (_ : Fin 1) (w : ℂ) => w) j ((fun z : ℂ => z) z))
    (fun _ => 1) 1 1 1 1 Set.univ
    (fun _ => analyticOnNhd_id) isPreconnected_univ (Set.mem_univ _)
    analyticAt_id analyticAt_const rfl one_ne_zero (by rw [hderiv]; exact one_ne_zero)
    one_pos one_pos (by rw [hderiv]; simp) one_pos one_pos hcut Filter.EventuallyEq.rfl
    (by
      have : Differentiable ℂ (fun z : ℂ => (1 : ℂ) * ∑ _j : Fin 1, (1 : ℂ[X]).eval z * z) := by
        simp
      exact this.diffContOnCl)
    (by intro z hz; simpa using (le_of_eq (by simpa using hz : ‖z‖ = 1)))
    (fun _ _ => le_rfl) (fun n _ => by simp)
    (by
      intro n
      refine ⟨if 1 = n then 1 else 0, ?_⟩
      have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [hid, iteratedDeriv_polynomial_eval_zero, Polynomial.coeff_X]
      split_ifs <;> simp [hfac])
    (by
      intro n hn
      have hn0 : n = 0 := by omega
      subst hn0
      simp)
  have := key 1 (Set.mem_univ _)
  simp at this

/-- The statement of `cauchy_sphere_holonomy_linear_relation` with the overconvergence hypothesis `D < ‖φ' 0‖ * R` removed. -/
def CauchySphereRelationWithoutOverconvergence : Prop :=
  ∀ (m K₀ : ℕ) (P : Fin m → ℂ[X]) (f : Fin m → ℂ → ℂ) (φ Φ G_ext : ℂ → ℂ) (d : ℕ → ℕ)
    (R D C M : ℝ) (U : Set ℂ),
    (∀ j : Fin m, AnalyticOnNhd ℂ (f j) U) → IsPreconnected U → (0 : ℂ) ∈ U →
    AnalyticAt ℂ φ 0 → AnalyticAt ℂ Φ 0 → φ 0 = 0 → Φ 0 ≠ 0 → deriv φ 0 ≠ 0 →
    0 < R → 0 < D → 0 < C → 0 < M →
    denomCutoff (‖deriv φ 0‖ * R) D C (M / ‖Φ 0‖) 0 ≤ K₀ →
    G_ext =ᶠ[nhds (0 : ℂ)] (fun z : ℂ => Φ z * ∑ j : Fin m, (P j).eval (φ z) * f j (φ z)) →
    DiffContOnCl ℂ G_ext (Metric.ball (0 : ℂ) R) →
    (∀ z ∈ Metric.sphere (0 : ℂ) R, ‖G_ext z‖ ≤ M) →
    (∀ n : ℕ, K₀ ≤ n → 1 ≤ d n) →
    (∀ n : ℕ, K₀ ≤ n → (d n : ℝ) ≤ C * D ^ n) →
    (∀ n : ℕ, ∃ z : ℤ,
      (d n : ℂ) * (iteratedDeriv n (fun w : ℂ => ∑ j : Fin m, (P j).eval w * f j w) 0 /
        (n.factorial : ℂ)) = (z : ℂ)) →
    (∀ n : ℕ, n < K₀ →
      iteratedDeriv n (fun w : ℂ => ∑ j : Fin m, (P j).eval w * f j w) 0 = 0) →
    ∀ w ∈ U, ∑ j : Fin m, (P j).eval w * f j w = 0

/-- O3 hypothesis-necessity witness away from the degenerate point: with the overconvergence
hypothesis dropped, the statement is false at `R = 1/2`, `D = 1` (so `D = 2 * ‖φ' 0‖ * R`), with
`m = 1`, `P = 1`, `f w = w`, `φ = id`, `Φ = 1`, `d = 1`, `C = M = 1`, `K₀ = 1`. Here the cutoff
divides by `log (1/2) ≠ 0`. -/
theorem O3_overconvergence_hypothesis_necessary_strict :
    ¬ CauchySphereRelationWithoutOverconvergence := by
  intro h
  have hid : (fun w : ℂ => ∑ _j : Fin 1, (1 : ℂ[X]).eval w * w) =
      fun w : ℂ => (Polynomial.X : ℂ[X]).eval w := by
    funext w; simp
  have hderiv : deriv (fun z : ℂ => z) 0 = 1 := by simp
  have hcut : denomCutoff (‖deriv (fun z : ℂ => z) 0‖ * (1 / 2)) 1 1 (1 / ‖(1 : ℂ)‖) 0 ≤ 1 := by
    rw [hderiv]; unfold denomCutoff; simp
  have key := h 1 1 (fun _ => 1) (fun _ w => w) (fun z => z) (fun _ => 1)
    (fun z : ℂ => (fun _ : ℂ => (1 : ℂ)) z *
      ∑ j : Fin 1, ((fun _ : Fin 1 => (1 : ℂ[X])) j).eval ((fun z : ℂ => z) z) *
        (fun (_ : Fin 1) (w : ℂ) => w) j ((fun z : ℂ => z) z))
    (fun _ => 1) (1 / 2) 1 1 1 Set.univ
    (fun _ => analyticOnNhd_id) isPreconnected_univ (Set.mem_univ _)
    analyticAt_id analyticAt_const rfl one_ne_zero (by rw [hderiv]; exact one_ne_zero)
    (by norm_num) one_pos one_pos one_pos hcut Filter.EventuallyEq.rfl
    (by
      have : Differentiable ℂ (fun z : ℂ => (1 : ℂ) * ∑ _j : Fin 1, (1 : ℂ[X]).eval z * z) := by
        simp
      exact this.diffContOnCl)
    (by
      intro z hz
      have hz' : ‖z‖ = 1 / 2 := by simpa using hz
      simp only [Finset.univ_unique, Finset.sum_singleton, Polynomial.eval_one, one_mul]
      rw [hz']; norm_num)
    (fun _ _ => le_rfl) (fun n _ => by simp)
    (by
      intro n
      refine ⟨if 1 = n then 1 else 0, ?_⟩
      have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [hid, iteratedDeriv_polynomial_eval_zero, Polynomial.coeff_X]
      split_ifs <;> simp [hfac])
    (by
      intro n hn
      have hn0 : n = 0 := by omega
      subst hn0
      simp)
  have := key 1 (Set.mem_univ _)
  simp at this

end PiTower.HolonomyCauchyAndVandermonde
