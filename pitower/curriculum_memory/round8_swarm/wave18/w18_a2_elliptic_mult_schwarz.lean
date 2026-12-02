import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import PiTower.Verified.Round8SchneiderEllipticFoundation

/-
# Multiplicity Schwarz Bound and Elliptic Extrapolation (`PiTower.Staging.W18A2EllipticMultSchwarz`)

Formalizes the multiplicity zero-factorization lemma, the multiplicity Schwarz derivative
bound, and the generalized elliptic extrapolation inequality for `MvPolynomial` expressions
in `(z, ℘[L](z))`.

Main components:
1. Multiplicity zero factorization (`exists_entire_factor_of_mult_zeros`).
2. Multiplicity Schwarz derivative bound (`schwarz_mult_iteratedDeriv_bound`).
3. Generalized elliptic extrapolation inequality (`elliptic_extrapolation_bound`).
4. O3 necessity and zero-order controls (`o3_factor_requires_vanishing`,
   `o3_elliptic_extrapolation_at_zero_order`).
-/

namespace PiTower.Staging.W18A2EllipticMultSchwarz

open Complex Real Filter Topology
open PiTower.Round8SchneiderEllipticFoundation

section LocalFactorizationHelpers

/-- Local equality on a neighborhood preserves all iterated derivatives at the center. -/
private lemma eventuallyEq_iteratedDeriv_eq {f g : ℂ → ℂ} {c : ℂ} :
    ∀ n : ℕ, f =ᶠ[𝓝 c] g → iteratedDeriv n f c = iteratedDeriv n g c
  | 0, h => by simp [iteratedDeriv_zero, h.eq_of_nhds]
  | n + 1, h => by
    have hderiv : deriv f =ᶠ[𝓝 c] deriv g := by
      filter_upwards [h.eventually_nhds] with z hz
      exact Filter.EventuallyEq.deriv_eq hz
    simpa [iteratedDeriv_succ'] using eventuallyEq_iteratedDeriv_eq n hderiv

/-- For `H` analytic at `0` and `k < N`, the `k`-th derivative of `w ↦ w ^ N * H w` at `0`
vanishes. -/
private lemma iteratedDeriv_pow_mul_eq_zero_of_lt {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0)
    {N k : ℕ} (hk : k < N) :
    iteratedDeriv k (fun w : ℂ => w ^ N * H w) 0 = 0 := by
  have hpow_cd : ContDiffAt ℂ k (fun w : ℂ => w ^ N) 0 :=
    ((analyticAt_id (𝕜 := ℂ)).pow N).contDiffAt.of_le le_top
  have hH_cd : ContDiffAt ℂ k H 0 := hH.contDiffAt.of_le le_top
  change iteratedDeriv k ((fun w : ℂ => w ^ N) * H) 0 = 0
  rw [iteratedDeriv_mul (n := k) (x := (0 : ℂ)) hpow_cd hH_cd]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hni : N - i ≠ 0 := by omega
  rw [iteratedDeriv_pow, zero_pow hni]
  ring

/-- For `H` analytic at `0`, the `N`-th derivative of `w ↦ w ^ N * H w` at `0` equals
`(N.factorial : ℂ) * H 0`. -/
private lemma iteratedDeriv_pow_mul_self {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0) (N : ℕ) :
    iteratedDeriv N (fun w : ℂ => w ^ N * H w) 0 = (N.factorial : ℂ) * H 0 := by
  have hpow_cd : ContDiffAt ℂ N (fun w : ℂ => w ^ N) 0 :=
    ((analyticAt_id (𝕜 := ℂ)).pow N).contDiffAt.of_le le_top
  have hH_cd : ContDiffAt ℂ N H 0 := hH.contDiffAt.of_le le_top
  change iteratedDeriv N ((fun w : ℂ => w ^ N) * H) 0 = _
  rw [iteratedDeriv_mul (n := N) (x := (0 : ℂ)) hpow_cd hH_cd]
  rw [Finset.sum_eq_single N]
  · rw [iteratedDeriv_pow, Nat.descFactorial_self]
    simp
  · intro i hi hne
    have hiN : i < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
    have hni : N - i ≠ 0 := by omega
    rw [iteratedDeriv_pow, zero_pow hni]
    ring
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) hnot

/-- Shifted to `c`, for `H` analytic at `c` and `k < N`, the `k`-th derivative of
`z ↦ (z - c) ^ N * H z` at `c` vanishes. -/
private lemma iteratedDeriv_sub_pow_mul_eq_zero_of_lt {H : ℂ → ℂ} {c : ℂ}
    (hH : AnalyticAt ℂ H c) {N k : ℕ} (hk : k < N) :
    iteratedDeriv k (fun z : ℂ => (z - c) ^ N * H z) c = 0 := by
  have hshift := congrFun (iteratedDeriv_comp_add_const k (fun z : ℂ => (z - c) ^ N * H z) c) 0
  simp only [zero_add, add_sub_cancel_right] at hshift
  rw [← hshift]
  have hHc : AnalyticAt ℂ (fun w : ℂ => H (w + c)) 0 := by
    let shift : ℂ → ℂ := fun w => w + c
    have hcomp : AnalyticAt ℂ shift 0 := analyticAt_id.add analyticAt_const
    have hH0 : AnalyticAt ℂ H (shift 0) := by simpa [shift] using hH
    exact hH0.comp hcomp
  exact iteratedDeriv_pow_mul_eq_zero_of_lt hHc hk

/-- Shifted to `c`, for `H` analytic at `c`, the `N`-th derivative of `z ↦ (z - c) ^ N * H z`
at `c` equals `(N.factorial : ℂ) * H c`. -/
private lemma iteratedDeriv_sub_pow_mul_self {H : ℂ → ℂ} {c : ℂ}
    (hH : AnalyticAt ℂ H c) (N : ℕ) :
    iteratedDeriv N (fun z : ℂ => (z - c) ^ N * H z) c = (N.factorial : ℂ) * H c := by
  have hshift := congrFun (iteratedDeriv_comp_add_const N (fun z : ℂ => (z - c) ^ N * H z) c) 0
  simp only [zero_add, add_sub_cancel_right] at hshift
  rw [← hshift]
  have hHc : AnalyticAt ℂ (fun w : ℂ => H (w + c)) 0 := by
    let shift : ℂ → ℂ := fun w => w + c
    have hcomp : AnalyticAt ℂ shift 0 := analyticAt_id.add analyticAt_const
    have hH0 : AnalyticAt ℂ H (shift 0) := by simpa [shift] using hH
    exact hH0.comp hcomp
  simpa using iteratedDeriv_pow_mul_self hHc N

/-- Local Taylor factorization: if `F` is analytic at `c` and vanishes to order `M` at `c`,
then `F z = (z - c) ^ M * H z` for a function `H` analytic at `c` satisfying
`iteratedDeriv M F c = (M.factorial : ℂ) * H c`. -/
private lemma analyticAt_eq_sub_pow_mul_of_vanish {F : ℂ → ℂ} {c : ℂ}
    (hF : AnalyticAt ℂ F c) (M : ℕ) (hvan : ∀ t < M, iteratedDeriv t F c = 0) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H c ∧
      (∀ z : ℂ, F z = (z - c) ^ M * H z) ∧
      iteratedDeriv M F c = (M.factorial : ℂ) * H c := by
  let fShift : ℂ → ℂ := fun w => F (w + c)
  have hfShift_an : AnalyticAt ℂ fShift 0 := by
    let shift : ℂ → ℂ := fun w => w + c
    have hcomp : AnalyticAt ℂ shift 0 := analyticAt_id.add analyticAt_const
    have hF0 : AnalyticAt ℂ F (shift 0) := by simpa [shift] using hF
    exact hF0.comp hcomp
  obtain ⟨G, hG_an, hG_eq⟩ := hfShift_an.exists_eq_sum_add_pow_mul M
  have hG_simp : ∀ w : ℂ, F (w + c) = w ^ M * G w := by
    intro w
    have hsum0 : ∑ i ∈ Finset.range M, (w ^ i / (i.factorial : ℂ)) • iteratedDeriv i fShift 0 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hderiv_eq : iteratedDeriv i fShift 0 = iteratedDeriv i F c := by
        simpa [fShift] using congrFun (iteratedDeriv_comp_add_const i F c) 0
      rw [hderiv_eq, hvan i (Finset.mem_range.mp hi), smul_zero]
    have hEq := hG_eq w
    rw [hsum0, zero_add, smul_eq_mul] at hEq
    exact hEq
  let H : ℂ → ℂ := fun z => G (z - c)
  have hH_an : AnalyticAt ℂ H c := by
    let unshift : ℂ → ℂ := fun z => z - c
    have hsub : AnalyticAt ℂ unshift c := analyticAt_id.sub analyticAt_const
    have hG0 : AnalyticAt ℂ G (unshift c) := by simpa [unshift, sub_self] using hG_an
    exact hG0.comp hsub
  have hF_eq : ∀ z : ℂ, F z = (z - c) ^ M * H z := fun z => by
    simpa [H, sub_add_cancel] using hG_simp (z - c)
  have hF_deriv : iteratedDeriv M F c = (M.factorial : ℂ) * H c := by
    have hfun : F = fun z : ℂ => (z - c) ^ M * H z := funext hF_eq
    rw [hfun]
    exact iteratedDeriv_sub_pow_mul_self hH_an M
  exact ⟨H, hH_an, hF_eq, hF_deriv⟩

/-- Single-point entire multiplicity factorization using `analyticAt_iterate_dslope`. -/
private lemma exists_entire_factor_of_pow_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℂ) :
    ∀ m : ℕ, (∀ t < m, iteratedDeriv t f c = 0) →
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z : ℂ, f z = (z - c) ^ m * g z
  | 0, _ => ⟨f, hf, fun z => by simp⟩
  | m + 1, hvan => by
    have hfc : f c = 0 := by simpa [iteratedDeriv_zero] using hvan 0 (Nat.zero_lt_succ m)
    let h : ℂ → ℂ := dslope f c
    have hh_an : ∀ z : ℂ, AnalyticAt ℂ h z := fun z =>
      by simpa [h] using analyticAt_iterate_dslope f c (fun w => hf.analyticAt w) 1 z
    have hh_diff : Differentiable ℂ h := fun z => (hh_an z).differentiableAt
    have hfh : ∀ z : ℂ, f z = (z - c) * h z := fun z => by
      simpa [h, smul_eq_mul] using (sub_smul_dslope_of_zero hfc z).symm
    have hh_van : ∀ t < m, iteratedDeriv t h c = 0 := by
      intro t ht
      induction t using Nat.strong_induction_on with
      | _ t iht =>
        have hft : iteratedDeriv (t + 1) f c = 0 := hvan (t + 1) (Nat.add_lt_add_right ht 1)
        have hlin_cd : ContDiffAt ℂ (t + 1 : ℕ) (fun z : ℂ => z - c) c :=
          (analyticAt_id.sub analyticAt_const).contDiffAt.of_le le_top
        have hh_cd : ContDiffAt ℂ (t + 1 : ℕ) h c := (hh_an c).contDiffAt.of_le le_top
        have hfun : f = (fun z : ℂ => z - c) * h := funext hfh
        rw [hfun, iteratedDeriv_mul (n := t + 1) (x := c) hlin_cd hh_cd] at hft
        have hsum_split :
            ∑ i ∈ Finset.range (t + 2),
              ((t + 1).choose i : ℂ) * iteratedDeriv i (fun z : ℂ => z - c) c *
                iteratedDeriv (t + 1 - i) h c =
            ((t + 1 : ℕ) : ℂ) * iteratedDeriv t h c := by
          rw [Finset.sum_eq_single 1]
          · have hderiv1 : iteratedDeriv 1 (fun z : ℂ => z - c) c = 1 := by
              rw [iteratedDeriv_one]
              simp
            simp [hderiv1]
          · intro i _ hi1
            rcases Nat.eq_zero_or_pos i with rfl | hi_pos
            · simp [iteratedDeriv_zero]
            · have hi2 : 2 ≤ i := by omega
              have hderiv_ge2 : iteratedDeriv i (fun z : ℂ => z - c) c = 0 := by
                have hd1 : deriv (fun z : ℂ => z - c) = fun _ => (1 : ℂ) := by
                  funext z; simp
                have hd2 : deriv (fun _ : ℂ => (1 : ℂ)) = fun _ => (0 : ℂ) := by
                  funext z; simp
                obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
                rw [iteratedDeriv_succ', hd1, iteratedDeriv_succ', hd2]
                simp
              simp [hderiv_ge2]
          · intro hnot
            exact absurd (Finset.mem_range.mpr (by omega)) hnot
        rw [hsum_split] at hft
        have hne : ((t + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t)
        exact (mul_eq_zero.mp hft).resolve_left hne
    obtain ⟨g, hg_diff, hg_eq⟩ := exists_entire_factor_of_pow_zero hh_diff c m hh_van
    refine ⟨g, hg_diff, fun z => ?_⟩
    rw [hfh z, hg_eq z, pow_succ]
    ring

end LocalFactorizationHelpers

section Gates

/-- Gate 1: Multi-point entire factorization with prescribed zero multiplicities. -/
theorem exists_entire_factor_of_mult_zeros :
    ∀ f : ℂ → ℂ, Differentiable ℂ f →
      ∀ (S : Finset ℂ) (μ : ℂ → ℕ),
        (∀ c ∈ S, ∀ t < μ c, iteratedDeriv t f c = 0) →
        ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
          ∀ z, f z = (∏ c ∈ S, (z - c) ^ μ c) * g z := by
  classical
  intro f hf S μ
  induction S using Finset.induction with
  | empty =>
    intro _
    exact ⟨f, hf, fun z => by simp⟩
  | insert a t ha ih =>
    intro hzero
    obtain ⟨g₀, hg₀_diff, hg₀_eq⟩ :=
      ih (fun c hc j hj => hzero c (Finset.mem_insert_of_mem hc) j hj)
    let P : ℂ → ℂ := fun z => ∏ c ∈ t, (z - c) ^ μ c
    have hP_diff : Differentiable ℂ P := by
      unfold P
      fun_prop
    have hPa_ne : P a ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun c hc => ?_
      exact pow_ne_zero _ (sub_ne_zero.mpr fun h => ha (h ▸ hc))
    have hfun_eq : f = P * g₀ := funext hg₀_eq
    have hg₀_van : ∀ j < μ a, iteratedDeriv j g₀ a = 0 := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ihj =>
        intro hj
        have hfj : iteratedDeriv j f a = 0 := hzero a (Finset.mem_insert_self a t) j hj
        have hP_cd : ContDiffAt ℂ (j : WithTop ℕ∞) P a :=
          (hP_diff.analyticAt a).contDiffAt.of_le le_top
        have hg₀_cd : ContDiffAt ℂ (j : WithTop ℕ∞) g₀ a :=
          (hg₀_diff.analyticAt a).contDiffAt.of_le le_top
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
    obtain ⟨g, hg_diff, hg_eq⟩ := exists_entire_factor_of_pow_zero hg₀_diff a (μ a) hg₀_van
    refine ⟨g, hg_diff, fun z => ?_⟩
    rw [hg₀_eq z, hg_eq z, Finset.prod_insert ha]
    ring

/-- Gate 2: Multiplicity Schwarz derivative bound on a disk of radius `R`. -/
theorem schwarz_mult_iteratedDeriv_bound :
    ∀ f : ℂ → ℂ, Differentiable ℂ f →
      ∀ (S : Finset ℂ) (μ : ℂ → ℕ) (r R B : ℝ),
        0 ≤ r → r < R →
        (∀ c ∈ S, ‖c‖ ≤ r) →
        (∀ c ∈ S, ∀ t < μ c, iteratedDeriv t f c = 0) →
        (∀ w : ℂ, ‖w‖ = R → ‖f w‖ ≤ B) →
        ∀ z₀ ∈ S,
          ‖iteratedDeriv (μ z₀) f z₀‖ ≤
            ((μ z₀).factorial : ℝ) * B * (2 * r) ^ (∑ c ∈ S.erase z₀, μ c) /
              (R - r) ^ (∑ c ∈ S, μ c) := by
  intro f hf S μ r R B hr hrR hS hzero hcircle z₀ hz₀
  obtain ⟨g, hg_diff, hg_eq⟩ := exists_entire_factor_of_mult_zeros f hf S μ hzero
  have hR_pos : 0 < R := lt_of_le_of_lt hr hrR
  have hsub_pos : 0 < R - r := sub_pos.mpr hrR
  let M : ℕ := ∑ c ∈ S, μ c
  have hU_bdd : Bornology.IsBounded (Metric.ball (0 : ℂ) R) := Metric.isBounded_ball
  have hg_cont : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) R) := hg_diff.diffContOnCl
  have hfront : ∀ w ∈ frontier (Metric.ball (0 : ℂ) R), ‖g w‖ ≤ B / (R - r) ^ M := by
    intro w hw
    have hw_sph : w ∈ Metric.sphere (0 : ℂ) R := Metric.frontier_ball_subset_sphere hw
    have hw_norm : ‖w‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hw_sph
    have hprod_low : (R - r) ^ M ≤ ‖∏ c ∈ S, (w - c) ^ μ c‖ := by
      rw [norm_prod, show (R - r) ^ M = ∏ c ∈ S, (R - r) ^ μ c by
        simpa [M] using (Finset.prod_pow_eq_pow_sum S μ (R - r)).symm]
      refine Finset.prod_le_prod₀ (fun _ _ => pow_nonneg hsub_pos.le _) fun c hc => ?_
      rw [norm_pow]
      have h1 : ‖w‖ - ‖c‖ ≤ ‖w - c‖ := norm_sub_norm_le w c
      have hc_le : ‖c‖ ≤ r := hS c hc
      exact pow_le_pow_left₀ hsub_pos.le (by linarith) (μ c)
    have hfw : ‖f w‖ ≤ B := hcircle w hw_norm
    have hfeq : ‖f w‖ = ‖∏ c ∈ S, (w - c) ^ μ c‖ * ‖g w‖ := by
      rw [hg_eq w, norm_mul]
    rw [le_div_iff₀ (pow_pos hsub_pos M)]
    calc ‖g w‖ * (R - r) ^ M
        ≤ ‖g w‖ * ‖∏ c ∈ S, (w - c) ^ μ c‖ := mul_le_mul_of_nonneg_left hprod_low (norm_nonneg _)
      _ = ‖f w‖ := by rw [hfeq, mul_comm]
      _ ≤ B := hfw
  have hz₀_cl : z₀ ∈ closure (Metric.ball (0 : ℂ) R) := by
    rw [closure_ball (0 : ℂ) hR_pos.ne', Metric.mem_closedBall, dist_zero_right]
    exact hrR.le.trans' (hS z₀ hz₀)
  have hg_z₀ : ‖g z₀‖ ≤ B / (R - r) ^ M :=
    Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hg_cont hfront hz₀_cl
  let H : ℂ → ℂ := fun z => (∏ c ∈ S.erase z₀, (z - c) ^ μ c) * g z
  have hH_diff : Differentiable ℂ H := by
    unfold H
    fun_prop
  have hf_eq_H : f = fun z : ℂ => (z - z₀) ^ μ z₀ * H z := by
    funext z
    rw [hg_eq z, ← Finset.mul_prod_erase S (fun c => (z - c) ^ μ c) hz₀]
    dsimp [H]
    ring
  have hderiv_eq : iteratedDeriv (μ z₀) f z₀ = ((μ z₀).factorial : ℂ) * H z₀ := by
    rw [hf_eq_H]
    exact iteratedDeriv_sub_pow_mul_self (hH_diff.analyticAt z₀) (μ z₀)
  have hprod_z₀ : ‖∏ c ∈ S.erase z₀, (z₀ - c) ^ μ c‖ ≤ (2 * r) ^ (∑ c ∈ S.erase z₀, μ c) := by
    rw [norm_prod, show (2 * r) ^ (∑ c ∈ S.erase z₀, μ c) =
        ∏ c ∈ S.erase z₀, (2 * r) ^ μ c by
      exact (Finset.prod_pow_eq_pow_sum (S.erase z₀) μ (2 * r)).symm]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c hc => ?_
    rw [norm_pow]
    have h1 : ‖z₀ - c‖ ≤ ‖z₀‖ + ‖c‖ := norm_sub_le z₀ c
    have hz₀_le : ‖z₀‖ ≤ r := hS z₀ hz₀
    have hc_le : ‖c‖ ≤ r := hS c (Finset.mem_of_mem_erase hc)
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) (μ c)
  have hHz₀ : ‖H z₀‖ ≤ (2 * r) ^ (∑ c ∈ S.erase z₀, μ c) * (B / (R - r) ^ M) := by
    dsimp [H]
    rw [norm_mul]
    exact mul_le_mul hprod_z₀ hg_z₀ (norm_nonneg _) (by positivity)
  rw [hderiv_eq, norm_mul, Complex.norm_natCast]
  calc ((μ z₀).factorial : ℝ) * ‖H z₀‖
      ≤ ((μ z₀).factorial : ℝ) * ((2 * r) ^ (∑ c ∈ S.erase z₀, μ c) * (B / (R - r) ^ M)) :=
        mul_le_mul_of_nonneg_left hHz₀ (Nat.cast_nonneg _)
    _ = ((μ z₀).factorial : ℝ) * B * (2 * r) ^ (∑ c ∈ S.erase z₀, μ c) /
          (R - r) ^ (∑ c ∈ S, μ c) := by
        dsimp [M]
        ring

end Gates

section EllipticExtrapolation

/-- Half-period lattice shift point `L.ω₁ / 2 + k * L.ω₁`. -/
private noncomputable def halfGridPt (L : PeriodPair) (k : ℕ) : ℂ :=
  L.ω₁ / 2 + (k : ℂ) * L.ω₁

/-- The half-grid points `halfGridPt L k` never lie in `L.lattice`. -/
private lemma halfGridPt_notMem_lattice (L : PeriodPair) (k : ℕ) :
    halfGridPt L k ∉ L.lattice := by
  intro hmem
  have hk_mem : (k : ℂ) * L.ω₁ ∈ L.lattice := by
    simpa using nat_mul_omega1_mem_lattice L k
  have hsub := L.lattice.sub_mem hmem hk_mem
  have heq : halfGridPt L k - (k : ℂ) * L.ω₁ = L.ω₁ / 2 := by
    dsimp [halfGridPt]
    ring
  rw [heq] at hsub
  exact L.ω₁_div_two_notMem_lattice hsub

/-- `halfGridPt L` is injective on `ℕ`. -/
private lemma halfGridPt_injective (L : PeriodPair) : Function.Injective (halfGridPt L) := by
  intro k₁ k₂ h
  dsimp [halfGridPt] at h
  have h1 : ((k₁ : ℂ) - (k₂ : ℂ)) * L.ω₁ = 0 := by
    linear_combination h
  have h2 : (k₁ : ℂ) - (k₂ : ℂ) = 0 := (mul_eq_zero.mp h1).resolve_right (omega1_ne_zero L)
  exact Nat.cast_injective (sub_eq_zero.mp h2)

/-- Adding `k * L.ω₁` leaves `ellipticTheta L` invariant. -/
private lemma ellipticTheta_add_nat_mul_omega1 (L : PeriodPair) (z : ℂ) :
    ∀ k : ℕ, ellipticTheta L (z + (k : ℂ) * L.ω₁) = ellipticTheta L z
  | 0 => by simp
  | k + 1 => by
    have harg : z + ((k + 1 : ℕ) : ℂ) * L.ω₁ = (z + (k : ℂ) * L.ω₁) + L.ω₁ := by
      push_cast
      ring
    rw [harg, ellipticTheta_add_omega1 L, ellipticTheta_add_nat_mul_omega1 L z k]

/-- Headline: generalized elliptic extrapolation inequality for polynomial expressions in
`(z, ℘[L](z))` along half-period shifts. -/
theorem elliptic_extrapolation_bound :
    ∀ L : PeriodPair, ∃ A : ℝ, 1 ≤ A ∧
      ∀ (n S M k₀ t₀ : ℕ) (P : MvPolynomial (Fin 2) ℂ),
        P.degreeOf 1 ≤ n →
        (∀ k < S, ∀ t < M,
          iteratedDeriv t (fun w => MvPolynomial.eval
            (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
            (L.ω₁ / 2 + (k : ℂ) * L.ω₁) = 0) →
        (∀ t < t₀,
          iteratedDeriv t (fun w => MvPolynomial.eval
            (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
            (L.ω₁ / 2 + (k₀ : ℂ) * L.ω₁) = 0) →
        ∀ R : ℝ, 2 ≤ R →
          4 * ((S : ℝ) + (k₀ : ℝ) + 1) * ‖L.ω₁‖ ≤ R →
          ‖iteratedDeriv t₀ (fun w => MvPolynomial.eval
            (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
            (L.ω₁ / 2 + (k₀ : ℂ) * L.ω₁)‖ ≤
              (t₀.factorial : ℝ) * (∑ a ∈ P.support, ‖P.coeff a‖) *
                (1 + R) ^ (P.degreeOf 0) * A ^ n * Real.exp (A * (n : ℝ) * R ^ 2) *
                (3 * ((S : ℝ) + (k₀ : ℝ) + 1) * ‖L.ω₁‖ / R) ^ (M * (S - 1)) := by
  intro L
  obtain ⟨C₁, C₂, _, hC₂_pos, hgrowth⟩ := ellipticTheta_and_ellipticPsi_growth L
  obtain ⟨s, c, hc_ne, gθ, hgθ_diff, hgθ_c, hfac_θ⟩ := ellipticTheta_half_period_factorization L
  let C₁' : ℝ := max 1 C₁
  have hC₁'_ge1 : 1 ≤ C₁' := le_max_left 1 C₁
  have hc_norm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  let A : ℝ := max 1 (max (C₁' ^ 2 / ‖c‖ ^ 2) (2 * C₂))
  refine ⟨A, le_max_left 1 _, ?_⟩
  intro n S M k₀ t₀ P hdeg1 hvanS hvan0 R hR2 hR4
  let F : ℂ → ℂ := fun w => MvPolynomial.eval
    (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P
  let G : ℂ → ℂ := fun z => ∑ a ∈ P.support, P.coeff a * z ^ a 0 *
    ellipticTheta L z ^ (2 * (n - a 1)) * ellipticPsi L z ^ a 1
  have hG_diff : Differentiable ℂ G := by
    have hθ := differentiable_ellipticTheta L
    have hψ := differentiable_ellipticPsi L
    unfold G
    refine Differentiable.fun_sum fun a _ => ?_
    fun_prop
  have hF_eval : ∀ w : ℂ, F w = ∑ a ∈ P.support,
      P.coeff a * w ^ a 0 * PeriodPair.weierstrassP L w ^ a 1 := by
    intro w
    dsimp [F]
    rw [MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hprod : (∏ i ∈ a.support,
        (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) i ^ a i) =
        w ^ a 0 * PeriodPair.weierstrassP L w ^ a 1 := by
      have hsub := Finsupp.prod_of_support_subset a (Finset.subset_univ a.support)
        (fun i k => (if i = 0 then w else PeriodPair.weierstrassP L w) ^ k)
        (fun _ _ => pow_zero _)
      change a.prod (fun i k => (if i = 0 then w else PeriodPair.weierstrassP L w) ^ k) = _
      rw [hsub, Fin.prod_univ_two]
      simp
    rw [hprod, mul_assoc]
  have hG_eq : ∀ z : ℂ, z ∉ L.lattice → G z = ellipticTheta L z ^ (2 * n) * F z := by
    intro z hz
    rw [hF_eval z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha1 : a 1 ≤ n := (MvPolynomial.monomial_le_degreeOf 1 ha).trans hdeg1
    rw [ellipticPsi_of_notMem_lattice L hz, mul_pow, ← pow_mul]
    have hexp : 2 * (n - a 1) + 2 * a 1 = 2 * n := by omega
    calc P.coeff a * z ^ a 0 * ellipticTheta L z ^ (2 * (n - a 1)) *
          (ellipticTheta L z ^ (2 * a 1) * PeriodPair.weierstrassP L z ^ a 1)
        = P.coeff a * z ^ a 0 *
            (ellipticTheta L z ^ (2 * (n - a 1)) * ellipticTheta L z ^ (2 * a 1)) *
            PeriodPair.weierstrassP L z ^ a 1 := by ring
      _ = P.coeff a * z ^ a 0 * ellipticTheta L z ^ (2 * n) *
            PeriodPair.weierstrassP L z ^ a 1 := by rw [← pow_add, hexp]
      _ = ellipticTheta L z ^ (2 * n) *
            (P.coeff a * z ^ a 0 * PeriodPair.weierstrassP L z ^ a 1) := by ring
  have hF_an : ∀ z : ℂ, z ∉ L.lattice → AnalyticAt ℂ F z := by
    have hF_diffOn : DifferentiableOn ℂ F (↑L.lattice)ᶜ := by
      intro z hz
      have hwp : DifferentiableAt ℂ (PeriodPair.weierstrassP L) z :=
        L.differentiableOn_weierstrassP.differentiableAt
          (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
      have hsum_diff : DifferentiableAt ℂ
          (fun w => ∑ a ∈ P.support, P.coeff a * w ^ a 0 * PeriodPair.weierstrassP L w ^ a 1) z := by
        refine DifferentiableAt.fun_sum fun a _ => ?_
        exact ((differentiableAt_const _).mul (differentiableAt_id.pow _)).mul (hwp.pow _)
      have hfun : F = fun w => ∑ a ∈ P.support,
          P.coeff a * w ^ a 0 * PeriodPair.weierstrassP L w ^ a 1 := funext hF_eval
      rw [hfun]
      exact hsum_diff.differentiableWithinAt
    exact hF_diffOn.analyticOnNhd L.isClosed_lattice.isOpen_compl
  let B : ℝ := (∑ a ∈ P.support, ‖P.coeff a‖) * (1 + R) ^ (P.degreeOf 0) *
    (C₁' ^ 2) ^ n * Real.exp (2 * C₂ * (n : ℝ) * R ^ 2)
  have hB_nonneg : 0 ≤ B := by
    have hsum_nn : 0 ≤ ∑ a ∈ P.support, ‖P.coeff a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hR1_nn : 0 ≤ 1 + R := by linarith
    positivity
  have hG_circle : ∀ w : ℂ, ‖w‖ = R → ‖G w‖ ≤ B := by
    intro w hw
    have hw_nn : 0 ≤ R := by linarith
    have h1R_ge1 : 1 ≤ 1 + R := by linarith
    let M_gr : ℝ := C₁' * Real.exp (C₂ * R ^ 2)
    have hM_gr_ge1 : 1 ≤ M_gr := by
      have hexp_ge1 : 1 ≤ Real.exp (C₂ * R ^ 2) := Real.one_le_exp (by positivity)
      exact one_le_mul_of_one_le_of_one_le hC₁'_ge1 hexp_ge1
    have hθ_bd : ‖ellipticTheta L w‖ ≤ M_gr := by
      have hg := (hgrowth w).1
      rw [hw] at hg
      exact hg.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C₁) (Real.exp_pos _).le)
    have hψ_bd : ‖ellipticPsi L w‖ ≤ M_gr := by
      have hg := (hgrowth w).2
      rw [hw] at hg
      exact hg.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C₁) (Real.exp_pos _).le)
    have hM_gr_pow : M_gr ^ (2 * n) = (C₁' ^ 2) ^ n * Real.exp (2 * C₂ * (n : ℝ) * R ^ 2) := by
      dsimp [M_gr]
      rw [mul_pow, pow_mul C₁' 2 n, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    calc ‖G w‖
        ≤ ∑ a ∈ P.support,
            ‖P.coeff a * w ^ a 0 * ellipticTheta L w ^ (2 * (n - a 1)) *
              ellipticPsi L w ^ a 1‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ P.support,
            ‖P.coeff a‖ * (1 + R) ^ (P.degreeOf 0) *
              ((C₁' ^ 2) ^ n * Real.exp (2 * C₂ * (n : ℝ) * R ^ 2)) := by
          refine Finset.sum_le_sum fun a ha => ?_
          rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, hw]
          have ha0 : a 0 ≤ P.degreeOf 0 := MvPolynomial.monomial_le_degreeOf 0 ha
          have ha1 : a 1 ≤ n := (MvPolynomial.monomial_le_degreeOf 1 ha).trans hdeg1
          have hw_pow : R ^ a 0 ≤ (1 + R) ^ P.degreeOf 0 :=
            (pow_le_pow_left₀ hw_nn (by linarith) (a 0)).trans
              (pow_le_pow_right₀ h1R_ge1 ha0)
          have htp_le : ‖ellipticTheta L w‖ ^ (2 * (n - a 1)) * ‖ellipticPsi L w‖ ^ a 1 ≤
              M_gr ^ (2 * n) := by
            have h1 : ‖ellipticTheta L w‖ ^ (2 * (n - a 1)) ≤ M_gr ^ (2 * (n - a 1)) :=
              pow_le_pow_left₀ (norm_nonneg _) hθ_bd _
            have h2 : ‖ellipticPsi L w‖ ^ a 1 ≤ M_gr ^ a 1 :=
              pow_le_pow_left₀ (norm_nonneg _) hψ_bd _
            have hexp_le : 2 * (n - a 1) + a 1 ≤ 2 * n := by omega
            calc ‖ellipticTheta L w‖ ^ (2 * (n - a 1)) * ‖ellipticPsi L w‖ ^ a 1
                ≤ M_gr ^ (2 * (n - a 1)) * M_gr ^ a 1 :=
                  mul_le_mul h1 h2 (pow_nonneg (norm_nonneg _) _) (by positivity)
              _ = M_gr ^ (2 * (n - a 1) + a 1) := (pow_add _ _ _).symm
              _ ≤ M_gr ^ (2 * n) := pow_le_pow_right₀ hM_gr_ge1 hexp_le
          rw [← hM_gr_pow, mul_assoc (‖P.coeff a‖ * R ^ a 0)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hw_pow (norm_nonneg _)) htp_le
            (by positivity) (by positivity)
      _ = B := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          dsimp [B]
          ring
  let idxSet : Finset ℕ := insert k₀ (Finset.range S)
  let S_pts : Finset ℂ := idxSet.image (halfGridPt L)
  let μ : ℂ → ℕ := fun z => if z = halfGridPt L k₀ then 2 * n * s + t₀ else 2 * n * s + M
  have hθ_shift : ∀ k : ℕ, ∀ z : ℂ,
      ellipticTheta L z = (z - halfGridPt L k) ^ s * gθ (z - (k : ℂ) * L.ω₁) := by
    intro k z
    have hper := ellipticTheta_add_nat_mul_omega1 L (z - (k : ℂ) * L.ω₁) k
    rw [sub_add_cancel] at hper
    rw [hper, hfac_θ (z - (k : ℂ) * L.ω₁)]
    have hsub : z - (k : ℂ) * L.ω₁ - L.ω₁ / 2 = z - halfGridPt L k := by
      dsimp [halfGridPt]
      ring
    rw [hsub]
  have hpt_factor : ∀ (k K : ℕ),
      (∀ t < K, iteratedDeriv t F (halfGridPt L k) = 0) →
      ∃ W : ℂ → ℂ, AnalyticAt ℂ W (halfGridPt L k) ∧
        W (halfGridPt L k) * (K.factorial : ℂ) =
          c ^ (2 * n) * iteratedDeriv K F (halfGridPt L k) ∧
        (∀ t < 2 * n * s + K, iteratedDeriv t G (halfGridPt L k) = 0) ∧
        iteratedDeriv (2 * n * s + K) G (halfGridPt L k) =
          ((2 * n * s + K).factorial : ℂ) * W (halfGridPt L k) := by
    intro k K hvanK
    have hnot : halfGridPt L k ∉ L.lattice := halfGridPt_notMem_lattice L k
    obtain ⟨H, hH_an, hF_eq, hF_deriv⟩ :=
      analyticAt_eq_sub_pow_mul_of_vanish (hF_an (halfGridPt L k) hnot) K hvanK
    let gk : ℂ → ℂ := fun z => gθ (z - (k : ℂ) * L.ω₁)
    have hgk_diff : Differentiable ℂ gk :=
      hgθ_diff.comp (differentiable_id.sub (differentiable_const _))
    have hgk_val : gk (halfGridPt L k) = c := by
      have harg : halfGridPt L k - (k : ℂ) * L.ω₁ = L.ω₁ / 2 := by
        dsimp [halfGridPt]
        ring
      dsimp [gk]
      rw [harg, hgθ_c]
    let W : ℂ → ℂ := fun z => gk z ^ (2 * n) * H z
    have hW_an : AnalyticAt ℂ W (halfGridPt L k) :=
      ((hgk_diff.analyticAt _).pow (2 * n)).mul hH_an
    have hW_val : W (halfGridPt L k) * (K.factorial : ℂ) =
        c ^ (2 * n) * iteratedDeriv K F (halfGridPt L k) := by
      dsimp [W]
      rw [hgk_val, hF_deriv]
      ring
    have hG_loc : G =ᶠ[𝓝 (halfGridPt L k)]
        fun z => (z - halfGridPt L k) ^ (2 * n * s + K) * W z := by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hnot] with z hz
      rw [hG_eq z hz, hθ_shift k z, hF_eq z]
      have hpow_s : (s : ℕ) * (2 * n) = 2 * n * s := Nat.mul_comm s (2 * n)
      calc ((z - halfGridPt L k) ^ s * gk z) ^ (2 * n) * ((z - halfGridPt L k) ^ K * H z)
          = (z - halfGridPt L k) ^ (s * (2 * n)) * gk z ^ (2 * n) *
              ((z - halfGridPt L k) ^ K * H z) := by rw [mul_pow, ← pow_mul]
        _ = (z - halfGridPt L k) ^ (2 * n * s + K) * (gk z ^ (2 * n) * H z) := by
            rw [hpow_s, pow_add]
            ring
    refine ⟨W, hW_an, hW_val, ?_, ?_⟩
    · intro t ht
      rw [eventuallyEq_iteratedDeriv_eq t hG_loc]
      exact iteratedDeriv_sub_pow_mul_eq_zero_of_lt hW_an ht
    · rw [eventuallyEq_iteratedDeriv_eq (2 * n * s + K) hG_loc]
      exact iteratedDeriv_sub_pow_mul_self hW_an (2 * n * s + K)
  have hS_zero : ∀ z ∈ S_pts, ∀ t < μ z, iteratedDeriv t G z = 0 := by
    intro z hz t ht
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    by_cases hkk₀ : k = k₀
    · subst hkk₀
      have hμ : μ (halfGridPt L k) = 2 * n * s + t₀ := by simp [μ]
      rw [hμ] at ht
      obtain ⟨_, _, _, hvan_G, _⟩ := hpt_factor k t₀ hvan0
      exact hvan_G t ht
    · have hkS : k < S := by
        rcases Finset.mem_insert.mp hk with h_eq | h_rng
        · exact absurd h_eq hkk₀
        · exact Finset.mem_range.mp h_rng
      have hzne : halfGridPt L k ≠ halfGridPt L k₀ := fun h =>
        hkk₀ (halfGridPt_injective L h)
      have hμ : μ (halfGridPt L k) = 2 * n * s + M := by simp [μ, hzne]
      rw [hμ] at ht
      obtain ⟨_, _, _, hvan_G, _⟩ := hpt_factor k M (hvanS k hkS)
      exact hvan_G t ht
  let r : ℝ := ((S : ℝ) + (k₀ : ℝ) + 1) * ‖L.ω₁‖
  have hr_nn : 0 ≤ r := by
    have : (0 : ℝ) ≤ (S : ℝ) + (k₀ : ℝ) + 1 := by positivity
    exact mul_nonneg this (norm_nonneg _)
  have hr_lt_R : r < R := by
    dsimp [r] at *
    linarith
  have hS_norm : ∀ z ∈ S_pts, ‖z‖ ≤ r := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    have hk_le : (k : ℝ) ≤ (S : ℝ) + (k₀ : ℝ) := by
      rcases Finset.mem_insert.mp hk with rfl | h_rng
      · linarith [Nat.cast_nonneg (α := ℝ) S]
      · have hlt : k < S := Finset.mem_range.mp h_rng
        have hcast : (k : ℝ) ≤ S := (Nat.cast_lt.mpr hlt).le
        linarith [Nat.cast_nonneg (α := ℝ) k₀]
    have hhalf : ‖L.ω₁ / 2‖ = ‖L.ω₁‖ / 2 := by simp
    calc ‖halfGridPt L k‖
        = ‖L.ω₁ / 2 + (k : ℂ) * L.ω₁‖ := rfl
      _ ≤ ‖L.ω₁ / 2‖ + ‖(k : ℂ) * L.ω₁‖ := norm_add_le _ _
      _ = ‖L.ω₁‖ / 2 + (k : ℝ) * ‖L.ω₁‖ := by rw [hhalf, norm_mul, Complex.norm_natCast]
      _ = ((k : ℝ) + 1 / 2) * ‖L.ω₁‖ := by ring
      _ ≤ ((S : ℝ) + (k₀ : ℝ) + 1) * ‖L.ω₁‖ := by
          gcongr
          linarith
  let z₀ : ℂ := halfGridPt L k₀
  have hz₀_mem : z₀ ∈ S_pts :=
    Finset.mem_image.mpr ⟨k₀, Finset.mem_insert_self k₀ _, rfl⟩
  have hsch := schwarz_mult_iteratedDeriv_bound G hG_diff S_pts μ r R B hr_nn hr_lt_R
    hS_norm hS_zero hG_circle z₀ hz₀_mem
  have hμ_z₀ : μ z₀ = 2 * n * s + t₀ := by simp [μ, z₀]
  obtain ⟨W₀, _, hW₀_val, _, hG_lead⟩ := hpt_factor k₀ t₀ hvan0
  have hlink :
      ((2 * n * s + t₀).factorial : ℝ) * ‖c‖ ^ (2 * n) * ‖iteratedDeriv t₀ F z₀‖ =
        (t₀.factorial : ℝ) * ‖iteratedDeriv (μ z₀) G z₀‖ := by
    have hC : ((2 * n * s + t₀).factorial : ℂ) * c ^ (2 * n) * iteratedDeriv t₀ F z₀ =
        (t₀.factorial : ℂ) * iteratedDeriv (μ z₀) G z₀ := by
      dsimp [z₀]
      rw [hμ_z₀, hG_lead, mul_assoc, ← hW₀_val]
      ring
    have hnorm := congrArg norm hC
    simpa [norm_mul, norm_pow, Complex.norm_natCast, mul_assoc] using hnorm
  have hRsub_ge1 : 1 ≤ R - r := by
    dsimp [r] at *
    linarith
  have hRsub_pos : 0 < R - r := by linarith
  have hR_pos : 0 < R := by linarith
  have hratio_le : (2 * r) / (R - r) ≤ 3 * r / R := by
    rw [div_le_div_iff₀ hRsub_pos hR_pos]
    dsimp [r] at *
    nlinarith
  have hratio_le1 : 3 * r / R ≤ 1 := by
    rw [div_le_one hR_pos]
    dsimp [r] at *
    linarith
  have hsum_erase_ge : M * (S - 1) ≤ ∑ x ∈ S_pts.erase z₀, μ x := by
    have hcard_ge : S - 1 ≤ (S_pts.erase z₀).card := by
      have hinj : (S_pts.erase z₀).card = S_pts.card - 1 := Finset.card_erase_of_mem hz₀_mem
      have hS_pts_card : S_pts.card = idxSet.card :=
        Finset.card_image_of_injective idxSet (halfGridPt_injective L)
      have hidx_card : S ≤ idxSet.card := by
        calc S = (Finset.range S).card := (Finset.card_range S).symm
          _ ≤ idxSet.card := Finset.card_le_card (Finset.subset_insert k₀ _)
      omega
    have hterm_ge : ∀ x ∈ S_pts.erase z₀, M ≤ μ x := by
      intro x hx
      have hne : x ≠ z₀ := (Finset.mem_erase.mp hx).1
      simp [μ, z₀, hne]
    calc M * (S - 1)
        ≤ M * (S_pts.erase z₀).card := Nat.mul_le_mul_left M hcard_ge
      _ = ∑ _x ∈ S_pts.erase z₀, M := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ S_pts.erase z₀, μ x := Finset.sum_le_sum hterm_ge
  have hpow_quot :
      (2 * r) ^ (∑ x ∈ S_pts.erase z₀, μ x) / (R - r) ^ (∑ x ∈ S_pts, μ x) ≤
        (3 * r / R) ^ (M * (S - 1)) := by
    have hsum_split : ∑ x ∈ S_pts, μ x = μ z₀ + ∑ x ∈ S_pts.erase z₀, μ x :=
      (Finset.add_sum_erase S_pts μ hz₀_mem).symm
    have hRsub_pow_ge1 : 1 ≤ (R - r) ^ μ z₀ := one_le_pow₀ hRsub_ge1
    calc (2 * r) ^ (∑ x ∈ S_pts.erase z₀, μ x) / (R - r) ^ (∑ x ∈ S_pts, μ x)
        = ((2 * r) / (R - r)) ^ (∑ x ∈ S_pts.erase z₀, μ x) / (R - r) ^ μ z₀ := by
            rw [hsum_split, pow_add, div_pow]
            ring
      _ ≤ ((2 * r) / (R - r)) ^ (∑ x ∈ S_pts.erase z₀, μ x) :=
            div_le_self (by positivity) hRsub_pow_ge1
      _ ≤ (3 * r / R) ^ (∑ x ∈ S_pts.erase z₀, μ x) :=
            pow_le_pow_left₀ (by positivity) hratio_le _
      _ ≤ (3 * r / R) ^ (M * (S - 1)) :=
            pow_le_pow_of_le_one (by positivity) hratio_le1 hsum_erase_ge
  have hfac_pos : (0 : ℝ) < ((2 * n * s + t₀).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hc_pow_pos : (0 : ℝ) < ‖c‖ ^ (2 * n) := pow_pos hc_norm_pos (2 * n)
  have hmul_sch :
      ((2 * n * s + t₀).factorial : ℝ) * ‖c‖ ^ (2 * n) * ‖iteratedDeriv t₀ F z₀‖ ≤
        ((2 * n * s + t₀).factorial : ℝ) * (t₀.factorial : ℝ) * B *
          (3 * r / R) ^ (M * (S - 1)) := by
    rw [hlink]
    have hsch' : (t₀.factorial : ℝ) * ‖iteratedDeriv (μ z₀) G z₀‖ ≤
        (t₀.factorial : ℝ) * (((μ z₀).factorial : ℝ) * B *
          ((2 * r) ^ (∑ x ∈ S_pts.erase z₀, μ x) / (R - r) ^ (∑ x ∈ S_pts, μ x))) := by
      have h1 : (t₀.factorial : ℝ) * ‖iteratedDeriv (μ z₀) G z₀‖ ≤
          (t₀.factorial : ℝ) * (((μ z₀).factorial : ℝ) * B *
            (2 * r) ^ (∑ x ∈ S_pts.erase z₀, μ x) / (R - r) ^ (∑ x ∈ S_pts, μ x)) :=
        mul_le_mul_of_nonneg_left hsch (Nat.cast_nonneg _)
      simpa [mul_div_assoc] using h1
    calc (t₀.factorial : ℝ) * ‖iteratedDeriv (μ z₀) G z₀‖
        ≤ (t₀.factorial : ℝ) * (((μ z₀).factorial : ℝ) * B *
            ((2 * r) ^ (∑ x ∈ S_pts.erase z₀, μ x) / (R - r) ^ (∑ x ∈ S_pts, μ x))) := hsch'
      _ ≤ (t₀.factorial : ℝ) * (((μ z₀).factorial : ℝ) * B * (3 * r / R) ^ (M * (S - 1))) := by
            gcongr
      _ = ((2 * n * s + t₀).factorial : ℝ) * (t₀.factorial : ℝ) * B *
            (3 * r / R) ^ (M * (S - 1)) := by
            rw [hμ_z₀]
            ring
  have hcancel : ‖c‖ ^ (2 * n) * ‖iteratedDeriv t₀ F z₀‖ ≤
      (t₀.factorial : ℝ) * B * (3 * r / R) ^ (M * (S - 1)) := by
    have h1 : ((2 * n * s + t₀).factorial : ℝ) * (‖c‖ ^ (2 * n) * ‖iteratedDeriv t₀ F z₀‖) ≤
        ((2 * n * s + t₀).factorial : ℝ) *
          ((t₀.factorial : ℝ) * B * (3 * r / R) ^ (M * (S - 1))) := by
      linarith
    exact le_of_mul_le_mul_left h1 hfac_pos
  have hB_div : B / ‖c‖ ^ (2 * n) ≤ (∑ a ∈ P.support, ‖P.coeff a‖) *
      (1 + R) ^ (P.degreeOf 0) * A ^ n * Real.exp (A * (n : ℝ) * R ^ 2) := by
    have hA1 : C₁' ^ 2 / ‖c‖ ^ 2 ≤ A := (le_max_left _ _).trans (le_max_right 1 _)
    have hA2 : 2 * C₂ ≤ A := (le_max_right _ _).trans (le_max_right 1 _)
    have hpow_A : (C₁' ^ 2) ^ n / ‖c‖ ^ (2 * n) ≤ A ^ n := by
      rw [pow_mul ‖c‖ 2 n, ← div_pow]
      exact pow_le_pow_left₀ (by positivity) hA1 n
    have hexp_A : Real.exp (2 * C₂ * (n : ℝ) * R ^ 2) ≤ Real.exp (A * (n : ℝ) * R ^ 2) := by
      rw [Real.exp_le_exp]
      have hnn : 0 ≤ (n : ℝ) * R ^ 2 := by positivity
      nlinarith
    dsimp [B]
    calc (∑ a ∈ P.support, ‖P.coeff a‖) * (1 + R) ^ P.degreeOf 0 * (C₁' ^ 2) ^ n *
            Real.exp (2 * C₂ * (n : ℝ) * R ^ 2) / ‖c‖ ^ (2 * n)
        = (∑ a ∈ P.support, ‖P.coeff a‖) * (1 + R) ^ P.degreeOf 0 *
            ((C₁' ^ 2) ^ n / ‖c‖ ^ (2 * n)) * Real.exp (2 * C₂ * (n : ℝ) * R ^ 2) := by ring
      _ ≤ (∑ a ∈ P.support, ‖P.coeff a‖) * (1 + R) ^ P.degreeOf 0 *
            A ^ n * Real.exp (A * (n : ℝ) * R ^ 2) := by gcongr
  have hdiv : ‖iteratedDeriv t₀ F z₀‖ ≤
      (t₀.factorial : ℝ) * (B / ‖c‖ ^ (2 * n)) * (3 * r / R) ^ (M * (S - 1)) := by
    rw [← le_div_iff₀' hc_pow_pos] at hcancel
    refine hcancel.trans_eq ?_
    ring
  calc ‖iteratedDeriv t₀ F z₀‖
      ≤ (t₀.factorial : ℝ) * (B / ‖c‖ ^ (2 * n)) * (3 * r / R) ^ (M * (S - 1)) := hdiv
    _ ≤ (t₀.factorial : ℝ) * ((∑ a ∈ P.support, ‖P.coeff a‖) *
          (1 + R) ^ (P.degreeOf 0) * A ^ n * Real.exp (A * (n : ℝ) * R ^ 2)) *
          (3 * r / R) ^ (M * (S - 1)) := by gcongr
    _ = (t₀.factorial : ℝ) * (∑ a ∈ P.support, ‖P.coeff a‖) *
          (1 + R) ^ (P.degreeOf 0) * A ^ n * Real.exp (A * (n : ℝ) * R ^ 2) *
          (3 * ((S : ℝ) + (k₀ : ℝ) + 1) * ‖L.ω₁‖ / R) ^ (M * (S - 1)) := by
        dsimp [r]
        ring

end EllipticExtrapolation

section O3Controls

/-- O3 necessity control for Gate 1: the derivative vanishing hypothesis is required. -/
theorem o3_factor_requires_vanishing :
    ¬ ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ z, (1 : ℂ) = (∏ c ∈ ({0} : Finset ℂ), (z - c) ^ (1 : ℕ)) * g z := by
  rintro ⟨g, _, hg⟩
  have h0 := hg 0
  simp at h0

/-- O3 zero-order check for `elliptic_extrapolation_bound`: at `M = 0` and `t₀ = 0`,
the vanishing hypotheses are vacuous and the bound still holds. -/
theorem o3_elliptic_extrapolation_at_zero_order :
    ∀ L : PeriodPair, ∃ A : ℝ, 1 ≤ A ∧
      ∀ (n S k₀ : ℕ) (P : MvPolynomial (Fin 2) ℂ),
        P.degreeOf 1 ≤ n →
        ∀ R : ℝ, 2 ≤ R →
          4 * ((S : ℝ) + (k₀ : ℝ) + 1) * ‖L.ω₁‖ ≤ R →
          ‖MvPolynomial.eval
            (fun i : Fin 2 => if i = 0 then (L.ω₁ / 2 + (k₀ : ℂ) * L.ω₁)
              else PeriodPair.weierstrassP L (L.ω₁ / 2 + (k₀ : ℂ) * L.ω₁)) P‖ ≤
            (∑ a ∈ P.support, ‖P.coeff a‖) *
              (1 + R) ^ (P.degreeOf 0) * A ^ n * Real.exp (A * (n : ℝ) * R ^ 2) := by
  intro L
  obtain ⟨A, hA1, hbound⟩ := elliptic_extrapolation_bound L
  refine ⟨A, hA1, ?_⟩
  intro n S k₀ P hdeg1 R hR2 hR4
  have hb := hbound n S 0 k₀ 0 P hdeg1
    (fun _ _ t ht => absurd ht (Nat.not_lt_zero t))
    (fun t ht => absurd ht (Nat.not_lt_zero t))
    R hR2 hR4
  simpa [iteratedDeriv_zero] using hb

end O3Controls

end PiTower.Staging.W18A2EllipticMultSchwarz
