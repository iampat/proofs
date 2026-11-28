import Mathlib.NumberTheory.NumberField.House
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Exp
import PiTower.Verified.HermiteLindemann

/-!
# Shared Schneider Transcendence Engine (`PiTower.Verified.SchneiderEngine`)

Public reusable analytic and algebraic-number-theory lemmas extracted verbatim from
`PiTower.Verified.GelfondSchneider` (leaving `GelfondSchneider.lean` byte-identical):
1. `exists_entire_factor_of_zeros`: entire zero factorization via `dslope`.
2. `schwarz_interpolation_bound`: Schwarz / maximum-modulus interpolation bound.
3. `exp_poly_ne_zero_somewhere`: non-vanishing of nonzero exponential polynomials.
4. `exists_pos_nat_mul_isIntegral`: clearing denominators to produce algebraic integers.
5. `one_le_norm_algebraNorm_of_ne_zero`: Liouville rational-norm lower bound `1 ≤ ‖Norm η‖`.
6. `exists_siegel_const_numberField`: uniform number-field Siegel constant over `𝓞 K`.
-/

namespace PiTower.SchneiderEngine

open scoped Polynomial NumberField
open Complex Filter Metric Set

/-! ## Section 1: Entire Zero Factorization & Schwarz Interpolation Bound -/

/-- If `f : ℂ → ℂ` is entire and vanishes on a finite set `S : Finset ℂ`, then
`f z = (∏ c ∈ S, (z - c)) * g z` for some entire function `g : ℂ → ℂ`. -/
theorem exists_entire_factor_of_zeros {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ∀ (S : Finset ℂ), (∀ c ∈ S, f c = 0) →
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z : ℂ, f z = (∏ c ∈ S, (z - c)) * g z := by
  classical
  intro S
  induction S using Finset.induction with
  | empty =>
    intro _
    exact ⟨f, hf, fun z => by simp⟩
  | insert a t ha ih =>
    intro hzero
    obtain ⟨g₀, hg₀_diff, hg₀_eq⟩ := ih (fun c hc => hzero c (Finset.mem_insert_of_mem hc))
    have hga : g₀ a = 0 := by
      have hfa : f a = 0 := hzero a (Finset.mem_insert_self a t)
      rw [hg₀_eq a] at hfa
      have hprod_ne : (∏ c ∈ t, (a - c)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun c hc => ?_
        exact sub_ne_zero.mpr (fun h => ha (h ▸ hc))
      exact (mul_eq_zero.mp hfa).resolve_left hprod_ne
    refine ⟨dslope g₀ a, ?_, ?_⟩
    · rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hg₀_diff.differentiableOn
    · intro z
      rw [hg₀_eq z, Finset.prod_insert ha]
      have hd : (z - a) * dslope g₀ a z = g₀ z := by
        simpa [smul_eq_mul] using sub_smul_dslope_of_zero hga z
      rw [← hd]
      ring

/-- Schwarz / Maximum Modulus interpolation bound: if an entire function `f : ℂ → ℂ` vanishes
on `S : Finset ℂ`, all points of `S` and `z₀` lie in the closed ball of radius `r`,
and `‖f w‖ ≤ B` on the circle `‖w‖ = R` (`r < R`), then
`‖f z₀‖ ≤ B * ((2 * r) / (R - r)) ^ S.card`. -/
theorem schwarz_interpolation_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (S : Finset ℂ) (hzero : ∀ c ∈ S, f c = 0)
    {r R B : ℝ} (hr : 0 ≤ r) (hrR : r < R) (_hB : 0 ≤ B)
    (hS : ∀ c ∈ S, ‖c‖ ≤ r) {z₀ : ℂ} (hz₀ : ‖z₀‖ ≤ r)
    (hcircle : ∀ w : ℂ, ‖w‖ = R → ‖f w‖ ≤ B) :
    ‖f z₀‖ ≤ B * ((2 * r) / (R - r)) ^ S.card := by
  obtain ⟨g, hg_diff, hg_eq⟩ := exists_entire_factor_of_zeros hf S hzero
  have hR_pos : 0 < R := lt_of_le_of_lt hr hrR
  have hsub_pos : 0 < R - r := sub_pos.mpr hrR
  have hU_bdd : Bornology.IsBounded (Metric.ball (0 : ℂ) R) := Metric.isBounded_ball
  have hg_cont : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) R) := hg_diff.diffContOnCl
  have hfront : ∀ w ∈ frontier (Metric.ball (0 : ℂ) R), ‖g w‖ ≤ B / (R - r) ^ S.card := by
    intro w hw
    have hw_sph : w ∈ Metric.sphere (0 : ℂ) R := Metric.frontier_ball_subset_sphere hw
    have hw_norm : ‖w‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hw_sph
    have hprod_low : (R - r) ^ S.card ≤ ‖∏ c ∈ S, (w - c)‖ := by
      rw [norm_prod]
      have hcard : (R - r) ^ S.card = ∏ _c ∈ S, (R - r) := by simp
      rw [hcard]
      gcongr with c hc
      have h1 : ‖w‖ - ‖c‖ ≤ ‖w - c‖ := norm_sub_norm_le w c
      have hc_le : ‖c‖ ≤ r := hS c hc
      linarith
    have hprod_pos : 0 < ‖∏ c ∈ S, (w - c)‖ := lt_of_lt_of_le (pow_pos hsub_pos _) hprod_low
    have hfw : ‖f w‖ ≤ B := hcircle w hw_norm
    have hfeq : ‖f w‖ = ‖∏ c ∈ S, (w - c)‖ * ‖g w‖ := by
      rw [hg_eq w, norm_mul]
    rw [le_div_iff₀ (pow_pos hsub_pos _)]
    calc ‖g w‖ * (R - r) ^ S.card
        ≤ ‖g w‖ * ‖∏ c ∈ S, (w - c)‖ := mul_le_mul_of_nonneg_left hprod_low (norm_nonneg _)
      _ = ‖f w‖ := by rw [hfeq, mul_comm]
      _ ≤ B := hfw
  have hz₀_cl : z₀ ∈ closure (Metric.ball (0 : ℂ) R) := by
    rw [closure_ball (0 : ℂ) hR_pos.ne', Metric.mem_closedBall, dist_zero_right]
    exact hrR.le.trans' hz₀
  have hg_z₀ : ‖g z₀‖ ≤ B / (R - r) ^ S.card :=
    Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hg_cont hfront hz₀_cl
  have hprod_z₀ : ‖∏ c ∈ S, (z₀ - c)‖ ≤ (2 * r) ^ S.card := by
    rw [norm_prod]
    have hcard : (2 * r) ^ S.card = ∏ _c ∈ S, (2 * r) := by simp
    rw [hcard]
    gcongr with c hc
    have h1 : ‖z₀ - c‖ ≤ ‖z₀‖ + ‖c‖ := norm_sub_le z₀ c
    have hc_le : ‖c‖ ≤ r := hS c hc
    linarith
  rw [hg_eq z₀, norm_mul, div_pow]
  calc ‖∏ c ∈ S, (z₀ - c)‖ * ‖g z₀‖
      ≤ (2 * r) ^ S.card * (B / (R - r) ^ S.card) :=
        mul_le_mul hprod_z₀ hg_z₀ (norm_nonneg _) (by positivity)
    _ = B * ((2 * r) ^ S.card / (R - r) ^ S.card) := by ring

/-! ## Section 2: Non-Vanishing of Nonzero Exponential Polynomials -/

/-- A nonzero exponential polynomial `∑_{j, k} c_{j, k} z^j exp(k * lam * z)` with `lam ≠ 0`
cannot vanish identically on `ℂ`. -/
theorem exp_poly_ne_zero_somewhere {J K_deg : ℕ} {lam : ℂ} (hlam : lam ≠ 0)
    (c : Fin J × Fin K_deg → ℂ) (hc_ne : ∃ p : Fin J × Fin K_deg, c p ≠ 0) :
    ∃ z₀ : ℂ,
      (∑ j : Fin J, ∑ k : Fin K_deg,
        c (j, k) * z₀ ^ j.1 * Complex.exp ((k.1 : ℂ) * lam * z₀)) ≠ 0 := by
  classical
  let activeK : Finset (Fin K_deg) := Finset.univ.filter (fun k => ∃ j : Fin J, c (j, k) ≠ 0)
  have hactiveK_ne : activeK.Nonempty := by
    rcases hc_ne with ⟨⟨j, k⟩, hjk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨j, hjk⟩⟩⟩
  let k_max : Fin K_deg := activeK.max' hactiveK_ne
  have hk_max_mem : k_max ∈ activeK := Finset.max'_mem activeK hactiveK_ne
  let activeJ : Finset (Fin J) := Finset.univ.filter (fun j => c (j, k_max) ≠ 0)
  have hactiveJ_ne : activeJ.Nonempty := by
    rcases (Finset.mem_filter.mp hk_max_mem).2 with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let j_max : Fin J := activeJ.max' hactiveJ_ne
  have hj_max_mem : j_max ∈ activeJ := Finset.max'_mem activeJ hactiveJ_ne
  have hc_lead_ne : c (j_max, k_max) ≠ 0 := (Finset.mem_filter.mp hj_max_mem).2
  have hc_lead_pos : 0 < ‖c (j_max, k_max)‖ := norm_pos_iff.mpr hc_lead_ne
  have hlam_norm_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  have hnsq_pos : 0 < Complex.normSq lam := Complex.normSq_pos.mpr hlam
  let z : ℝ → ℂ := fun t => (t : ℂ) * (starRingEnd ℂ lam)
  have hlam_z : ∀ t : ℝ, lam * z t = ((Complex.normSq lam * t : ℝ) : ℂ) := by
    intro t
    have hmul : lam * starRingEnd ℂ lam = (Complex.normSq lam : ℂ) := Complex.mul_conj lam
    calc lam * ((t : ℂ) * starRingEnd ℂ lam)
        = (lam * starRingEnd ℂ lam) * (t : ℂ) := by ring
      _ = (Complex.normSq lam : ℂ) * (t : ℂ) := by rw [hmul]
      _ = ((Complex.normSq lam * t : ℝ) : ℂ) := by push_cast; rfl
  have hnorm_z : ∀ t : ℝ, 0 ≤ t → ‖z t‖ = t * ‖lam‖ := by
    intro t ht
    simp [z, Real.norm_of_nonneg ht]
  have hnorm_exp : ∀ (k : ℕ) (t : ℝ),
      ‖Complex.exp ((k : ℂ) * lam * z t)‖ = Real.exp ((k : ℝ) * Complex.normSq lam * t) := by
    intro k t
    have harg : (k : ℂ) * lam * z t = (((k : ℝ) * Complex.normSq lam * t : ℝ) : ℂ) := by
      rw [mul_assoc, hlam_z t]
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal]
  let scale : ℝ → ℝ := fun t =>
    (t * ‖lam‖) ^ j_max.1 * Real.exp ((k_max.1 : ℝ) * Complex.normSq lam * t)
  have hscale_pos : ∀ t : ℝ, 0 < t → 0 < scale t := by
    intro t ht
    exact mul_pos (pow_pos (mul_pos ht hlam_norm_pos) _) (Real.exp_pos _)
  let rem : (Fin J × Fin K_deg) → ℝ → ℝ := fun p t =>
    ‖c p‖ * (t * ‖lam‖) ^ p.1.1 / (t * ‖lam‖) ^ j_max.1 *
      Real.exp (((p.2.1 : ℝ) - (k_max.1 : ℝ)) * Complex.normSq lam * t)
  have hrem_tend : ∀ p : Fin J × Fin K_deg, p ≠ (j_max, k_max) →
      Tendsto (rem p) atTop (nhds 0) := by
    rintro ⟨j, k⟩ hne
    by_cases hcz : c (j, k) = 0
    · have h0 : rem (j, k) = fun _ => 0 := by funext t; simp [rem, hcz]
      rw [h0]
      exact tendsto_const_nhds
    · have hk_le : k ≤ k_max :=
        Finset.le_max' activeK k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨j, hcz⟩⟩)
      rcases eq_or_lt_of_le hk_le with rfl | hk_lt
      · have hj_le : j ≤ j_max :=
          Finset.le_max' activeJ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcz⟩)
        have hj_lt : j.1 < j_max.1 := by
          rcases eq_or_lt_of_le hj_le with rfl | hlt
          · exact absurd rfl hne
          · exact hlt
        have hd_pos : 0 < j_max.1 - j.1 := Nat.sub_pos_of_lt hj_lt
        have hrew : ∀ᶠ t : ℝ in atTop,
            rem (j, k_max) t = ‖c (j, k_max)‖ * ((t * ‖lam‖) ^ (j_max.1 - j.1))⁻¹ := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          have hpos : 0 < t * ‖lam‖ := mul_pos ht hlam_norm_pos
          simp only [rem, sub_self, zero_mul, Real.exp_zero, mul_one]
          have hsplit : (t * ‖lam‖) ^ j_max.1 =
              (t * ‖lam‖) ^ j.1 * (t * ‖lam‖) ^ (j_max.1 - j.1) := by
            rw [← pow_add, Nat.add_sub_of_le hj_lt.le]
          rw [hsplit]
          field_simp [hpos.ne']
        have ht_inf : Tendsto (fun t : ℝ => (t * ‖lam‖) ^ (j_max.1 - j.1)) atTop atTop :=
          (tendsto_pow_atTop hd_pos.ne').comp (tendsto_id.atTop_mul_const hlam_norm_pos)
        have hinv : Tendsto (fun t : ℝ => ‖c (j, k_max)‖ * ((t * ‖lam‖) ^ (j_max.1 - j.1))⁻¹)
            atTop (nhds 0) := by
          simpa using (tendsto_inv_atTop_zero.comp ht_inf).const_mul ‖c (j, k_max)‖
        exact hinv.congr' (hrew.mono fun _ h => h.symm)
      · have hk_val_lt : k.1 < k_max.1 := hk_lt
        let δ : ℝ := ((k_max.1 : ℝ) - (k.1 : ℝ)) * Complex.normSq lam
        have hδ_pos : 0 < δ := by
          have : (k.1 : ℝ) < (k_max.1 : ℝ) := Nat.cast_lt.mpr hk_val_lt
          exact mul_pos (sub_pos.mpr this) hnsq_pos
        have hdom : Tendsto (fun t : ℝ =>
            (‖c (j, k)‖ * (‖lam‖ / δ) ^ j.1) * ((δ * t) ^ j.1 * Real.exp (-(δ * t))))
            atTop (nhds 0) := by
          have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j.1).comp
            (tendsto_id.const_mul_atTop hδ_pos)
          simpa using h1.const_mul (‖c (j, k)‖ * (‖lam‖ / δ) ^ j.1)
        refine squeeze_zero' ?_ ?_ hdom
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          have hpos : 0 < t * ‖lam‖ := mul_pos ht hlam_norm_pos
          dsimp only [rem]
          positivity
        · filter_upwards [eventually_gt_atTop (max 1 ‖lam‖⁻¹)] with t ht
          have ht1 : 1 < t := lt_of_le_of_lt (le_max_left _ _) ht
          have ht_lam : 1 ≤ t * ‖lam‖ := by
            have h1 : ‖lam‖⁻¹ < t := lt_of_le_of_lt (le_max_right _ _) ht
            have h2 := mul_lt_mul_of_pos_right h1 hlam_norm_pos
            rw [inv_mul_cancel₀ hlam_norm_pos.ne'] at h2
            exact h2.le
          have hpow_ge1 : 1 ≤ (t * ‖lam‖) ^ j_max.1 := one_le_pow₀ ht_lam
          have hexp_eq : ((k.1 : ℝ) - (k_max.1 : ℝ)) * Complex.normSq lam * t = -(δ * t) := by
            dsimp only [δ]; ring
          have hdiv_le : ‖c (j, k)‖ * (t * ‖lam‖) ^ j.1 / (t * ‖lam‖) ^ j_max.1 ≤
              ‖c (j, k)‖ * (t * ‖lam‖) ^ j.1 :=
            div_le_self (by positivity) hpow_ge1
          have hrew : ‖c (j, k)‖ * (t * ‖lam‖) ^ j.1 =
              (‖c (j, k)‖ * (‖lam‖ / δ) ^ j.1) * (δ * t) ^ j.1 := by
            rw [mul_assoc, ← mul_pow]
            congr 2
            field_simp [hδ_pos.ne']
          dsimp only [rem]
          rw [hexp_eq]
          calc ‖c (j, k)‖ * (t * ‖lam‖) ^ j.1 / (t * ‖lam‖) ^ j_max.1 * Real.exp (-(δ * t))
              ≤ (‖c (j, k)‖ * (t * ‖lam‖) ^ j.1) * Real.exp (-(δ * t)) :=
                mul_le_mul_of_nonneg_right hdiv_le (Real.exp_pos _).le
            _ = (‖c (j, k)‖ * (‖lam‖ / δ) ^ j.1) * ((δ * t) ^ j.1 * Real.exp (-(δ * t))) := by
                rw [hrew]; ring
  let rest : Finset (Fin J × Fin K_deg) := Finset.univ.erase (j_max, k_max)
  have hsum_tend : Tendsto (fun t => ∑ p ∈ rest, rem p t) atTop (nhds 0) := by
    have hgen : ∀ s : Finset (Fin J × Fin K_deg),
        (∀ p ∈ s, Tendsto (rem p) atTop (nhds 0)) →
        Tendsto (fun t => ∑ p ∈ s, rem p t) atTop (nhds 0) := by
      intro s
      induction s using Finset.induction with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        have h1 := hs a (Finset.mem_insert_self a s)
        have h2 := ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
        simpa [Finset.sum_insert ha] using h1.add h2
    exact hgen rest fun p hp => hrem_tend p (Finset.mem_erase.mp hp).1
  have hev : ∀ᶠ t : ℝ in atTop, 0 < t ∧ ∑ p ∈ rest, rem p t < ‖c (j_max, k_max)‖ :=
    (eventually_gt_atTop (0 : ℝ)).and (hsum_tend.eventually (gt_mem_nhds hc_lead_pos))
  obtain ⟨t, ht_pos, hrest_lt⟩ := hev.exists
  refine ⟨z t, ?_⟩
  intro hzero_sum
  have hsum_prod :
      ∑ p : Fin J × Fin K_deg, c p * (z t) ^ p.1.1 * Complex.exp ((p.2.1 : ℂ) * lam * z t) = 0 := by
    rw [← Finset.sum_product'] at hzero_sum
    exact hzero_sum
  have hlead_eq :
      c (j_max, k_max) * (z t) ^ j_max.1 * Complex.exp ((k_max.1 : ℂ) * lam * z t) =
      -(∑ p ∈ rest, c p * (z t) ^ p.1.1 * Complex.exp ((p.2.1 : ℂ) * lam * z t)) := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun p : Fin J × Fin K_deg => c p * (z t) ^ p.1.1 * Complex.exp ((p.2.1 : ℂ) * lam * z t))
      (Finset.mem_univ (j_max, k_max))
    rw [hsum_prod] at hsplit
    exact eq_neg_of_add_eq_zero_left hsplit
  have hlead_norm :
      ‖c (j_max, k_max) * (z t) ^ j_max.1 * Complex.exp ((k_max.1 : ℂ) * lam * z t)‖ =
      ‖c (j_max, k_max)‖ * scale t := by
    rw [norm_mul, norm_mul, norm_pow, hnorm_z t ht_pos.le, hnorm_exp k_max.1 t, mul_assoc]
  have hrest_norm :
      ‖∑ p ∈ rest, c p * (z t) ^ p.1.1 * Complex.exp ((p.2.1 : ℂ) * lam * z t)‖ ≤
      (∑ p ∈ rest, rem p t) * scale t := by
    calc ‖∑ p ∈ rest, c p * (z t) ^ p.1.1 * Complex.exp ((p.2.1 : ℂ) * lam * z t)‖
        ≤ ∑ p ∈ rest, ‖c p * (z t) ^ p.1.1 * Complex.exp ((p.2.1 : ℂ) * lam * z t)‖ :=
          norm_sum_le _ _
      _ = ∑ p ∈ rest, rem p t * scale t := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [norm_mul, norm_mul, norm_pow, hnorm_z t ht_pos.le, hnorm_exp p.2.1 t]
          dsimp only [rem, scale]
          have hpow_ne : (t * ‖lam‖) ^ j_max.1 ≠ 0 :=
            pow_ne_zero _ (mul_pos ht_pos hlam_norm_pos).ne'
          have hexp_eq : Real.exp (((p.2.1 : ℝ) - (k_max.1 : ℝ)) * Complex.normSq lam * t) *
              Real.exp ((k_max.1 : ℝ) * Complex.normSq lam * t) =
              Real.exp ((p.2.1 : ℝ) * Complex.normSq lam * t) := by
            rw [← Real.exp_add]
            congr 1
            ring
          calc ‖c p‖ * (t * ‖lam‖) ^ p.1.1 * Real.exp ((p.2.1 : ℝ) * Complex.normSq lam * t)
              = (‖c p‖ * (t * ‖lam‖) ^ p.1.1 / (t * ‖lam‖) ^ j_max.1 * (t * ‖lam‖) ^ j_max.1) *
                  (Real.exp (((p.2.1 : ℝ) - (k_max.1 : ℝ)) * Complex.normSq lam * t) *
                    Real.exp ((k_max.1 : ℝ) * Complex.normSq lam * t)) := by
                  rw [div_mul_cancel₀ _ hpow_ne, hexp_eq]
            _ = ‖c p‖ * (t * ‖lam‖) ^ p.1.1 / (t * ‖lam‖) ^ j_max.1 *
                  Real.exp (((p.2.1 : ℝ) - (k_max.1 : ℝ)) * Complex.normSq lam * t) *
                  ((t * ‖lam‖) ^ j_max.1 * Real.exp ((k_max.1 : ℝ) * Complex.normSq lam * t)) := by
                  ring
      _ = (∑ p ∈ rest, rem p t) * scale t := by rw [← Finset.sum_mul]
  have hnorm_eq : ‖c (j_max, k_max)‖ * scale t ≤ (∑ p ∈ rest, rem p t) * scale t := by
    rw [← hlead_norm, hlead_eq, norm_neg]
    exact hrest_norm
  have hle : ‖c (j_max, k_max)‖ ≤ ∑ p ∈ rest, rem p t :=
    le_of_mul_le_mul_right hnorm_eq (hscale_pos t ht_pos)
  linarith

/-! ## Section 3: Algebraic Denominator Clearing, Norm Lower Bound, & Siegel Constant -/

/-- For any algebraic element `x` in an intermediate field `K ⊆ ℂ`, there exists a positive
integer `q ≥ 1` such that `(q : K) * x` is integral over `ℤ`. -/
theorem exists_pos_nat_mul_isIntegral {K : IntermediateField ℚ ℂ} (x : K)
    (hx : IsAlgebraic ℚ (x : ℂ)) :
    ∃ q : ℕ, 1 ≤ q ∧ IsIntegral ℤ ((q : K) * x) := by
  obtain ⟨P₀, hP₀_ne, hP₀_eval⟩ := PiTower.isAlgebraic_int_of_isAlgebraic_rat hx
  let P : ℤ[X] := if 0 < P₀.leadingCoeff then P₀ else -P₀
  have hP_ne : P ≠ 0 := by
    dsimp only [P]
    split_ifs <;> simp [hP₀_ne]
  have hP_eval : Polynomial.aeval (x : ℂ) P = 0 := by
    dsimp only [P]
    split_ifs <;> simp [hP₀_eval]
  have hlead_pos : 0 < P.leadingCoeff := by
    dsimp only [P]
    have hne : P₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₀_ne
    split_ifs with h
    · exact h
    · rw [Polynomial.leadingCoeff_neg]
      omega
  let q : ℕ := P.leadingCoeff.toNat
  have hq_ge1 : 1 ≤ q := by omega
  have hq_cast : (q : ℤ) = P.leadingCoeff := Int.toNat_of_nonneg hlead_pos.le
  let n : ℕ := P.natDegree
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    have hP_const : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn_eq
    have hlead0 : P.leadingCoeff = P.coeff 0 := by
      rw [Polynomial.leadingCoeff, show P.natDegree = 0 from hn_eq]
    rw [hP_const, Polynomial.aeval_C] at hP_eval
    have : (P.leadingCoeff : ℂ) = 0 := by simpa [hlead0] using hP_eval
    have : P.leadingCoeff = 0 := Int.cast_eq_zero.mp this
    omega
  let Q : ℤ[X] := Polynomial.X ^ n +
    ∑ i ∈ Finset.range n, Polynomial.C (P.coeff i * (q : ℤ) ^ (n - 1 - i)) * Polynomial.X ^ i
  have hQ_monic : Q.Monic := by
    have hdeg_sum : (∑ i ∈ Finset.range n,
        Polynomial.C (P.coeff i * (q : ℤ) ^ (n - 1 - i)) * Polynomial.X ^ i).degree <
        (Polynomial.X ^ n : ℤ[X]).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr ?_
      intro i hi
      have hi_lt : i < n := Finset.mem_range.mp hi
      calc (Polynomial.C (P.coeff i * (q : ℤ) ^ (n - 1 - i)) * Polynomial.X ^ i).degree
          ≤ (Polynomial.C (P.coeff i * (q : ℤ) ^ (n - 1 - i))).degree +
              (Polynomial.X ^ i : ℤ[X]).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + (i : WithBot ℕ) := by
            gcongr
            · exact Polynomial.degree_C_le
            · rw [Polynomial.degree_X_pow]
        _ = (i : WithBot ℕ) := zero_add _
        _ < (n : WithBot ℕ) := WithBot.coe_lt_coe.mpr hi_lt
    simpa [Q] using (Polynomial.monic_X_pow n).add_of_left hdeg_sum
  have hQ_eval_C : Polynomial.aeval ((q : ℂ) * (x : ℂ)) Q = 0 := by
    have hP_sum : Polynomial.aeval (x : ℂ) P =
        (q : ℂ) * (x : ℂ) ^ n +
          ∑ i ∈ Finset.range n, (P.coeff i : ℂ) * (x : ℂ) ^ i := by
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, add_comm]
      have hlead_eq : P.coeff n = (q : ℤ) := by
        rw [hq_cast]; rfl
      simp [n, hlead_eq, zsmul_eq_mul]
    have hQ_sum : Polynomial.aeval ((q : ℂ) * (x : ℂ)) Q =
        (q : ℂ) ^ (n - 1) * Polynomial.aeval (x : ℂ) P := by
      rw [hP_sum]
      simp only [Q, map_add, map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        mul_add, Finset.mul_sum]
      congr 1
      · rw [mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn_pos]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt : i < n := Finset.mem_range.mp hi
        simp only [eq_intCast, Int.cast_natCast]
        rw [mul_pow]
        have hexp : (n - 1 - i) + i = n - 1 := by omega
        calc (P.coeff i : ℂ) * (q : ℂ) ^ (n - 1 - i) * ((q : ℂ) ^ i * (x : ℂ) ^ i)
            = (P.coeff i : ℂ) * ((q : ℂ) ^ (n - 1 - i) * (q : ℂ) ^ i) * (x : ℂ) ^ i := by ring
          _ = (P.coeff i : ℂ) * (q : ℂ) ^ (n - 1) * (x : ℂ) ^ i := by rw [← pow_add, hexp]
          _ = (q : ℂ) ^ (n - 1) * ((P.coeff i : ℂ) * (x : ℂ) ^ i) := by ring
    rw [hQ_sum, hP_eval, mul_zero]
  have hQ_eval_K : Polynomial.aeval ((q : K) * x) Q = 0 := by
    apply K.val.injective
    have hmap : K.val (Polynomial.aeval ((q : K) * x) Q) =
        Polynomial.aeval (K.val ((q : K) * x)) Q := by
      simpa using (Polynomial.aeval_algHom_apply (K.val.restrictScalars ℤ) ((q : K) * x) Q).symm
    change K.val (Polynomial.aeval ((q : K) * x) Q) = K.val 0
    rw [hmap, map_zero]
    simpa [map_mul, map_natCast] using hQ_eval_C
  exact ⟨q, hq_ge1, ⟨Q, hQ_monic, hQ_eval_K⟩⟩

/-- For any nonzero algebraic integer `η : 𝓞 K` in a number field `K`,
the rational norm satisfies `1 ≤ ‖Algebra.norm ℚ (η : K)‖`. -/
theorem one_le_norm_algebraNorm_of_ne_zero {K : Type*} [Field K] [NumberField K]
    (η : 𝓞 K) (hη : (η : K) ≠ 0) :
    (1 : ℝ) ≤ ‖Algebra.norm ℚ (η : K)‖ := by
  have hint_Q : IsIntegral ℤ (Algebra.norm ℚ (η : K)) :=
    Algebra.isIntegral_norm ℚ (NumberField.RingOfIntegers.isIntegral_coe η)
  obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hint_Q
  have hnorm_ne : Algebra.norm ℚ (η : K) ≠ 0 := by
    intro h0
    exact hη ((Algebra.norm_eq_zero_iff (R := ℚ) (S := K)).mp h0)
  have hz_ne : z ≠ 0 := by
    intro h0
    apply hnorm_ne
    rw [← hz, h0, map_zero]
  rw [← hz, ← Rat.norm_cast_real, Real.norm_eq_abs]
  have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne
  simpa [eq_intCast] using (Int.cast_le (R := ℝ)).mpr h1

/-- Uniform number-field Siegel constant extracted cleanly from
`NumberField.house.exists_ne_zero_int_vec_house_le`. -/
theorem exists_siegel_const_numberField (K : Type*) [Field K] [NumberField K]
    [DecidableEq (K →+* ℂ)] :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : Matrix ι κ (𝓞 K))
        (_ha : a ≠ 0) {p q : ℕ} (_h0p : 0 < p) (_hpq : p < q)
        (_cardι : Fintype.card ι = p) (_cardκ : Fintype.card κ = q) {A : ℝ}
        (_hA : 1 ≤ A)
        (_habs : ∀ k l, NumberField.house ((algebraMap (𝓞 K) K) (a k l)) ≤ A),
        ∃ ξ : κ → 𝓞 K,
          ξ ≠ 0 ∧ a.mulVec ξ = 0 ∧
          ∀ l, NumberField.house ((algebraMap (𝓞 K) K) (ξ l)) ≤
            C * (C * (q : ℝ) * A) ^ ((p : ℝ) / ((q : ℝ) - (p : ℝ))) := by
  have hex : ∃ c₀ : ℝ,
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : Matrix ι κ (𝓞 K))
        (_ha : a ≠ 0) {p q : ℕ} (_h0p : 0 < p) (_hpq : p < q)
        (_cardι : Fintype.card ι = p) (_cardκ : Fintype.card κ = q) {A : ℝ}
        (_habs : ∀ k l, NumberField.house ((algebraMap (𝓞 K) K) (a k l)) ≤ A),
        ∃ ξ : κ → 𝓞 K,
          ξ ≠ 0 ∧ a.mulVec ξ = 0 ∧
          ∀ l, NumberField.house ((algebraMap (𝓞 K) K) (ξ l)) ≤
            c₀ * (c₀ * (q : ℝ) * A) ^ ((p : ℝ) / ((q : ℝ) - (p : ℝ))) :=
    ⟨_, fun {ι κ _ _} a ha {p q} h0p hpq cardι cardκ {A} habs =>
      NumberField.house.exists_ne_zero_int_vec_house_le K a ha h0p hpq cardκ habs cardι⟩
  rcases hex with ⟨c₀, hc₀⟩
  have hc₀_pos : 0 < c₀ := by
    let M23 : Matrix (Fin 2) (Fin 3) (𝓞 K) := Matrix.of ![![1, 1, 0], ![0, 1, 1]]
    have hM23_ne : M23 ≠ 0 := by
      intro h0
      have := congrFun (congrFun h0 0) 0
      simp [M23] at this
    have hhouse1 : NumberField.house (1 : K) = 1 := by
      simpa using NumberField.house_intCast (K := K) 1
    have hhouse0 : NumberField.house (0 : K) = 0 := by
      simpa using NumberField.house_intCast (K := K) 0
    have habs23 : ∀ k l, NumberField.house ((algebraMap (𝓞 K) K) (M23 k l)) ≤ 1 := by
      intro k l
      fin_cases k <;> fin_cases l <;> simp [M23, hhouse1, hhouse0]
    obtain ⟨ξ0, hξ0_ne, -, hξ0_bd⟩ := hc₀ M23 hM23_ne (p := 2) (q := 3)
      (by decide) (by decide) (by simp) (by simp) habs23
    have hex_l : ∃ l : Fin 3, ξ0 l ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hξ0_ne (funext hall)
    obtain ⟨l, hl_ne⟩ := hex_l
    have hl_K_ne : ((algebraMap (𝓞 K) K) (ξ0 l)) ≠ 0 := by
      intro h0
      exact hl_ne (Subtype.ext h0)
    have hge1 : (1 : ℝ) ≤ NumberField.house ((algebraMap (𝓞 K) K) (ξ0 l)) :=
      NumberField.one_le_house_of_isIntegral (NumberField.RingOfIntegers.isIntegral_coe (ξ0 l)) hl_K_ne
    have hbd := hξ0_bd l
    have hexp2 : ((2 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
    rw [hexp2, Real.rpow_natCast] at hbd
    have hcube : (1 : ℝ) ≤ 9 * c₀ ^ 3 := by
      have : c₀ * (c₀ * ((3 : ℕ) : ℝ) * 1) ^ 2 = 9 * c₀ ^ 3 := by norm_num; ring
      linarith
    by_contra hle0
    push Not at hle0
    have hcube_le0 : c₀ ^ 3 ≤ 0 := by nlinarith [sq_nonneg c₀]
    linarith
  refine ⟨max 1 c₀, le_max_left _ _, ?_⟩
  intro ι κ _ _ a ha p q h0p hpq cardι cardκ A hA habs
  obtain ⟨ξ, hξ_ne, hξ_mul, hξ_bd⟩ := hc₀ a ha h0p hpq cardι cardκ habs
  refine ⟨ξ, hξ_ne, hξ_mul, fun l => (hξ_bd l).trans ?_⟩
  have he_nonneg : 0 ≤ (p : ℝ) / ((q : ℝ) - (p : ℝ)) := by
    have : (p : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hpq
    exact div_nonneg (Nat.cast_nonneg p) (sub_nonneg.mpr this.le)
  have h1 : c₀ ≤ max 1 c₀ := le_max_right _ _
  have h2 : c₀ * (q : ℝ) * A ≤ max 1 c₀ * (q : ℝ) * A :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg q)) (by linarith)
  have h3 : (c₀ * (q : ℝ) * A) ^ ((p : ℝ) / ((q : ℝ) - (p : ℝ))) ≤
      (max 1 c₀ * (q : ℝ) * A) ^ ((p : ℝ) / ((q : ℝ) - (p : ℝ))) :=
    Real.rpow_le_rpow (by positivity) h2 he_nonneg
  exact mul_le_mul h1 h3 (Real.rpow_nonneg (by positivity) _) (by positivity)

end PiTower.SchneiderEngine
