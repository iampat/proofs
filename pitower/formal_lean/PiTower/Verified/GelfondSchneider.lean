import Mathlib.NumberTheory.NumberField.House
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Real.Sqrt
import PiTower.Verified.Defs
import PiTower.Verified.ConditionalReductions
import PiTower.Verified.MinimalHypotheses
import PiTower.Verified.HermiteLindemann

/-!
# Rung 5 (Gold): Unconditional Gelfond–Schneider Theorem (`PiTower.Verified.GelfondSchneider`)

Proves the full complex and real Gelfond–Schneider theorem unconditionally in Lean 4
(100% kernel-checked, complete proof, standard foundations only), discharging
`PiTower.GelfondSchneiderProp` and making the transcendental fake-`π` decoy theorem
`exists_transcendental_tet2_eq_two` unconditional!

## Main Results
- `gelfond_schneider_complex`: for algebraic `α, β : ℂ` with `β ∉ ℚ` and nonzero `lam : ℂ`
  satisfying `Complex.exp lam = α`, `Complex.exp (β * lam)` is transcendental over `ℚ`.
- `gelfond_schneider_real : GelfondSchneiderProp`: for algebraic `a, b : ℝ` with `0 < a`,
  `a ≠ 1`, and `Irrational b`, `a ^ b` is transcendental over `ℚ`.
- `exists_transcendental_tet2_eq_two`: unconditionally proves there exists a transcendental
  real `T > 1` satisfying `tetration T 2 = 2` (discharging Round 1's conditional decoy theorem).
- `transcendental_two_rpow_sqrt_two`: Hilbert's 7th problem showcase `2 ^ √2`.
- `transcendental_exp_pi`: Gelfond's constant `e ^ π` is transcendental over `ℚ`.

## Proof Architecture (Schneider's Method)
1. **Entire Zero Factorization & Schwarz–Maximum-Modulus Interpolation:**
   Uses `Complex.differentiableOn_dslope` and `Complex.norm_le_of_forall_mem_frontier_norm_le`
   to factor out `M²` distinct grid zeros `m + n * β` and bound `‖f z₀‖ ≤ B * (2r / (R - r)) ^ M²`.
2. **Exponential-Polynomial Non-Vanishing:**
   Evaluates along the ray `t ↦ t * conj lam` to show every nonzero exponential polynomial
   is non-identically-zero, hence non-vanishing on the grid `ℕ + ℕ * β`.
3. **Number-Field Siegel Lemma & Liouville Norm Bound:**
   Works in the number field `K = ℚ(α, β, γ)` using Mathlib's
   `NumberField.house.exists_ne_zero_int_vec_house_le` (Siegel's lemma over `𝓞 K`) and
   `NumberField.norm_norm_le_norm_mul_house_pow` (Liouville norm lower bound) with parameters
   `M₀ = t⁴`, `K_deg = t³`, `J = 2 * t⁵` (exact Siegel exponent `p / (q - p) = 1`) and
   circle radius `R = (4 * t + 1) * (1 + ‖β‖) * M`.
-/

namespace PiTower

open scoped Polynomial NumberField
open Complex Filter Metric Set

/-! ## Section 1: Entire Zero Factorization & Schwarz Interpolation Bound -/

/-- If `f : ℂ → ℂ` is entire and vanishes on a finite set `S : Finset ℂ`, then
`f z = (∏ c ∈ S, (z - c)) * g z` for some entire function `g : ℂ → ℂ`. -/
private theorem exists_entire_factor_of_zeros {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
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
private theorem schwarz_interpolation_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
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
private theorem exp_poly_ne_zero_somewhere {J K_deg : ℕ} {lam : ℂ} (hlam : lam ≠ 0)
    (c : Fin J × Fin K_deg → ℂ) (hc_ne : ∃ p : Fin J × Fin K_deg, c p ≠ 0) :
    ∃ z₀ : ℂ,
      (∑ j : Fin J, ∑ k : Fin K_deg,
        c (j, k) * z₀ ^ j.1 * Complex.exp ((k.1 : ℂ) * lam * z₀)) ≠ 0 := by
  classical
  -- Pick maximal `k_max` with a nonzero column, then maximal `j_max` in that column.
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
  -- Evaluate along `z t = (t : ℂ) * starRingEnd ℂ lam` as `t : ℝ → +∞`.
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
  -- Define the normalized remainder term for each `(j, k) ≠ (j_max, k_max)`.
  let scale : ℝ → ℝ := fun t =>
    (t * ‖lam‖) ^ j_max.1 * Real.exp ((k_max.1 : ℝ) * Complex.normSq lam * t)
  have hscale_pos : ∀ t : ℝ, 0 < t → 0 < scale t := by
    intro t ht
    exact mul_pos (pow_pos (mul_pos ht hlam_norm_pos) _) (Real.exp_pos _)
  let rem : (Fin J × Fin K_deg) → ℝ → ℝ := fun p t =>
    ‖c p‖ * (t * ‖lam‖) ^ p.1.1 / (t * ‖lam‖) ^ j_max.1 *
      Real.exp (((p.2.1 : ℝ) - (k_max.1 : ℝ)) * Complex.normSq lam * t)
  -- Every non-leading nonzero term tends to `0` as `t → +∞`.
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
      · -- Same `k = k_max`, so `j < j_max`.
        have hj_le : j ≤ j_max :=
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
      · -- Strictly smaller `k < k_max`: exponential decay beats polynomial growth.
        have hk_val_lt : k.1 < k_max.1 := hk_lt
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
  -- Sum of all non-leading remainder norms tends to `0`, so eventually `< ‖c (j_max, k_max)‖`.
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

/-- Distinctness of the grid points `m + n * β` when `β ∉ ℚ`. -/
private theorem grid_point_injective {β : ℂ} (hβ_irr : ¬ ∃ q : ℚ, β = (q : ℂ)) :
    Function.Injective (fun p : ℕ × ℕ => (p.1 : ℂ) + (p.2 : ℂ) * β) := by
  rintro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ hEq
  have hsub : ((m₁ : ℤ) - (m₂ : ℤ) : ℂ) + ((n₁ : ℤ) - (n₂ : ℤ) : ℂ) * β = 0 := by
    push_cast
    linear_combination hEq
  have hn : n₁ = n₂ := by
    by_contra hne
    have hdiff_ne_Z : ((n₁ : ℤ) - (n₂ : ℤ)) ≠ 0 := by omega
    have hdiff_ne_C : ((n₁ : ℂ) - (n₂ : ℂ)) ≠ 0 := by
      have : (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hdiff_ne_Z
      simpa using this
    apply hβ_irr
    refine ⟨-(((m₁ : ℤ) - (m₂ : ℤ) : ℚ) / ((n₁ : ℤ) - (n₂ : ℤ) : ℚ)), ?_⟩
    push_cast
    field_simp [hdiff_ne_C]
    linear_combination hsub
  subst hn
  have hm_C : (m₁ : ℂ) = (m₂ : ℂ) := by linear_combination hEq
  have hm : m₁ = m₂ := Nat.cast_injective hm_C
  subst hm
  rfl

/-- A nonzero exponential polynomial with `lam ≠ 0` must be nonzero at some grid point
`m + n * β` (`m, n : ℕ`) whenever `β ∉ ℚ`. -/
private theorem exp_poly_ne_zero_on_grid {J K_deg : ℕ} {β lam : ℂ}
    (hβ_irr : ¬ ∃ q : ℚ, β = (q : ℂ)) (hlam : lam ≠ 0)
    (c : Fin J × Fin K_deg → ℂ) (hc_ne : ∃ p : Fin J × Fin K_deg, c p ≠ 0) :
    ∃ m n : ℕ,
      (∑ j : Fin J, ∑ k : Fin K_deg,
        c (j, k) * ((m : ℂ) + (n : ℂ) * β) ^ j.1 *
          Complex.exp ((k.1 : ℂ) * lam * ((m : ℂ) + (n : ℂ) * β))) ≠ 0 := by
  classical
  let f : ℂ → ℂ := fun z =>
    ∑ j : Fin J, ∑ k : Fin K_deg, c (j, k) * z ^ j.1 * Complex.exp ((k.1 : ℂ) * lam * z)
  by_contra hall
  push Not at hall
  obtain ⟨z₀, hz₀_ne⟩ := exp_poly_ne_zero_somewhere hlam c hc_ne
  have hf_diff : Differentiable ℂ f := by
    unfold f
    fun_prop
  -- Constants independent of `M`.
  let C_c : ℝ := ∑ j : Fin J, ∑ k : Fin K_deg, ‖c (j, k)‖
  have hC_c_nonneg : 0 ≤ C_c := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  let L : ℝ := 1 + ‖β‖ + ‖z₀‖
  have hL_ge1 : 1 ≤ L := by dsimp only [L]; linarith [norm_nonneg β, norm_nonneg z₀]
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  -- For every `M ≥ 1`, Schwarz interpolation on `M²` zeros in `r = L * M` with `R = 5 * r` gives
  -- `‖f z₀‖ ≤ B_M * (1 / 2) ^ (M²) → 0`.
  have hbound_M : ∀ M : ℕ, 1 ≤ M →
      ‖f z₀‖ ≤ C_c * (5 * L * (M : ℝ)) ^ J * Real.exp ((K_deg : ℝ) * ‖lam‖ * (5 * L * (M : ℝ))) *
        ((1 / 2 : ℝ) ^ (M * M)) := by
    intro M hM1
    let S : Finset ℂ := (Finset.range M ×ˢ Finset.range M).image
      (fun p : ℕ × ℕ => (p.1 : ℂ) + (p.2 : ℂ) * β)
    have hS_card : S.card = M * M := by
      rw [Finset.card_image_of_injective _ (grid_point_injective hβ_irr), Finset.card_product,
        Finset.card_range]
    let r : ℝ := L * (M : ℝ)
    let R : ℝ := 5 * r
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
    have hr_pos : 0 < r := mul_pos hL_pos hM_pos
    have hR_ge1 : 1 ≤ R := by dsimp only [R, r]; nlinarith
    have hS_zero : ∀ w ∈ S, f w = 0 := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨⟨m, n⟩, _, rfl⟩
      exact hall m n
    have hS_norm : ∀ w ∈ S, ‖w‖ ≤ r := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨⟨m, n⟩, hmn, rfl⟩
      rcases Finset.mem_product.mp hmn with ⟨hm, hn⟩
      have hm_le : (m : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hm).le
      have hn_le : (n : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hn).le
      calc ‖(m : ℂ) + (n : ℂ) * β‖
          ≤ ‖(m : ℂ)‖ + ‖(n : ℂ) * β‖ := norm_add_le _ _
        _ = (m : ℝ) + (n : ℝ) * ‖β‖ := by rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
        _ ≤ (M : ℝ) + (M : ℝ) * ‖β‖ := by gcongr
        _ ≤ L * (M : ℝ) := by dsimp only [L]; nlinarith [norm_nonneg z₀]
    have hz₀_le : ‖z₀‖ ≤ r := by
      dsimp only [r, L]
      nlinarith [norm_nonneg β, norm_nonneg z₀]
    have hcircle : ∀ w : ℂ, ‖w‖ = R →
        ‖f w‖ ≤ C_c * R ^ J * Real.exp ((K_deg : ℝ) * ‖lam‖ * R) := by
      intro w hw
      have hterm : ∀ (j : Fin J) (k : Fin K_deg),
          ‖c (j, k) * w ^ j.1 * Complex.exp ((k.1 : ℂ) * lam * w)‖ ≤
          ‖c (j, k)‖ * R ^ J * Real.exp ((K_deg : ℝ) * ‖lam‖ * R) := by
        intro j k
        rw [norm_mul, norm_mul, norm_pow, hw, Complex.norm_exp]
        have hpow_le : R ^ j.1 ≤ R ^ J := pow_le_pow_right₀ hR_ge1 j.2.le
        have hre_le : (((k.1 : ℂ) * lam * w).re) ≤ (K_deg : ℝ) * ‖lam‖ * R := by
          calc (((k.1 : ℂ) * lam * w).re)
              ≤ ‖(k.1 : ℂ) * lam * w‖ := Complex.re_le_norm _
            _ = (k.1 : ℝ) * ‖lam‖ * R := by
                rw [norm_mul, norm_mul, Complex.norm_natCast, hw]
            _ ≤ (K_deg : ℝ) * ‖lam‖ * R := by
                gcongr
                exact Nat.cast_le.mpr k.2.le
        have hexp_le : Real.exp (((k.1 : ℂ) * lam * w).re) ≤
            Real.exp ((K_deg : ℝ) * ‖lam‖ * R) := Real.exp_le_exp.mpr hre_le
        gcongr
      calc ‖f w‖
          ≤ ∑ j : Fin J, ‖∑ k : Fin K_deg, c (j, k) * w ^ j.1 * Complex.exp ((k.1 : ℂ) * lam * w)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j : Fin J, ∑ k : Fin K_deg,
              ‖c (j, k) * w ^ j.1 * Complex.exp ((k.1 : ℂ) * lam * w)‖ :=
            Finset.sum_le_sum fun _ _ => norm_sum_le _ _
        _ ≤ ∑ j : Fin J, ∑ k : Fin K_deg,
              ‖c (j, k)‖ * R ^ J * Real.exp ((K_deg : ℝ) * ‖lam‖ * R) :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hterm j k
        _ = C_c * R ^ J * Real.exp ((K_deg : ℝ) * ‖lam‖ * R) := by
            simp only [C_c, Finset.sum_mul]
    have hsch := schwarz_interpolation_bound hf_diff S hS_zero hr_pos.le (by dsimp only [R]; linarith)
      (by positivity) hS_norm hz₀_le hcircle
    have hratio : (2 * r) / (R - r) = 1 / 2 := by
      dsimp only [R]
      field_simp [hr_pos.ne']
      ring
    rw [hS_card, hratio] at hsch
    simpa [R, r, mul_assoc] using hsch
  -- Take `M` large enough that `C_c * (5 * L * M)^J * exp(K_deg * ‖lam‖ * 5 * L * M) * (1/2)^(M²) < ‖f z₀‖`.
  have hfz₀_pos : 0 < ‖f z₀‖ := norm_pos_iff.mpr hz₀_ne
  let A₀ : ℝ := (K_deg : ℝ) * ‖lam‖ * (5 * L) + (J : ℝ) * (5 * L) + C_c + 1
  have hA₀_pos : 0 < A₀ := by dsimp only [A₀]; positivity
  -- Choose `M ≥ 1` with `M * Real.log 2 > A₀ + |Real.log ‖f z₀‖| + 1`.
  let M : ℕ := max 1 (Nat.floor ((A₀ + |Real.log ‖f z₀‖| + 1) / Real.log 2) + 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM_gt : (A₀ + |Real.log ‖f z₀‖| + 1) / Real.log 2 < (M : ℝ) := by
    have h1 : (A₀ + |Real.log ‖f z₀‖| + 1) / Real.log 2 <
        (Nat.floor ((A₀ + |Real.log ‖f z₀‖| + 1) / Real.log 2) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : ((Nat.floor ((A₀ + |Real.log ‖f z₀‖| + 1) / Real.log 2) + 1 : ℕ) : ℝ) ≤ (M : ℝ) :=
      Nat.cast_le.mpr (le_max_right _ _)
    push_cast at h2
    linarith
  have hM_log2 : A₀ + |Real.log ‖f z₀‖| + 1 < (M : ℝ) * Real.log 2 :=
    (div_lt_iff₀ hlog2_pos).mp hM_gt
  have hbm := hbound_M M hM1
  -- Show the RHS is `< ‖f z₀‖`.
  have hC_le : C_c ≤ Real.exp C_c := (Real.add_one_le_exp C_c).trans' (by linarith)
  have hpow_le : (5 * L * (M : ℝ)) ^ J ≤ Real.exp ((J : ℝ) * (5 * L) * (M : ℝ)) := by
    have h1 : 5 * L * (M : ℝ) ≤ Real.exp (5 * L * (M : ℝ)) :=
      (Real.add_one_le_exp _).trans' (by linarith)
    calc (5 * L * (M : ℝ)) ^ J
        ≤ (Real.exp (5 * L * (M : ℝ))) ^ J := pow_le_pow_left₀ (by positivity) h1 J
      _ = Real.exp ((J : ℝ) * (5 * L) * (M : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hhalf_eq : ((1 / 2 : ℝ) ^ (M * M)) = Real.exp (-((M : ℝ) * (M : ℝ) * Real.log 2)) := by
    rw [one_div, inv_pow, Real.exp_neg]
    congr 1
    conv_lhs => rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hexp_lt :
      Real.exp (C_c + (J : ℝ) * (5 * L) * (M : ℝ) + (K_deg : ℝ) * ‖lam‖ * (5 * L * (M : ℝ)) -
        (M : ℝ) * (M : ℝ) * Real.log 2) < ‖f z₀‖ := by
    rw [← Real.exp_log hfz₀_pos, Real.exp_lt_exp]
    have h1 : C_c + (J : ℝ) * (5 * L) * (M : ℝ) + (K_deg : ℝ) * ‖lam‖ * (5 * L * (M : ℝ)) ≤
        A₀ * (M : ℝ) := by
      dsimp only [A₀]
      nlinarith only [hC_c_nonneg, hM_ge1]
    have h2 : -|Real.log ‖f z₀‖| ≤ Real.log ‖f z₀‖ := neg_abs_le _
    nlinarith only [hM_log2, hM_ge1, hM_pos, abs_nonneg (Real.log ‖f z₀‖), h1, h2]
  have hprod_le :
      C_c * (5 * L * (M : ℝ)) ^ J * Real.exp ((K_deg : ℝ) * ‖lam‖ * (5 * L * (M : ℝ))) *
        ((1 / 2 : ℝ) ^ (M * M)) ≤
      Real.exp (C_c + (J : ℝ) * (5 * L) * (M : ℝ) + (K_deg : ℝ) * ‖lam‖ * (5 * L * (M : ℝ)) -
        (M : ℝ) * (M : ℝ) * Real.log 2) := by
    rw [hhalf_eq]
    have hstep1 :
        C_c * (5 * L * (M : ℝ)) ^ J ≤ Real.exp C_c * Real.exp ((J : ℝ) * (5 * L) * (M : ℝ)) :=
      mul_le_mul hC_le hpow_le (by positivity) (Real.exp_pos _).le
    have hstep2 :
        C_c * (5 * L * (M : ℝ)) ^ J * Real.exp ((K_deg : ℝ) * ‖lam‖ * (5 * L * (M : ℝ))) *
          Real.exp (-((M : ℝ) * (M : ℝ) * Real.log 2)) ≤
        Real.exp C_c * Real.exp ((J : ℝ) * (5 * L) * (M : ℝ)) *
          Real.exp ((K_deg : ℝ) * ‖lam‖ * (5 * L * (M : ℝ))) *
          Real.exp (-((M : ℝ) * (M : ℝ) * Real.log 2)) := by
      gcongr
    refine hstep2.trans ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))
  linarith

/-! ## Section 3: Algebraic Denominator Clearing, Norm Lower Bound, & Siegel Constant -/

/-- For any algebraic element `x` in an intermediate field `K ⊆ ℂ`, there exists a positive
integer `q ≥ 1` such that `(q : K) * x` is integral over `ℤ`. -/
private theorem exists_pos_nat_mul_isIntegral {K : IntermediateField ℚ ℂ} (x : K)
    (hx : IsAlgebraic ℚ (x : ℂ)) :
    ∃ q : ℕ, 1 ≤ q ∧ IsIntegral ℤ ((q : K) * x) := by
  obtain ⟨P₀, hP₀_ne, hP₀_eval⟩ := isAlgebraic_int_of_isAlgebraic_rat hx
  -- Ensure positive leading coefficient.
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
  -- Construct the monic polynomial `Q(Y) = Y^n + ∑_{i < n} C (P.coeff i * q^(n - 1 - i)) * Y^i`.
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
private theorem one_le_norm_algebraNorm_of_ne_zero {K : Type*} [Field K] [NumberField K]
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
private theorem exists_siegel_const_numberField (K : Type*) [Field K] [NumberField K]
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
  -- Probe with a `2 × 3` matrix (`p / (q - p) = 2`) to deduce `0 < c₀`.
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

/-! ## Section 4: Asymptotic Contradiction Helper & Full Complex Gelfond–Schneider Theorem -/

/-- Pure real-analytic asymptotic contradiction step closing Schneider's proof once
the Liouville lower bound and Schwarz upper bound have been combined. -/
private theorem gelfond_asymptotic_contradiction
    {d t M : ℕ} {H₀ C_K Bβ lam_norm : ℝ}
    (hd_pos : 0 < d) (ht_ge2 : 2 ≤ t) (hM_ge : t ^ 4 ≤ M)
    (hH₀_ge1 : 1 ≤ H₀) (hC_K_ge1 : 1 ≤ C_K) (hBβ_ge1 : 1 ≤ Bβ) (hlam_nn : 0 ≤ lam_norm)
    (hC_lt :
      (d : ℝ) * (2 * Real.log C_K + 18 + 2 * Real.log (2 * H₀) + 12 + 2 * Real.log H₀) +
      (d : ℝ) * (2 * Real.log (2 * H₀) + 12 + 2 * Real.log H₀) +
      (2 * Real.log (5 * Bβ) + 14 + 5 * lam_norm * Bβ + 3 * Real.log H₀) + 1 <
      Real.log (2 * (t : ℝ)))
    (hcomb :
      let M₀ : ℕ := t ^ 4
      let K_deg : ℕ := t ^ 3
      let J : ℕ := 2 * t ^ 5
      let A_bd : ℝ := (2 * H₀ * (M₀ : ℝ)) ^ J * H₀ ^ (2 * K_deg * M₀)
      let P_bd : ℝ := C_K ^ 2 * ((J * K_deg : ℕ) : ℝ) * A_bd
      let R : ℝ := (4 * (t : ℝ) + 1) * (Bβ * (M : ℝ))
      (1 : ℝ) ≤
        H₀ ^ J * H₀ ^ (2 * K_deg * M) *
          (((J * K_deg : ℕ) : ℝ) * P_bd * R ^ J * Real.exp ((K_deg : ℝ) * lam_norm * R) *
            (1 / (2 * (t : ℝ))) ^ (M * M)) *
        (((J * K_deg : ℕ) : ℝ) * P_bd * ((2 * H₀ * (M : ℝ)) ^ J * H₀ ^ (2 * K_deg * M))) ^ (d - 1)) :
    False := by
  let M₀ : ℕ := t ^ 4
  let K_deg : ℕ := t ^ 3
  let J : ℕ := 2 * t ^ 5
  let A_bd : ℝ := (2 * H₀ * (M₀ : ℝ)) ^ J * H₀ ^ (2 * K_deg * M₀)
  let P_bd : ℝ := C_K ^ 2 * ((J * K_deg : ℕ) : ℝ) * A_bd
  let R : ℝ := (4 * (t : ℝ) + 1) * (Bβ * (M : ℝ))
  let C_total : ℝ :=
    (d : ℝ) * (2 * Real.log C_K + 18 + 2 * Real.log (2 * H₀) + 12 + 2 * Real.log H₀) +
    (d : ℝ) * (2 * Real.log (2 * H₀) + 12 + 2 * Real.log H₀) +
    (2 * Real.log (5 * Bβ) + 14 + 5 * lam_norm * Bβ + 3 * Real.log H₀) + 1
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hM₀_pos : 0 < M₀ := pow_pos (by omega) 4
  have hK_pos : 0 < K_deg := pow_pos (by omega) 3
  have hJ_pos : 0 < J := by dsimp only [J]; positivity
  have hM_pos : 0 < M := lt_of_lt_of_le hM₀_pos hM_ge
  have hM_pos_R : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_ge1_R : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM_pos
  have hH₀_pos : 0 < H₀ := lt_of_lt_of_le zero_lt_one hH₀_ge1
  have hC_K_pos : 0 < C_K := lt_of_lt_of_le zero_lt_one hC_K_ge1
  have hBβ_pos : 0 < Bβ := lt_of_lt_of_le zero_lt_one hBβ_ge1
  have hJK_pos : (0 : ℝ) < ((J * K_deg : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hJ_pos hK_pos)
  have hA_pos : 0 < A_bd := by dsimp only [A_bd]; positivity
  have hP_pos : 0 < P_bd := by dsimp only [P_bd]; positivity
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hlogH₀_nonneg : 0 ≤ Real.log H₀ := Real.log_nonneg hH₀_ge1
  have hlog2H₀_nonneg : 0 ≤ Real.log (2 * H₀) := Real.log_nonneg (by linarith only [hH₀_ge1])
  have hlogCK_nonneg : 0 ≤ Real.log C_K := Real.log_nonneg hC_K_ge1
  have hlog5Bβ_nonneg : 0 ≤ Real.log (5 * Bβ) := Real.log_nonneg (by linarith only [hBβ_ge1])
  -- Take `Real.log` of `hcomb` cleanly factor-by-factor without unfolding `P_bd`.
  have hlog_ge0 : (0 : ℝ) ≤ Real.log
      (H₀ ^ J * H₀ ^ (2 * K_deg * M) *
        (((J * K_deg : ℕ) : ℝ) * P_bd * R ^ J * Real.exp ((K_deg : ℝ) * lam_norm * R) *
          (1 / (2 * (t : ℝ))) ^ (M * M)) *
      (((J * K_deg : ℕ) : ℝ) * P_bd * ((2 * H₀ * (M : ℝ)) ^ J * H₀ ^ (2 * K_deg * M))) ^ (d - 1)) := by
    rw [← Real.log_one]
    exact Real.log_le_log zero_lt_one hcomb
  have hlog_f1 : Real.log (H₀ ^ J * H₀ ^ (2 * K_deg * M)) =
      (J : ℝ) * Real.log H₀ + ((2 * K_deg * M : ℕ) : ℝ) * Real.log H₀ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hlog_f2 : Real.log
      (((J * K_deg : ℕ) : ℝ) * P_bd * R ^ J * Real.exp ((K_deg : ℝ) * lam_norm * R) *
        (1 / (2 * (t : ℝ))) ^ (M * M)) =
      Real.log ((J * K_deg : ℕ) : ℝ) + Real.log P_bd + (J : ℝ) * Real.log R +
        (K_deg : ℝ) * lam_norm * R - ((M * M : ℕ) : ℝ) * Real.log (2 * (t : ℝ)) := by
    have hinv : Real.log ((1 / (2 * (t : ℝ))) ^ (M * M)) =
        -((M * M : ℕ) : ℝ) * Real.log (2 * (t : ℝ)) := by
      rw [Real.log_pow, one_div, Real.log_inv]; ring
    have hmul1 := Real.log_mul
      (show (((J * K_deg : ℕ) : ℝ) * P_bd * R ^ J * Real.exp ((K_deg : ℝ) * lam_norm * R)) ≠ 0 by positivity)
      (show ((1 / (2 * (t : ℝ))) ^ (M * M)) ≠ 0 by positivity)
    have hmul2 := Real.log_mul
      (show (((J * K_deg : ℕ) : ℝ) * P_bd * R ^ J) ≠ 0 by positivity)
      (show Real.exp ((K_deg : ℝ) * lam_norm * R) ≠ 0 by positivity)
    have hmul3 := Real.log_mul
      (show (((J * K_deg : ℕ) : ℝ) * P_bd) ≠ 0 by positivity)
      (show R ^ J ≠ 0 by positivity)
    have hmul4 := Real.log_mul (show ((J * K_deg : ℕ) : ℝ) ≠ 0 by positivity) hP_pos.ne'
    rw [hmul1, hmul2, hmul3, hmul4, Real.log_pow, Real.log_exp, hinv]
    ring
  have hlog_f3 : Real.log
      ((((J * K_deg : ℕ) : ℝ) * P_bd * ((2 * H₀ * (M : ℝ)) ^ J * H₀ ^ (2 * K_deg * M))) ^ (d - 1)) =
      ((d - 1 : ℕ) : ℝ) * (Real.log ((J * K_deg : ℕ) : ℝ) + Real.log P_bd +
        (J : ℝ) * Real.log (2 * H₀ * (M : ℝ)) + ((2 * K_deg * M : ℕ) : ℝ) * Real.log H₀) := by
    rw [Real.log_pow]
    congr 1
    have hmul1 := Real.log_mul
      (show (((J * K_deg : ℕ) : ℝ) * P_bd) ≠ 0 by positivity)
      (show ((2 * H₀ * (M : ℝ)) ^ J * H₀ ^ (2 * K_deg * M)) ≠ 0 by positivity)
    have hmul2 := Real.log_mul (show ((J * K_deg : ℕ) : ℝ) ≠ 0 by positivity) hP_pos.ne'
    have hmul3 := Real.log_mul
      (show (2 * H₀ * (M : ℝ)) ^ J ≠ 0 by positivity)
      (show H₀ ^ (2 * K_deg * M) ≠ 0 by positivity)
    rw [hmul1, hmul2, hmul3, Real.log_pow, Real.log_pow]
    ring
  have hlog_all :
      Real.log
        (H₀ ^ J * H₀ ^ (2 * K_deg * M) *
          (((J * K_deg : ℕ) : ℝ) * P_bd * R ^ J * Real.exp ((K_deg : ℝ) * lam_norm * R) *
            (1 / (2 * (t : ℝ))) ^ (M * M)) *
        (((J * K_deg : ℕ) : ℝ) * P_bd * ((2 * H₀ * (M : ℝ)) ^ J * H₀ ^ (2 * K_deg * M))) ^ (d - 1)) =
      (d : ℝ) * Real.log ((J * K_deg : ℕ) : ℝ) +
      (d : ℝ) * Real.log P_bd +
      ((d - 1 : ℕ) : ℝ) * ((J : ℝ) * Real.log (2 * H₀ * (M : ℝ)) +
        ((2 * K_deg * M : ℕ) : ℝ) * Real.log H₀) +
      (J : ℝ) * Real.log H₀ + ((2 * K_deg * M : ℕ) : ℝ) * Real.log H₀ +
      (J : ℝ) * Real.log R + (K_deg : ℝ) * lam_norm * R -
      ((M * M : ℕ) : ℝ) * Real.log (2 * (t : ℝ)) := by
    have hd_sub : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
      have : (d - 1) + 1 = d := Nat.sub_add_cancel hd_pos
      exact_mod_cast this
    have houter1 := Real.log_mul
      (show (H₀ ^ J * H₀ ^ (2 * K_deg * M) *
        (((J * K_deg : ℕ) : ℝ) * P_bd * R ^ J * Real.exp ((K_deg : ℝ) * lam_norm * R) *
          (1 / (2 * (t : ℝ))) ^ (M * M))) ≠ 0 by positivity)
      (show ((((J * K_deg : ℕ) : ℝ) * P_bd *
        ((2 * H₀ * (M : ℝ)) ^ J * H₀ ^ (2 * K_deg * M))) ^ (d - 1)) ≠ 0 by positivity)
    have houter2 := Real.log_mul
      (show (H₀ ^ J * H₀ ^ (2 * K_deg * M)) ≠ 0 by positivity)
      (show (((J * K_deg : ℕ) : ℝ) * P_bd * R ^ J * Real.exp ((K_deg : ℝ) * lam_norm * R) *
        (1 / (2 * (t : ℝ))) ^ (M * M)) ≠ 0 by positivity)
    rw [houter1, houter2, hlog_f1, hlog_f2, hlog_f3]
    linear_combination hd_sub * Real.log ((J * K_deg : ℕ) : ℝ) + hd_sub * Real.log P_bd
  rw [hlog_all] at hlog_ge0
  -- Elementary upper bounds on each piece in multiples of `(M : ℝ) ^ 2`.
  have hM_ge_t4 : (t : ℝ) ^ 4 ≤ (M : ℝ) := by exact_mod_cast hM_ge
  have hM2_ge_t8 : (t : ℝ) ^ 8 ≤ (M : ℝ) ^ 2 := by
    have hsq : ((t : ℝ) ^ 4) ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hM_ge_t4 2
    have hpow8 : ((t : ℝ) ^ 4) ^ 2 = (t : ℝ) ^ 8 := by ring
    linarith only [hsq, hpow8]
  have ht_le_M2 : (t : ℝ) ≤ (M : ℝ) ^ 2 :=
    (le_self_pow₀ ht_ge1 (by decide : 8 ≠ 0)).trans hM2_ge_t8
  have ht5_le_M2 : (t : ℝ) ^ 5 ≤ (M : ℝ) ^ 2 :=
    (pow_le_pow_right₀ ht_ge1 (by decide : 5 ≤ 8)).trans hM2_ge_t8
  have ht6_le_M2 : (t : ℝ) ^ 6 ≤ (M : ℝ) ^ 2 :=
    (pow_le_pow_right₀ ht_ge1 (by decide : 6 ≤ 8)).trans hM2_ge_t8
  have ht7_le_M2 : (t : ℝ) ^ 7 ≤ (M : ℝ) ^ 2 :=
    (pow_le_pow_right₀ ht_ge1 (by decide : 7 ≤ 8)).trans hM2_ge_t8
  have hM_le_M2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith only [hM_ge1_R]
  have h1_le_M2 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith only [hM_ge1_R]
  have hlogt_le_t : Real.log (t : ℝ) ≤ (t : ℝ) :=
    (Real.log_le_sub_one_of_pos ht_pos).trans (by linarith only)
  have hlog_JK : Real.log ((J * K_deg : ℕ) : ℝ) ≤ 9 * (M : ℝ) ^ 2 := by
    have hJK_eq : ((J * K_deg : ℕ) : ℝ) = 2 * (t : ℝ) ^ 8 := by
      dsimp only [J, K_deg]; push_cast; ring
    rw [hJK_eq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hlog2_le : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    push_cast
    linarith only [hlog2_le, h1_le_M2, hlogt_le_t, ht_le_M2]
  have ht5_logM : (t : ℝ) ^ 5 * Real.log (M : ℝ) ≤ 6 * (M : ℝ) ^ 2 := by
    have hsplit : Real.log (M : ℝ) = 5 * Real.log (t : ℝ) + Real.log ((M : ℝ) / (t : ℝ) ^ 5) := by
      rw [Real.log_div hM_pos_R.ne' (pow_pos ht_pos 5).ne', Real.log_pow]
      push_cast; ring
    have hdiv_le : Real.log ((M : ℝ) / (t : ℝ) ^ 5) ≤ (M : ℝ) / (t : ℝ) ^ 5 :=
      (Real.log_le_sub_one_of_pos (div_pos hM_pos_R (pow_pos ht_pos 5))).trans (by linarith only)
    rw [hsplit, mul_add]
    have hterm2 : (t : ℝ) ^ 5 * Real.log ((M : ℝ) / (t : ℝ) ^ 5) ≤ (M : ℝ) := by
      calc (t : ℝ) ^ 5 * Real.log ((M : ℝ) / (t : ℝ) ^ 5)
          ≤ (t : ℝ) ^ 5 * ((M : ℝ) / (t : ℝ) ^ 5) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = (M : ℝ) := mul_div_cancel₀ _ (pow_pos ht_pos 5).ne'
    have hterm1 : (t : ℝ) ^ 5 * (5 * Real.log (t : ℝ)) ≤ 5 * (t : ℝ) ^ 6 := by
      have h1 : (t : ℝ) ^ 5 * Real.log (t : ℝ) ≤ (t : ℝ) ^ 5 * (t : ℝ) :=
        mul_le_mul_of_nonneg_left hlogt_le_t (by positivity)
      have hpow6 : (t : ℝ) ^ 5 * (t : ℝ) = (t : ℝ) ^ 6 := by ring
      linarith only [h1, hpow6]
    linarith only [hterm1, hterm2, ht6_le_M2, hM_le_M2]
  have hJ_cast : (J : ℝ) = 2 * (t : ℝ) ^ 5 := by dsimp only [J]; push_cast; ring
  have h2KM_le : ((2 * K_deg * M : ℕ) : ℝ) ≤ 2 * (M : ℝ) ^ 2 := by
    have h1 : (K_deg : ℝ) = (t : ℝ) ^ 3 := by dsimp only [K_deg]; push_cast; ring
    have h2 : (t : ℝ) ^ 3 ≤ (t : ℝ) ^ 4 := pow_le_pow_right₀ ht_ge1 (by decide)
    have h3 : (K_deg : ℝ) ≤ (M : ℝ) := by linarith only [h1, h2, hM_ge_t4]
    push_cast; nlinarith only [h3, hM_pos_R]
  have hlog_Pbd : Real.log P_bd ≤
      (2 * Real.log C_K + 9 + 2 * Real.log (2 * H₀) + 12 + 2 * Real.log H₀) * (M : ℝ) ^ 2 := by
    have hlogP : Real.log P_bd = 2 * Real.log C_K + Real.log ((J * K_deg : ℕ) : ℝ) +
        (J : ℝ) * Real.log (2 * H₀) + (J : ℝ) * Real.log (M₀ : ℝ) +
        ((2 * K_deg * M₀ : ℕ) : ℝ) * Real.log H₀ := by
      dsimp only [P_bd, A_bd]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow,
        Real.log_mul (by positivity) (Nat.cast_pos.mpr hM₀_pos).ne']
      push_cast; ring
    rw [hlogP]
    have h2KM₀_cast : ((2 * K_deg * M₀ : ℕ) : ℝ) = 2 * (t : ℝ) ^ 7 := by
      dsimp only [K_deg, M₀]; push_cast; ring
    have hM₀_le_M : Real.log (M₀ : ℝ) ≤ Real.log (M : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hM₀_pos) (Nat.cast_le.mpr hM_ge)
    have hJ_logM₀ : (J : ℝ) * Real.log (M₀ : ℝ) ≤ 12 * (M : ℝ) ^ 2 := by
      rw [hJ_cast]
      have h1 : (t : ℝ) ^ 5 * Real.log (M₀ : ℝ) ≤ (t : ℝ) ^ 5 * Real.log (M : ℝ) :=
        mul_le_mul_of_nonneg_left hM₀_le_M (by positivity)
      linarith only [h1, ht5_logM]
    have hC_term : 2 * Real.log C_K ≤ 2 * Real.log C_K * (M : ℝ) ^ 2 := by
      nlinarith only [h1_le_M2, hlogCK_nonneg]
    have h2H_term : (J : ℝ) * Real.log (2 * H₀) ≤ 2 * Real.log (2 * H₀) * (M : ℝ) ^ 2 := by
      rw [hJ_cast]; nlinarith only [ht5_le_M2, hlog2H₀_nonneg]
    have hH_term : ((2 * K_deg * M₀ : ℕ) : ℝ) * Real.log H₀ ≤ 2 * Real.log H₀ * (M : ℝ) ^ 2 := by
      rw [h2KM₀_cast]; nlinarith only [ht7_le_M2, hlogH₀_nonneg]
    linarith only [hC_term, hlog_JK, h2H_term, hJ_logM₀, hH_term]
  have hlog_house_piece :
      (J : ℝ) * Real.log (2 * H₀ * (M : ℝ)) + ((2 * K_deg * M : ℕ) : ℝ) * Real.log H₀ ≤
      (2 * Real.log (2 * H₀) + 12 + 2 * Real.log H₀) * (M : ℝ) ^ 2 := by
    rw [Real.log_mul (by positivity) hM_pos_R.ne']
    have h1 : (J : ℝ) * Real.log (2 * H₀) ≤ 2 * Real.log (2 * H₀) * (M : ℝ) ^ 2 := by
      rw [hJ_cast]; nlinarith only [ht5_le_M2, hlog2H₀_nonneg]
    have h2 : (J : ℝ) * Real.log (M : ℝ) ≤ 12 * (M : ℝ) ^ 2 := by
      rw [hJ_cast]; linarith only [ht5_logM]
    have h3 : ((2 * K_deg * M : ℕ) : ℝ) * Real.log H₀ ≤ 2 * Real.log H₀ * (M : ℝ) ^ 2 := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_right h2KM_le hlogH₀_nonneg
    linarith only [h1, h2, h3]
  have hR_le : R ≤ 5 * (t : ℝ) * Bβ * (M : ℝ) := by
    have h4t : 4 * (t : ℝ) + 1 ≤ 5 * (t : ℝ) := by linarith only [ht_ge1]
    have hmul := mul_le_mul_of_nonneg_right h4t (mul_pos hBβ_pos hM_pos_R).le
    dsimp only [R]
    linarith only [hmul]
  have hlog_R_piece :
      (J : ℝ) * Real.log R ≤ (2 * Real.log (5 * Bβ) + 14) * (M : ℝ) ^ 2 := by
    have hR_le' : R ≤ (5 * Bβ) * (t : ℝ) * (M : ℝ) := by linarith only [hR_le]
    have hlogR_le : Real.log R ≤ Real.log (5 * Bβ) + Real.log (t : ℝ) + Real.log (M : ℝ) := by
      calc Real.log R ≤ Real.log ((5 * Bβ) * (t : ℝ) * (M : ℝ)) := Real.log_le_log hR_pos hR_le'
        _ = Real.log (5 * Bβ) + Real.log (t : ℝ) + Real.log (M : ℝ) := by
            rw [Real.log_mul (by positivity) hM_pos_R.ne',
              Real.log_mul (by positivity) ht_pos.ne']
    have h1 : (J : ℝ) * Real.log R ≤
        (J : ℝ) * Real.log (5 * Bβ) + (J : ℝ) * Real.log (t : ℝ) + (J : ℝ) * Real.log (M : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hlogR_le (Nat.cast_nonneg J)
      linarith only [hm]
    have h2 : (J : ℝ) * Real.log (5 * Bβ) ≤ 2 * Real.log (5 * Bβ) * (M : ℝ) ^ 2 := by
      rw [hJ_cast]; nlinarith only [ht5_le_M2, hlog5Bβ_nonneg]
    have h3 : (J : ℝ) * Real.log (t : ℝ) ≤ 2 * (M : ℝ) ^ 2 := by
      rw [hJ_cast]
      have hle1 : (t : ℝ) ^ 5 * Real.log (t : ℝ) ≤ (t : ℝ) ^ 5 * (t : ℝ) :=
        mul_le_mul_of_nonneg_left hlogt_le_t (by positivity)
      have hpow6 : (t : ℝ) ^ 5 * (t : ℝ) = (t : ℝ) ^ 6 := by ring
      linarith only [hle1, hpow6, ht6_le_M2]
    have h4 : (J : ℝ) * Real.log (M : ℝ) ≤ 12 * (M : ℝ) ^ 2 := by
      rw [hJ_cast]; linarith only [ht5_logM]
    linarith only [h1, h2, h3, h4]
  have hexp_R_piece : (K_deg : ℝ) * lam_norm * R ≤ 5 * lam_norm * Bβ * (M : ℝ) ^ 2 := by
    have hK_cast : (K_deg : ℝ) = (t : ℝ) ^ 3 := by dsimp only [K_deg]; push_cast; ring
    have hKt_le : (K_deg : ℝ) * (t : ℝ) ≤ (M : ℝ) := by
      rw [hK_cast]
      have h4 : (t : ℝ) ^ 3 * (t : ℝ) = (t : ℝ) ^ 4 := by ring
      linarith only [h4, hM_ge_t4]
    calc (K_deg : ℝ) * lam_norm * R
        ≤ (K_deg : ℝ) * lam_norm * (5 * (t : ℝ) * Bβ * (M : ℝ)) := by gcongr
      _ = 5 * lam_norm * Bβ * ((K_deg : ℝ) * (t : ℝ)) * (M : ℝ) := by ring
      _ ≤ 5 * lam_norm * Bβ * (M : ℝ) * (M : ℝ) := by gcongr
      _ = 5 * lam_norm * Bβ * (M : ℝ) ^ 2 := by ring
  have hpre_H_piece :
      (J : ℝ) * Real.log H₀ + ((2 * K_deg * M : ℕ) : ℝ) * Real.log H₀ ≤
      4 * Real.log H₀ * (M : ℝ) ^ 2 := by
    have h1 : (J : ℝ) * Real.log H₀ ≤ 2 * Real.log H₀ * (M : ℝ) ^ 2 := by
      rw [hJ_cast]; nlinarith only [ht5_le_M2, hlogH₀_nonneg]
    have h2 : ((2 * K_deg * M : ℕ) : ℝ) * Real.log H₀ ≤ 2 * Real.log H₀ * (M : ℝ) ^ 2 := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_right h2KM_le hlogH₀_nonneg
    linarith only [h1, h2]
  have hd_sub_eq : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    have h1 : (d - 1) + 1 = d := Nat.sub_add_cancel hd_pos
    have hcast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast h1
    linarith only [hcast]
  have hMM_eq : ((M * M : ℕ) : ℝ) = (M : ℝ) ^ 2 := by push_cast; ring
  have hsum_le :
      (d : ℝ) * Real.log ((J * K_deg : ℕ) : ℝ) +
      (d : ℝ) * Real.log P_bd +
      ((d - 1 : ℕ) : ℝ) * ((J : ℝ) * Real.log (2 * H₀ * (M : ℝ)) +
        ((2 * K_deg * M : ℕ) : ℝ) * Real.log H₀) +
      (J : ℝ) * Real.log H₀ + ((2 * K_deg * M : ℕ) : ℝ) * Real.log H₀ +
      (J : ℝ) * Real.log R + (K_deg : ℝ) * lam_norm * R ≤
      C_total * (M : ℝ) ^ 2 := by
    have h1 : (d : ℝ) * Real.log ((J * K_deg : ℕ) : ℝ) ≤ (d : ℝ) * (9 * (M : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hlog_JK (Nat.cast_nonneg d)
    have h2 : (d : ℝ) * Real.log P_bd ≤
        (d : ℝ) * ((2 * Real.log C_K + 9 + 2 * Real.log (2 * H₀) + 12 + 2 * Real.log H₀) *
          (M : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hlog_Pbd (Nat.cast_nonneg d)
    have h3 : ((d - 1 : ℕ) : ℝ) * ((J : ℝ) * Real.log (2 * H₀ * (M : ℝ)) +
          ((2 * K_deg * M : ℕ) : ℝ) * Real.log H₀) ≤
        ((d - 1 : ℕ) : ℝ) * ((2 * Real.log (2 * H₀) + 12 + 2 * Real.log H₀) * (M : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hlog_house_piece (Nat.cast_nonneg _)
    have hM2_pos : 0 < (M : ℝ) ^ 2 := pow_pos hM_pos_R 2
    dsimp only [C_total]
    rw [hd_sub_eq] at h3 ⊢
    nlinarith only [h1, h2, h3, hpre_H_piece, hlog_R_piece, hexp_R_piece,
      hlog2H₀_nonneg, hlogH₀_nonneg, hM2_pos]
  rw [hMM_eq] at hlog_ge0
  have hcontra : (0 : ℝ) ≤ (C_total - Real.log (2 * (t : ℝ))) * (M : ℝ) ^ 2 := by
    linarith only [hlog_ge0, hsum_le]
  have hneg : (C_total - Real.log (2 * (t : ℝ))) * (M : ℝ) ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hC_lt) (pow_pos hM_pos_R 2)
  linarith only [hcontra, hneg]

/-- **Complex Gelfond–Schneider Theorem (Unconditional):**
for algebraic `α, β : ℂ` with `β ∉ ℚ` and nonzero `lam : ℂ` satisfying `Complex.exp lam = α`,
`Complex.exp (β * lam)` is transcendental over `ℚ`. -/
theorem gelfond_schneider_complex {α β lam : ℂ}
    (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β)
    (hβ_irr : ¬ ∃ q : ℚ, β = (q : ℂ))
    (hlam : lam ≠ 0) (hexp : Complex.exp lam = α) :
    Transcendental ℚ (Complex.exp (β * lam)) := by
  classical
  intro hγ
  set γ : ℂ := Complex.exp (β * lam) with hγ_def
  -- Step 1: Construct the number field `K = ℚ(α, β, γ) ⊆ ℂ`.
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({α, β, γ} : Set ℂ)
  have hfin_K : FiniteDimensional ℚ K := by
    refine IntermediateField.finiteDimensional_adjoin (S := ({α, β, γ} : Set ℂ)) ?_
    rintro x (rfl | rfl | rfl)
    · exact hα.isIntegral
    · exact hβ.isIntegral
    · exact hγ.isIntegral
  have : FiniteDimensional ℚ K := hfin_K
  have : NumberField K := NumberField.mk
  let ι_C : K →+* ℂ := K.val.toRingHom
  have hι_C_apply : ∀ x : K, ι_C x = (x : ℂ) := fun _ => rfl
  let αK : K := ⟨α, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let βK : K := ⟨β, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let γK : K := ⟨γ, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  -- Clear denominators to obtain algebraic integers `α_int, β_int, γ_int : 𝓞 K`.
  obtain ⟨q_α, hq_α_ge1, hα_int⟩ := exists_pos_nat_mul_isIntegral αK hα
  obtain ⟨q_β, hq_β_ge1, hβ_int⟩ := exists_pos_nat_mul_isIntegral βK hβ
  obtain ⟨q_γ, hq_γ_ge1, hγ_int⟩ := exists_pos_nat_mul_isIntegral γK hγ
  let α_int : 𝓞 K := ⟨(q_α : K) * αK, hα_int⟩
  let β_int : 𝓞 K := ⟨(q_β : K) * βK, hβ_int⟩
  let γ_int : 𝓞 K := ⟨(q_γ : K) * γK, hγ_int⟩
  -- Uniform Siegel constant `C_K ≥ 1` for `K`.
  obtain ⟨C_K, hC_K_ge1, hSiegel⟩ := exists_siegel_const_numberField K
  have hC_K_pos : 0 < C_K := lt_of_lt_of_le zero_lt_one hC_K_ge1
  -- Fixed constants depending only on `(K, α, β, γ, lam)`.
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  let H₀ : ℝ := max 1 (max (q_α : ℝ) (max (q_β : ℝ) (max (q_γ : ℝ)
    (max (NumberField.house (α_int : K))
      (max (NumberField.house (β_int : K)) (NumberField.house (γ_int : K)))))))
  have hH₀_ge1 : 1 ≤ H₀ := le_max_left _ _
  have hH₀_pos : 0 < H₀ := lt_of_lt_of_le zero_lt_one hH₀_ge1
  have hqα_le : (q_α : ℝ) ≤ H₀ :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hqβ_le : (q_β : ℝ) ≤ H₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hqγ_le : (q_γ : ℝ) ≤ H₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hhα_le : NumberField.house (α_int : K) ≤ H₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  have hhβ_le : NumberField.house (β_int : K) ≤ H₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  have hhγ_le : NumberField.house (γ_int : K) ≤ H₀ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  have hlogH₀_nonneg : 0 ≤ Real.log H₀ := Real.log_nonneg hH₀_ge1
  have hlog2H₀_nonneg : 0 ≤ Real.log (2 * H₀) := Real.log_nonneg (by linarith)
  have hlogCK_nonneg : 0 ≤ Real.log C_K := Real.log_nonneg hC_K_ge1
  let Bβ : ℝ := 1 + ‖β‖
  have hBβ_ge1 : 1 ≤ Bβ := by dsimp only [Bβ]; linarith [norm_nonneg β]
  have hlog5Bβ_nonneg : 0 ≤ Real.log (5 * Bβ) := Real.log_nonneg (by linarith)
  -- Explicit global constant `C_total` independent of `t` and `M`.
  let C_total : ℝ :=
    (d : ℝ) * (2 * Real.log C_K + 18 + 2 * Real.log (2 * H₀) + 12 + 2 * Real.log H₀) +
    (d : ℝ) * (2 * Real.log (2 * H₀) + 12 + 2 * Real.log H₀) +
    (2 * Real.log (5 * Bβ) + 14 + 5 * ‖lam‖ * Bβ + 3 * Real.log H₀) + 1
  -- Step 2: Choose large integer parameter `t ≥ 2` with `C_total < Real.log (2 * t)`.
  let t : ℕ := max 2 (Nat.floor (Real.exp C_total) + 1)
  have ht_ge2 : 2 ≤ t := le_max_left _ _
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hC_lt_log2t : C_total < Real.log (2 * (t : ℝ)) := by
    have h1 : Real.exp C_total < (Nat.floor (Real.exp C_total) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : ((Nat.floor (Real.exp C_total) + 1 : ℕ) : ℝ) ≤ (t : ℝ) :=
      Nat.cast_le.mpr (le_max_right _ _)
    push_cast at h2
    have h3 : Real.exp C_total < 2 * (t : ℝ) := by linarith
    have h4 := Real.log_lt_log (Real.exp_pos C_total) h3
    rwa [Real.log_exp] at h4
  -- Parameters: `M₀ = t⁴`, `K_deg = t³`, `J = 2 * t⁵`, exact Siegel exponent `p / (q - p) = 1`.
  let M₀ : ℕ := t ^ 4
  let K_deg : ℕ := t ^ 3
  let J : ℕ := 2 * t ^ 5
  have hM₀_pos : 0 < M₀ := pow_pos (by omega) 4
  have hK_pos : 0 < K_deg := pow_pos (by omega) 3
  have hJ_pos : 0 < J := by dsimp only [J]; positivity
  -- Step 3: Build the Siegel matrix `a` over `𝓞 K` for `(m, n) ∈ [0, M₀)²` and `(j, k) ∈ [0, J) × [0, K_deg)`.
  let a : Matrix (Fin M₀ × Fin M₀) (Fin J × Fin K_deg) (𝓞 K) := fun mn jk =>
    (q_β : 𝓞 K) ^ (J - 1 - jk.1.1) *
      ((q_β : 𝓞 K) * (mn.1.1 : 𝓞 K) + (mn.2.1 : 𝓞 K) * β_int) ^ jk.1.1 *
    (q_α : 𝓞 K) ^ (K_deg * M₀ - jk.2.1 * mn.1.1) * α_int ^ (jk.2.1 * mn.1.1) *
    (q_γ : 𝓞 K) ^ (K_deg * M₀ - jk.2.1 * mn.2.1) * γ_int ^ (jk.2.1 * mn.2.1)
  have ha_ne : a ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 (⟨0, hM₀_pos⟩, ⟨0, hM₀_pos⟩)) (⟨0, hJ_pos⟩, ⟨0, hK_pos⟩)
    have hval := congrArg (algebraMap (𝓞 K) K) h00
    simp only [a, Matrix.zero_apply, map_zero, map_mul, map_pow, map_natCast, zero_mul, pow_zero,
      mul_one, Nat.sub_zero] at hval
    have hqβ_ne : (q_β : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqα_ne : (q_α : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqγ_ne : (q_γ : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hprod_ne : (q_β : K) ^ (J - 1) * (q_α : K) ^ (K_deg * M₀) * (q_γ : K) ^ (K_deg * M₀) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ hqβ_ne) (pow_ne_zero _ hqα_ne)) (pow_ne_zero _ hqγ_ne)
    exact hprod_ne hval
  -- Helper bound on the house of any single monomial entry at `(m, n) ≤ M_bd`.
  have hhouse_entry : ∀ (M_bd m n : ℕ) (_hM_bd : 1 ≤ M_bd) (_hm : m ≤ M_bd) (_hn : n ≤ M_bd)
      (j : Fin J) (k : Fin K_deg),
      NumberField.house ((algebraMap (𝓞 K) K)
        ((q_β : 𝓞 K) ^ (J - 1 - j.1) *
          ((q_β : 𝓞 K) * (m : 𝓞 K) + (n : 𝓞 K) * β_int) ^ j.1 *
        (q_α : 𝓞 K) ^ (K_deg * M_bd - k.1 * m) * α_int ^ (k.1 * m) *
        (q_γ : 𝓞 K) ^ (K_deg * M_bd - k.1 * n) * γ_int ^ (k.1 * n))) ≤
      (2 * H₀ * (M_bd : ℝ)) ^ J * H₀ ^ (2 * K_deg * M_bd) := by
    intro M_bd m n hM_bd hm hn j k
    have hM_ge1_R : (1 : ℝ) ≤ (M_bd : ℝ) := Nat.one_le_cast.mpr hM_bd
    have hm_le : (m : ℝ) ≤ (M_bd : ℝ) := Nat.cast_le.mpr hm
    have hn_le : (n : ℝ) ≤ (M_bd : ℝ) := Nat.cast_le.mpr hn
    have hhouse_nat : ∀ r : ℕ, NumberField.house (r : K) = (r : ℝ) := by
      intro r
      have h1 := NumberField.house_intCast (K := K) (r : ℤ)
      simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)] using h1
    have hlin_house : NumberField.house ((q_β : K) * (m : K) + (n : K) * (β_int : K)) ≤
        2 * H₀ * (M_bd : ℝ) := by
      calc NumberField.house ((q_β : K) * (m : K) + (n : K) * (β_int : K))
          ≤ NumberField.house ((q_β : K) * (m : K)) +
              NumberField.house ((n : K) * (β_int : K)) := NumberField.house_add_le _ _
        _ ≤ NumberField.house (q_β : K) * NumberField.house (m : K) +
              NumberField.house (n : K) * NumberField.house (β_int : K) :=
            add_le_add (NumberField.house_mul_le _ _) (NumberField.house_mul_le _ _)
        _ = (q_β : ℝ) * (m : ℝ) + (n : ℝ) * NumberField.house (β_int : K) := by
            rw [hhouse_nat, hhouse_nat, hhouse_nat]
        _ ≤ H₀ * (M_bd : ℝ) + (M_bd : ℝ) * H₀ := by
            have h1 : (q_β : ℝ) * (m : ℝ) ≤ H₀ * (M_bd : ℝ) :=
              mul_le_mul hqβ_le hm_le (Nat.cast_nonneg m) hH₀_pos.le
            have h2 : (n : ℝ) * NumberField.house (β_int : K) ≤ (M_bd : ℝ) * H₀ :=
              mul_le_mul hn_le hhβ_le (NumberField.house_nonneg _) (by linarith)
            linarith
        _ = 2 * H₀ * (M_bd : ℝ) := by ring
    have hkm_le : k.1 * m ≤ K_deg * M_bd := Nat.mul_le_mul k.2.le hm
    have hkn_le : k.1 * n ≤ K_deg * M_bd := Nat.mul_le_mul k.2.le hn
    have hj_le : j.1 ≤ J - 1 := Nat.le_sub_one_of_lt j.2
    have h2HM_ge_H₀ : H₀ ≤ 2 * H₀ * (M_bd : ℝ) := by nlinarith
    have h2HM_ge1 : 1 ≤ 2 * H₀ * (M_bd : ℝ) := hH₀_ge1.trans h2HM_ge_H₀
    simp only [map_mul, map_pow, map_add, map_natCast]
    calc NumberField.house
          ((q_β : K) ^ (J - 1 - j.1) * ((q_β : K) * (m : K) + (n : K) * (β_int : K)) ^ j.1 *
            (q_α : K) ^ (K_deg * M_bd - k.1 * m) * (α_int : K) ^ (k.1 * m) *
            (q_γ : K) ^ (K_deg * M_bd - k.1 * n) * (γ_int : K) ^ (k.1 * n))
        ≤ NumberField.house ((q_β : K) ^ (J - 1 - j.1)) *
            NumberField.house (((q_β : K) * (m : K) + (n : K) * (β_int : K)) ^ j.1) *
            NumberField.house ((q_α : K) ^ (K_deg * M_bd - k.1 * m)) *
            NumberField.house ((α_int : K) ^ (k.1 * m)) *
            NumberField.house ((q_γ : K) ^ (K_deg * M_bd - k.1 * n)) *
            NumberField.house ((γ_int : K) ^ (k.1 * n)) := by
          have h1 := NumberField.house_mul_le
            ((q_β : K) ^ (J - 1 - j.1) * ((q_β : K) * (m : K) + (n : K) * (β_int : K)) ^ j.1 *
              (q_α : K) ^ (K_deg * M_bd - k.1 * m) * (α_int : K) ^ (k.1 * m) *
              (q_γ : K) ^ (K_deg * M_bd - k.1 * n))
            ((γ_int : K) ^ (k.1 * n))
          have h2 := NumberField.house_mul_le
            ((q_β : K) ^ (J - 1 - j.1) * ((q_β : K) * (m : K) + (n : K) * (β_int : K)) ^ j.1 *
              (q_α : K) ^ (K_deg * M_bd - k.1 * m) * (α_int : K) ^ (k.1 * m))
            ((q_γ : K) ^ (K_deg * M_bd - k.1 * n))
          have h3 := NumberField.house_mul_le
            ((q_β : K) ^ (J - 1 - j.1) * ((q_β : K) * (m : K) + (n : K) * (β_int : K)) ^ j.1 *
              (q_α : K) ^ (K_deg * M_bd - k.1 * m))
            ((α_int : K) ^ (k.1 * m))
          have h4 := NumberField.house_mul_le
            ((q_β : K) ^ (J - 1 - j.1) * ((q_β : K) * (m : K) + (n : K) * (β_int : K)) ^ j.1)
            ((q_α : K) ^ (K_deg * M_bd - k.1 * m))
          have h5 := NumberField.house_mul_le
            ((q_β : K) ^ (J - 1 - j.1))
            (((q_β : K) * (m : K) + (n : K) * (β_int : K)) ^ j.1)
          have hnn : ∀ x : K, 0 ≤ NumberField.house x := NumberField.house_nonneg
          calc _ ≤ _ := h1
            _ ≤ _ := mul_le_mul_of_nonneg_right h2 (hnn _)
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (hnn _)) (hnn _)
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h4 (hnn _)) (hnn _)) (hnn _)
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5 (hnn _))
                  (hnn _)) (hnn _)) (hnn _)
      _ = (q_β : ℝ) ^ (J - 1 - j.1) *
            NumberField.house ((q_β : K) * (m : K) + (n : K) * (β_int : K)) ^ j.1 *
            (q_α : ℝ) ^ (K_deg * M_bd - k.1 * m) * NumberField.house (α_int : K) ^ (k.1 * m) *
            (q_γ : ℝ) ^ (K_deg * M_bd - k.1 * n) * NumberField.house (γ_int : K) ^ (k.1 * n) := by
          simp only [NumberField.house_pow, hhouse_nat]
      _ ≤ (2 * H₀ * (M_bd : ℝ)) ^ (J - 1 - j.1) * (2 * H₀ * (M_bd : ℝ)) ^ j.1 *
            H₀ ^ (K_deg * M_bd - k.1 * m) * H₀ ^ (k.1 * m) *
            H₀ ^ (K_deg * M_bd - k.1 * n) * H₀ ^ (k.1 * n) := by
          have hb1 : (q_β : ℝ) ^ (J - 1 - j.1) ≤ (2 * H₀ * (M_bd : ℝ)) ^ (J - 1 - j.1) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hqβ_le.trans h2HM_ge_H₀) _
          have hb2 : NumberField.house ((q_β : K) * (m : K) + (n : K) * (β_int : K)) ^ j.1 ≤
              (2 * H₀ * (M_bd : ℝ)) ^ j.1 :=
            pow_le_pow_left₀ (NumberField.house_nonneg _) hlin_house _
          have hb3 : (q_α : ℝ) ^ (K_deg * M_bd - k.1 * m) ≤ H₀ ^ (K_deg * M_bd - k.1 * m) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hqα_le _
          have hb4 : NumberField.house (α_int : K) ^ (k.1 * m) ≤ H₀ ^ (k.1 * m) :=
            pow_le_pow_left₀ (NumberField.house_nonneg _) hhα_le _
          have hb5 : (q_γ : ℝ) ^ (K_deg * M_bd - k.1 * n) ≤ H₀ ^ (K_deg * M_bd - k.1 * n) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hqγ_le _
          have hb6 : NumberField.house (γ_int : K) ^ (k.1 * n) ≤ H₀ ^ (k.1 * n) :=
            pow_le_pow_left₀ (NumberField.house_nonneg _) hhγ_le _
          exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hb1 hb2
            (pow_nonneg (NumberField.house_nonneg _) _) (by positivity)) hb3
            (by positivity) (by positivity)) hb4
            (pow_nonneg (NumberField.house_nonneg _) _) (by positivity)) hb5
            (by positivity) (by positivity)) hb6
            (pow_nonneg (NumberField.house_nonneg _) _) (by positivity)
      _ = (2 * H₀ * (M_bd : ℝ)) ^ (J - 1) * H₀ ^ (2 * K_deg * M_bd) := by
          have h1 : (2 * H₀ * (M_bd : ℝ)) ^ (J - 1 - j.1) * (2 * H₀ * (M_bd : ℝ)) ^ j.1 =
              (2 * H₀ * (M_bd : ℝ)) ^ (J - 1) := by
            rw [← pow_add, Nat.sub_add_cancel hj_le]
          have h2 : H₀ ^ (K_deg * M_bd - k.1 * m) * H₀ ^ (k.1 * m) = H₀ ^ (K_deg * M_bd) := by
            rw [← pow_add, Nat.sub_add_cancel hkm_le]
          have h3 : H₀ ^ (K_deg * M_bd - k.1 * n) * H₀ ^ (k.1 * n) = H₀ ^ (K_deg * M_bd) := by
            rw [← pow_add, Nat.sub_add_cancel hkn_le]
          have h4 : H₀ ^ (K_deg * M_bd) * H₀ ^ (K_deg * M_bd) = H₀ ^ (2 * K_deg * M_bd) := by
            rw [← pow_add]; congr 1; ring
          calc (2 * H₀ * (M_bd : ℝ)) ^ (J - 1 - j.1) * (2 * H₀ * (M_bd : ℝ)) ^ j.1 *
                H₀ ^ (K_deg * M_bd - k.1 * m) * H₀ ^ (k.1 * m) *
                H₀ ^ (K_deg * M_bd - k.1 * n) * H₀ ^ (k.1 * n)
              = ((2 * H₀ * (M_bd : ℝ)) ^ (J - 1 - j.1) * (2 * H₀ * (M_bd : ℝ)) ^ j.1) *
                ((H₀ ^ (K_deg * M_bd - k.1 * m) * H₀ ^ (k.1 * m)) *
                 (H₀ ^ (K_deg * M_bd - k.1 * n) * H₀ ^ (k.1 * n))) := by ring
            _ = (2 * H₀ * (M_bd : ℝ)) ^ (J - 1) * H₀ ^ (2 * K_deg * M_bd) := by
                rw [h1, h2, h3, h4]
      _ ≤ (2 * H₀ * (M_bd : ℝ)) ^ J * H₀ ^ (2 * K_deg * M_bd) := by
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h2HM_ge1 (Nat.sub_le J 1))
            (by positivity)
  -- Apply Siegel's Lemma with `p = M₀ * M₀ = t^8` and `q = J * K_deg = 2 * t^8`.
  let A_bd : ℝ := (2 * H₀ * (M₀ : ℝ)) ^ J * H₀ ^ (2 * K_deg * M₀)
  have hA_ge1 : 1 ≤ A_bd := by
    have hM₀_ge1_R : (1 : ℝ) ≤ (M₀ : ℝ) := Nat.one_le_cast.mpr hM₀_pos
    have h1 : 1 ≤ (2 * H₀ * (M₀ : ℝ)) ^ J := one_le_pow₀ (by nlinarith only [hH₀_ge1, hM₀_ge1_R])
    have h2 : 1 ≤ H₀ ^ (2 * K_deg * M₀) := one_le_pow₀ hH₀_ge1
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have habs_a : ∀ mn jk, NumberField.house ((algebraMap (𝓞 K) K) (a mn jk)) ≤ A_bd :=
    fun mn jk => hhouse_entry M₀ mn.1.1 mn.2.1 hM₀_pos mn.1.2.le mn.2.2.le jk.1 jk.2
  have hp_lt_q : M₀ * M₀ < J * K_deg := by
    have h1 : J * K_deg = 2 * (M₀ * M₀) := by dsimp only [J, K_deg, M₀]; ring
    have h2 : 0 < M₀ * M₀ := Nat.mul_pos hM₀_pos hM₀_pos
    omega
  obtain ⟨ξ, hξ_ne, hξ_mul, hξ_bd⟩ := hSiegel a ha_ne (p := M₀ * M₀) (q := J * K_deg)
    (Nat.mul_pos hM₀_pos hM₀_pos) hp_lt_q (by simp) (by simp) hA_ge1 habs_a
  let P_bd : ℝ := C_K ^ 2 * ((J * K_deg : ℕ) : ℝ) * A_bd
  have hP_bd_ge1 : 1 ≤ P_bd := by
    have h1 : (1 : ℝ) ≤ C_K ^ 2 := one_le_pow₀ hC_K_ge1
    have h2 : (1 : ℝ) ≤ ((J * K_deg : ℕ) : ℝ) :=
      Nat.one_le_cast.mpr (Nat.mul_pos hJ_pos hK_pos)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) hA_ge1
  have hξ_house : ∀ jk, NumberField.house ((algebraMap (𝓞 K) K) (ξ jk)) ≤ P_bd := by
    intro jk
    have hexp1 : ((M₀ * M₀ : ℕ) : ℝ) / (((J * K_deg : ℕ) : ℝ) - ((M₀ * M₀ : ℕ) : ℝ)) = 1 := by
      have h1 : J * K_deg = 2 * (M₀ * M₀) := by dsimp only [J, K_deg, M₀]; ring
      have hpos : (0 : ℝ) < (M₀ : ℝ) * (M₀ : ℝ) := by
        have := Nat.cast_pos (α := ℝ).mpr hM₀_pos
        positivity
      rw [h1]
      push_cast
      field_simp [hpos.ne']
      ring
    have hbd := hξ_bd jk
    rw [hexp1, Real.rpow_one] at hbd
    have hrew : C_K * (C_K * ((J * K_deg : ℕ) : ℝ) * A_bd) = P_bd := by dsimp only [P_bd]; ring
    rwa [hrew] at hbd
  -- Step 4: Define the entire auxiliary function `f : ℂ → ℂ`.
  let coeff : Fin J × Fin K_deg → ℂ := fun jk => ι_C ((algebraMap (𝓞 K) K) (ξ jk))
  let f : ℂ → ℂ := fun z =>
    ∑ j : Fin J, ∑ k : Fin K_deg, coeff (j, k) * z ^ j.1 * Complex.exp ((k.1 : ℂ) * lam * z)
  have hf_diff : Differentiable ℂ f := by
    unfold f
    fun_prop
  -- Identity connecting scaled algebraic integer evaluations to `f (m + n * β)`.
  have heval_ident : ∀ (M_bd m n : ℕ) (_hm : m ≤ M_bd) (_hn : n ≤ M_bd),
      ι_C ((algebraMap (𝓞 K) K)
        (∑ j : Fin J, ∑ k : Fin K_deg,
          ξ (j, k) *
          ((q_β : 𝓞 K) ^ (J - 1 - j.1) *
            ((q_β : 𝓞 K) * (m : 𝓞 K) + (n : 𝓞 K) * β_int) ^ j.1 *
          (q_α : 𝓞 K) ^ (K_deg * M_bd - k.1 * m) * α_int ^ (k.1 * m) *
          (q_γ : 𝓞 K) ^ (K_deg * M_bd - k.1 * n) * γ_int ^ (k.1 * n)))) =
      (q_β : ℂ) ^ (J - 1) * (q_α : ℂ) ^ (K_deg * M_bd) * (q_γ : ℂ) ^ (K_deg * M_bd) *
        f ((m : ℂ) + (n : ℂ) * β) := by
    intro M_bd m n hm hn
    simp only [f, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have hkm_le : k.1 * m ≤ K_deg * M_bd := Nat.mul_le_mul k.2.le hm
    have hkn_le : k.1 * n ≤ K_deg * M_bd := Nat.mul_le_mul k.2.le hn
    have hj_le : j.1 ≤ J - 1 := Nat.le_sub_one_of_lt j.2
    have hα_val : ι_C ((algebraMap (𝓞 K) K) α_int) = (q_α : ℂ) * α := rfl
    have hβ_val : ι_C ((algebraMap (𝓞 K) K) β_int) = (q_β : ℂ) * β := rfl
    have hγ_val : ι_C ((algebraMap (𝓞 K) K) γ_int) = (q_γ : ℂ) * γ := rfl
    have hexp_mn : Complex.exp ((k.1 : ℂ) * lam * ((m : ℂ) + (n : ℂ) * β)) =
        α ^ (k.1 * m) * γ ^ (k.1 * n) := by
      have harg : (k.1 : ℂ) * lam * ((m : ℂ) + (n : ℂ) * β) =
          ((k.1 * m : ℕ) : ℂ) * lam + ((k.1 * n : ℕ) : ℂ) * (β * lam) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul, hexp, hγ_def]
    simp only [map_mul, map_pow, map_add, map_natCast, hα_val, hβ_val, hγ_val, hexp_mn]
    have h1 : ((q_β : ℂ) * (m : ℂ) + (n : ℂ) * ((q_β : ℂ) * β)) ^ j.1 =
        (q_β : ℂ) ^ j.1 * ((m : ℂ) + (n : ℂ) * β) ^ j.1 := by
      rw [← mul_pow]; congr 1; ring
    have h2 : (q_β : ℂ) ^ (J - 1 - j.1) * (q_β : ℂ) ^ j.1 = (q_β : ℂ) ^ (J - 1) := by
      rw [← pow_add, Nat.sub_add_cancel hj_le]
    have h3 : (q_α : ℂ) ^ (K_deg * M_bd - k.1 * m) * ((q_α : ℂ) * α) ^ (k.1 * m) =
        (q_α : ℂ) ^ (K_deg * M_bd) * α ^ (k.1 * m) := by
      rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hkm_le]
    have h4 : (q_γ : ℂ) ^ (K_deg * M_bd - k.1 * n) * ((q_γ : ℂ) * γ) ^ (k.1 * n) =
        (q_γ : ℂ) ^ (K_deg * M_bd) * γ ^ (k.1 * n) := by
      rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hkn_le]
    dsimp only [coeff]
    calc ι_C ((algebraMap (𝓞 K) K) (ξ (j, k))) *
          ((q_β : ℂ) ^ (J - 1 - j.1) * ((q_β : ℂ) * (m : ℂ) + (n : ℂ) * ((q_β : ℂ) * β)) ^ j.1 *
            (q_α : ℂ) ^ (K_deg * M_bd - k.1 * m) * ((q_α : ℂ) * α) ^ (k.1 * m) *
            (q_γ : ℂ) ^ (K_deg * M_bd - k.1 * n) * ((q_γ : ℂ) * γ) ^ (k.1 * n))
        = ι_C ((algebraMap (𝓞 K) K) (ξ (j, k))) *
          (((q_β : ℂ) ^ (J - 1 - j.1) * (q_β : ℂ) ^ j.1) * ((m : ℂ) + (n : ℂ) * β) ^ j.1 *
            ((q_α : ℂ) ^ (K_deg * M_bd - k.1 * m) * ((q_α : ℂ) * α) ^ (k.1 * m)) *
            ((q_γ : ℂ) ^ (K_deg * M_bd - k.1 * n) * ((q_γ : ℂ) * γ) ^ (k.1 * n))) := by
            rw [h1]; ring
      _ = (q_β : ℂ) ^ (J - 1) * (q_α : ℂ) ^ (K_deg * M_bd) * (q_γ : ℂ) ^ (K_deg * M_bd) *
          (ι_C ((algebraMap (𝓞 K) K) (ξ (j, k))) * ((m : ℂ) + (n : ℂ) * β) ^ j.1 *
            (α ^ (k.1 * m) * γ ^ (k.1 * n))) := by
            rw [h2, h3, h4]; ring
  -- Verify `f (m + n * β) = 0` for all `m, n < M₀`.
  have hf_zero_M₀ : ∀ m n : ℕ, m < M₀ → n < M₀ → f ((m : ℂ) + (n : ℂ) * β) = 0 := by
    intro m n hm hn
    have hrow := congrFun hξ_mul (⟨m, hm⟩, ⟨n, hn⟩)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
    have hsum0 : ∑ j : Fin J, ∑ k : Fin K_deg,
        ξ (j, k) * a (⟨m, hm⟩, ⟨n, hn⟩) (j, k) = 0 := by
      rw [← Finset.sum_product']
      have hcomm : ∀ p : Fin J × Fin K_deg,
          ξ p * a (⟨m, hm⟩, ⟨n, hn⟩) p = a (⟨m, hm⟩, ⟨n, hn⟩) p * ξ p := fun p => mul_comm _ _
      simp_rw [hcomm]
      exact hrow
    have hval := heval_ident M₀ m n hm.le hn.le
    change ι_C ((algebraMap (𝓞 K) K)
      (∑ j : Fin J, ∑ k : Fin K_deg, ξ (j, k) * a (⟨m, hm⟩, ⟨n, hn⟩) (j, k))) = _ at hval
    rw [hsum0, map_zero, map_zero] at hval
    have hscale_ne :
        (q_β : ℂ) ^ (J - 1) * (q_α : ℂ) ^ (K_deg * M₀) * (q_γ : ℂ) ^ (K_deg * M₀) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))))
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
    exact (mul_eq_zero.mp hval.symm).resolve_left hscale_ne
  -- Step 5: Find the minimal `M ≥ M₀` where `f` fails to vanish on `[0, M]²`.
  have hcoeff_ne : ∃ p : Fin J × Fin K_deg, coeff p ≠ 0 := by
    have hex : ∃ p : Fin J × Fin K_deg, ξ p ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hξ_ne (funext hall)
    rcases hex with ⟨p, hp⟩
    refine ⟨p, fun h0 => hp ?_⟩
    simpa [coeff, ι_C] using h0
  obtain ⟨m₀, n₀, hmn₀_ne⟩ := exp_poly_ne_zero_on_grid hβ_irr hlam coeff hcoeff_ne
  have hex_M : ∃ M : ℕ, ∃ m ≤ M, ∃ n ≤ M, f ((m : ℂ) + (n : ℂ) * β) ≠ 0 :=
    ⟨max m₀ n₀, m₀, le_max_left _ _, n₀, le_max_right _ _, hmn₀_ne⟩
  let M : ℕ := Nat.find hex_M
  obtain ⟨m_star, hm_star, n_star, hn_star, hfz_star_ne⟩ := Nat.find_spec hex_M
  have hM_ge_M₀ : M₀ ≤ M := by
    by_contra hlt
    push Not at hlt
    exact hfz_star_ne (hf_zero_M₀ m_star n_star (lt_of_le_of_lt hm_star hlt) (lt_of_le_of_lt hn_star hlt))
  have hM_pos : 0 < M := lt_of_lt_of_le hM₀_pos hM_ge_M₀
  have hM_ge1 : 1 ≤ M := hM_pos
  have hf_zero_M : ∀ m n : ℕ, m < M → n < M → f ((m : ℂ) + (n : ℂ) * β) = 0 := by
    intro m n hm hn
    by_contra hne
    have hlt : M - 1 < M := Nat.sub_lt hM_pos Nat.one_pos
    exact Nat.find_min hex_M hlt ⟨m, by omega, n, by omega, hne⟩
  -- Step 6: Build the nonzero algebraic integer `η : 𝓞 K` at `(m_star, n_star)` and bound `house η`.
  let η : 𝓞 K := ∑ j : Fin J, ∑ k : Fin K_deg,
    ξ (j, k) *
    ((q_β : 𝓞 K) ^ (J - 1 - j.1) *
      ((q_β : 𝓞 K) * (m_star : 𝓞 K) + (n_star : 𝓞 K) * β_int) ^ j.1 *
    (q_α : 𝓞 K) ^ (K_deg * M - k.1 * m_star) * α_int ^ (k.1 * m_star) *
    (q_γ : 𝓞 K) ^ (K_deg * M - k.1 * n_star) * γ_int ^ (k.1 * n_star))
  have hη_val : ι_C ((algebraMap (𝓞 K) K) η) =
      (q_β : ℂ) ^ (J - 1) * (q_α : ℂ) ^ (K_deg * M) * (q_γ : ℂ) ^ (K_deg * M) *
        f ((m_star : ℂ) + (n_star : ℂ) * β) :=
    heval_ident M m_star n_star hm_star hn_star
  have hη_K_ne : ((algebraMap (𝓞 K) K) η) ≠ 0 := by
    intro h0
    have h1 := congrArg ι_C h0
    rw [map_zero, hη_val] at h1
    have hscale_ne :
        (q_β : ℂ) ^ (J - 1) * (q_α : ℂ) ^ (K_deg * M) * (q_γ : ℂ) ^ (K_deg * M) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))))
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
    exact hfz_star_ne ((mul_eq_zero.mp h1).resolve_left hscale_ne)
  have hhouse_η :
      NumberField.house ((algebraMap (𝓞 K) K) η) ≤
      ((J * K_deg : ℕ) : ℝ) * P_bd * ((2 * H₀ * (M : ℝ)) ^ J * H₀ ^ (2 * K_deg * M)) := by
    let B_M : ℝ := (2 * H₀ * (M : ℝ)) ^ J * H₀ ^ (2 * K_deg * M)
    have hB_M_nonneg : 0 ≤ B_M := by dsimp only [B_M]; positivity
    dsimp only [η]
    rw [map_sum]
    calc NumberField.house (∑ j : Fin J, (algebraMap (𝓞 K) K)
            (∑ k : Fin K_deg, ξ (j, k) *
              ((q_β : 𝓞 K) ^ (J - 1 - j.1) *
                ((q_β : 𝓞 K) * (m_star : 𝓞 K) + (n_star : 𝓞 K) * β_int) ^ j.1 *
              (q_α : 𝓞 K) ^ (K_deg * M - k.1 * m_star) * α_int ^ (k.1 * m_star) *
              (q_γ : 𝓞 K) ^ (K_deg * M - k.1 * n_star) * γ_int ^ (k.1 * n_star))))
        ≤ ∑ j : Fin J, NumberField.house ((algebraMap (𝓞 K) K)
            (∑ k : Fin K_deg, ξ (j, k) *
              ((q_β : 𝓞 K) ^ (J - 1 - j.1) *
                ((q_β : 𝓞 K) * (m_star : 𝓞 K) + (n_star : 𝓞 K) * β_int) ^ j.1 *
              (q_α : 𝓞 K) ^ (K_deg * M - k.1 * m_star) * α_int ^ (k.1 * m_star) *
              (q_γ : 𝓞 K) ^ (K_deg * M - k.1 * n_star) * γ_int ^ (k.1 * n_star)))) :=
          NumberField.house_sum_le_sum_house _ _
      _ ≤ ∑ j : Fin J, ∑ k : Fin K_deg, P_bd * B_M := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [map_sum]
          refine (NumberField.house_sum_le_sum_house _ _).trans ?_
          refine Finset.sum_le_sum fun k _ => ?_
          rw [map_mul]
          refine (NumberField.house_mul_le _ _).trans ?_
          exact mul_le_mul (hξ_house (j, k))
            (hhouse_entry M m_star n_star hM_ge1 hm_star hn_star j k)
            (NumberField.house_nonneg _) (by linarith)
      _ = ((J * K_deg : ℕ) : ℝ) * P_bd * B_M := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  -- Step 7: Analytic upper bound on `‖f (m_star + n_star * β)‖` via Schwarz interpolation.
  let S : Finset ℂ := (Finset.range M ×ˢ Finset.range M).image
    (fun p : ℕ × ℕ => (p.1 : ℂ) + (p.2 : ℂ) * β)
  have hS_card : S.card = M * M := by
    rw [Finset.card_image_of_injective _ (grid_point_injective hβ_irr), Finset.card_product,
      Finset.card_range]
  let r : ℝ := Bβ * (M : ℝ)
  let R : ℝ := (4 * (t : ℝ) + 1) * r
  have hM_pos_R : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_ge1_R : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM_ge1
  have hr_pos : 0 < r := mul_pos (lt_of_lt_of_le zero_lt_one hBβ_ge1) hM_pos_R
  have hr_ge1 : 1 ≤ r := one_le_mul_of_one_le_of_one_le hBβ_ge1 hM_ge1_R
  have hR_ge1 : 1 ≤ R := one_le_mul_of_one_le_of_one_le (by linarith only [ht_ge1]) hr_ge1
  have hS_zero : ∀ w ∈ S, f w = 0 := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨⟨m, n⟩, hmn, rfl⟩
    rcases Finset.mem_product.mp hmn with ⟨hm, hn⟩
    exact hf_zero_M m n (Finset.mem_range.mp hm) (Finset.mem_range.mp hn)
  have hS_norm : ∀ w ∈ S, ‖w‖ ≤ r := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨⟨m, n⟩, hmn, rfl⟩
    rcases Finset.mem_product.mp hmn with ⟨hm, hn⟩
    have hm_le : (m : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hm).le
    have hn_le : (n : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hn).le
    calc ‖(m : ℂ) + (n : ℂ) * β‖
        ≤ ‖(m : ℂ)‖ + ‖(n : ℂ) * β‖ := norm_add_le _ _
      _ = (m : ℝ) + (n : ℝ) * ‖β‖ := by rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      _ ≤ (M : ℝ) + (M : ℝ) * ‖β‖ := by gcongr
      _ = r := by dsimp only [r, Bβ]; ring
  have hz_star_norm : ‖(m_star : ℂ) + (n_star : ℂ) * β‖ ≤ r := by
    have hm_le : (m_star : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hm_star
    have hn_le : (n_star : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hn_star
    calc ‖(m_star : ℂ) + (n_star : ℂ) * β‖
        ≤ ‖(m_star : ℂ)‖ + ‖(n_star : ℂ) * β‖ := norm_add_le _ _
      _ = (m_star : ℝ) + (n_star : ℝ) * ‖β‖ := by
          rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      _ ≤ (M : ℝ) + (M : ℝ) * ‖β‖ := by gcongr
      _ = r := by dsimp only [r, Bβ]; ring
  have hcircle : ∀ w : ℂ, ‖w‖ = R →
      ‖f w‖ ≤ ((J * K_deg : ℕ) : ℝ) * P_bd * R ^ J * Real.exp ((K_deg : ℝ) * ‖lam‖ * R) := by
    intro w hw
    have hcoeff_bd : ∀ j k, ‖coeff (j, k)‖ ≤ P_bd := fun j k =>
      (NumberField.norm_embedding_le_house ((algebraMap (𝓞 K) K) (ξ (j, k))) ι_C).trans
        (hξ_house (j, k))
    have hterm : ∀ (j : Fin J) (k : Fin K_deg),
        ‖coeff (j, k) * w ^ j.1 * Complex.exp ((k.1 : ℂ) * lam * w)‖ ≤
        P_bd * R ^ J * Real.exp ((K_deg : ℝ) * ‖lam‖ * R) := by
      intro j k
      rw [norm_mul, norm_mul, norm_pow, hw, Complex.norm_exp]
      have hpow_le : R ^ j.1 ≤ R ^ J := pow_le_pow_right₀ hR_ge1 j.2.le
      have hre_le : (((k.1 : ℂ) * lam * w).re) ≤ (K_deg : ℝ) * ‖lam‖ * R := by
        calc (((k.1 : ℂ) * lam * w).re)
            ≤ ‖(k.1 : ℂ) * lam * w‖ := Complex.re_le_norm _
          _ = (k.1 : ℝ) * ‖lam‖ * R := by rw [norm_mul, norm_mul, Complex.norm_natCast, hw]
          _ ≤ (K_deg : ℝ) * ‖lam‖ * R := by gcongr; exact Nat.cast_le.mpr k.2.le
      have hexp_le := Real.exp_le_exp.mpr hre_le
      have h1 : ‖coeff (j, k)‖ * R ^ j.1 ≤ P_bd * R ^ J :=
        mul_le_mul (hcoeff_bd j k) hpow_le (by positivity) (by linarith only [hP_bd_ge1])
      exact mul_le_mul h1 hexp_le (Real.exp_pos _).le (by positivity)
    calc ‖f w‖
        ≤ ∑ j : Fin J, ‖∑ k : Fin K_deg, coeff (j, k) * w ^ j.1 * Complex.exp ((k.1 : ℂ) * lam * w)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j : Fin J, ∑ k : Fin K_deg,
            ‖coeff (j, k) * w ^ j.1 * Complex.exp ((k.1 : ℂ) * lam * w)‖ :=
          Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ ≤ ∑ _j : Fin J, ∑ _k : Fin K_deg,
            P_bd * R ^ J * Real.exp ((K_deg : ℝ) * ‖lam‖ * R) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hterm j k
      _ = ((J * K_deg : ℕ) : ℝ) * P_bd * R ^ J * Real.exp ((K_deg : ℝ) * ‖lam‖ * R) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hr_lt_R : r < R := by
    have : (1 : ℝ) < 4 * (t : ℝ) + 1 := by linarith only [ht_ge1]
    exact lt_mul_of_one_lt_left hr_pos this
  have hsch := schwarz_interpolation_bound hf_diff S hS_zero hr_pos.le
    hr_lt_R (by positivity) hS_norm hz_star_norm hcircle
  have hratio : (2 * r) / (R - r) = 1 / (2 * (t : ℝ)) := by
    dsimp only [R]
    field_simp [hr_pos.ne', ht_pos.ne']
    ring
  rw [hS_card, hratio] at hsch
  -- Upper bound on `‖ι_C η‖`.
  have hnorm_η :
      ‖ι_C ((algebraMap (𝓞 K) K) η)‖ ≤
      H₀ ^ J * H₀ ^ (2 * K_deg * M) *
        (((J * K_deg : ℕ) : ℝ) * P_bd * R ^ J * Real.exp ((K_deg : ℝ) * ‖lam‖ * R) *
          (1 / (2 * (t : ℝ))) ^ (M * M)) := by
    rw [hη_val, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow,
      Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
    have hpre : (q_β : ℝ) ^ (J - 1) * (q_α : ℝ) ^ (K_deg * M) * (q_γ : ℝ) ^ (K_deg * M) ≤
        H₀ ^ J * H₀ ^ (2 * K_deg * M) := by
      have h1 : (q_β : ℝ) ^ (J - 1) ≤ H₀ ^ J :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hqβ_le _).trans (pow_le_pow_right₀ hH₀_ge1 (Nat.sub_le J 1))
      have h2 : (q_α : ℝ) ^ (K_deg * M) ≤ H₀ ^ (K_deg * M) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hqα_le _
      have h3 : (q_γ : ℝ) ^ (K_deg * M) ≤ H₀ ^ (K_deg * M) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hqγ_le _
      have h4 : H₀ ^ (K_deg * M) * H₀ ^ (K_deg * M) = H₀ ^ (2 * K_deg * M) := by
        rw [← pow_add]; congr 1; ring
      calc (q_β : ℝ) ^ (J - 1) * (q_α : ℝ) ^ (K_deg * M) * (q_γ : ℝ) ^ (K_deg * M)
          ≤ H₀ ^ J * H₀ ^ (K_deg * M) * H₀ ^ (K_deg * M) := by gcongr
        _ = H₀ ^ J * H₀ ^ (2 * K_deg * M) := by rw [mul_assoc, h4]
    exact mul_le_mul hpre hsch (norm_nonneg _) (by positivity)
  -- Step 8: Combine Liouville norm lower bound with analytic & house upper bounds via `gelfond_asymptotic_contradiction`.
  have hliouville :
      (1 : ℝ) ≤ ‖ι_C ((algebraMap (𝓞 K) K) η)‖ *
        NumberField.house ((algebraMap (𝓞 K) K) η) ^ (d - 1) :=
    (one_le_norm_algebraNorm_of_ne_zero η hη_K_ne).trans
      (NumberField.norm_norm_le_norm_mul_house_pow ((algebraMap (𝓞 K) K) η) ι_C)
  have hcomb :
      (1 : ℝ) ≤
      H₀ ^ J * H₀ ^ (2 * K_deg * M) *
        (((J * K_deg : ℕ) : ℝ) * P_bd * R ^ J * Real.exp ((K_deg : ℝ) * ‖lam‖ * R) *
          (1 / (2 * (t : ℝ))) ^ (M * M)) *
      (((J * K_deg : ℕ) : ℝ) * P_bd * ((2 * H₀ * (M : ℝ)) ^ J * H₀ ^ (2 * K_deg * M))) ^ (d - 1) := by
    refine hliouville.trans ?_
    exact mul_le_mul hnorm_η
      (pow_le_pow_left₀ (NumberField.house_nonneg _) hhouse_η (d - 1))
      (pow_nonneg (NumberField.house_nonneg _) _) (by positivity)
  exact gelfond_asymptotic_contradiction hd_pos ht_ge2 hM_ge_M₀ hH₀_ge1 hC_K_ge1 hBβ_ge1
    (norm_nonneg lam) hC_lt_log2t hcomb

/-! ## Section 5: Real Gelfond–Schneider, Hilbert's 7th Problem, `e^π`, & Unconditional Fake-`π` Decoy -/

/-- **Real Gelfond–Schneider Theorem (Unconditional):**
discharges `PiTower.GelfondSchneiderProp` completely! -/
theorem gelfond_schneider_real : GelfondSchneiderProp := by
  intro a b ha_pos ha_ne1 ha_alg hb_alg hb_irr
  have ha_C : IsAlgebraic ℚ (a : ℂ) := by
    rcases ha_alg with ⟨p, hp, hpeval⟩
    refine ⟨p, hp, ?_⟩
    have hcomp : Polynomial.aeval (a : ℂ) p = ((Polynomial.aeval a p : ℝ) : ℂ) := by
      simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) a p)
    rw [hcomp, hpeval, Complex.ofReal_zero]
  have hb_C : IsAlgebraic ℚ (b : ℂ) := by
    rcases hb_alg with ⟨p, hp, hpeval⟩
    refine ⟨p, hp, ?_⟩
    have hcomp : Polynomial.aeval (b : ℂ) p = ((Polynomial.aeval b p : ℝ) : ℂ) := by
      simpa using (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) b p)
    rw [hcomp, hpeval, Complex.ofReal_zero]
  have hb_not_rat : ¬ ∃ q : ℚ, (b : ℂ) = (q : ℂ) := by
    rintro ⟨q, hq⟩
    apply hb_irr
    refine ⟨q, ?_⟩
    have hcast : ((q : ℝ) : ℂ) = (b : ℂ) := by simpa using hq.symm
    exact Complex.ofReal_injective hcast
  have hlog_ne : Real.log a ≠ 0 := by
    intro h0
    apply ha_ne1
    have := congrArg Real.exp h0
    rwa [Real.exp_log ha_pos, Real.exp_zero] at this
  have hlam_ne : ((Real.log a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_ne
  have hexp_lam : Complex.exp ((Real.log a : ℝ) : ℂ) = (a : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log ha_pos]
  have htrans_C := gelfond_schneider_complex ha_C hb_C hb_not_rat hlam_ne hexp_lam
  have hpow_eq : Complex.exp ((b : ℂ) * ((Real.log a : ℝ) : ℂ)) = ((a ^ b : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.rpow_def_of_pos ha_pos, mul_comm]
  rw [hpow_eq] at htrans_C
  exact transcendental_real_of_ofReal htrans_C

/-- **Unconditional Transcendental Fake-`π` Decoy Theorem:**
discharges Round 1's `GelfondSchneiderProp` hypothesis in
`gelfondSchneider_implies_exists_transcendental_tet2_eq_two`! -/
theorem exists_transcendental_tet2_eq_two :
    ∃ T : ℝ, 1 < T ∧ Transcendental ℚ T ∧ tetration T 2 = 2 :=
  gelfondSchneider_implies_exists_transcendental_tet2_eq_two gelfond_schneider_real

/-- **Hilbert's 7th Problem Showcase:** `2 ^ √2` is transcendental over `ℚ`. -/
theorem transcendental_two_rpow_sqrt_two : Transcendental ℚ ((2 : ℝ) ^ Real.sqrt 2) := by
  have h2_alg : IsAlgebraic ℚ (2 : ℝ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ))
  have hsqrt2_alg : IsAlgebraic ℚ (Real.sqrt 2) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C 2, ?_, ?_⟩
    · intro h0
      have := congrArg (fun p : ℚ[X] => p.eval 0) h0
      simp at this
    · simp [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  exact gelfond_schneider_real 2 (Real.sqrt 2) (by norm_num) (by norm_num) h2_alg hsqrt2_alg
    irrational_sqrt_two

/-- **Gelfond's Constant (1934):** `e ^ π = (-1) ^ (-i)` is transcendental over `ℚ`. -/
theorem transcendental_exp_pi : Transcendental ℚ (Real.exp Real.pi) := by
  have hneg1_alg : IsAlgebraic ℚ (-1 : ℂ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-1 : ℚ))
  have hnegI_alg : IsAlgebraic ℚ (-Complex.I) := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · intro h0
      have := congrArg (fun p : ℚ[X] => p.eval 0) h0
      simp at this
    · simp
  have hnegI_irr : ¬ ∃ q : ℚ, (-Complex.I : ℂ) = (q : ℂ) := by
    rintro ⟨q, hq⟩
    have him := congrArg Complex.im hq
    simp at him
  have hIpi_ne : Complex.I * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hexp_Ipi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have htrans_C := gelfond_schneider_complex hneg1_alg hnegI_alg hnegI_irr hIpi_ne hexp_Ipi
  have harg : (-Complex.I) * (Complex.I * (Real.pi : ℂ)) = (Real.pi : ℂ) := by
    rw [← mul_assoc]
    simp
  rw [harg, ← Complex.ofReal_exp] at htrans_C
  exact transcendental_real_of_ofReal htrans_C

end PiTower
