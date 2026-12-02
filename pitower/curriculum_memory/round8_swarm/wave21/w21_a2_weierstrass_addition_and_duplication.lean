import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8EllipticValenceAndComplexMultiplication
import PiTower.Verified.Round8SchneiderEllipticFoundation
import PiTower.Verified.Round8WeierstrassDifferentialRing

/-
# Weierstrass Addition Law, Half-Period Shift Product, Duplication Law, and Derivative Laws

Formalizes Slot W21-A2:
1. Gate: Zero-derivative identity for the constant-sum addition auxiliary function.
2. Headline 1: The Weierstrass addition formula `weierstrassP_add`.
3. Headline 2: The half-period shift product `weierstrassP_half_omega1_shift_product`.
4. Headline 3: The duplication law `weierstrassP_two_mul`.
5. Headline 4: Cleared-denominator chord derivative law `weierstrassP_chord_deriv_law`.
6. Headline 5: Cleared-denominator tangent derivative law `weierstrassP_tangent_deriv_law`.
7. O3 controls for addition sign sensitivity and duplication lattice exclusion.
-/

namespace PiTower.Staging.W21A2WeierstrassAdditionAndDuplication

open Complex Filter Topology
open PiTower.Round8EllipticValenceAndComplexMultiplication
  (countable_lattice weierstrassP_eq_iff derivWeierstrassP_eq_zero_iff)
open PiTower.Round8SchneiderEllipticFoundation
  (derivWeierstrassP_half_omega1 weierstrassP_half_omega1_cubic)
open PiTower.Round8WeierstrassDifferentialRing
  (hasDerivAt_weierstrassP hasDerivAt_derivWeierstrassP
   weierstrassP_second_deriv_half_omega1_ne_zero)

private lemma weierstrassP_sub_ne_zero (L : PeriodPair) {u v : ℂ}
    (hu : u ∉ L.lattice) (hv : v ∉ L.lattice)
    (hsub : u - v ∉ L.lattice) (hadd : u + v ∉ L.lattice) :
    PeriodPair.weierstrassP L u - PeriodPair.weierstrassP L v ≠ 0 := by
  intro h
  rcases (weierstrassP_eq_iff L u v hu hv).mp (sub_eq_zero.mp h) with h1 | h1
  · exact hsub h1
  · exact hadd h1

/-- Gate: The constant-sum auxiliary function has derivative zero away from its poles. -/
theorem hasDerivAt_weierstrassP_add_aux_zero
    (L : PeriodPair) (s z : ℂ)
    (hs : s ∉ L.lattice) (hz : z ∉ L.lattice)
    (hsz : s - z ∉ L.lattice) (h2zs : 2 * z - s ∉ L.lattice) :
    HasDerivAt (fun z : ℂ => -PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (s - z) +
      ((PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (s - z)) /
        (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (s - z))) ^ 2 / 4) 0 z := by
  have hD : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (s - z) ≠ 0 :=
    weierstrassP_sub_ne_zero L hz hsz
      (by rw [show z - (s - z) = 2 * z - s by ring]; exact h2zs)
      (by rw [show z + (s - z) = s by ring]; exact hs)
  have hsub : HasDerivAt (fun u : ℂ => s - u) (-1) z :=
    ((hasDerivAt_const z s).fun_sub (hasDerivAt_id' z)).congr_deriv (by ring)
  have hp := hasDerivAt_weierstrassP L hz
  have hp' := hasDerivAt_derivWeierstrassP L z hz
  have hq : HasDerivAt (fun u => PeriodPair.weierstrassP L (s - u))
      (-PeriodPair.derivWeierstrassP L (s - z)) z :=
    ((hasDerivAt_weierstrassP L hsz).comp z hsub).congr_deriv (by ring)
  have hq' : HasDerivAt (fun u => PeriodPair.derivWeierstrassP L (s - u))
      (-(6 * PeriodPair.weierstrassP L (s - z) ^ 2 - L.g₂ / 2)) z :=
    ((hasDerivAt_derivWeierstrassP L (s - z) hsz).comp z hsub).congr_deriv (by ring)
  have hquot : HasDerivAt
      (fun u => (PeriodPair.derivWeierstrassP L u - PeriodPair.derivWeierstrassP L (s - u)) /
        (PeriodPair.weierstrassP L u - PeriodPair.weierstrassP L (s - u)))
      (2 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (s - z))) z := by
    refine ((hp'.fun_sub hq').fun_div (hp.fun_sub hq) hD).congr_deriv ?_
    have hp_sq := L.derivWeierstrassP_sq z hz
    have hq_sq := L.derivWeierstrassP_sq (s - z) hsz
    field_simp [hD]
    linear_combination 2 * (-hp_sq + hq_sq)
  have hterm : HasDerivAt
      (fun u => ((PeriodPair.derivWeierstrassP L u - PeriodPair.derivWeierstrassP L (s - u)) /
        (PeriodPair.weierstrassP L u - PeriodPair.weierstrassP L (s - u))) ^ 2 / 4)
      (PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (s - z)) z := by
    refine ((hquot.fun_pow 2).div_const 4).congr_deriv ?_
    push_cast
    rw [pow_one]
    calc (2 : ℂ) * ((PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (s - z)) /
            (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (s - z))) *
          (2 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (s - z))) / 4
        = ((PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (s - z)) /
            (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (s - z))) *
          (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (s - z)) := by ring
      _ = PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (s - z) :=
          div_mul_cancel₀ _ hD
  refine ((hp.fun_neg.fun_sub hq).fun_add hterm).congr_deriv (by ring)

/-- Headline 1: The Weierstrass addition law for `℘`. -/
theorem weierstrassP_add
    (L : PeriodPair) (z w : ℂ)
    (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hzw : z + w ∉ L.lattice) (hsub : z - w ∉ L.lattice) :
    PeriodPair.weierstrassP L (z + w) =
      -PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L w +
        ((PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L w) /
          (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L w)) ^ 2 / 4 := by
  let s : ℂ := z + w
  have hs : s ∉ L.lattice := hzw
  let F : ℂ → ℂ := fun u =>
    -PeriodPair.weierstrassP L u - PeriodPair.weierstrassP L (s - u) +
      ((PeriodPair.derivWeierstrassP L u - PeriodPair.derivWeierstrassP L (s - u)) /
        (PeriodPair.weierstrassP L u - PeriodPair.weierstrassP L (s - u))) ^ 2 / 4
  let B : Set ℂ :=
    (L.lattice : Set ℂ) ∪
      ((fun u : ℂ => s - u) ⁻¹' (L.lattice : Set ℂ)) ∪
      ((fun u : ℂ => 2 * u - s) ⁻¹' (L.lattice : Set ℂ))
  let U : Set ℂ := Bᶜ
  have hmemU : ∀ u, u ∈ U ↔ u ∉ L.lattice ∧ s - u ∉ L.lattice ∧ 2 * u - s ∉ L.lattice := by
    intro u
    simp only [U, B, Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, SetLike.mem_coe, not_or,
      and_assoc]
  have hU_open : IsOpen U := by
    have hB_closed : IsClosed B := by
      refine (L.isClosed_lattice.union ?_).union ?_
      · exact L.isClosed_lattice.preimage (continuous_const.sub continuous_id)
      · exact L.isClosed_lattice.preimage ((continuous_const.mul continuous_id).sub continuous_const)
    exact hB_closed.isOpen_compl
  have hB_count : B.Countable := by
    have hc : (L.lattice : Set ℂ).Countable := countable_lattice L
    refine (hc.union (hc.preimage ?_)).union (hc.preimage ?_)
    · intro u₁ u₂ h
      linear_combination -h
    · intro u₁ u₂ h
      linear_combination h / 2
  have hU_pre : IsPreconnected U :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by simp : 1 < Module.rank ℝ ℂ)
      hB_count).isPreconnected
  have hzU : z ∈ U := (hmemU z).mpr ⟨hz,
    by rw [show s - z = w by dsimp [s]; ring]; exact hw,
    by rw [show 2 * z - s = z - w by dsimp [s]; ring]; exact hsub⟩
  have hF_deriv_zero : ∀ u ∈ U, HasDerivAt F 0 u := by
    intro u hu
    obtain ⟨hu1, hu2, hu3⟩ := (hmemU u).mp hu
    exact hasDerivAt_weierstrassP_add_aux_zero L s u hs hu1 hu2 hu3
  have hF_diff : DifferentiableOn ℂ F U := fun u hu =>
    (hF_deriv_zero u hu).differentiableAt.differentiableWithinAt
  have hF_const : Set.EqOn F (fun _ => F z) U := by
    refine IsOpen.eqOn_of_deriv_eq hU_open hU_pre hF_diff (differentiableOn_const _)
      (fun u hu => ?_) hzU rfl
    rw [(hF_deriv_zero u hu).deriv, deriv_const]
  have hnearU : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ∈ U := by
    have h1 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ∉ L.lattice := by
      filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
        self_mem_nhdsWithin] with u hu hu0 hmem
      exact hu ⟨hmem, hu0⟩
    have h2 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), s - u ∉ L.lattice := by
      have ho : IsOpen {u : ℂ | s - u ∉ L.lattice} :=
        L.isClosed_lattice.isOpen_compl.preimage (continuous_const.sub continuous_id)
      exact nhdsWithin_le_nhds (ho.mem_nhds (by simpa using hs))
    have h3 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), 2 * u - s ∉ L.lattice := by
      have ho : IsOpen {u : ℂ | 2 * u - s ∉ L.lattice} :=
        L.isClosed_lattice.isOpen_compl.preimage ((continuous_const.mul continuous_id).sub continuous_const)
      have hns : 2 * (0 : ℂ) - s ∉ L.lattice := by
        intro hmem
        apply hs
        simpa using L.lattice.neg_mem hmem
      exact nhdsWithin_le_nhds (ho.mem_nhds hns)
    filter_upwards [h1, h2, h3] with u hu1 hu2 hu3
    exact (hmemU u).mpr ⟨hu1, hu2, hu3⟩
  have hF_tend_const : Tendsto F (𝓝[≠] (0 : ℂ)) (𝓝 (F z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hnearU] with u hu
    exact (hF_const hu).symm
  let P₀ : ℂ → ℂ := PeriodPair.weierstrassPExcept L 0
  let Q₀ : ℂ → ℂ := PeriodPair.derivWeierstrassPExcept L 0
  let A : ℂ → ℂ := fun u => Q₀ u - PeriodPair.derivWeierstrassP L (s - u)
  let Bfun : ℂ → ℂ := fun u => P₀ u - PeriodPair.weierstrassP L (s - u)
  let G : ℂ → ℂ := fun u =>
    -P₀ u - PeriodPair.weierstrassP L (s - u) +
      (-u * A u + u ^ 4 * A u ^ 2 / 4 - 2 * Bfun u - u ^ 2 * Bfun u ^ 2) /
        (1 + u ^ 2 * Bfun u) ^ 2
  have hFG : F =ᶠ[𝓝[≠] (0 : ℂ)] G := by
    filter_upwards [hnearU, self_mem_nhdsWithin] with u huU hu0
    have hu0' : u ≠ 0 := hu0
    obtain ⟨hu1, hu2, hu3⟩ := (hmemU u).mp huU
    have hP : PeriodPair.weierstrassP L u = 1 / u ^ 2 + P₀ u := by
      have hadd := L.weierstrassPExcept_add (0 : L.lattice) u
      simpa [P₀, add_comm] using hadd.symm
    have hQ : PeriodPair.derivWeierstrassP L u = -2 / u ^ 3 + Q₀ u := by
      have hsubQ := L.derivWeierstrassPExcept_sub (0 : L.lattice) u
      have hsubQ' : Q₀ u - 2 / u ^ 3 = PeriodPair.derivWeierstrassP L u := by
        simpa [Q₀] using hsubQ
      linear_combination -hsubQ'
    have hD_ne : PeriodPair.weierstrassP L u - PeriodPair.weierstrassP L (s - u) ≠ 0 :=
      weierstrassP_sub_ne_zero L hu1 hu2
        (by rw [show u - (s - u) = 2 * u - s by ring]; exact hu3)
        (by rw [show u + (s - u) = s by ring]; exact hs)
    have hden_eq : PeriodPair.weierstrassP L u - PeriodPair.weierstrassP L (s - u) =
        (1 + u ^ 2 * Bfun u) / u ^ 2 := by
      rw [hP]
      dsimp [Bfun]
      field_simp [hu0']
      ring
    have h1B_ne : 1 + u ^ 2 * Bfun u ≠ 0 := by
      intro h0
      apply hD_ne
      rw [hden_eq, h0, zero_div]
    have hnum_eq : PeriodPair.derivWeierstrassP L u - PeriodPair.derivWeierstrassP L (s - u) =
        (-2 + u ^ 3 * A u) / u ^ 3 := by
      rw [hQ]
      dsimp [A]
      field_simp [hu0']
      ring
    have hquot_eq : (PeriodPair.derivWeierstrassP L u - PeriodPair.derivWeierstrassP L (s - u)) /
          (PeriodPair.weierstrassP L u - PeriodPair.weierstrassP L (s - u)) =
        (-2 + u ^ 3 * A u) / (u * (1 + u ^ 2 * Bfun u)) := by
      rw [hnum_eq, hden_eq]
      field_simp [hu0', h1B_ne]
    dsimp [F, G]
    rw [hquot_eq, hP]
    set a := A u
    set b := Bfun u
    set p₀ := P₀ u
    set q := PeriodPair.weierstrassP L (s - u)
    field_simp [hu0', h1B_ne]
    ring
  have hP0_cont : ContinuousAt P₀ 0 := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have hQ0_cont : ContinuousAt Q₀ 0 := (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  have hPs_cont : ContinuousAt (fun u => PeriodPair.weierstrassP L (s - u)) 0 :=
    (L.analyticOnNhd_weierstrassP s hs).continuousAt.comp_of_eq
      (continuousAt_const.sub continuousAt_id) (sub_zero s)
  have hQs_cont : ContinuousAt (fun u => PeriodPair.derivWeierstrassP L (s - u)) 0 :=
    (L.analyticOnNhd_derivWeierstrassP s hs).continuousAt.comp_of_eq
      (continuousAt_const.sub continuousAt_id) (sub_zero s)
  have hA_cont : ContinuousAt A 0 := hQ0_cont.sub hQs_cont
  have hB_cont : ContinuousAt Bfun 0 := hP0_cont.sub hPs_cont
  have hden_ne : (1 + (0 : ℂ) ^ 2 * Bfun 0) ^ 2 ≠ 0 := by norm_num
  have hnum_cont : ContinuousAt
      (fun u => -u * A u + u ^ 4 * A u ^ 2 / 4 - 2 * Bfun u - u ^ 2 * Bfun u ^ 2) 0 := by
    have hid := continuous_id.continuousAt (x := (0 : ℂ))
    exact (((hid.neg.mul hA_cont).add (((hid.pow 4).mul (hA_cont.pow 2)).div_const 4)).sub
      (continuousAt_const.mul hB_cont)).sub ((hid.pow 2).mul (hB_cont.pow 2))
  have hden_cont : ContinuousAt (fun u => (1 + u ^ 2 * Bfun u) ^ 2) 0 :=
    (continuousAt_const.add ((continuous_id.continuousAt.pow 2).mul hB_cont)).pow 2
  have hG_cont : ContinuousAt G 0 :=
    (hP0_cont.neg.sub hPs_cont).add (hnum_cont.div hden_cont hden_ne)
  have hG0 : G 0 = PeriodPair.weierstrassP L s := by
    dsimp [G, Bfun, P₀]
    rw [L.weierstrassPExcept_zero 0, sub_zero]
    ring
  have hF_tend_ps : Tendsto F (𝓝[≠] (0 : ℂ)) (𝓝 (PeriodPair.weierstrassP L s)) := by
    rw [← hG0]
    exact (hG_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hFG.symm
  have h_eq : PeriodPair.weierstrassP L s = F z :=
    tendsto_nhds_unique hF_tend_ps hF_tend_const
  simpa [F, s] using h_eq

/-- Headline 2: Half-period shift product formula for `℘`. -/
theorem weierstrassP_half_omega1_shift_product
    (L : PeriodPair) (z : ℂ)
    (hz : z ∉ L.lattice) (hz' : z + L.ω₁ / 2 ∉ L.lattice) :
    (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (L.ω₁ / 2)) *
      (PeriodPair.weierstrassP L (z + L.ω₁ / 2) - PeriodPair.weierstrassP L (L.ω₁ / 2)) =
      3 * PeriodPair.weierstrassP L (L.ω₁ / 2) ^ 2 - L.g₂ / 4 := by
  have hsub : z - L.ω₁ / 2 ∉ L.lattice := by
    intro hmem
    apply hz'
    have hadd_eq : (z - L.ω₁ / 2) + L.ω₁ = z + L.ω₁ / 2 := by ring
    rw [← hadd_eq]
    exact L.lattice.add_mem hmem L.ω₁_mem_lattice
  have hadd := weierstrassP_add L z (L.ω₁ / 2) hz L.ω₁_div_two_notMem_lattice hz' hsub
  have hd0 := derivWeierstrassP_half_omega1 L
  have hsq := L.derivWeierstrassP_sq z hz
  have hcub := weierstrassP_half_omega1_cubic L
  have hne : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (L.ω₁ / 2) ≠ 0 :=
    weierstrassP_sub_ne_zero L hz L.ω₁_div_two_notMem_lattice hsub hz'
  have h1 : 4 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (L.ω₁ / 2)) ^ 2 *
      (PeriodPair.weierstrassP L (z + L.ω₁ / 2) + PeriodPair.weierstrassP L z +
        PeriodPair.weierstrassP L (L.ω₁ / 2)) =
      PeriodPair.derivWeierstrassP L z ^ 2 := by
    rw [hadd, hd0]
    field_simp [hne]
    ring
  have h2 : (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (L.ω₁ / 2)) *
      (4 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (L.ω₁ / 2)) *
        (PeriodPair.weierstrassP L (z + L.ω₁ / 2) - PeriodPair.weierstrassP L (L.ω₁ / 2)) -
        (12 * PeriodPair.weierstrassP L (L.ω₁ / 2) ^ 2 - L.g₂)) = 0 := by
    linear_combination h1 + hsq + hcub
  have h3 := (mul_eq_zero.mp h2).resolve_left hne
  linear_combination h3 / 4

/-- Headline 3: The Weierstrass duplication law. -/
theorem weierstrassP_two_mul
    (L : PeriodPair) (w : ℂ)
    (hw : w ∉ L.lattice) (h2w : (2 : ℂ) * w ∉ L.lattice) :
    4 * PeriodPair.derivWeierstrassP L w ^ 2 *
      (PeriodPair.weierstrassP L ((2 : ℂ) * w) + 2 * PeriodPair.weierstrassP L w) =
      (6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2) ^ 2 := by
  have hwp'_ne : PeriodPair.derivWeierstrassP L w ≠ 0 :=
    (derivWeierstrassP_eq_zero_iff L w hw).not.mpr h2w
  have hnear : ∀ᶠ z in 𝓝[≠] w, z ∉ L.lattice ∧ z + w ∉ L.lattice ∧ z - w ∉ L.lattice := by
    have h1 : ∀ᶠ z in 𝓝[≠] w, z ∉ L.lattice :=
      nhdsWithin_le_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hw)
    have h2 : ∀ᶠ z in 𝓝[≠] w, z + w ∉ L.lattice := by
      have ho : IsOpen {z : ℂ | z + w ∉ L.lattice} :=
        L.isClosed_lattice.isOpen_compl.preimage (continuous_id.add continuous_const)
      have hw2 : w + w ∉ L.lattice := by
        rw [show w + w = (2 : ℂ) * w by ring]
        exact h2w
      exact nhdsWithin_le_nhds (ho.mem_nhds hw2)
    have h3 : ∀ᶠ z in 𝓝[≠] w, z - w ∉ L.lattice := by
      have h0 : (fun z : ℂ => z - w) ⁻¹' (L.lattice \ {(0 : ℂ)})ᶜ ∈ 𝓝 w :=
        (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
          (by simpa using L.compl_lattice_sdiff_singleton_mem_nhds 0)
      filter_upwards [nhdsWithin_le_nhds h0, self_mem_nhdsWithin] with z hz hne hmem
      exact hz ⟨hmem, sub_ne_zero.mpr hne⟩
    filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
    exact ⟨hz1, hz2, hz3⟩
  have hEq : (fun z => PeriodPair.weierstrassP L (z + w)) =ᶠ[𝓝[≠] w]
      (fun z => -PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L w +
        (slope (PeriodPair.derivWeierstrassP L) w z /
          slope (PeriodPair.weierstrassP L) w z) ^ 2 / 4) := by
    filter_upwards [hnear, self_mem_nhdsWithin] with z ⟨hz1, hz2, hz3⟩ hz_ne
    rw [weierstrassP_add L z w hz1 hw hz2 hz3]
    simp only [slope_def_field]
    rw [div_div_div_cancel_right₀ (sub_ne_zero.mpr hz_ne)]
  have htw : w + w = (2 : ℂ) * w := by ring
  have hL : Tendsto (fun z => PeriodPair.weierstrassP L (z + w)) (𝓝[≠] w)
      (𝓝 (PeriodPair.weierstrassP L ((2 : ℂ) * w))) := by
    have hc : ContinuousAt (fun z => PeriodPair.weierstrassP L (z + w)) w :=
      (L.analyticOnNhd_weierstrassP ((2 : ℂ) * w) h2w).continuousAt.comp_of_eq
        (continuousAt_id.add continuousAt_const) (by simp [htw])
    have hct : Tendsto (fun z => PeriodPair.weierstrassP L (z + w)) (𝓝[≠] w)
        (𝓝 (PeriodPair.weierstrassP L (w + w))) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    rwa [htw] at hct
  have hP_cont : Tendsto (PeriodPair.weierstrassP L) (𝓝[≠] w) (𝓝 (PeriodPair.weierstrassP L w)) :=
    (L.analyticOnNhd_weierstrassP w hw).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hR : Tendsto
      (fun z => -PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L w +
        (slope (PeriodPair.derivWeierstrassP L) w z /
          slope (PeriodPair.weierstrassP L) w z) ^ 2 / 4)
      (𝓝[≠] w)
      (𝓝 (-PeriodPair.weierstrassP L w - PeriodPair.weierstrassP L w +
        ((6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2) /
          PeriodPair.derivWeierstrassP L w) ^ 2 / 4)) := by
    have hs1 : Tendsto (slope (PeriodPair.derivWeierstrassP L) w) (𝓝[≠] w)
        (𝓝 (6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2)) :=
      (hasDerivAt_derivWeierstrassP L w hw).tendsto_slope
    have hs2 : Tendsto (slope (PeriodPair.weierstrassP L) w) (𝓝[≠] w)
        (𝓝 (PeriodPair.derivWeierstrassP L w)) :=
      (hasDerivAt_weierstrassP L hw).tendsto_slope
    exact (hP_cont.neg.sub tendsto_const_nhds).add
      (((hs1.div hs2 hwp'_ne).pow 2).div_const 4)
  have heq : PeriodPair.weierstrassP L ((2 : ℂ) * w) =
      -PeriodPair.weierstrassP L w - PeriodPair.weierstrassP L w +
        ((6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2) /
          PeriodPair.derivWeierstrassP L w) ^ 2 / 4 :=
    tendsto_nhds_unique (hL.congr' hEq) hR
  rw [heq]
  field_simp [hwp'_ne]
  ring

/-- Headline 4: Cleared-denominator chord derivative law. -/
theorem weierstrassP_chord_deriv_law
    (L : PeriodPair) (z w : ℂ)
    (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) (hzw : z + w ∉ L.lattice) :
    (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L w) *
      (PeriodPair.derivWeierstrassP L (z + w) + PeriodPair.derivWeierstrassP L z) +
      (PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L w) *
        (PeriodPair.weierstrassP L (z + w) - PeriodPair.weierstrassP L z) = 0 := by
  by_cases hsub : z - w ∈ L.lattice
  · have hwp : PeriodPair.weierstrassP L z = PeriodPair.weierstrassP L w := by
      have h := L.weierstrassP_add_coe w ⟨z - w, hsub⟩
      have he : w + (z - w) = z := by ring
      simpa [he] using h
    have hwp' : PeriodPair.derivWeierstrassP L z = PeriodPair.derivWeierstrassP L w := by
      have h := L.derivWeierstrassP_add_coe w ⟨z - w, hsub⟩
      have he : w + (z - w) = z := by ring
      simpa [he] using h
    rw [hwp, hwp']
    ring
  · set p := PeriodPair.weierstrassP L z
    set p' := PeriodPair.derivWeierstrassP L z
    set q := PeriodPair.weierstrassP L w
    set q' := PeriodPair.derivWeierstrassP L w
    set r := PeriodPair.weierstrassP L (z + w)
    set r' := PeriodPair.derivWeierstrassP L (z + w)
    have hne : p - q ≠ 0 := weierstrassP_sub_ne_zero L hz hw hsub hzw
    have hadd : r = -p - q + ((p' - q') / (p - q)) ^ 2 / 4 :=
      weierstrassP_add L z w hz hw hzw hsub
    have hev : (fun u => PeriodPair.weierstrassP L (u + w)) =ᶠ[𝓝 z]
        (fun u => -PeriodPair.weierstrassP L u - q +
          ((PeriodPair.derivWeierstrassP L u - q') /
            (PeriodPair.weierstrassP L u - q)) ^ 2 / 4) := by
      have h1 : ∀ᶠ u in 𝓝 z, u ∉ L.lattice :=
        L.isClosed_lattice.isOpen_compl.mem_nhds hz
      have h2 : ∀ᶠ u in 𝓝 z, u + w ∉ L.lattice :=
        (L.isClosed_lattice.isOpen_compl.preimage (continuous_id.add continuous_const)).mem_nhds hzw
      have h3 : ∀ᶠ u in 𝓝 z, u - w ∉ L.lattice :=
        (L.isClosed_lattice.isOpen_compl.preimage (continuous_id.sub continuous_const)).mem_nhds hsub
      filter_upwards [h1, h2, h3] with u hu1 hu2 hu3
      exact weierstrassP_add L u w hu1 hw hu2 hu3
    have hlhs : HasDerivAt (fun u => PeriodPair.weierstrassP L (u + w)) r' z := by
      have h1 : HasDerivAt (fun u => u + w) 1 z := (hasDerivAt_id' z).add_const w
      simpa [Function.comp_def, r'] using (hasDerivAt_weierstrassP L hzw).comp z h1
    have hp := hasDerivAt_weierstrassP L hz
    have hp' := hasDerivAt_derivWeierstrassP L z hz
    have hquot : HasDerivAt
        (fun u => (PeriodPair.derivWeierstrassP L u - q') / (PeriodPair.weierstrassP L u - q))
        (((6 * p ^ 2 - L.g₂ / 2) * (p - q) - (p' - q') * p') / (p - q) ^ 2) z :=
      (hp'.sub_const q').fun_div (hp.sub_const q) hne
    have hrhs : HasDerivAt
        (fun u => -PeriodPair.weierstrassP L u - q +
          ((PeriodPair.derivWeierstrassP L u - q') /
            (PeriodPair.weierstrassP L u - q)) ^ 2 / 4)
        (-p' + 2 * ((p' - q') / (p - q)) ^ 1 *
          (((6 * p ^ 2 - L.g₂ / 2) * (p - q) - (p' - q') * p') / (p - q) ^ 2) / 4) z :=
      (hp.fun_neg.sub_const q).fun_add ((hquot.fun_pow 2).div_const 4)
    have hderiv : r' = -p' + 2 * ((p' - q') / (p - q)) ^ 1 *
        (((6 * p ^ 2 - L.g₂ / 2) * (p - q) - (p' - q') * p') / (p - q) ^ 2) / 4 :=
      (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs
    have hr1 : 4 * (p - q) ^ 2 * (r - p) = 4 * (-2 * p - q) * (p - q) ^ 2 + (p' - q') ^ 2 := by
      rw [hadd]
      field_simp [hne]
      ring
    have hr2 : 2 * (p - q) ^ 3 * (r' + p') =
        (p' - q') * ((6 * p ^ 2 - L.g₂ / 2) * (p - q) - (p' - q') * p') := by
      rw [hderiv]
      field_simp [hne]
      ring
    have hcomb : 2 * (6 * p ^ 2 - L.g₂ / 2) * (p - q) - 2 * (p' - q') * p' +
        4 * (-2 * p - q) * (p - q) ^ 2 + (p' - q') ^ 2 = 0 := by
      linear_combination -(L.derivWeierstrassP_sq z hz) + L.derivWeierstrassP_sq w hw
    have hmul : 4 * (p - q) ^ 2 * ((p - q) * (r' + p') + (p' - q') * (r - p)) = 0 := by
      linear_combination 2 * hr2 + (p' - q') * hr1 + (p' - q') * hcomb
    have hnz : 4 * (p - q) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hne)
    exact (mul_eq_zero.mp hmul).resolve_left hnz

/-- Headline 5: Cleared-denominator tangent derivative law. -/
theorem weierstrassP_tangent_deriv_law
    (L : PeriodPair) (w : ℂ)
    (hw : w ∉ L.lattice) (h2w : (2 : ℂ) * w ∉ L.lattice) :
    PeriodPair.derivWeierstrassP L w *
      (PeriodPair.derivWeierstrassP L ((2 : ℂ) * w) + PeriodPair.derivWeierstrassP L w) +
      (6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2) *
        (PeriodPair.weierstrassP L ((2 : ℂ) * w) - PeriodPair.weierstrassP L w) = 0 := by
  let G : ℂ → ℂ := fun z =>
    slope (PeriodPair.weierstrassP L) w z *
      (PeriodPair.derivWeierstrassP L (z + w) + PeriodPair.derivWeierstrassP L z) +
    slope (PeriodPair.derivWeierstrassP L) w z *
      (PeriodPair.weierstrassP L (z + w) - PeriodPair.weierstrassP L z)
  have hG0 : G =ᶠ[𝓝[≠] w] 0 := by
    have h1 : ∀ᶠ z in 𝓝[≠] w, z ∉ L.lattice :=
      nhdsWithin_le_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hw)
    have h2 : ∀ᶠ z in 𝓝[≠] w, z + w ∉ L.lattice := by
      have ho : IsOpen {z : ℂ | z + w ∉ L.lattice} :=
        L.isClosed_lattice.isOpen_compl.preimage (continuous_id.add continuous_const)
      have hw2 : w + w ∉ L.lattice := by
        rw [show w + w = (2 : ℂ) * w by ring]
        exact h2w
      exact nhdsWithin_le_nhds (ho.mem_nhds hw2)
    filter_upwards [h1, h2] with z hz hzw
    have hchord := weierstrassP_chord_deriv_law L z w hz hw hzw
    dsimp [G]
    rw [slope_def_field, slope_def_field]
    change ((PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L w) / (z - w)) *
        (PeriodPair.derivWeierstrassP L (z + w) + PeriodPair.derivWeierstrassP L z) +
      ((PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L w) / (z - w)) *
        (PeriodPair.weierstrassP L (z + w) - PeriodPair.weierstrassP L z) = 0
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, hchord, zero_div]
  have hs1 : Tendsto (slope (PeriodPair.weierstrassP L) w) (𝓝[≠] w)
      (𝓝 (PeriodPair.derivWeierstrassP L w)) :=
    (hasDerivAt_weierstrassP L hw).tendsto_slope
  have hs2 : Tendsto (slope (PeriodPair.derivWeierstrassP L) w) (𝓝[≠] w)
      (𝓝 (6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2)) :=
    (hasDerivAt_derivWeierstrassP L w hw).tendsto_slope
  have hp_w : Tendsto (PeriodPair.weierstrassP L) (𝓝[≠] w) (𝓝 (PeriodPair.weierstrassP L w)) :=
    (L.analyticOnNhd_weierstrassP w hw).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hq_w : Tendsto (PeriodPair.derivWeierstrassP L) (𝓝[≠] w)
      (𝓝 (PeriodPair.derivWeierstrassP L w)) :=
    (L.analyticOnNhd_derivWeierstrassP w hw).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htw : w + w = (2 : ℂ) * w := by ring
  have hp_2w : Tendsto (fun z => PeriodPair.weierstrassP L (z + w)) (𝓝[≠] w)
      (𝓝 (PeriodPair.weierstrassP L ((2 : ℂ) * w))) := by
    have hc : ContinuousAt (fun z => PeriodPair.weierstrassP L (z + w)) w :=
      (L.analyticOnNhd_weierstrassP ((2 : ℂ) * w) h2w).continuousAt.comp_of_eq
        (continuousAt_id.add continuousAt_const) (by simp [htw])
    have hct : Tendsto (fun z => PeriodPair.weierstrassP L (z + w)) (𝓝[≠] w)
        (𝓝 (PeriodPair.weierstrassP L (w + w))) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    rwa [htw] at hct
  have hq_2w : Tendsto (fun z => PeriodPair.derivWeierstrassP L (z + w)) (𝓝[≠] w)
      (𝓝 (PeriodPair.derivWeierstrassP L ((2 : ℂ) * w))) := by
    have hc : ContinuousAt (fun z => PeriodPair.derivWeierstrassP L (z + w)) w :=
      (L.analyticOnNhd_derivWeierstrassP ((2 : ℂ) * w) h2w).continuousAt.comp_of_eq
        (continuousAt_id.add continuousAt_const) (by simp [htw])
    have hct : Tendsto (fun z => PeriodPair.derivWeierstrassP L (z + w)) (𝓝[≠] w)
        (𝓝 (PeriodPair.derivWeierstrassP L (w + w))) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    rwa [htw] at hct
  have hGt : Tendsto G (𝓝[≠] w)
      (𝓝 (PeriodPair.derivWeierstrassP L w *
          (PeriodPair.derivWeierstrassP L ((2 : ℂ) * w) + PeriodPair.derivWeierstrassP L w) +
        (6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2) *
          (PeriodPair.weierstrassP L ((2 : ℂ) * w) - PeriodPair.weierstrassP L w))) :=
    (hs1.mul (hq_2w.add hq_w)).add (hs2.mul (hp_2w.sub hp_w))
  have hGz : Tendsto G (𝓝[≠] w) (𝓝 0) :=
    tendsto_const_nhds.congr' hG0.symm
  exact tendsto_nhds_unique hGt hGz

/-- O3 control: changing the sign between `℘'(z)` and `℘'(w)` alters the addition formula. -/
theorem o3_addition_sign_matters :
    ∃ p q a b : ℂ, p ≠ a ∧
      -p - a + ((q + b) / (p - a)) ^ 2 / 4 ≠ -p - a + ((q - b) / (p - a)) ^ 2 / 4 :=
  ⟨1, 1, 0, 1, by norm_num, by norm_num⟩

/-- O3 control: the duplication identity fails at the half-period `L.ω₁ / 2`. -/
theorem o3_duplication_needs_two_mul_notMem_lattice :
    ∀ L : PeriodPair,
      4 * PeriodPair.derivWeierstrassP L (L.ω₁ / 2) ^ 2 *
        (PeriodPair.weierstrassP L ((2 : ℂ) * (L.ω₁ / 2)) +
          2 * PeriodPair.weierstrassP L (L.ω₁ / 2)) ≠
        (6 * PeriodPair.weierstrassP L (L.ω₁ / 2) ^ 2 - L.g₂ / 2) ^ 2 := by
  intro L
  rw [derivWeierstrassP_half_omega1 L]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul]
  exact (pow_ne_zero 2 (weierstrassP_second_deriv_half_omega1_ne_zero L)).symm

end PiTower.Staging.W21A2WeierstrassAdditionAndDuplication
