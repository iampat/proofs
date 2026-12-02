import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8EllipticMultiplicitySchwarz
import PiTower.Verified.Round8WeierstrassDifferentialRing
import PiTower.Verified.Round8SchneiderEllipticFoundation

/-
# Periodic Extrapolation Bound for `tauEval`

Formalizes the periodic extrapolation bound for bivariate polynomial evaluations
`P(℘[L](w), ℘[L]((ω₂ / ω₁) * w))` along half-period translates `L.ω₁ / 2 + k * L.ω₁`:
1. `tauEval_add_omega1`: strict `L.ω₁`-periodicity of `tauEval L P`.
2. `tau_extrapolation_bound`: periodic multiplicity Schwarz extrapolation bound at `L.ω₁ / 2`.
3. `o3_tauEval_second_deriv_ne_zero`: second-derivative nonvanishing witness at `L.ω₁ / 2`.
-/

namespace PiTower.Staging.W20A3TauExtrapolationBound

open Complex Real Filter Topology
open PiTower.Round8SchneiderEllipticFoundation
open PiTower.Round8WeierstrassDifferentialRing
open PiTower.Round8EllipticMultiplicitySchwarz

noncomputable section

/-- Shared evaluation of a bivariate polynomial `P` at `(℘[L](w), ℘[L]((L.ω₂ / L.ω₁) * w))`. -/
noncomputable def tauEval (L : PeriodPair) (P : MvPolynomial (Fin 2) ℂ) (w : ℂ) : ℂ := MvPolynomial.eval (fun i : Fin 2 => if i = 0 then PeriodPair.weierstrassP L w else PeriodPair.weierstrassP L (L.ω₂ / L.ω₁ * w)) P

section PeriodicityAndGrid

/-- Shifting by `L.ω₁` leaves `tauEval L P` invariant. -/
theorem tauEval_add_omega1 (L : PeriodPair) (P : MvPolynomial (Fin 2) ℂ) (w : ℂ) :
    tauEval L P (w + L.ω₁) = tauEval L P w := by
  have hω₁ : L.ω₁ ≠ 0 := omega1_ne_zero L
  have h1 : PeriodPair.weierstrassP L (w + L.ω₁) = PeriodPair.weierstrassP L w :=
    L.weierstrassP_add_coe w ⟨L.ω₁, L.ω₁_mem_lattice⟩
  have hmul : L.ω₂ / L.ω₁ * (w + L.ω₁) = L.ω₂ / L.ω₁ * w + L.ω₂ := by
    field_simp
  have h2 : PeriodPair.weierstrassP L (L.ω₂ / L.ω₁ * (w + L.ω₁)) =
      PeriodPair.weierstrassP L (L.ω₂ / L.ω₁ * w) := by
    rw [hmul]
    exact L.weierstrassP_add_coe (L.ω₂ / L.ω₁ * w) ⟨L.ω₂, L.ω₂_mem_lattice⟩
  have harg : (fun i : Fin 2 => if i = 0 then PeriodPair.weierstrassP L (w + L.ω₁)
        else PeriodPair.weierstrassP L (L.ω₂ / L.ω₁ * (w + L.ω₁))) =
      (fun i : Fin 2 => if i = 0 then PeriodPair.weierstrassP L w
        else PeriodPair.weierstrassP L (L.ω₂ / L.ω₁ * w)) := by
    ext i
    fin_cases i
    · exact h1
    · exact h2
  unfold tauEval
  rw [harg]

/-- Adding any natural multiple of `L.ω₁` leaves `tauEval L P` invariant. -/
lemma tauEval_add_nat_mul_omega1 (L : PeriodPair) (P : MvPolynomial (Fin 2) ℂ) (w : ℂ) :
    ∀ k : ℕ, tauEval L P (w + (k : ℂ) * L.ω₁) = tauEval L P w
  | 0 => by simp
  | k + 1 => by
    have harg : w + ((k + 1 : ℕ) : ℂ) * L.ω₁ = (w + (k : ℂ) * L.ω₁) + L.ω₁ := by
      push_cast
      ring
    rw [harg, tauEval_add_omega1 L P, tauEval_add_nat_mul_omega1 L P w k]

/-- Iterated derivatives of `tauEval L P` are invariant under shifts by `k * L.ω₁`. -/
lemma iteratedDeriv_tauEval_add_nat_mul_omega1 (L : PeriodPair) (P : MvPolynomial (Fin 2) ℂ)
    (t : ℕ) (w : ℂ) (k : ℕ) :
    iteratedDeriv t (tauEval L P) (w + (k : ℂ) * L.ω₁) = iteratedDeriv t (tauEval L P) w := by
  have hshift := congrFun (iteratedDeriv_comp_add_const t (tauEval L P) ((k : ℂ) * L.ω₁)) w
  have hfun : (fun x : ℂ => tauEval L P (x + (k : ℂ) * L.ω₁)) = tauEval L P :=
    funext fun x => tauEval_add_nat_mul_omega1 L P x k
  rw [hfun] at hshift
  exact hshift.symm

/-- The half-period `L.ω₂ / 2` does not lie in `L.lattice`. -/
lemma omega2_div_two_notMem_lattice (L : PeriodPair) : L.ω₂ / 2 ∉ L.lattice := by
  intro hmem
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hmem
  have hcomb : ((2 * m : ℤ) : ℝ) • L.ω₁ + ((2 * n - 1 : ℤ) : ℝ) • L.ω₂ = 0 := by
    simp only [Complex.real_smul]
    push_cast
    have hmn' : (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ = L.ω₂ / 2 := hmn
    linear_combination 2 * hmn'
  have hlin := LinearIndependent.pair_iff.mp L.indep _ _ hcomb
  have hzero : ((2 * n - 1 : ℤ) : ℝ) = 0 := hlin.2
  have hz : (2 * n - 1 : ℤ) = 0 := by exact_mod_cast hzero
  omega

/-- Scaled half-grid points `(L.ω₂ / L.ω₁) * halfGridPt L k` never lie in `L.lattice`. -/
lemma tau_mul_halfGridPt_notMem_lattice (L : PeriodPair) (k : ℕ) :
    L.ω₂ / L.ω₁ * halfGridPt L k ∉ L.lattice := by
  intro hmem
  have hω₁ : L.ω₁ ≠ 0 := omega1_ne_zero L
  have hmul : L.ω₂ / L.ω₁ * halfGridPt L k = L.ω₂ / 2 + (k : ℂ) * L.ω₂ := by
    dsimp [halfGridPt]
    field_simp
  have hk_mem : (k : ℂ) * L.ω₂ ∈ L.lattice := by
    simpa using int_comb_mem_lattice L 0 (k : ℤ)
  rw [hmul] at hmem
  have hsub := L.lattice.sub_mem hmem hk_mem
  simp only [add_sub_cancel_right] at hsub
  exact omega2_div_two_notMem_lattice L hsub

/-- Away from poles of `℘[L](w)` and `℘[L]((L.ω₂ / L.ω₁) * w)`, `tauEval L P` is analytic. -/
lemma analyticAt_tauEval (L : PeriodPair) (P : MvPolynomial (Fin 2) ℂ) {z : ℂ}
    (hz1 : z ∉ L.lattice) (hz2 : L.ω₂ / L.ω₁ * z ∉ L.lattice) :
    AnalyticAt ℂ (tauEval L P) z := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hfun : tauEval L (MvPolynomial.C c) = fun _ => c := by
      ext w
      simp [tauEval]
    rw [hfun]
    exact analyticAt_const
  | add p q hp hq =>
    have hfun : tauEval L (p + q) = fun w => tauEval L p w + tauEval L q w := by
      ext w
      simp [tauEval]
    rw [hfun]
    exact hp.add hq
  | mul_X p i hp =>
    have hfun : tauEval L (p * MvPolynomial.X i) = fun w =>
        tauEval L p w * (if i = 0 then PeriodPair.weierstrassP L w
          else PeriodPair.weierstrassP L (L.ω₂ / L.ω₁ * w)) := by
      ext w
      simp [tauEval]
    rw [hfun]
    refine hp.mul ?_
    by_cases hi : i = 0
    · have h0 : (fun w : ℂ => if i = 0 then PeriodPair.weierstrassP L w
          else PeriodPair.weierstrassP L (L.ω₂ / L.ω₁ * w)) = PeriodPair.weierstrassP L := by
        ext w
        simp [hi]
      rw [h0]
      exact L.analyticOnNhd_weierstrassP z hz1
    · have h1 : (fun w : ℂ => if i = 0 then PeriodPair.weierstrassP L w
          else PeriodPair.weierstrassP L (L.ω₂ / L.ω₁ * w)) =
          fun w => PeriodPair.weierstrassP L (L.ω₂ / L.ω₁ * w) := by
        ext w
        simp [hi]
      rw [h1]
      exact (L.analyticOnNhd_weierstrassP (L.ω₂ / L.ω₁ * z) hz2).comp
        (analyticAt_const.mul analyticAt_id)

/-- Every half-grid point `halfGridPt L k` has an open neighborhood avoiding poles of both
`℘[L](w)` and `℘[L]((L.ω₂ / L.ω₁) * w)`. -/
lemma halfGridPt_avoid_poles_nhds (L : PeriodPair) (k : ℕ) :
    {w : ℂ | w ∉ L.lattice ∧ L.ω₂ / L.ω₁ * w ∉ L.lattice} ∈ 𝓝 (halfGridPt L k) := by
  have h1 : (↑L.lattice : Set ℂ)ᶜ ∈ 𝓝 (halfGridPt L k) :=
    L.isClosed_lattice.isOpen_compl.mem_nhds (halfGridPt_notMem_lattice L k)
  have hopen2 : IsOpen ((fun w : ℂ => L.ω₂ / L.ω₁ * w) ⁻¹' (↑L.lattice : Set ℂ)ᶜ) :=
    L.isClosed_lattice.isOpen_compl.preimage (continuous_const.mul continuous_id)
  have h2 : ((fun w : ℂ => L.ω₂ / L.ω₁ * w) ⁻¹' (↑L.lattice : Set ℂ)ᶜ) ∈ 𝓝 (halfGridPt L k) :=
    hopen2.mem_nhds (tau_mul_halfGridPt_notMem_lattice L k)
  exact Filter.inter_mem h1 h2

end PeriodicityAndGrid

section JointThetaFactorization

/-- Finite-order factorization of `w ↦ ellipticTheta L ((L.ω₂ / L.ω₁) * w)` at `L.ω₁ / 2`. -/
lemma ellipticTheta_tau_half_period_factorization (L : PeriodPair) :
    ∃ (s₂ : ℕ) (c₂ : ℂ),
      c₂ ≠ 0 ∧
      ∃ g₂ : ℂ → ℂ, Differentiable ℂ g₂ ∧ g₂ (L.ω₁ / 2) = c₂ ∧
        ∀ z, ellipticTheta L (L.ω₂ / L.ω₁ * z) = (z - L.ω₁ / 2) ^ s₂ * g₂ z := by
  let τ : ℂ := L.ω₂ / L.ω₁
  let Θ₂ : ℂ → ℂ := fun z => ellipticTheta L (τ * z)
  have hΘ₂_diff : Differentiable ℂ Θ₂ :=
    (differentiable_ellipticTheta L).comp (differentiable_const τ |>.mul differentiable_id)
  have hΘ₂_an : ∀ z, AnalyticAt ℂ Θ₂ z := fun z =>
    (hΘ₂_diff.differentiableOn.analyticOnNhd isOpen_univ) z (Set.mem_univ z)
  have hτ_ne : τ ≠ 0 := div_ne_zero (omega2_ne_zero L) (omega1_ne_zero L)
  have hΘ₂_ne : ∃ z : ℂ, Θ₂ z ≠ 0 := by
    obtain ⟨w, hw⟩ := exists_ellipticTheta_ne_zero L
    refine ⟨τ⁻¹ * w, ?_⟩
    dsimp [Θ₂]
    rwa [← mul_assoc, mul_inv_cancel₀ hτ_ne, one_mul]
  let z₀ : ℂ := L.ω₁ / 2
  obtain ⟨p, hp⟩ := hΘ₂_an z₀
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hloc : ∀ᶠ z in 𝓝 z₀, Θ₂ z = 0 := hp.locally_zero_iff.mpr hp0
    have han : AnalyticOnNhd ℂ Θ₂ Set.univ :=
      hΘ₂_diff.differentiableOn.analyticOnNhd isOpen_univ
    have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ z₀) hloc
    obtain ⟨w, hw⟩ := hΘ₂_ne
    exact hw (heq (Set.mem_univ w))
  let s₂ : ℕ := p.order
  let g₂ : ℂ → ℂ := (Function.swap dslope z₀)^[s₂] Θ₂
  let c₂ : ℂ := g₂ z₀
  have hc₂_ne : c₂ ≠ 0 := hp.iterate_dslope_fslope_ne_zero hp_ne
  have hg₂_diff : Differentiable ℂ g₂ := fun z =>
    (analyticAt_iterate_dslope Θ₂ z₀ hΘ₂_an s₂ z).differentiableAt
  have hfac : ∀ z, Θ₂ z = (z - z₀) ^ s₂ * g₂ z := fun z => by
    simpa [smul_eq_mul, s₂, g₂] using hp.eq_pow_order_mul_iterate_dslope z
  exact ⟨s₂, c₂, hc₂_ne, g₂, hg₂_diff, rfl, hfac⟩

/-- Joint finite-order factorization of `z ↦ ellipticTheta L z * ellipticTheta L ((L.ω₂ / L.ω₁) * z)`
at `L.ω₁ / 2`. -/
lemma joint_ellipticTheta_half_period_factorization (L : PeriodPair) :
    ∃ (s : ℕ) (c : ℂ),
      c ≠ 0 ∧
      ∃ gθ : ℂ → ℂ, Differentiable ℂ gθ ∧ gθ (L.ω₁ / 2) = c ∧
        ∀ z, ellipticTheta L z * ellipticTheta L (L.ω₂ / L.ω₁ * z) =
          (z - L.ω₁ / 2) ^ s * gθ z := by
  obtain ⟨s₁, c₁, hc₁_ne, g₁, hg₁_diff, hg₁_c, hfac₁⟩ := ellipticTheta_half_period_factorization L
  obtain ⟨s₂, c₂, hc₂_ne, g₂, hg₂_diff, hg₂_c, hfac₂⟩ := ellipticTheta_tau_half_period_factorization L
  refine ⟨s₁ + s₂, c₁ * c₂, mul_ne_zero hc₁_ne hc₂_ne, fun z => g₁ z * g₂ z,
    hg₁_diff.mul hg₂_diff, by simp [hg₁_c, hg₂_c], fun z => ?_⟩
  rw [hfac₁ z, hfac₂ z, pow_add]
  ring

end JointThetaFactorization

section ExtrapolationBound

/-- Periodic extrapolation bound for `tauEval L P` at the half-period `L.ω₁ / 2`. -/
theorem tau_extrapolation_bound (L : PeriodPair) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (n S t₀ : ℕ) (P : MvPolynomial (Fin 2) ℂ),
        P.degreeOf 0 ≤ n → P.degreeOf 1 ≤ n →
        (∀ t < t₀, iteratedDeriv t (tauEval L P) (L.ω₁ / 2) = 0) →
        ∀ R : ℝ, 2 ≤ R → 4 * ((S : ℝ) + 1) * ‖L.ω₁‖ ≤ R →
          ‖iteratedDeriv t₀ (tauEval L P) (L.ω₁ / 2)‖ ≤
            (t₀.factorial : ℝ) * (∑ a ∈ P.support, ‖P.coeff a‖) * A ^ n *
              Real.exp (A * (n : ℝ) * R ^ 2) *
              (3 * ((S : ℝ) + 1) * ‖L.ω₁‖ / R) ^ (t₀ * (S - 1)) := by
  obtain ⟨C₁, C₂, _, hC₂_pos, hgrowth⟩ := ellipticTheta_and_ellipticPsi_growth L
  obtain ⟨s, c, hc_ne, gθ, hgθ_diff, hgθ_c, hfac_θ⟩ :=
    joint_ellipticTheta_half_period_factorization L
  let τ : ℂ := L.ω₂ / L.ω₁
  let C₁' : ℝ := max 1 C₁
  let C₂' : ℝ := C₂ * (1 + ‖τ‖ ^ 2)
  have hC₁'_ge1 : 1 ≤ C₁' := le_max_left 1 C₁
  have hC₂'_pos : 0 < C₂' := by
    have hpos : 0 < 1 + ‖τ‖ ^ 2 := by positivity
    exact mul_pos hC₂_pos hpos
  have hc_norm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  let A : ℝ := max 1 (max (C₁' ^ 4 / ‖c‖ ^ 2) (4 * C₂'))
  refine ⟨A, le_max_left 1 _, ?_⟩
  intro n S t₀ P hdeg0 hdeg1 hvan0 R hR2 hR4
  let G : ℂ → ℂ := fun w => ∑ a ∈ P.support,
    P.coeff a *
      ellipticTheta L w ^ (2 * (n - a 0)) * ellipticPsi L w ^ a 0 *
      ellipticTheta L (τ * w) ^ (2 * (n - a 1)) * ellipticPsi L (τ * w) ^ a 1
  have hG_diff : Differentiable ℂ G := by
    have hθ := differentiable_ellipticTheta L
    have hψ := differentiable_ellipticPsi L
    have hθτ : Differentiable ℂ (fun w => ellipticTheta L (τ * w)) :=
      hθ.comp ((differentiable_const τ).mul differentiable_id)
    have hψτ : Differentiable ℂ (fun w => ellipticPsi L (τ * w)) :=
      hψ.comp ((differentiable_const τ).mul differentiable_id)
    unfold G
    refine Differentiable.fun_sum fun a _ => ?_
    exact ((((differentiable_const (P.coeff a)).mul (hθ.pow _)).mul (hψ.pow _)).mul
      (hθτ.pow _)).mul (hψτ.pow _)
  have htau_eval : ∀ w : ℂ, tauEval L P w = ∑ a ∈ P.support,
      P.coeff a * PeriodPair.weierstrassP L w ^ a 0 *
        PeriodPair.weierstrassP L (τ * w) ^ a 1 := by
    intro w
    dsimp [tauEval, τ]
    rw [MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hprod : (∏ i ∈ a.support,
        (fun i : Fin 2 => if i = 0 then PeriodPair.weierstrassP L w
          else PeriodPair.weierstrassP L (L.ω₂ / L.ω₁ * w)) i ^ a i) =
        PeriodPair.weierstrassP L w ^ a 0 *
          PeriodPair.weierstrassP L (L.ω₂ / L.ω₁ * w) ^ a 1 := by
      have hsub := Finsupp.prod_of_support_subset a (Finset.subset_univ a.support)
        (fun i k => (if i = 0 then PeriodPair.weierstrassP L w
          else PeriodPair.weierstrassP L (L.ω₂ / L.ω₁ * w)) ^ k)
        (fun _ _ => pow_zero _)
      change a.prod (fun i k => (if i = 0 then PeriodPair.weierstrassP L w
        else PeriodPair.weierstrassP L (L.ω₂ / L.ω₁ * w)) ^ k) = _
      rw [hsub, Fin.prod_univ_two]
      simp
    rw [hprod, mul_assoc]
  have hG_eq : ∀ z : ℂ, z ∉ L.lattice → τ * z ∉ L.lattice →
      G z = (ellipticTheta L z * ellipticTheta L (τ * z)) ^ (2 * n) * tauEval L P z := by
    intro z hz1 hz2
    rw [htau_eval z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha0 : a 0 ≤ n := (MvPolynomial.monomial_le_degreeOf 0 ha).trans hdeg0
    have ha1 : a 1 ≤ n := (MvPolynomial.monomial_le_degreeOf 1 ha).trans hdeg1
    rw [ellipticPsi_of_notMem_lattice L hz1, ellipticPsi_of_notMem_lattice L hz2,
      mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    have hexp0 : 2 * (n - a 0) + 2 * a 0 = 2 * n := by omega
    have hexp1 : 2 * (n - a 1) + 2 * a 1 = 2 * n := by omega
    calc P.coeff a * ellipticTheta L z ^ (2 * (n - a 0)) *
          (ellipticTheta L z ^ (2 * a 0) * PeriodPair.weierstrassP L z ^ a 0) *
          ellipticTheta L (τ * z) ^ (2 * (n - a 1)) *
          (ellipticTheta L (τ * z) ^ (2 * a 1) * PeriodPair.weierstrassP L (τ * z) ^ a 1)
        = P.coeff a *
            (ellipticTheta L z ^ (2 * (n - a 0)) * ellipticTheta L z ^ (2 * a 0)) *
            (ellipticTheta L (τ * z) ^ (2 * (n - a 1)) * ellipticTheta L (τ * z) ^ (2 * a 1)) *
            (PeriodPair.weierstrassP L z ^ a 0 * PeriodPair.weierstrassP L (τ * z) ^ a 1) := by
          ring
      _ = P.coeff a * ellipticTheta L z ^ (2 * n) * ellipticTheta L (τ * z) ^ (2 * n) *
            (PeriodPair.weierstrassP L z ^ a 0 * PeriodPair.weierstrassP L (τ * z) ^ a 1) := by
          rw [← pow_add, hexp0, ← pow_add, hexp1]
      _ = (ellipticTheta L z * ellipticTheta L (τ * z)) ^ (2 * n) *
            (P.coeff a * PeriodPair.weierstrassP L z ^ a 0 *
              PeriodPair.weierstrassP L (τ * z) ^ a 1) := by
          rw [mul_pow]
          ring
  let B : ℝ := (∑ a ∈ P.support, ‖P.coeff a‖) *
    (C₁' ^ 4) ^ n * Real.exp (4 * C₂' * (n : ℝ) * R ^ 2)
  have hB_nonneg : 0 ≤ B := by
    have hsum_nn : 0 ≤ ∑ a ∈ P.support, ‖P.coeff a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    positivity
  have hG_circle : ∀ w : ℂ, ‖w‖ = R → ‖G w‖ ≤ B := by
    intro w hw
    let M_gr : ℝ := C₁' * Real.exp (C₂' * R ^ 2)
    have hM_gr_ge1 : 1 ≤ M_gr := by
      have hexp_ge1 : 1 ≤ Real.exp (C₂' * R ^ 2) := Real.one_le_exp (by positivity)
      exact one_le_mul_of_one_le_of_one_le hC₁'_ge1 hexp_ge1
    have hC₁_le : C₁ ≤ C₁' := le_max_right 1 C₁
    have hw_exp : C₂ * ‖w‖ ^ 2 ≤ C₂' * R ^ 2 := by
      rw [hw]
      dsimp [C₂']
      have hle : (1 : ℝ) ≤ 1 + ‖τ‖ ^ 2 := by linarith [sq_nonneg ‖τ‖]
      calc C₂ * R ^ 2 = C₂ * 1 * R ^ 2 := by ring
        _ ≤ C₂ * (1 + ‖τ‖ ^ 2) * R ^ 2 := by gcongr
    have hτw_exp : C₂ * ‖τ * w‖ ^ 2 ≤ C₂' * R ^ 2 := by
      rw [norm_mul, hw]
      dsimp [C₂']
      have hle : ‖τ‖ ^ 2 ≤ 1 + ‖τ‖ ^ 2 := by linarith
      calc C₂ * (‖τ‖ * R) ^ 2 = C₂ * ‖τ‖ ^ 2 * R ^ 2 := by ring
        _ ≤ C₂ * (1 + ‖τ‖ ^ 2) * R ^ 2 := by gcongr
    have hθ_bd : ‖ellipticTheta L w‖ ≤ M_gr := by
      have hg := (hgrowth w).1
      have hexp : Real.exp (C₂ * ‖w‖ ^ 2) ≤ Real.exp (C₂' * R ^ 2) := Real.exp_le_exp.mpr hw_exp
      exact hg.trans (mul_le_mul hC₁_le hexp (Real.exp_pos _).le (by positivity))
    have hψ_bd : ‖ellipticPsi L w‖ ≤ M_gr := by
      have hg := (hgrowth w).2
      have hexp : Real.exp (C₂ * ‖w‖ ^ 2) ≤ Real.exp (C₂' * R ^ 2) := Real.exp_le_exp.mpr hw_exp
      exact hg.trans (mul_le_mul hC₁_le hexp (Real.exp_pos _).le (by positivity))
    have hθτ_bd : ‖ellipticTheta L (τ * w)‖ ≤ M_gr := by
      have hg := (hgrowth (τ * w)).1
      have hexp : Real.exp (C₂ * ‖τ * w‖ ^ 2) ≤ Real.exp (C₂' * R ^ 2) :=
        Real.exp_le_exp.mpr hτw_exp
      exact hg.trans (mul_le_mul hC₁_le hexp (Real.exp_pos _).le (by positivity))
    have hψτ_bd : ‖ellipticPsi L (τ * w)‖ ≤ M_gr := by
      have hg := (hgrowth (τ * w)).2
      have hexp : Real.exp (C₂ * ‖τ * w‖ ^ 2) ≤ Real.exp (C₂' * R ^ 2) :=
        Real.exp_le_exp.mpr hτw_exp
      exact hg.trans (mul_le_mul hC₁_le hexp (Real.exp_pos _).le (by positivity))
    have hM_gr_pow : M_gr ^ (4 * n) = (C₁' ^ 4) ^ n * Real.exp (4 * C₂' * (n : ℝ) * R ^ 2) := by
      dsimp [M_gr]
      rw [mul_pow, pow_mul C₁' 4 n, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    calc ‖G w‖
        ≤ ∑ a ∈ P.support,
            ‖P.coeff a * ellipticTheta L w ^ (2 * (n - a 0)) * ellipticPsi L w ^ a 0 *
              ellipticTheta L (τ * w) ^ (2 * (n - a 1)) *
              ellipticPsi L (τ * w) ^ a 1‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ P.support,
            ‖P.coeff a‖ * ((C₁' ^ 4) ^ n * Real.exp (4 * C₂' * (n : ℝ) * R ^ 2)) := by
          refine Finset.sum_le_sum fun a ha => ?_
          rw [norm_mul, norm_mul, norm_mul, norm_mul,
            norm_pow, norm_pow, norm_pow, norm_pow]
          have ha0 : a 0 ≤ n := (MvPolynomial.monomial_le_degreeOf 0 ha).trans hdeg0
          have ha1 : a 1 ≤ n := (MvPolynomial.monomial_le_degreeOf 1 ha).trans hdeg1
          have h1 : ‖ellipticTheta L w‖ ^ (2 * (n - a 0)) ≤ M_gr ^ (2 * (n - a 0)) :=
            pow_le_pow_left₀ (norm_nonneg _) hθ_bd _
          have h2 : ‖ellipticPsi L w‖ ^ a 0 ≤ M_gr ^ a 0 :=
            pow_le_pow_left₀ (norm_nonneg _) hψ_bd _
          have h3 : ‖ellipticTheta L (τ * w)‖ ^ (2 * (n - a 1)) ≤ M_gr ^ (2 * (n - a 1)) :=
            pow_le_pow_left₀ (norm_nonneg _) hθτ_bd _
          have h4 : ‖ellipticPsi L (τ * w)‖ ^ a 1 ≤ M_gr ^ a 1 :=
            pow_le_pow_left₀ (norm_nonneg _) hψτ_bd _
          have hexp_le : 2 * (n - a 0) + a 0 + (2 * (n - a 1) + a 1) ≤ 4 * n := by omega
          have htp_le :
              ‖ellipticTheta L w‖ ^ (2 * (n - a 0)) * ‖ellipticPsi L w‖ ^ a 0 *
                ‖ellipticTheta L (τ * w)‖ ^ (2 * (n - a 1)) *
                ‖ellipticPsi L (τ * w)‖ ^ a 1 ≤ M_gr ^ (4 * n) := by
            calc ‖ellipticTheta L w‖ ^ (2 * (n - a 0)) * ‖ellipticPsi L w‖ ^ a 0 *
                  ‖ellipticTheta L (τ * w)‖ ^ (2 * (n - a 1)) *
                  ‖ellipticPsi L (τ * w)‖ ^ a 1
                ≤ M_gr ^ (2 * (n - a 0)) * M_gr ^ a 0 *
                    M_gr ^ (2 * (n - a 1)) * M_gr ^ a 1 := by
                  have h12 : ‖ellipticTheta L w‖ ^ (2 * (n - a 0)) * ‖ellipticPsi L w‖ ^ a 0 ≤
                      M_gr ^ (2 * (n - a 0)) * M_gr ^ a 0 :=
                    mul_le_mul h1 h2 (pow_nonneg (norm_nonneg _) _) (by positivity)
                  have h34 : ‖ellipticTheta L (τ * w)‖ ^ (2 * (n - a 1)) *
                        ‖ellipticPsi L (τ * w)‖ ^ a 1 ≤
                      M_gr ^ (2 * (n - a 1)) * M_gr ^ a 1 :=
                    mul_le_mul h3 h4 (pow_nonneg (norm_nonneg _) _) (by positivity)
                  have h1234 := mul_le_mul h12 h34 (by positivity) (by positivity)
                  simpa [mul_assoc] using h1234
              _ = M_gr ^ (2 * (n - a 0) + a 0 + (2 * (n - a 1) + a 1)) := by
                  rw [← pow_add, ← pow_add, ← pow_add]
                  ring
              _ ≤ M_gr ^ (4 * n) := pow_le_pow_right₀ hM_gr_ge1 hexp_le
          rw [← hM_gr_pow]
          have hnorm_rearr :
              ‖P.coeff a‖ * ‖ellipticTheta L w‖ ^ (2 * (n - a 0)) *
                ‖ellipticPsi L w‖ ^ a 0 *
                ‖ellipticTheta L (τ * w)‖ ^ (2 * (n - a 1)) *
                ‖ellipticPsi L (τ * w)‖ ^ a 1 =
              ‖P.coeff a‖ * (‖ellipticTheta L w‖ ^ (2 * (n - a 0)) *
                ‖ellipticPsi L w‖ ^ a 0 *
                ‖ellipticTheta L (τ * w)‖ ^ (2 * (n - a 1)) *
                ‖ellipticPsi L (τ * w)‖ ^ a 1) := by ring
          rw [hnorm_rearr]
          exact mul_le_mul_of_nonneg_left htp_le (norm_nonneg _)
      _ = B := by
          rw [← Finset.sum_mul]
          dsimp [B]
          ring
  let idxSet : Finset ℕ := insert 0 (Finset.range S)
  let S_pts : Finset ℂ := idxSet.image (halfGridPt L)
  let z₀ : ℂ := halfGridPt L 0
  have hz₀_eq : z₀ = L.ω₁ / 2 := by simp [z₀, halfGridPt]
  let μ : ℂ → ℕ := fun z => if z = z₀ then 2 * n * s + t₀ else t₀
  have hz₀_van : ∀ t < t₀, iteratedDeriv t (tauEval L P) z₀ = 0 := by
    rw [hz₀_eq]
    exact hvan0
  have hz₀_an : AnalyticAt ℂ (tauEval L P) z₀ :=
    analyticAt_tauEval L P (halfGridPt_notMem_lattice L 0)
      (tau_mul_halfGridPt_notMem_lattice L 0)
  obtain ⟨H₀, hH₀_an, htau_eq₀, htau_deriv₀⟩ :=
    analyticAt_eq_sub_pow_mul_of_vanish hz₀_an t₀ hz₀_van
  let W₀ : ℂ → ℂ := fun z => gθ z ^ (2 * n) * H₀ z
  have hW₀_an : AnalyticAt ℂ W₀ z₀ := ((hgθ_diff.analyticAt z₀).pow (2 * n)).mul hH₀_an
  have hW₀_val : W₀ z₀ * (t₀.factorial : ℂ) =
      c ^ (2 * n) * iteratedDeriv t₀ (tauEval L P) z₀ := by
    dsimp [W₀]
    rw [hz₀_eq, hgθ_c, ← hz₀_eq, htau_deriv₀]
    ring
  have hG_loc₀ : G =ᶠ[𝓝 z₀] fun z => (z - z₀) ^ (2 * n * s + t₀) * W₀ z := by
    filter_upwards [halfGridPt_avoid_poles_nhds L 0] with z hz
    rw [hG_eq z hz.1 hz.2, hfac_θ z, ← hz₀_eq, htau_eq₀ z]
    have hpow_s : s * (2 * n) = 2 * n * s := Nat.mul_comm s (2 * n)
    calc ((z - z₀) ^ s * gθ z) ^ (2 * n) * ((z - z₀) ^ t₀ * H₀ z)
        = (z - z₀) ^ (s * (2 * n)) * gθ z ^ (2 * n) * ((z - z₀) ^ t₀ * H₀ z) := by
          rw [mul_pow, ← pow_mul]
      _ = (z - z₀) ^ (2 * n * s + t₀) * (gθ z ^ (2 * n) * H₀ z) := by
          rw [hpow_s, pow_add]
          ring
  have hG_van₀ : ∀ t < 2 * n * s + t₀, iteratedDeriv t G z₀ = 0 := fun t ht => by
    rw [eventuallyEq_iteratedDeriv_eq t hG_loc₀]
    exact iteratedDeriv_sub_pow_mul_eq_zero_of_lt hW₀_an ht
  have hG_lead₀ : iteratedDeriv (2 * n * s + t₀) G z₀ =
      ((2 * n * s + t₀).factorial : ℂ) * W₀ z₀ := by
    rw [eventuallyEq_iteratedDeriv_eq (2 * n * s + t₀) hG_loc₀]
    exact iteratedDeriv_sub_pow_mul_self hW₀_an (2 * n * s + t₀)
  have hS_zero : ∀ z ∈ S_pts, ∀ t < μ z, iteratedDeriv t G z = 0 := by
    intro z hz t ht
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
    by_cases hk0 : k = 0
    · subst hk0
      have hz_eq : halfGridPt L 0 = z₀ := rfl
      have hμ : μ (halfGridPt L 0) = 2 * n * s + t₀ := by simp [μ, hz_eq]
      rw [hμ] at ht
      exact hG_van₀ t ht
    · have hzne : halfGridPt L k ≠ z₀ := fun h => hk0 (halfGridPt_injective L h)
      have hμ : μ (halfGridPt L k) = t₀ := by simp [μ, hzne]
      rw [hμ] at ht
      have hvan_k : ∀ j < t₀, iteratedDeriv j (tauEval L P) (halfGridPt L k) = 0 := by
        intro j hj
        dsimp [halfGridPt]
        rw [iteratedDeriv_tauEval_add_nat_mul_omega1 L P j (L.ω₁ / 2) k]
        exact hvan0 j hj
      have hk_an : AnalyticAt ℂ (tauEval L P) (halfGridPt L k) :=
        analyticAt_tauEval L P (halfGridPt_notMem_lattice L k)
          (tau_mul_halfGridPt_notMem_lattice L k)
      obtain ⟨Hk, hHk_an, htau_eqk, _⟩ :=
        analyticAt_eq_sub_pow_mul_of_vanish hk_an t₀ hvan_k
      let Wk : ℂ → ℂ := fun w =>
        (ellipticTheta L w * ellipticTheta L (τ * w)) ^ (2 * n) * Hk w
      have hWk_an : AnalyticAt ℂ Wk (halfGridPt L k) := by
        have hθ_an : AnalyticAt ℂ (ellipticTheta L) (halfGridPt L k) :=
          analyticAt_ellipticTheta L (halfGridPt L k)
        have hθτ_an : AnalyticAt ℂ (fun w => ellipticTheta L (τ * w)) (halfGridPt L k) :=
          (analyticAt_ellipticTheta L (τ * halfGridPt L k)).comp
            (analyticAt_const.mul analyticAt_id)
        exact ((hθ_an.mul hθτ_an).pow (2 * n)).mul hHk_an
      have hG_lock : G =ᶠ[𝓝 (halfGridPt L k)]
          fun w => (w - halfGridPt L k) ^ t₀ * Wk w := by
        filter_upwards [halfGridPt_avoid_poles_nhds L k] with w hw
        rw [hG_eq w hw.1 hw.2, htau_eqk w]
        dsimp [Wk]
        ring
      rw [eventuallyEq_iteratedDeriv_eq t hG_lock]
      exact iteratedDeriv_sub_pow_mul_eq_zero_of_lt hWk_an ht
  let r : ℝ := ((S : ℝ) + 1) * ‖L.ω₁‖
  have hr_nn : 0 ≤ r := by
    have : (0 : ℝ) ≤ (S : ℝ) + 1 := by positivity
    exact mul_nonneg this (norm_nonneg _)
  have hr_lt_R : r < R := by
    dsimp [r] at *
    linarith
  have hS_norm : ∀ z ∈ S_pts, ‖z‖ ≤ r := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    have hk_le : (k : ℝ) ≤ (S : ℝ) := by
      rcases Finset.mem_insert.mp hk with rfl | h_rng
      · exact Nat.cast_nonneg S
      · exact (Nat.cast_lt.mpr (Finset.mem_range.mp h_rng)).le
    have hhalf : ‖L.ω₁ / 2‖ = ‖L.ω₁‖ / 2 := by simp
    calc ‖halfGridPt L k‖
        = ‖L.ω₁ / 2 + (k : ℂ) * L.ω₁‖ := rfl
      _ ≤ ‖L.ω₁ / 2‖ + ‖(k : ℂ) * L.ω₁‖ := norm_add_le _ _
      _ = ‖L.ω₁‖ / 2 + (k : ℝ) * ‖L.ω₁‖ := by rw [hhalf, norm_mul, Complex.norm_natCast]
      _ = ((k : ℝ) + 1 / 2) * ‖L.ω₁‖ := by ring
      _ ≤ ((S : ℝ) + 1) * ‖L.ω₁‖ := by
          gcongr
          linarith
  have hz₀_mem : z₀ ∈ S_pts :=
    Finset.mem_image.mpr ⟨0, Finset.mem_insert_self 0 _, rfl⟩
  have hsch := schwarz_mult_iteratedDeriv_bound G hG_diff S_pts μ r R B hr_nn hr_lt_R
    hS_norm hS_zero hG_circle z₀ hz₀_mem
  have hμ_z₀ : μ z₀ = 2 * n * s + t₀ := by simp [μ]
  have hlink :
      ((2 * n * s + t₀).factorial : ℝ) * ‖c‖ ^ (2 * n) *
          ‖iteratedDeriv t₀ (tauEval L P) z₀‖ =
        (t₀.factorial : ℝ) * ‖iteratedDeriv (μ z₀) G z₀‖ := by
    have hC : ((2 * n * s + t₀).factorial : ℂ) * c ^ (2 * n) *
          iteratedDeriv t₀ (tauEval L P) z₀ =
        (t₀.factorial : ℂ) * iteratedDeriv (μ z₀) G z₀ := by
      rw [hμ_z₀, hG_lead₀, mul_assoc, ← hW₀_val]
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
  have hsum_erase_ge : t₀ * (S - 1) ≤ ∑ x ∈ S_pts.erase z₀, μ x := by
    have hcard_ge : S - 1 ≤ (S_pts.erase z₀).card := by
      have hinj : (S_pts.erase z₀).card = S_pts.card - 1 := Finset.card_erase_of_mem hz₀_mem
      have hS_pts_card : S_pts.card = idxSet.card :=
        Finset.card_image_of_injective idxSet (halfGridPt_injective L)
      have hidx_card : S ≤ idxSet.card := by
        calc S = (Finset.range S).card := (Finset.card_range S).symm
          _ ≤ idxSet.card := Finset.card_le_card (Finset.subset_insert 0 _)
      omega
    have hterm_ge : ∀ x ∈ S_pts.erase z₀, t₀ ≤ μ x := by
      intro x hx
      have hne : x ≠ z₀ := (Finset.mem_erase.mp hx).1
      simp [μ, hne]
    calc t₀ * (S - 1)
        ≤ t₀ * (S_pts.erase z₀).card := Nat.mul_le_mul_left t₀ hcard_ge
      _ = ∑ _x ∈ S_pts.erase z₀, t₀ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ S_pts.erase z₀, μ x := Finset.sum_le_sum hterm_ge
  have hpow_quot :
      (2 * r) ^ (∑ x ∈ S_pts.erase z₀, μ x) / (R - r) ^ (∑ x ∈ S_pts, μ x) ≤
        (3 * r / R) ^ (t₀ * (S - 1)) := by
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
      _ ≤ (3 * r / R) ^ (t₀ * (S - 1)) :=
            pow_le_pow_of_le_one (by positivity) hratio_le1 hsum_erase_ge
  have hfac_pos : (0 : ℝ) < ((2 * n * s + t₀).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hc_pow_pos : (0 : ℝ) < ‖c‖ ^ (2 * n) := pow_pos hc_norm_pos (2 * n)
  have hmul_sch :
      ((2 * n * s + t₀).factorial : ℝ) * ‖c‖ ^ (2 * n) *
          ‖iteratedDeriv t₀ (tauEval L P) z₀‖ ≤
        ((2 * n * s + t₀).factorial : ℝ) * (t₀.factorial : ℝ) * B *
          (3 * r / R) ^ (t₀ * (S - 1)) := by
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
      _ ≤ (t₀.factorial : ℝ) *
            (((μ z₀).factorial : ℝ) * B * (3 * r / R) ^ (t₀ * (S - 1))) := by
          gcongr
      _ = ((2 * n * s + t₀).factorial : ℝ) * (t₀.factorial : ℝ) * B *
            (3 * r / R) ^ (t₀ * (S - 1)) := by
          rw [hμ_z₀]
          ring
  have hcancel : ‖c‖ ^ (2 * n) * ‖iteratedDeriv t₀ (tauEval L P) z₀‖ ≤
      (t₀.factorial : ℝ) * B * (3 * r / R) ^ (t₀ * (S - 1)) := by
    have h1 : ((2 * n * s + t₀).factorial : ℝ) *
          (‖c‖ ^ (2 * n) * ‖iteratedDeriv t₀ (tauEval L P) z₀‖) ≤
        ((2 * n * s + t₀).factorial : ℝ) *
          ((t₀.factorial : ℝ) * B * (3 * r / R) ^ (t₀ * (S - 1))) := by
      linarith
    exact le_of_mul_le_mul_left h1 hfac_pos
  have hB_div : B / ‖c‖ ^ (2 * n) ≤ (∑ a ∈ P.support, ‖P.coeff a‖) *
      A ^ n * Real.exp (A * (n : ℝ) * R ^ 2) := by
    have hA1 : C₁' ^ 4 / ‖c‖ ^ 2 ≤ A := (le_max_left _ _).trans (le_max_right 1 _)
    have hA2 : 4 * C₂' ≤ A := (le_max_right _ _).trans (le_max_right 1 _)
    have hpow_A : (C₁' ^ 4) ^ n / ‖c‖ ^ (2 * n) ≤ A ^ n := by
      rw [pow_mul ‖c‖ 2 n, ← div_pow]
      exact pow_le_pow_left₀ (by positivity) hA1 n
    have hexp_A : Real.exp (4 * C₂' * (n : ℝ) * R ^ 2) ≤ Real.exp (A * (n : ℝ) * R ^ 2) := by
      rw [Real.exp_le_exp]
      have hnn : 0 ≤ (n : ℝ) * R ^ 2 := by positivity
      nlinarith
    dsimp [B]
    calc (∑ a ∈ P.support, ‖P.coeff a‖) * (C₁' ^ 4) ^ n *
            Real.exp (4 * C₂' * (n : ℝ) * R ^ 2) / ‖c‖ ^ (2 * n)
        = (∑ a ∈ P.support, ‖P.coeff a‖) *
            ((C₁' ^ 4) ^ n / ‖c‖ ^ (2 * n)) * Real.exp (4 * C₂' * (n : ℝ) * R ^ 2) := by ring
      _ ≤ (∑ a ∈ P.support, ‖P.coeff a‖) *
            A ^ n * Real.exp (A * (n : ℝ) * R ^ 2) := by gcongr
  have hdiv : ‖iteratedDeriv t₀ (tauEval L P) z₀‖ ≤
      (t₀.factorial : ℝ) * (B / ‖c‖ ^ (2 * n)) * (3 * r / R) ^ (t₀ * (S - 1)) := by
    rw [← le_div_iff₀' hc_pow_pos] at hcancel
    refine hcancel.trans_eq ?_
    ring
  rw [← hz₀_eq]
  calc ‖iteratedDeriv t₀ (tauEval L P) z₀‖
      ≤ (t₀.factorial : ℝ) * (B / ‖c‖ ^ (2 * n)) * (3 * r / R) ^ (t₀ * (S - 1)) := hdiv
    _ ≤ (t₀.factorial : ℝ) * ((∑ a ∈ P.support, ‖P.coeff a‖) *
          A ^ n * Real.exp (A * (n : ℝ) * R ^ 2)) *
          (3 * r / R) ^ (t₀ * (S - 1)) := by gcongr
    _ = (t₀.factorial : ℝ) * (∑ a ∈ P.support, ‖P.coeff a‖) * A ^ n *
          Real.exp (A * (n : ℝ) * R ^ 2) *
          (3 * ((S : ℝ) + 1) * ‖L.ω₁‖ / R) ^ (t₀ * (S - 1)) := by
        dsimp [r]
        ring

end ExtrapolationBound

section O3Controls

/-- O3 non-vanishing control: the second derivative of `tauEval L (X₀ - C (℘[L](ω₁ / 2)))` at
`L.ω₁ / 2` does not vanish. -/
theorem o3_tauEval_second_deriv_ne_zero (L : PeriodPair) :
    iteratedDeriv 2 (tauEval L (MvPolynomial.X 0 - MvPolynomial.C (PeriodPair.weierstrassP L (L.ω₁ / 2)))) (L.ω₁ / 2) ≠ 0 := by
  let P : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.X 0 - MvPolynomial.C (PeriodPair.weierstrassP L (L.ω₁ / 2))
  have hfun : tauEval L P =
      fun w => PeriodPair.weierstrassP L w - PeriodPair.weierstrassP L (L.ω₁ / 2) := by
    ext w
    simp [tauEval, P]
  have hnhds : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 (L.ω₁ / 2) :=
    L.isClosed_lattice.isOpen_compl.mem_nhds L.ω₁_div_two_notMem_lattice
  have h1 : deriv (tauEval L P) =ᶠ[𝓝 (L.ω₁ / 2)] PeriodPair.derivWeierstrassP L := by
    rw [hfun]
    filter_upwards [hnhds] with w hw
    exact ((hasDerivAt_weierstrassP L hw).sub_const _).deriv
  change iteratedDeriv 2 (tauEval L P) (L.ω₁ / 2) ≠ 0
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1.deriv_eq,
    (hasDerivAt_derivWeierstrassP L (L.ω₁ / 2) L.ω₁_div_two_notMem_lattice).deriv]
  exact weierstrassP_second_deriv_half_omega1_ne_zero L

end O3Controls

end

end PiTower.Staging.W20A3TauExtrapolationBound
