import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8EllipticMultiplicitySchwarz
import PiTower.Verified.Round8SchneiderEllipticFoundation

/-
# Meromorphic Order Extrapolation Bound

Formalizes finite-set exact-order factorization for nonzero entire functions,
the general meromorphic order extrapolation inequality via multiplicity Schwarz bounds,
and O3 necessity and zero-order controls.
-/

namespace PiTower.Round8MeromorphicExtrapolation

open Complex Real Filter Topology
open PiTower.Round8SchneiderEllipticFoundation
open PiTower.Round8EllipticMultiplicitySchwarz

section FinsetFactorization

/-- Extract the exact finite vanishing order of a nonzero entire function at a point `c`. -/
private lemma exists_entire_factor_exact_at_point {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∃ z : ℂ, f z ≠ 0) (c : ℂ) :
    ∃ (k : ℕ) (g : ℂ → ℂ),
      Differentiable ℂ g ∧ g c ≠ 0 ∧ ∀ z : ℂ, f z = (z - c) ^ k * g z := by
  have hf_an : ∀ z : ℂ, AnalyticAt ℂ f z := fun z =>
    (hf.differentiableOn.analyticOnNhd isOpen_univ) z (Set.mem_univ z)
  obtain ⟨p, hp⟩ := hf_an c
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hloc : ∀ᶠ z in 𝓝 c, f z = 0 := hp.locally_zero_iff.mpr hp0
    have han : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
    have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ c) hloc
    obtain ⟨w, hw⟩ := hne
    exact hw (heq (Set.mem_univ w))
  let k : ℕ := p.order
  let g : ℂ → ℂ := (Function.swap dslope c)^[k] f
  have hgc_ne : g c ≠ 0 := hp.iterate_dslope_fslope_ne_zero hp_ne
  have hg_diff : Differentiable ℂ g := fun z =>
    (analyticAt_iterate_dslope f c hf_an k z).differentiableAt
  have hfac : ∀ z : ℂ, f z = (z - c) ^ k * g z := fun z => by
    simpa [smul_eq_mul, k, g] using hp.eq_pow_order_mul_iterate_dslope z
  exact ⟨k, g, hg_diff, hgc_ne, hfac⟩

/-- Factor out the exact vanishing orders of a nonzero entire function on any finite set. -/
theorem exists_entire_factorization_at_finset :
    ∀ Θ : ℂ → ℂ, Differentiable ℂ Θ → (∃ z : ℂ, Θ z ≠ 0) →
      ∀ pts : Finset ℂ, ∃ (s : ℂ → ℕ) (g : ℂ → ℂ),
        Differentiable ℂ g ∧ (∀ c ∈ pts, g c ≠ 0) ∧
        ∀ z : ℂ, Θ z = (∏ c ∈ pts, (z - c) ^ s c) * g z := by
  classical
  intro Θ hΘ hΘ_ne pts
  induction pts using Finset.induction with
  | empty =>
    refine ⟨fun _ => 0, Θ, hΘ, fun c hc => ?_, fun z => by simp⟩
    simp at hc
  | insert a t ha ih =>
    obtain ⟨s₀, g₀, hg₀_diff, hg₀_ne, hg₀_eq⟩ := ih
    have hg₀_exists_ne : ∃ z : ℂ, g₀ z ≠ 0 := by
      obtain ⟨w, hw⟩ := hΘ_ne
      refine ⟨w, fun h0 => hw ?_⟩
      rw [hg₀_eq w, h0, mul_zero]
    obtain ⟨k, g, hg_diff, hga_ne, hfac⟩ :=
      exists_entire_factor_exact_at_point hg₀_diff hg₀_exists_ne a
    let s : ℂ → ℕ := fun c => if c = a then k else s₀ c
    refine ⟨s, g, hg_diff, ?_, ?_⟩
    · intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hct
      · exact hga_ne
      · have hg₀_c : g₀ c ≠ 0 := hg₀_ne c hct
        intro hgc
        apply hg₀_c
        rw [hfac c, hgc, mul_zero]
    · intro z
      have hprod_t : ∏ c ∈ t, (z - c) ^ s c = ∏ c ∈ t, (z - c) ^ s₀ c := by
        refine Finset.prod_congr rfl fun c hct => ?_
        have hne : c ≠ a := fun hca => ha (hca ▸ hct)
        simp [s, hne]
      rw [Finset.prod_insert ha, hprod_t]
      simp only [s, ↓reduceIte]
      rw [hg₀_eq z, hfac z]
      ring

end FinsetFactorization

section MeromorphicExtrapolation

/-- Analyticity of a bivariate polynomial evaluation in two locally analytic functions. -/
private lemma analyticAt_mvPoly_eval {f₀ f₁ : ℂ → ℂ} {z : ℂ}
    (hf₀ : AnalyticAt ℂ f₀ z) (hf₁ : AnalyticAt ℂ f₁ z) (P : MvPolynomial (Fin 2) ℂ) :
    AnalyticAt ℂ (fun w => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f₀ w else f₁ w) P) z := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hfun : (fun w => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f₀ w else f₁ w)
        (MvPolynomial.C c)) = fun _ => c := by
      ext w
      simp
    rw [hfun]
    exact analyticAt_const
  | add p q hp hq =>
    have hfun : (fun w => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f₀ w else f₁ w)
        (p + q)) = fun w =>
        MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f₀ w else f₁ w) p +
          MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f₀ w else f₁ w) q := by
      ext w
      simp
    rw [hfun]
    exact hp.add hq
  | mul_X p i hp =>
    have hfun : (fun w => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f₀ w else f₁ w)
        (p * MvPolynomial.X i)) = fun w =>
        MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f₀ w else f₁ w) p *
          (if i = 0 then f₀ w else f₁ w) := by
      ext w
      simp
    rw [hfun]
    refine hp.mul ?_
    by_cases hi : i = 0
    · have h0 : (fun w : ℂ => if i = 0 then f₀ w else f₁ w) = f₀ := by
        ext w
        simp [hi]
      rw [h0]
      exact hf₀
    · have h1 : (fun w : ℂ => if i = 0 then f₀ w else f₁ w) = f₁ := by
        ext w
        simp [hi]
      rw [h1]
      exact hf₁

/-- Extrapolation inequality for two meromorphic functions of finite order, from the Schwarz lemma
with multiplicities. -/
theorem meromorphic_order_extrapolation_bound :
    ∀ (ρ S : ℕ), 1 ≤ ρ → 1 ≤ S →
      ∀ (f₀ f₁ Θ Ψ₀ Ψ₁ : ℂ → ℂ) (U : Set ℂ),
        IsOpen U → Differentiable ℂ Θ → Differentiable ℂ Ψ₀ → Differentiable ℂ Ψ₁ →
        (∃ z : ℂ, Θ z ≠ 0) →
        (∀ z ∈ U, AnalyticAt ℂ f₀ z ∧ AnalyticAt ℂ f₁ z ∧ Ψ₀ z = Θ z * f₀ z ∧ Ψ₁ z = Θ z * f₁ z) →
        (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ z : ℂ,
          ‖Θ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ ρ) ∧
          ‖Ψ₀ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ ρ) ∧
          ‖Ψ₁ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ ρ)) →
        ∀ w : Fin S → ℂ, Function.Injective w → (∀ r : Fin S, w r ∈ U) →
        ∃ A w_max : ℝ, 1 ≤ A ∧ 0 < w_max ∧
          ∀ (n t₀ : ℕ) (r₀ : Fin S) (P : MvPolynomial (Fin 2) ℂ),
            P.degreeOf 0 ≤ n → P.degreeOf 1 ≤ n →
            (∀ r : Fin S, ∀ t < t₀,
              iteratedDeriv t (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f₀ z else f₁ z) P) (w r) = 0) →
            ∀ R : ℝ, 2 ≤ R → 4 * w_max ≤ R →
            ‖iteratedDeriv t₀ (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f₀ z else f₁ z) P) (w r₀)‖ ≤
              (t₀.factorial : ℝ) * (∑ a ∈ P.support, ‖P.coeff a‖) * A ^ n *
              Real.exp (A * (n : ℝ) * R ^ ρ) * (3 * w_max / R) ^ (t₀ * (S - 1)) := by
  intro ρ S _ _ f₀ f₁ Θ Ψ₀ Ψ₁ U hU_open hΘ hΨ₀ hΨ₁ hΘ_ne hU_an hgrowth_ex w hw_inj hwU
  obtain ⟨C₁, C₂, _, hC₂_pos, hgrowth⟩ := hgrowth_ex
  let pts : Finset ℂ := Finset.univ.image w
  have hw_mem : ∀ r : Fin S, w r ∈ pts := fun r =>
    Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
  let w_max : ℝ := 1 + ∑ r : Fin S, ‖w r‖
  have hw_max_ge1 : 1 ≤ w_max := by
    have hsum : 0 ≤ ∑ r : Fin S, ‖w r‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    dsimp [w_max]
    linarith
  have hw_max_pos : 0 < w_max := lt_of_lt_of_le zero_lt_one hw_max_ge1
  have hw_max_nn : 0 ≤ w_max := hw_max_pos.le
  have hpts_norm : ∀ c ∈ pts, ‖c‖ ≤ w_max := by
    intro c hc
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hc
    have hle : ‖w r‖ ≤ ∑ q : Fin S, ‖w q‖ :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ r)
    dsimp [w_max]
    linarith
  obtain ⟨s, g, hg_diff, hg_ne, hΘ_fac⟩ := exists_entire_factorization_at_finset Θ hΘ hΘ_ne pts
  let cofFun : Fin S → ℂ → ℂ := fun r z => (∏ c ∈ pts.erase (w r), (z - c) ^ s c) * g z
  let cofVal : Fin S → ℂ := fun r => cofFun r (w r)
  have hcof_diff : ∀ r : Fin S, Differentiable ℂ (cofFun r) := by
    intro r
    unfold cofFun
    fun_prop
  have hΘ_split : ∀ (r : Fin S) (z : ℂ), Θ z = (z - w r) ^ s (w r) * cofFun r z := by
    intro r z
    rw [hΘ_fac z, ← Finset.mul_prod_erase pts (fun c => (z - c) ^ s c) (hw_mem r)]
    dsimp [cofFun]
    ring
  have hcof_ne : ∀ r : Fin S, cofVal r ≠ 0 := by
    intro r
    dsimp [cofVal, cofFun]
    refine mul_ne_zero ?_ (hg_ne (w r) (hw_mem r))
    refine Finset.prod_ne_zero_iff.mpr fun c hc => ?_
    exact pow_ne_zero _ (sub_ne_zero.mpr (Finset.mem_erase.mp hc).1.symm)
  have hcof_pos : ∀ r : Fin S, 0 < ‖cofVal r‖ := fun r => norm_pos_iff.mpr (hcof_ne r)
  let C₁' : ℝ := max 1 C₁
  have hC₁'_ge1 : 1 ≤ C₁' := le_max_left 1 C₁
  have hC₁_le : C₁ ≤ C₁' := le_max_right 1 C₁
  let invCofSum : ℝ := ∑ r : Fin S, ‖cofVal r‖⁻¹ ^ 2
  have hinv_le : ∀ r : Fin S, ‖cofVal r‖⁻¹ ^ 2 ≤ invCofSum := fun r => by
    dsimp only [invCofSum]
    exact Finset.single_le_sum (f := fun q : Fin S => ‖cofVal q‖⁻¹ ^ 2)
      (fun q _ => sq_nonneg (‖cofVal q‖⁻¹)) (Finset.mem_univ r)
  let A : ℝ := max 1 (max (C₁' ^ 2 * invCofSum) (2 * C₂))
  refine ⟨A, w_max, le_max_left 1 _, hw_max_pos, ?_⟩
  intro n t₀ r₀ P hdeg0 hdeg1 hvan R hR2 hR4
  let F : ℂ → ℂ := fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f₀ z else f₁ z) P
  let G : ℂ → ℂ := fun z =>
    ∑ a ∈ P.support, P.coeff a * Θ z ^ (2 * n - a 0 - a 1) * Ψ₀ z ^ a 0 * Ψ₁ z ^ a 1
  have hG_diff : Differentiable ℂ G := by
    unfold G
    refine Differentiable.fun_sum fun a _ => ?_
    exact (((differentiable_const (P.coeff a)).mul (hΘ.pow _)).mul (hΨ₀.pow _)).mul (hΨ₁.pow _)
  have hF_eval : ∀ z : ℂ, F z = ∑ a ∈ P.support, P.coeff a * f₀ z ^ a 0 * f₁ z ^ a 1 := by
    intro z
    dsimp [F]
    rw [MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hprod : (∏ i ∈ a.support,
        (fun j : Fin 2 => if j = 0 then f₀ z else f₁ z) i ^ a i) =
        f₀ z ^ a 0 * f₁ z ^ a 1 := by
      have hsub := Finsupp.prod_of_support_subset a (Finset.subset_univ a.support)
        (fun i k => (if i = 0 then f₀ z else f₁ z) ^ k)
        (fun _ _ => pow_zero _)
      change a.prod (fun i k => (if i = 0 then f₀ z else f₁ z) ^ k) = _
      rw [hsub, Fin.prod_univ_two]
      simp
    rw [hprod, mul_assoc]
  have hG_eq : ∀ z ∈ U, G z = Θ z ^ (2 * n) * F z := by
    intro z hzU
    obtain ⟨_, _, hΨ₀_eq, hΨ₁_eq⟩ := hU_an z hzU
    rw [hF_eval z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha0 : a 0 ≤ n := (MvPolynomial.monomial_le_degreeOf 0 ha).trans hdeg0
    have ha1 : a 1 ≤ n := (MvPolynomial.monomial_le_degreeOf 1 ha).trans hdeg1
    have hexp : 2 * n - a 0 - a 1 + a 0 + a 1 = 2 * n := by omega
    rw [hΨ₀_eq, hΨ₁_eq, mul_pow, mul_pow]
    calc P.coeff a * Θ z ^ (2 * n - a 0 - a 1) * (Θ z ^ a 0 * f₀ z ^ a 0) *
          (Θ z ^ a 1 * f₁ z ^ a 1)
        = P.coeff a * (Θ z ^ (2 * n - a 0 - a 1) * Θ z ^ a 0 * Θ z ^ a 1) *
            (f₀ z ^ a 0 * f₁ z ^ a 1) := by ring
      _ = P.coeff a * Θ z ^ (2 * n) * (f₀ z ^ a 0 * f₁ z ^ a 1) := by
          rw [← pow_add, ← pow_add, hexp]
      _ = Θ z ^ (2 * n) * (P.coeff a * f₀ z ^ a 0 * f₁ z ^ a 1) := by ring
  let B : ℝ := (∑ a ∈ P.support, ‖P.coeff a‖) * (C₁' ^ 2) ^ n *
    Real.exp (2 * C₂ * (n : ℝ) * R ^ ρ)
  have hG_circle : ∀ z : ℂ, ‖z‖ = R → ‖G z‖ ≤ B := by
    intro z hz
    let M_gr : ℝ := C₁' * Real.exp (C₂ * R ^ ρ)
    have hM_gr_nn : 0 ≤ M_gr := mul_nonneg (by linarith) (Real.exp_pos _).le
    have hΘ_bd : ‖Θ z‖ ≤ M_gr := by
      have hg := (hgrowth z).1
      rw [hz] at hg
      exact hg.trans (mul_le_mul_of_nonneg_right hC₁_le (Real.exp_pos _).le)
    have hΨ₀_bd : ‖Ψ₀ z‖ ≤ M_gr := by
      have hg := (hgrowth z).2.1
      rw [hz] at hg
      exact hg.trans (mul_le_mul_of_nonneg_right hC₁_le (Real.exp_pos _).le)
    have hΨ₁_bd : ‖Ψ₁ z‖ ≤ M_gr := by
      have hg := (hgrowth z).2.2
      rw [hz] at hg
      exact hg.trans (mul_le_mul_of_nonneg_right hC₁_le (Real.exp_pos _).le)
    have hM_gr_pow : M_gr ^ (2 * n) = (C₁' ^ 2) ^ n * Real.exp (2 * C₂ * (n : ℝ) * R ^ ρ) := by
      dsimp [M_gr]
      rw [mul_pow, pow_mul C₁' 2 n, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    calc ‖G z‖
        ≤ ∑ a ∈ P.support,
            ‖P.coeff a * Θ z ^ (2 * n - a 0 - a 1) * Ψ₀ z ^ a 0 * Ψ₁ z ^ a 1‖ :=
          norm_sum_le _ _
      _ ≤ ∑ a ∈ P.support,
            ‖P.coeff a‖ * ((C₁' ^ 2) ^ n * Real.exp (2 * C₂ * (n : ℝ) * R ^ ρ)) := by
          refine Finset.sum_le_sum fun a ha => ?_
          rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
          have ha0 : a 0 ≤ n := (MvPolynomial.monomial_le_degreeOf 0 ha).trans hdeg0
          have ha1 : a 1 ≤ n := (MvPolynomial.monomial_le_degreeOf 1 ha).trans hdeg1
          have hexp : 2 * n - a 0 - a 1 + a 0 + a 1 = 2 * n := by omega
          have h1 : ‖Θ z‖ ^ (2 * n - a 0 - a 1) ≤ M_gr ^ (2 * n - a 0 - a 1) :=
            pow_le_pow_left₀ (norm_nonneg _) hΘ_bd _
          have h2 : ‖Ψ₀ z‖ ^ a 0 ≤ M_gr ^ a 0 :=
            pow_le_pow_left₀ (norm_nonneg _) hΨ₀_bd _
          have h3 : ‖Ψ₁ z‖ ^ a 1 ≤ M_gr ^ a 1 :=
            pow_le_pow_left₀ (norm_nonneg _) hΨ₁_bd _
          have htp_le : ‖Θ z‖ ^ (2 * n - a 0 - a 1) * ‖Ψ₀ z‖ ^ a 0 * ‖Ψ₁ z‖ ^ a 1 ≤
              M_gr ^ (2 * n) := by
            have h12 : ‖Θ z‖ ^ (2 * n - a 0 - a 1) * ‖Ψ₀ z‖ ^ a 0 ≤
                M_gr ^ (2 * n - a 0 - a 1) * M_gr ^ a 0 :=
              mul_le_mul h1 h2 (pow_nonneg (norm_nonneg _) _) (by positivity)
            calc ‖Θ z‖ ^ (2 * n - a 0 - a 1) * ‖Ψ₀ z‖ ^ a 0 * ‖Ψ₁ z‖ ^ a 1
                ≤ M_gr ^ (2 * n - a 0 - a 1) * M_gr ^ a 0 * M_gr ^ a 1 :=
                  mul_le_mul h12 h3 (pow_nonneg (norm_nonneg _) _) (by positivity)
              _ = M_gr ^ (2 * n - a 0 - a 1 + a 0 + a 1) := by
                  rw [← pow_add, ← pow_add]
              _ = M_gr ^ (2 * n) := by rw [hexp]
          rw [← hM_gr_pow]
          have hnorm_rearr :
              ‖P.coeff a‖ * ‖Θ z‖ ^ (2 * n - a 0 - a 1) * ‖Ψ₀ z‖ ^ a 0 * ‖Ψ₁ z‖ ^ a 1 =
                ‖P.coeff a‖ * (‖Θ z‖ ^ (2 * n - a 0 - a 1) * ‖Ψ₀ z‖ ^ a 0 * ‖Ψ₁ z‖ ^ a 1) := by
            ring
          rw [hnorm_rearr]
          exact mul_le_mul_of_nonneg_left htp_le (norm_nonneg (P.coeff a))
      _ = B := by
          rw [← Finset.sum_mul]
          dsimp [B]
          ring
  let μ : ℂ → ℕ := fun z => 2 * n * s z + t₀
  have hpt_factor : ∀ r : Fin S,
      ∃ W : ℂ → ℂ, AnalyticAt ℂ W (w r) ∧
        W (w r) * (t₀.factorial : ℂ) = cofVal r ^ (2 * n) * iteratedDeriv t₀ F (w r) ∧
        (∀ t < μ (w r), iteratedDeriv t G (w r) = 0) ∧
        iteratedDeriv (μ (w r)) G (w r) = ((μ (w r)).factorial : ℂ) * W (w r) := by
    intro r
    have hF_an : AnalyticAt ℂ F (w r) :=
      analyticAt_mvPoly_eval (hU_an (w r) (hwU r)).1 (hU_an (w r) (hwU r)).2.1 P
    obtain ⟨H, hH_an, hF_eq, hF_deriv⟩ :=
      analyticAt_eq_sub_pow_mul_of_vanish hF_an t₀ (hvan r)
    let W : ℂ → ℂ := fun z => cofFun r z ^ (2 * n) * H z
    have hW_an : AnalyticAt ℂ W (w r) :=
      (((hcof_diff r).analyticAt (w r)).pow (2 * n)).mul hH_an
    have hW_val : W (w r) * (t₀.factorial : ℂ) =
        cofVal r ^ (2 * n) * iteratedDeriv t₀ F (w r) := by
      dsimp [W, cofVal]
      rw [hF_deriv]
      ring
    have hG_loc : G =ᶠ[𝓝 (w r)] fun z => (z - w r) ^ μ (w r) * W z := by
      filter_upwards [hU_open.mem_nhds (hwU r)] with z hz
      rw [hG_eq z hz, hΘ_split r z, hF_eq z]
      have hpow_s : s (w r) * (2 * n) = 2 * n * s (w r) := Nat.mul_comm _ _
      calc ((z - w r) ^ s (w r) * cofFun r z) ^ (2 * n) * ((z - w r) ^ t₀ * H z)
          = (z - w r) ^ (s (w r) * (2 * n)) * cofFun r z ^ (2 * n) *
              ((z - w r) ^ t₀ * H z) := by rw [mul_pow, ← pow_mul]
        _ = (z - w r) ^ μ (w r) * (cofFun r z ^ (2 * n) * H z) := by
            dsimp [μ]
            rw [hpow_s, pow_add]
            ring
    refine ⟨W, hW_an, hW_val, ?_, ?_⟩
    · intro t ht
      rw [eventuallyEq_iteratedDeriv_eq t hG_loc]
      exact iteratedDeriv_sub_pow_mul_eq_zero_of_lt hW_an ht
    · rw [eventuallyEq_iteratedDeriv_eq (μ (w r)) hG_loc]
      exact iteratedDeriv_sub_pow_mul_self hW_an (μ (w r))
  have hpts_zero : ∀ z ∈ pts, ∀ t < μ z, iteratedDeriv t G z = 0 := by
    intro z hz t ht
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨_, _, _, hvanG, _⟩ := hpt_factor r
    exact hvanG t ht
  let z₀ : ℂ := w r₀
  have hr_lt_R : w_max < R := by linarith
  have hsch := schwarz_mult_iteratedDeriv_bound G hG_diff pts μ w_max R B hw_max_nn hr_lt_R
    hpts_norm hpts_zero hG_circle z₀ (hw_mem r₀)
  obtain ⟨W₀, _, hW₀_val, _, hG_lead⟩ := hpt_factor r₀
  have hlink :
      ((μ z₀).factorial : ℝ) * ‖cofVal r₀‖ ^ (2 * n) * ‖iteratedDeriv t₀ F z₀‖ =
        (t₀.factorial : ℝ) * ‖iteratedDeriv (μ z₀) G z₀‖ := by
    have hC : ((μ z₀).factorial : ℂ) * cofVal r₀ ^ (2 * n) * iteratedDeriv t₀ F z₀ =
        (t₀.factorial : ℂ) * iteratedDeriv (μ z₀) G z₀ := by
      dsimp [z₀]
      rw [hG_lead, mul_assoc, ← hW₀_val]
      ring
    have hnorm := congrArg norm hC
    simpa [norm_mul, norm_pow, Complex.norm_natCast, mul_assoc] using hnorm
  have hR_pos : 0 < R := by linarith
  have hRsub_ge1 : 1 ≤ R - w_max := by linarith
  have hRsub_pos : 0 < R - w_max := by linarith
  have hratio_le : (2 * w_max) / (R - w_max) ≤ 3 * w_max / R := by
    rw [div_le_div_iff₀ hRsub_pos hR_pos]
    nlinarith
  have hratio_le1 : 3 * w_max / R ≤ 1 := by
    rw [div_le_one hR_pos]
    linarith
  have hsum_erase_ge : t₀ * (S - 1) ≤ ∑ x ∈ pts.erase z₀, μ x := by
    have hpts_card : pts.card = S := by
      rw [Finset.card_image_of_injective Finset.univ hw_inj, Finset.card_fin]
    have hcard_erase : (pts.erase z₀).card = S - 1 := by
      rw [Finset.card_erase_of_mem (hw_mem r₀), hpts_card]
    calc t₀ * (S - 1)
        = t₀ * (pts.erase z₀).card := by rw [hcard_erase]
      _ = ∑ _x ∈ pts.erase z₀, t₀ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ pts.erase z₀, μ x := Finset.sum_le_sum fun x _ => Nat.le_add_left t₀ _
  have hpow_quot :
      (2 * w_max) ^ (∑ x ∈ pts.erase z₀, μ x) / (R - w_max) ^ (∑ x ∈ pts, μ x) ≤
        (3 * w_max / R) ^ (t₀ * (S - 1)) := by
    have hsum_split : ∑ x ∈ pts, μ x = μ z₀ + ∑ x ∈ pts.erase z₀, μ x :=
      (Finset.add_sum_erase pts μ (hw_mem r₀)).symm
    have hRsub_pow_ge1 : 1 ≤ (R - w_max) ^ μ z₀ := one_le_pow₀ hRsub_ge1
    calc (2 * w_max) ^ (∑ x ∈ pts.erase z₀, μ x) / (R - w_max) ^ (∑ x ∈ pts, μ x)
        = ((2 * w_max) / (R - w_max)) ^ (∑ x ∈ pts.erase z₀, μ x) / (R - w_max) ^ μ z₀ := by
          rw [hsum_split, pow_add, div_pow]
          ring
      _ ≤ ((2 * w_max) / (R - w_max)) ^ (∑ x ∈ pts.erase z₀, μ x) :=
          div_le_self (by positivity) hRsub_pow_ge1
      _ ≤ (3 * w_max / R) ^ (∑ x ∈ pts.erase z₀, μ x) :=
          pow_le_pow_left₀ (by positivity) hratio_le _
      _ ≤ (3 * w_max / R) ^ (t₀ * (S - 1)) :=
          pow_le_pow_of_le_one (by positivity) hratio_le1 hsum_erase_ge
  have hfac_pos : (0 : ℝ) < ((μ z₀).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcof_pow_pos : (0 : ℝ) < ‖cofVal r₀‖ ^ (2 * n) := pow_pos (hcof_pos r₀) (2 * n)
  have hmul_sch :
      ((μ z₀).factorial : ℝ) * ‖cofVal r₀‖ ^ (2 * n) * ‖iteratedDeriv t₀ F z₀‖ ≤
        ((μ z₀).factorial : ℝ) * (t₀.factorial : ℝ) * B * (3 * w_max / R) ^ (t₀ * (S - 1)) := by
    rw [hlink]
    have hsch' : (t₀.factorial : ℝ) * ‖iteratedDeriv (μ z₀) G z₀‖ ≤
        (t₀.factorial : ℝ) * (((μ z₀).factorial : ℝ) * B *
          ((2 * w_max) ^ (∑ x ∈ pts.erase z₀, μ x) / (R - w_max) ^ (∑ x ∈ pts, μ x))) := by
      have h1 : (t₀.factorial : ℝ) * ‖iteratedDeriv (μ z₀) G z₀‖ ≤
          (t₀.factorial : ℝ) * (((μ z₀).factorial : ℝ) * B *
            (2 * w_max) ^ (∑ x ∈ pts.erase z₀, μ x) / (R - w_max) ^ (∑ x ∈ pts, μ x)) :=
        mul_le_mul_of_nonneg_left hsch (Nat.cast_nonneg _)
      simpa [mul_div_assoc] using h1
    calc (t₀.factorial : ℝ) * ‖iteratedDeriv (μ z₀) G z₀‖
        ≤ (t₀.factorial : ℝ) * (((μ z₀).factorial : ℝ) * B *
            ((2 * w_max) ^ (∑ x ∈ pts.erase z₀, μ x) / (R - w_max) ^ (∑ x ∈ pts, μ x))) := hsch'
      _ ≤ (t₀.factorial : ℝ) *
            (((μ z₀).factorial : ℝ) * B * (3 * w_max / R) ^ (t₀ * (S - 1))) := by
          gcongr
      _ = ((μ z₀).factorial : ℝ) * (t₀.factorial : ℝ) * B *
            (3 * w_max / R) ^ (t₀ * (S - 1)) := by ring
  have hcancel : ‖cofVal r₀‖ ^ (2 * n) * ‖iteratedDeriv t₀ F z₀‖ ≤
      (t₀.factorial : ℝ) * B * (3 * w_max / R) ^ (t₀ * (S - 1)) := by
    have h1 : ((μ z₀).factorial : ℝ) * (‖cofVal r₀‖ ^ (2 * n) * ‖iteratedDeriv t₀ F z₀‖) ≤
        ((μ z₀).factorial : ℝ) * ((t₀.factorial : ℝ) * B * (3 * w_max / R) ^ (t₀ * (S - 1))) := by
      linarith
    exact le_of_mul_le_mul_left h1 hfac_pos
  have hB_div : B / ‖cofVal r₀‖ ^ (2 * n) ≤ (∑ a ∈ P.support, ‖P.coeff a‖) *
      A ^ n * Real.exp (A * (n : ℝ) * R ^ ρ) := by
    have hA1 : C₁' ^ 2 / ‖cofVal r₀‖ ^ 2 ≤ A := by
      calc C₁' ^ 2 / ‖cofVal r₀‖ ^ 2
          = C₁' ^ 2 * ‖cofVal r₀‖⁻¹ ^ 2 := by rw [div_eq_mul_inv, inv_pow]
        _ ≤ C₁' ^ 2 * invCofSum := mul_le_mul_of_nonneg_left (hinv_le r₀) (sq_nonneg _)
        _ ≤ A := (le_max_left _ _).trans (le_max_right 1 _)
    have hA2 : 2 * C₂ ≤ A := (le_max_right _ _).trans (le_max_right 1 _)
    have hpow_A : (C₁' ^ 2) ^ n / ‖cofVal r₀‖ ^ (2 * n) ≤ A ^ n := by
      rw [pow_mul ‖cofVal r₀‖ 2 n, ← div_pow]
      exact pow_le_pow_left₀ (by positivity) hA1 n
    have hexp_A : Real.exp (2 * C₂ * (n : ℝ) * R ^ ρ) ≤ Real.exp (A * (n : ℝ) * R ^ ρ) := by
      rw [Real.exp_le_exp]
      have hnn : 0 ≤ (n : ℝ) * R ^ ρ := by positivity
      nlinarith
    dsimp [B]
    calc (∑ a ∈ P.support, ‖P.coeff a‖) * (C₁' ^ 2) ^ n *
            Real.exp (2 * C₂ * (n : ℝ) * R ^ ρ) / ‖cofVal r₀‖ ^ (2 * n)
        = (∑ a ∈ P.support, ‖P.coeff a‖) *
            ((C₁' ^ 2) ^ n / ‖cofVal r₀‖ ^ (2 * n)) * Real.exp (2 * C₂ * (n : ℝ) * R ^ ρ) := by
          ring
      _ ≤ (∑ a ∈ P.support, ‖P.coeff a‖) * A ^ n * Real.exp (A * (n : ℝ) * R ^ ρ) := by gcongr
  have hdiv : ‖iteratedDeriv t₀ F z₀‖ ≤
      (t₀.factorial : ℝ) * (B / ‖cofVal r₀‖ ^ (2 * n)) * (3 * w_max / R) ^ (t₀ * (S - 1)) := by
    rw [← le_div_iff₀' hcof_pow_pos] at hcancel
    refine hcancel.trans_eq ?_
    ring
  calc ‖iteratedDeriv t₀ F z₀‖
      ≤ (t₀.factorial : ℝ) * (B / ‖cofVal r₀‖ ^ (2 * n)) * (3 * w_max / R) ^ (t₀ * (S - 1)) := hdiv
    _ ≤ (t₀.factorial : ℝ) * ((∑ a ∈ P.support, ‖P.coeff a‖) *
          A ^ n * Real.exp (A * (n : ℝ) * R ^ ρ)) * (3 * w_max / R) ^ (t₀ * (S - 1)) := by
        gcongr
    _ = (t₀.factorial : ℝ) * (∑ a ∈ P.support, ‖P.coeff a‖) * A ^ n *
          Real.exp (A * (n : ℝ) * R ^ ρ) * (3 * w_max / R) ^ (t₀ * (S - 1)) := by ring

end MeromorphicExtrapolation

section O3Controls

/-- O3 zero-order check for `meromorphic_order_extrapolation_bound`: at `t₀ = 0`,
the vanishing hypothesis is vacuous and the bound still holds. -/
theorem o3_extrapolation_at_zero_order :
    ∀ (ρ S : ℕ), 1 ≤ ρ → 1 ≤ S →
      ∀ (f₀ f₁ Θ Ψ₀ Ψ₁ : ℂ → ℂ) (U : Set ℂ),
        IsOpen U → Differentiable ℂ Θ → Differentiable ℂ Ψ₀ → Differentiable ℂ Ψ₁ →
        (∃ z : ℂ, Θ z ≠ 0) →
        (∀ z ∈ U, AnalyticAt ℂ f₀ z ∧ AnalyticAt ℂ f₁ z ∧ Ψ₀ z = Θ z * f₀ z ∧ Ψ₁ z = Θ z * f₁ z) →
        (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ z : ℂ,
          ‖Θ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ ρ) ∧
          ‖Ψ₀ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ ρ) ∧
          ‖Ψ₁ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ ρ)) →
        ∀ w : Fin S → ℂ, Function.Injective w → (∀ r : Fin S, w r ∈ U) →
        ∃ A w_max : ℝ, 1 ≤ A ∧ 0 < w_max ∧
          ∀ (n : ℕ) (r₀ : Fin S) (P : MvPolynomial (Fin 2) ℂ),
            P.degreeOf 0 ≤ n → P.degreeOf 1 ≤ n →
            ∀ R : ℝ, 2 ≤ R → 4 * w_max ≤ R →
            ‖MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f₀ (w r₀) else f₁ (w r₀)) P‖ ≤
              (∑ a ∈ P.support, ‖P.coeff a‖) * A ^ n * Real.exp (A * (n : ℝ) * R ^ ρ) := by
  intro ρ S hρ hS f₀ f₁ Θ Ψ₀ Ψ₁ U hU_open hΘ hΨ₀ hΨ₁ hΘ_ne hU_an hgrowth w hw_inj hwU
  obtain ⟨A, w_max, hA1, hw_pos, hbound⟩ := meromorphic_order_extrapolation_bound ρ S hρ hS
    f₀ f₁ Θ Ψ₀ Ψ₁ U hU_open hΘ hΨ₀ hΨ₁ hΘ_ne hU_an hgrowth w hw_inj hwU
  refine ⟨A, w_max, hA1, hw_pos, ?_⟩
  intro n r₀ P hdeg0 hdeg1 R hR2 hR4
  have hb := hbound n 0 r₀ P hdeg0 hdeg1
    (fun _ t ht => absurd ht (Nat.not_lt_zero t)) R hR2 hR4
  simpa [iteratedDeriv_zero] using hb

/-- O3 control: a factor `(z - 0) ^ 2` cannot be split off the identity function, so the exponent must be
the exact order. -/
theorem o3_theta_factor_needs_exact_order :
    ¬ ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 ≠ 0 ∧ ∀ z : ℂ, z = (z - 0) ^ 2 * g z := by
  rintro ⟨g, hg, -, h⟩
  have hc : ContinuousAt g 0 := hg.continuous.continuousAt
  have hev : ∀ᶠ z in nhds (0 : ℂ), ‖g z‖ < ‖g 0‖ + 1 :=
    (hc.norm).eventually (gt_mem_nhds (by linarith))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let r : ℝ := min (ε / 2) (1 / (‖g 0‖ + 1))
  have hpos : 0 < ‖g 0‖ + 1 := by positivity
  have hr : 0 < r := lt_min (by linarith) (by positivity)
  have hz := h (r : ℂ)
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h1 : (1 : ℂ) = (r : ℂ) * g (r : ℂ) := by
    have h2 : (r : ℂ) * 1 = (r : ℂ) * ((r : ℂ) * g (r : ℂ)) := by
      rw [mul_one]
      calc (r : ℂ) = ((r : ℂ) - 0) ^ 2 * g (r : ℂ) := hz
        _ = (r : ℂ) * ((r : ℂ) * g (r : ℂ)) := by ring
    exact mul_left_cancel₀ hr0 h2
  have hn : (1 : ℝ) = r * ‖g (r : ℂ)‖ := by
    have := congrArg norm h1
    rwa [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at this
  have hlt : ‖g (r : ℂ)‖ < ‖g 0‖ + 1 := by
    apply hball
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr_le : r ≤ 1 / (‖g 0‖ + 1) := min_le_right _ _
  have : r * ‖g (r : ℂ)‖ < 1 := by
    calc r * ‖g (r : ℂ)‖ < r * (‖g 0‖ + 1) := mul_lt_mul_of_pos_left hlt hr
      _ ≤ 1 / (‖g 0‖ + 1) * (‖g 0‖ + 1) := mul_le_mul_of_nonneg_right hr_le hpos.le
      _ = 1 := by field_simp
  linarith

end O3Controls

end PiTower.Round8MeromorphicExtrapolation
