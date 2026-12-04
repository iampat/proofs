import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8EllipticMultiplicitySchwarz
import PiTower.Verified.Round8SchneiderEllipticFoundation
import PiTower.Verified.Round8WeierstrassZetaAndLegendre

/-
# Chudnovsky Multi-Row and Period-1 Extrapolation Bound (Node 5a)

Formalizes:
1. Lower bound `norm_ellipticTheta_rowPt_ge` for `‖ellipticTheta L (rowPt L k)‖` along
   half-period row shifts `rowPt L k = ω₂ / 2 + k * ω₂`, plus nonvanishing `o3_ellipticTheta_rowPt_ne_zero`.
2. Periodicity in `L.ω₁` of the twisted Weierstrass zeta function `zetaTwist L z = ζ(z) - κ * z`
   and of iterated derivatives of `P.evalEval (zetaTwist L z) (℘ L z)`.
3. Pole-cleared entire construction `Φ(z)` using `ellipticPsi`, `ellipticTheta`, and `zetaTwistPsi`,
   yielding the multi-row + `ω₁`-translate Chudnovsky extrapolation inequality
   `chudnovsky_row_extrapolation_bound`.
4. Non-vacuous O3 control `o3_chudnovsky_row_extrapolation_at_one` at `P = 1`, `K = 0`, `t₀ = 0`.
-/

namespace PiTower.Staging.W25CH6ChudnovskyRowExtrapolation

open Filter Topology Polynomial
open scoped Polynomial.Bivariate
open PiTower.Round8SchneiderEllipticFoundation
  (ellipticTau ellipticTheta ellipticPsi ellipticThetaMultiplier
   differentiable_ellipticTheta differentiable_ellipticPsi
   omega1_ne_zero int_comb_mem_lattice ellipticPsi_of_notMem_lattice
   ellipticTheta_add_int_comb ellipticTheta_and_ellipticPsi_growth)
open PiTower.Round8WeierstrassZetaAndLegendre
  (weierstrassZeta weierstrassEta1 weierstrassEta2 ellipticZetaPsi
   ellipticTheta_simple_lattice_zeros hasDerivAt_weierstrassZeta
   weierstrassZeta_add_omega1 differentiable_ellipticZetaPsi
   ellipticZetaPsi_of_notMem_lattice ellipticZetaPsi_growth)
open PiTower.Round8EllipticMultiplicitySchwarz
  (eventuallyEq_iteratedDeriv_eq schwarz_mult_iteratedDeriv_bound)

noncomputable section

section SharedDefinitions

/-- Normalized quasi-period ratio `κ = η₁ / ω₁`. -/
noncomputable def kappa (L : PeriodPair) : ℂ := weierstrassEta1 L / L.ω₁

/-- Twisted Weierstrass zeta function `f(z) = ζ(z) - κ * z`, periodic in `ω₁`. -/
noncomputable def zetaTwist (L : PeriodPair) (z : ℂ) : ℂ := weierstrassZeta L z - kappa L * z

/-- Half-period row point `u_k = ω₂ / 2 + k * ω₂`. -/
noncomputable def rowPt (L : PeriodPair) (k : ℕ) : ℂ := L.ω₂ / 2 + (k : ℂ) * L.ω₂

/-- Degree in the inner variable `X` of a bivariate polynomial `P : ℂ[X][Y]`. -/
noncomputable def degU (P : ℂ[X][Y]) : ℕ := (Polynomial.Bivariate.swap P).natDegree

end SharedDefinitions

section RowGridAndThetaLowerBound

private noncomputable def rowGridPt (L : PeriodPair) (k : ℕ) (h : ℤ) : ℂ :=
  rowPt L k + (h : ℂ) * L.ω₁

private lemma rowGridPt_notMem_lattice (L : PeriodPair) (k : ℕ) (h : ℤ) :
    rowGridPt L k h ∉ L.lattice := by
  intro hmem
  have hcomb : (h : ℂ) * L.ω₁ + ((k : ℤ) : ℂ) * L.ω₂ ∈ L.lattice :=
    int_comb_mem_lattice L h (k : ℤ)
  have hsub := L.lattice.sub_mem hmem hcomb
  have heq : rowGridPt L k h - ((h : ℂ) * L.ω₁ + ((k : ℤ) : ℂ) * L.ω₂) = L.ω₂ / 2 := by
    dsimp [rowGridPt, rowPt]
    push_cast
    ring
  rw [heq] at hsub
  exact L.ω₂_div_two_notMem_lattice hsub

private lemma rowGridPt_norm_le (L : PeriodPair) (k : ℕ) (h : ℤ) :
    ‖rowGridPt L k h‖ ≤ ((k : ℝ) + 1 / 2) * ‖L.ω₂‖ + |(h : ℝ)| * ‖L.ω₁‖ := by
  have hhalf : ‖L.ω₂ / 2‖ = ‖L.ω₂‖ / 2 := by simp
  have h1 : ‖rowGridPt L k h‖ ≤ ‖rowPt L k‖ + ‖(h : ℂ) * L.ω₁‖ := by
    dsimp [rowGridPt]
    exact norm_add_le _ _
  have h2 : ‖rowPt L k‖ ≤ ‖L.ω₂ / 2‖ + ‖(k : ℂ) * L.ω₂‖ := by
    dsimp [rowPt]
    exact norm_add_le _ _
  rw [hhalf, norm_mul, Complex.norm_natCast] at h2
  rw [norm_mul, Complex.norm_intCast] at h1
  linarith

private lemma rowPt_notMem_lattice (L : PeriodPair) (k : ℕ) :
    rowPt L k ∉ L.lattice := by
  simpa [rowGridPt] using rowGridPt_notMem_lattice L k 0

private lemma rowGridPt_injective (L : PeriodPair) :
    Function.Injective (fun p : ℕ × ℤ => rowGridPt L p.1 p.2) := by
  rintro ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ heq
  dsimp only [rowGridPt, rowPt] at heq
  have hrel : ((h₁ : ℝ) - (h₂ : ℝ)) • L.ω₁ + ((k₁ : ℝ) - (k₂ : ℝ)) • L.ω₂ = 0 := by
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    linear_combination heq
  have hpair := LinearIndependent.pair_iff.mp L.indep ((h₁ : ℝ) - (h₂ : ℝ)) ((k₁ : ℝ) - (k₂ : ℝ)) hrel
  have hk_real : (k₁ : ℝ) = (k₂ : ℝ) := sub_eq_zero.mp hpair.2
  have hh_real : (h₁ : ℝ) = (h₂ : ℝ) := sub_eq_zero.mp hpair.1
  have hk : k₁ = k₂ := Nat.cast_injective hk_real
  have hh : h₁ = h₂ := Int.cast_injective hh_real
  ext <;> assumption

/-- Lower bound for `‖ellipticTheta L (rowPt L k)‖` along `L.ω₂`, controlled by
`c₁ * Real.exp (-c₂ * (k + 1) ^ 2)`. -/
theorem norm_ellipticTheta_rowPt_ge :
    ∀ L : PeriodPair, ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ k : ℕ, c₁ * Real.exp (-c₂ * ((k : ℝ) + 1) ^ 2) ≤
        ‖PiTower.Round8SchneiderEllipticFoundation.ellipticTheta L (rowPt L k)‖ := by
  intro L
  have hθ_ne : ellipticTheta L (L.ω₂ / 2) ≠ 0 := by
    intro h0
    exact L.ω₂_div_two_notMem_lattice (((ellipticTheta_simple_lattice_zeros L).1 (L.ω₂ / 2)).mp h0)
  let c₁ : ℝ := ‖ellipticTheta L (L.ω₂ / 2)‖
  have hc₁_pos : 0 < c₁ := norm_pos_iff.mpr hθ_ne
  let w₀ : ℂ := (1 + ellipticTau L) / 2 + (L.ω₂ / 2) / L.ω₁
  let c₂ : ℝ := Real.pi * (‖ellipticTau L‖ + ‖w₀‖ + 1)
  have hc₂_pos : 0 < c₂ := by
    have hsum : 0 < ‖ellipticTau L‖ + ‖w₀‖ + 1 := by positivity
    exact mul_pos Real.pi_pos hsum
  refine ⟨c₁, c₂, hc₁_pos, hc₂_pos, fun k => ?_⟩
  have harg : rowPt L k = L.ω₂ / 2 + (((0 : ℤ) : ℂ) * L.ω₁ + ((k : ℤ) : ℂ) * L.ω₂) := by
    dsimp [rowPt]
    push_cast
    ring
  rw [harg, ellipticTheta_add_int_comb L (L.ω₂ / 2) 0 (k : ℤ), norm_mul]
  let j : ℤ := if 0 < (L.ω₂ / L.ω₁).im then (k : ℤ) else -(k : ℤ)
  let E : ℂ := -Real.pi * Complex.I * ((j : ℂ) ^ 2 * ellipticTau L + 2 * (j : ℂ) * w₀)
  have hmult_norm : ‖ellipticThetaMultiplier L (k : ℤ) (L.ω₂ / 2)‖ = Real.exp E.re := by
    unfold ellipticThetaMultiplier
    dsimp only [j, w₀, E]
    rw [Complex.norm_exp]
  have hj_norm : ‖(j : ℂ)‖ = (k : ℝ) := by
    rw [Complex.norm_intCast]
    dsimp only [j]
    split_ifs <;> simp
  have hE_norm : ‖E‖ ≤ Real.pi * ((k : ℝ) ^ 2 * ‖ellipticTau L‖ + 2 * (k : ℝ) * ‖w₀‖) := by
    dsimp only [E]
    rw [Complex.norm_mul, Complex.norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg Real.pi_pos.le]
    gcongr
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_mul, norm_pow, hj_norm]
    · rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_ofNat, hj_norm]
  have hk_sq : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have h2k : 2 * (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
    nlinarith [sq_nonneg (k : ℝ)]
  have hE_le : ‖E‖ ≤ c₂ * ((k : ℝ) + 1) ^ 2 := by
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    have hτ : 0 ≤ ‖ellipticTau L‖ := norm_nonneg _
    have hw : 0 ≤ ‖w₀‖ := norm_nonneg _
    have h1 : (k : ℝ) ^ 2 * ‖ellipticTau L‖ + 2 * (k : ℝ) * ‖w₀‖ ≤
        (‖ellipticTau L‖ + ‖w₀‖ + 1) * ((k : ℝ) + 1) ^ 2 := by
      have ha : (k : ℝ) ^ 2 * ‖ellipticTau L‖ ≤ ((k : ℝ) + 1) ^ 2 * ‖ellipticTau L‖ :=
        mul_le_mul_of_nonneg_right hk_sq hτ
      have hb : 2 * (k : ℝ) * ‖w₀‖ ≤ ((k : ℝ) + 1) ^ 2 * ‖w₀‖ :=
        mul_le_mul_of_nonneg_right h2k hw
      have hc : 0 ≤ ((k : ℝ) + 1) ^ 2 := sq_nonneg _
      linarith
    calc ‖E‖
        ≤ Real.pi * ((k : ℝ) ^ 2 * ‖ellipticTau L‖ + 2 * (k : ℝ) * ‖w₀‖) := hE_norm
      _ ≤ Real.pi * ((‖ellipticTau L‖ + ‖w₀‖ + 1) * ((k : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hpi
      _ = c₂ * ((k : ℝ) + 1) ^ 2 := by dsimp [c₂]; ring
  have hre_ge : -c₂ * ((k : ℝ) + 1) ^ 2 ≤ E.re := by
    have hneg_re : -E.re ≤ ‖E‖ := by
      simpa [Complex.neg_re, norm_neg] using Complex.re_le_norm (-E)
    linarith
  have hexp_ge : Real.exp (-c₂ * ((k : ℝ) + 1) ^ 2) ≤
      ‖ellipticThetaMultiplier L (k : ℤ) (L.ω₂ / 2)‖ := by
    rw [hmult_norm, Real.exp_le_exp]
    exact hre_ge
  calc c₁ * Real.exp (-c₂ * ((k : ℝ) + 1) ^ 2)
      ≤ c₁ * ‖ellipticThetaMultiplier L (k : ℤ) (L.ω₂ / 2)‖ :=
        mul_le_mul_of_nonneg_left hexp_ge hc₁_pos.le
    _ = ‖ellipticThetaMultiplier L (k : ℤ) (L.ω₂ / 2)‖ * c₁ := mul_comm _ _

/-- O3 nonvanishing control: `ellipticTheta L (rowPt L k)` is nonzero for every `L` and `k`. -/
theorem o3_ellipticTheta_rowPt_ne_zero :
    ∀ (L : PeriodPair) (k : ℕ),
      PiTower.Round8SchneiderEllipticFoundation.ellipticTheta L (rowPt L k) ≠ 0 := by
  intro L k h0
  exact rowPt_notMem_lattice L k (((ellipticTheta_simple_lattice_zeros L).1 (rowPt L k)).mp h0)

end RowGridAndThetaLowerBound

section BivariateAndPeriodicityHelpers

private lemma coeff_coeff_swap (P : ℂ[X][Y]) (m n : ℕ) :
    ((Polynomial.Bivariate.swap P).coeff m).coeff n = (P.coeff n).coeff m := by
  induction P using Polynomial.induction_on' generalizing m n with
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, hp, hq]
  | monomial k f =>
    induction f using Polynomial.induction_on' generalizing m n k with
    | add f g hf hg =>
      simp only [map_add, Polynomial.coeff_add, hf, hg]
    | monomial j a =>
      rw [Polynomial.Bivariate.swap_monomial_monomial]
      simp only [Polynomial.coeff_monomial]
      by_cases hmj : m = j
      · subst hmj
        by_cases hnk : n = k
        · subst hnk
          simp
        · simp [hnk]
      · by_cases hnk : n = k
        · subst hnk
          simp [hmj]
        · simp [hmj, hnk]

private lemma le_degU_of_mem_support {P : ℂ[X][Y]} {n m : ℕ}
    (hm : m ∈ (P.coeff n).support) : m ≤ degU P := by
  have hne : (P.coeff n).coeff m ≠ 0 := Polynomial.mem_support_iff.mp hm
  have hswap : ((Polynomial.Bivariate.swap P).coeff m).coeff n ≠ 0 := by
    rwa [coeff_coeff_swap]
  have hcoeff_ne : (Polynomial.Bivariate.swap P).coeff m ≠ 0 := fun h0 => by
    rw [h0, Polynomial.coeff_zero] at hswap
    exact hswap rfl
  exact Polynomial.le_natDegree_of_ne_zero hcoeff_ne

private lemma evalEval_eq_double_sum (P : ℂ[X][Y]) (x y : ℂ) :
    P.evalEval x y = ∑ n ∈ P.support, ∑ m ∈ (P.coeff n).support,
      (P.coeff n).coeff m * x ^ m * y ^ n := by
  rw [Polynomial.evalEval]
  rw [show Polynomial.eval (Polynomial.C y) P =
      ∑ n ∈ P.support, P.coeff n * Polynomial.C y ^ n by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]]
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]

private lemma zetaTwist_add_omega1 (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    zetaTwist L (z + L.ω₁) = zetaTwist L z := by
  have hω₁ : L.ω₁ ≠ 0 := omega1_ne_zero L
  unfold zetaTwist kappa
  rw [weierstrassZeta_add_omega1 L z hz]
  field_simp [hω₁]
  ring

private lemma zetaTwist_add_int_mul_omega1 (L : PeriodPair) (h : ℤ) {z : ℂ}
    (hz : z ∉ L.lattice) :
    zetaTwist L (z + (h : ℂ) * L.ω₁) = zetaTwist L z := by
  induction h using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hn : z + ((n : ℤ) : ℂ) * L.ω₁ ∉ L.lattice := by
      intro hmem
      have hsub := L.lattice.sub_mem hmem (int_comb_mem_lattice L (n : ℤ) 0)
      have harg : z + ((n : ℤ) : ℂ) * L.ω₁ -
          (((n : ℤ) : ℂ) * L.ω₁ + ((0 : ℤ) : ℂ) * L.ω₂) = z := by
        push_cast
        ring
      rw [harg] at hsub
      exact hz hsub
    have harg : z + (((n : ℤ) + 1 : ℤ) : ℂ) * L.ω₁ = (z + ((n : ℤ) : ℂ) * L.ω₁) + L.ω₁ := by
      push_cast
      ring
    rw [harg, zetaTwist_add_omega1 L hn, ih]
  | pred n ih =>
    have hn1 : z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * L.ω₁ ∉ L.lattice := by
      intro hmem
      have hsub := L.lattice.sub_mem hmem (int_comb_mem_lattice L (-(n : ℤ) - 1) 0)
      have harg : z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * L.ω₁ -
          (((-(n : ℤ) - 1 : ℤ) : ℂ) * L.ω₁ + ((0 : ℤ) : ℂ) * L.ω₂) = z := by
        push_cast
        ring
      rw [harg] at hsub
      exact hz hsub
    have harg : z + ((-(n : ℤ) : ℤ) : ℂ) * L.ω₁ =
        (z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * L.ω₁) + L.ω₁ := by
      push_cast
      ring
    have hadd := zetaTwist_add_omega1 L hn1
    rw [← harg, ih] at hadd
    exact hadd.symm

private lemma iteratedDeriv_evalEval_add_int_mul_omega1 (L : PeriodPair) (P : ℂ[X][Y])
    (h : ℤ) {z : ℂ} (hz : z ∉ L.lattice) (t : ℕ) :
    iteratedDeriv t (fun w => P.evalEval (zetaTwist L w) (PeriodPair.weierstrassP L w))
      (z + (h : ℂ) * L.ω₁) =
    iteratedDeriv t (fun w => P.evalEval (zetaTwist L w) (PeriodPair.weierstrassP L w)) z := by
  have hshift := congrFun
    (iteratedDeriv_comp_add_const t
      (fun w => P.evalEval (zetaTwist L w) (PeriodPair.weierstrassP L w)) ((h : ℂ) * L.ω₁)) z
  rw [← hshift]
  refine eventuallyEq_iteratedDeriv_eq t ?_
  filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
  have hlat : (h : ℂ) * L.ω₁ ∈ L.lattice := by
    simpa using int_comb_mem_lattice L h 0
  have hwp : PeriodPair.weierstrassP L (w + (h : ℂ) * L.ω₁) = PeriodPair.weierstrassP L w :=
    L.weierstrassP_add_coe w ⟨(h : ℂ) * L.ω₁, hlat⟩
  rw [zetaTwist_add_int_mul_omega1 L h hw, hwp]

private lemma analyticAt_evalEval_zetaTwist_weierstrassP (L : PeriodPair) (P : ℂ[X][Y])
    {z : ℂ} (hz : z ∉ L.lattice) :
    AnalyticAt ℂ (fun w => P.evalEval (zetaTwist L w) (PeriodPair.weierstrassP L w)) z := by
  let F : ℂ → ℂ := fun w => P.evalEval (zetaTwist L w) (PeriodPair.weierstrassP L w)
  have hF_fun : F = fun w => ∑ n ∈ P.support, ∑ m ∈ (P.coeff n).support,
      (P.coeff n).coeff m * zetaTwist L w ^ m * PeriodPair.weierstrassP L w ^ n := by
    ext w
    exact evalEval_eq_double_sum P _ _
  have hF_diffOn : DifferentiableOn ℂ F (↑L.lattice)ᶜ := by
    intro w hw
    have hw_not : w ∉ L.lattice := hw
    have hζ : DifferentiableAt ℂ (zetaTwist L) w := by
      unfold zetaTwist
      exact (hasDerivAt_weierstrassZeta L w hw_not).differentiableAt.sub
        ((differentiableAt_const _).mul differentiableAt_id)
    have hwp : DifferentiableAt ℂ (PeriodPair.weierstrassP L) w :=
      L.differentiableOn_weierstrassP.differentiableAt
        (L.isClosed_lattice.isOpen_compl.mem_nhds hw_not)
    have hsum_diff : DifferentiableAt ℂ
        (fun u => ∑ n ∈ P.support, ∑ m ∈ (P.coeff n).support,
          (P.coeff n).coeff m * zetaTwist L u ^ m * PeriodPair.weierstrassP L u ^ n) w := by
      refine DifferentiableAt.fun_sum fun n _ => ?_
      refine DifferentiableAt.fun_sum fun m _ => ?_
      exact (((differentiableAt_const _).mul (hζ.pow m)).mul (hwp.pow n))
    rw [hF_fun]
    exact hsum_diff.differentiableWithinAt
  exact hF_diffOn.analyticOnNhd L.isClosed_lattice.isOpen_compl z hz

end BivariateAndPeriodicityHelpers

section EntirePoleClearingAndLeibniz

private noncomputable def zetaTwistPsi (L : PeriodPair) (z : ℂ) : ℂ :=
  ellipticZetaPsi L z - kappa L * z * ellipticTheta L z ^ 2

private lemma differentiable_zetaTwistPsi (L : PeriodPair) :
    Differentiable ℂ (zetaTwistPsi L) := by
  have h1 := differentiable_ellipticZetaPsi L
  have h2 := differentiable_ellipticTheta L
  unfold zetaTwistPsi
  fun_prop

private lemma zetaTwistPsi_of_notMem_lattice (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    zetaTwistPsi L z = ellipticTheta L z ^ 2 * zetaTwist L z := by
  unfold zetaTwistPsi zetaTwist
  rw [ellipticZetaPsi_of_notMem_lattice L z hz]
  ring

private lemma zetaTwistPsi_growth (L : PeriodPair) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ z : ℂ,
      ‖zetaTwistPsi L z‖ ≤ C₁ * (1 + ‖z‖) * Real.exp (C₂ * ‖z‖ ^ 2) := by
  obtain ⟨B₁, B₂, hB₁, hB₂, hζ⟩ := ellipticZetaPsi_growth L
  obtain ⟨A₁, A₂, hA₁, hA₂, hθ⟩ := ellipticTheta_and_ellipticPsi_growth L
  let C₁ : ℝ := B₁ + ‖kappa L‖ * A₁ ^ 2
  let C₂ : ℝ := max B₂ (2 * A₂)
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := lt_of_lt_of_le hB₂ (le_max_left B₂ (2 * A₂))
  refine ⟨C₁, C₂, hC₁, hC₂, fun z => ?_⟩
  have h1_le : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hz_le : ‖z‖ ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hterm1 : ‖ellipticZetaPsi L z‖ ≤ B₁ * (1 + ‖z‖) * Real.exp (C₂ * ‖z‖ ^ 2) := by
    have hA : B₁ * Real.exp (B₂ * ‖z‖ ^ 2) ≤ B₁ * Real.exp (C₂ * ‖z‖ ^ 2) := by
      gcongr
      exact le_max_left B₂ (2 * A₂)
    have hB : B₁ * Real.exp (C₂ * ‖z‖ ^ 2) ≤ B₁ * (1 + ‖z‖) * Real.exp (C₂ * ‖z‖ ^ 2) := by
      calc B₁ * Real.exp (C₂ * ‖z‖ ^ 2)
          = B₁ * 1 * Real.exp (C₂ * ‖z‖ ^ 2) := by ring
        _ ≤ B₁ * (1 + ‖z‖) * Real.exp (C₂ * ‖z‖ ^ 2) := by gcongr
    exact (hζ z).trans (hA.trans hB)
  have hterm2 : ‖kappa L * z * ellipticTheta L z ^ 2‖ ≤
      (‖kappa L‖ * A₁ ^ 2) * (1 + ‖z‖) * Real.exp (C₂ * ‖z‖ ^ 2) := by
    have hθ2 : ‖ellipticTheta L z ^ 2‖ ≤ A₁ ^ 2 * Real.exp (2 * A₂ * ‖z‖ ^ 2) := by
      rw [norm_pow]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hθ z).1 2
      have haux : (A₁ * Real.exp (A₂ * ‖z‖ ^ 2)) ^ 2 = A₁ ^ 2 * Real.exp (2 * A₂ * ‖z‖ ^ 2) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring
      rwa [haux] at hsq
    have hexp : Real.exp (2 * A₂ * ‖z‖ ^ 2) ≤ Real.exp (C₂ * ‖z‖ ^ 2) := by
      gcongr
      exact le_max_right B₂ (2 * A₂)
    calc ‖kappa L * z * ellipticTheta L z ^ 2‖
        = ‖kappa L‖ * ‖z‖ * ‖ellipticTheta L z ^ 2‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖kappa L‖ * (1 + ‖z‖) * (A₁ ^ 2 * Real.exp (2 * A₂ * ‖z‖ ^ 2)) := by
          gcongr
      _ ≤ ‖kappa L‖ * (1 + ‖z‖) * (A₁ ^ 2 * Real.exp (C₂ * ‖z‖ ^ 2)) := by gcongr
      _ = (‖kappa L‖ * A₁ ^ 2) * (1 + ‖z‖) * Real.exp (C₂ * ‖z‖ ^ 2) := by ring
  unfold zetaTwistPsi
  calc ‖ellipticZetaPsi L z - kappa L * z * ellipticTheta L z ^ 2‖
      ≤ ‖ellipticZetaPsi L z‖ + ‖kappa L * z * ellipticTheta L z ^ 2‖ := norm_sub_le _ _
    _ ≤ B₁ * (1 + ‖z‖) * Real.exp (C₂ * ‖z‖ ^ 2) +
          (‖kappa L‖ * A₁ ^ 2) * (1 + ‖z‖) * Real.exp (C₂ * ‖z‖ ^ 2) := add_le_add hterm1 hterm2
    _ = C₁ * (1 + ‖z‖) * Real.exp (C₂ * ‖z‖ ^ 2) := by dsimp [C₁]; ring

private lemma iteratedDeriv_mul_of_vanish {Θ F : ℂ → ℂ} {c : ℂ}
    (hΘ : AnalyticAt ℂ Θ c) (hF : AnalyticAt ℂ F c) (M : ℕ)
    (hvan : ∀ t < M, iteratedDeriv t F c = 0) :
    (∀ t < M, iteratedDeriv t (fun z => Θ z * F z) c = 0) ∧
      iteratedDeriv M (fun z => Θ z * F z) c = Θ c * iteratedDeriv M F c := by
  constructor
  · intro t ht
    have hΘ_cd : ContDiffAt ℂ t Θ c := hΘ.contDiffAt.of_le le_top
    have hF_cd : ContDiffAt ℂ t F c := hF.contDiffAt.of_le le_top
    change iteratedDeriv t (Θ * F) c = 0
    rw [iteratedDeriv_mul hΘ_cd hF_cd]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : t - i < M := by omega
    rw [hvan (t - i) hsub, mul_zero]
  · have hΘ_cd : ContDiffAt ℂ M Θ c := hΘ.contDiffAt.of_le le_top
    have hF_cd : ContDiffAt ℂ M F c := hF.contDiffAt.of_le le_top
    change iteratedDeriv M (Θ * F) c = Θ c * iteratedDeriv M F c
    rw [iteratedDeriv_mul hΘ_cd hF_cd, Finset.sum_eq_single 0]
    · simp [iteratedDeriv_zero]
    · intro i hi hne
      have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : M - i < M := by omega
      rw [hvan (M - i) hsub, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos M)) hnot

end EntirePoleClearingAndLeibniz

section MainTheorem

/-- Multi-row and `ω₁`-translate Chudnovsky extrapolation inequality for bivariate polynomials in
`(zetaTwist L z, PeriodPair.weierstrassP L z)` (Node 5a). -/
theorem chudnovsky_row_extrapolation_bound :
    ∀ L : PeriodPair, ∃ A : ℝ, 1 ≤ A ∧
      ∀ (K T H k₀ t₀ : ℕ) (P : ℂ[X][Y]),
        (∀ k < K, ∀ t < T, iteratedDeriv t
          (fun z => P.evalEval (zetaTwist L z) (PeriodPair.weierstrassP L z)) (rowPt L k) = 0) →
        (∀ t < t₀, iteratedDeriv t
          (fun z => P.evalEval (zetaTwist L z) (PeriodPair.weierstrassP L z)) (rowPt L k₀) = 0) →
        ∀ R : ℝ, 4 * ((K : ℝ) + k₀ + H + 1) * (‖L.ω₁‖ + ‖L.ω₂‖) ≤ R →
          ‖iteratedDeriv t₀ (fun z => P.evalEval (zetaTwist L z) (PeriodPair.weierstrassP L z))
              (rowPt L k₀)‖ ≤
            (t₀.factorial : ℝ) * (∑ n ∈ P.support, ∑ m ∈ (P.coeff n).support, ‖(P.coeff n).coeff m‖) *
              A ^ (P.natDegree + degU P + 1) * (1 + R) ^ (degU P) *
              Real.exp (A * ((P.natDegree : ℝ) + degU P) * R ^ 2) *
              (3 * ((K : ℝ) + k₀ + H + 1) * (‖L.ω₁‖ + ‖L.ω₂‖) / R) ^ (T * K * (2 * H + 1)) := by
  intro L
  obtain ⟨C₁, C₂, _, hC₂_pos, hth_gr⟩ := ellipticTheta_and_ellipticPsi_growth L
  obtain ⟨D₁, D₂, _, hD₂_pos, hzf_gr⟩ := zetaTwistPsi_growth L
  obtain ⟨c₁, c₂, hc₁_pos, hc₂_pos, hth_low⟩ := norm_ellipticTheta_rowPt_ge L
  let δ : ℝ := ‖L.ω₁‖ + ‖L.ω₂‖
  have hδ_pos : 0 < δ := by
    have h1 : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (omega1_ne_zero L)
    have h2 : 0 ≤ ‖L.ω₂‖ := norm_nonneg _
    dsimp [δ]
    linarith
  let α : ℝ := max 1 (1 / δ)
  have hα_ge1 : 1 ≤ α := le_max_left 1 (1 / δ)
  have hαδ : 1 ≤ α * δ := by
    have h1 : 1 / δ ≤ α := le_max_right 1 (1 / δ)
    calc (1 : ℝ) = (1 / δ) * δ := by field_simp [hδ_pos.ne']
      _ ≤ α * δ := mul_le_mul_of_nonneg_right h1 hδ_pos.le
  let M₁ : ℝ := max 1 (max (C₁ ^ 2) (max C₁ D₁))
  have hM₁_ge1 : 1 ≤ M₁ := le_max_left 1 _
  have hC₁sq_le : C₁ ^ 2 ≤ M₁ := (le_max_left _ _).trans (le_max_right 1 _)
  have hC₁_le : C₁ ≤ M₁ := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right 1 _)
  have hD₁_le : D₁ ≤ M₁ := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right 1 _)
  let M₂ : ℝ := max (2 * C₂) D₂
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le (by positivity) (le_max_left (2 * C₂) D₂)
  have h2C₂_le : 2 * C₂ ≤ M₂ := le_max_left _ _
  have hC₂_le : C₂ ≤ M₂ := by linarith [hC₂_pos, h2C₂_le]
  have hD₂_le : D₂ ≤ M₂ := le_max_right _ _
  let A : ℝ := max 1 (max (M₁ * α / c₁ ^ 2) (M₂ * α ^ 2 + 2 * c₂ / δ ^ 2))
  have hA_ge1 : 1 ≤ A := le_max_left 1 _
  have hA_base : M₁ * α / c₁ ^ 2 ≤ A := (le_max_left _ _).trans (le_max_right 1 _)
  have hA_exp : M₂ * α ^ 2 + 2 * c₂ / δ ^ 2 ≤ A := (le_max_right _ _).trans (le_max_right 1 _)
  refine ⟨A, hA_ge1, ?_⟩
  intro K T H k₀ t₀ P hvanK hvan0 R hR4
  let F : ℂ → ℂ := fun z => P.evalEval (zetaTwist L z) (PeriodPair.weierstrassP L z)
  let S_P : ℝ := ∑ n ∈ P.support, ∑ m ∈ (P.coeff n).support, ‖(P.coeff n).coeff m‖
  let r : ℝ := ((K : ℝ) + k₀ + H + 1) * δ
  have hr_pos : 0 < r := by
    have h1 : (0 : ℝ) < (K : ℝ) + k₀ + H + 1 := by positivity
    exact mul_pos h1 hδ_pos
  have hr4_le_R : 4 * r ≤ R := by
    dsimp [r, δ]
    linarith
  have hR_pos : 0 < R := by linarith
  by_cases htriv : k₀ < K ∧ t₀ < T
  · have hzero : iteratedDeriv t₀ F (rowPt L k₀) = 0 := hvanK k₀ htriv.1 t₀ htriv.2
    rw [hzero, norm_zero]
    have hS_P_nn : 0 ≤ S_P := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h1R_nn : 0 ≤ 1 + R := by linarith
    have hratio_nn : 0 ≤ 3 * ((K : ℝ) + k₀ + H + 1) * (‖L.ω₁‖ + ‖L.ω₂‖) / R := by positivity
    positivity
  have hcase : K ≤ k₀ ∨ T ≤ t₀ := by omega
  let L₁ : ℕ := P.natDegree
  let L₂ : ℕ := degU P
  let Φ : ℂ → ℂ := fun z =>
    ∑ n ∈ P.support, ∑ m ∈ (P.coeff n).support,
      (P.coeff n).coeff m *
        (ellipticPsi L z ^ n * (ellipticTheta L z ^ 2) ^ (L₁ - n)) *
        (zetaTwistPsi L z ^ m * (ellipticTheta L z ^ 2) ^ (L₂ - m))
  let Θ_tot : ℂ → ℂ := fun z => (ellipticTheta L z ^ 2) ^ (L₁ + L₂)
  have hΦ_diff : Differentiable ℂ Φ := by
    have hθ := differentiable_ellipticTheta L
    have hψ := differentiable_ellipticPsi L
    have hzf := differentiable_zetaTwistPsi L
    unfold Φ
    refine Differentiable.fun_sum fun n _ => ?_
    refine Differentiable.fun_sum fun m _ => ?_
    fun_prop
  have hΘ_tot_diff : Differentiable ℂ Θ_tot := by
    have hθ := differentiable_ellipticTheta L
    unfold Θ_tot
    fun_prop
  have hΦ_eq : ∀ z : ℂ, z ∉ L.lattice → Φ z = Θ_tot z * F z := by
    intro z hz
    dsimp only [Φ, Θ_tot, F]
    rw [evalEval_eq_double_sum P, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hn_le : n ≤ L₁ := Polynomial.le_natDegree_of_mem_supp n hn
    have hm_le : m ≤ L₂ := le_degU_of_mem_support hm
    rw [ellipticPsi_of_notMem_lattice L hz, zetaTwistPsi_of_notMem_lattice L hz]
    have h1 : (ellipticTheta L z ^ 2 * PeriodPair.weierstrassP L z) ^ n *
        (ellipticTheta L z ^ 2) ^ (L₁ - n) =
        (ellipticTheta L z ^ 2) ^ L₁ * PeriodPair.weierstrassP L z ^ n := by
      have hexp : n + (L₁ - n) = L₁ := by omega
      calc (ellipticTheta L z ^ 2 * PeriodPair.weierstrassP L z) ^ n *
            (ellipticTheta L z ^ 2) ^ (L₁ - n)
          = ((ellipticTheta L z ^ 2) ^ n * (ellipticTheta L z ^ 2) ^ (L₁ - n)) *
              PeriodPair.weierstrassP L z ^ n := by rw [mul_pow]; ring
        _ = (ellipticTheta L z ^ 2) ^ L₁ * PeriodPair.weierstrassP L z ^ n := by
            rw [← pow_add, hexp]
    have h2 : (ellipticTheta L z ^ 2 * zetaTwist L z) ^ m *
        (ellipticTheta L z ^ 2) ^ (L₂ - m) =
        (ellipticTheta L z ^ 2) ^ L₂ * zetaTwist L z ^ m := by
      have hexp : m + (L₂ - m) = L₂ := by omega
      calc (ellipticTheta L z ^ 2 * zetaTwist L z) ^ m *
            (ellipticTheta L z ^ 2) ^ (L₂ - m)
          = ((ellipticTheta L z ^ 2) ^ m * (ellipticTheta L z ^ 2) ^ (L₂ - m)) *
              zetaTwist L z ^ m := by rw [mul_pow]; ring
        _ = (ellipticTheta L z ^ 2) ^ L₂ * zetaTwist L z ^ m := by
            rw [← pow_add, hexp]
    rw [h1, h2]
    calc (P.coeff n).coeff m * ((ellipticTheta L z ^ 2) ^ L₁ * PeriodPair.weierstrassP L z ^ n) *
          ((ellipticTheta L z ^ 2) ^ L₂ * zetaTwist L z ^ m)
        = ((ellipticTheta L z ^ 2) ^ L₁ * (ellipticTheta L z ^ 2) ^ L₂) *
            ((P.coeff n).coeff m * zetaTwist L z ^ m * PeriodPair.weierstrassP L z ^ n) := by ring
      _ = (ellipticTheta L z ^ 2) ^ (L₁ + L₂) *
            ((P.coeff n).coeff m * zetaTwist L z ^ m * PeriodPair.weierstrassP L z ^ n) := by
          rw [← pow_add]
  let R₁ : ℝ := α * R
  have hR_le_R₁ : R ≤ R₁ := by
    calc R = 1 * R := (one_mul R).symm
      _ ≤ α * R := mul_le_mul_of_nonneg_right hα_ge1 hR_pos.le
  have hR₁_ge1 : 1 ≤ R₁ := by
    have hδ_le_r : δ ≤ r := by
      dsimp [r]
      have hge1 : (1 : ℝ) ≤ (K : ℝ) + k₀ + H + 1 := by
        have hnn : (0 : ℝ) ≤ (K : ℝ) + k₀ + H := by positivity
        linarith
      calc δ = 1 * δ := (one_mul δ).symm
        _ ≤ ((K : ℝ) + k₀ + H + 1) * δ := mul_le_mul_of_nonneg_right hge1 hδ_pos.le
    have hδ_le_R : δ ≤ R := by linarith
    calc (1 : ℝ) ≤ α * δ := hαδ
      _ ≤ α * R := mul_le_mul_of_nonneg_left hδ_le_R (by positivity)
  let B : ℝ := S_P * M₁ ^ (L₁ + L₂) * (1 + R₁) ^ L₂ * Real.exp (M₂ * ((L₁ : ℝ) + L₂) * R₁ ^ 2)
  have hΦ_circle : ∀ w : ℂ, ‖w‖ = R₁ → ‖Φ w‖ ≤ B := by
    intro w hw
    let G_gr : ℝ := M₁ * Real.exp (M₂ * R₁ ^ 2)
    have hG_ge1 : 1 ≤ G_gr :=
      one_le_mul_of_one_le_of_one_le hM₁_ge1 (Real.one_le_exp (by positivity))
    have h1R₁_ge1 : 1 ≤ 1 + R₁ := by linarith
    have hθ2_bd : ‖ellipticTheta L w ^ 2‖ ≤ G_gr := by
      rw [norm_pow]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hth_gr w).1 2
      rw [hw] at h1
      have haux : (C₁ * Real.exp (C₂ * R₁ ^ 2)) ^ 2 = C₁ ^ 2 * Real.exp (2 * C₂ * R₁ ^ 2) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring
      have hexp : Real.exp (2 * C₂ * R₁ ^ 2) ≤ Real.exp (M₂ * R₁ ^ 2) := by
        gcongr
      calc ‖ellipticTheta L w‖ ^ 2
          ≤ C₁ ^ 2 * Real.exp (2 * C₂ * R₁ ^ 2) := by rwa [haux] at h1
        _ ≤ M₁ * Real.exp (M₂ * R₁ ^ 2) := by gcongr
    have hψ_bd : ‖ellipticPsi L w‖ ≤ G_gr := by
      have h1 := (hth_gr w).2
      rw [hw] at h1
      have h2 : C₁ * Real.exp (C₂ * R₁ ^ 2) ≤ M₁ * Real.exp (M₂ * R₁ ^ 2) := by
        gcongr
      exact h1.trans h2
    have hzf_bd : ‖zetaTwistPsi L w‖ ≤ (1 + R₁) * G_gr := by
      have h1 := hzf_gr w
      rw [hw] at h1
      have h2 : D₁ * (1 + R₁) * Real.exp (D₂ * R₁ ^ 2) ≤
          (1 + R₁) * (M₁ * Real.exp (M₂ * R₁ ^ 2)) := by
        calc D₁ * (1 + R₁) * Real.exp (D₂ * R₁ ^ 2)
            = (1 + R₁) * (D₁ * Real.exp (D₂ * R₁ ^ 2)) := by ring
          _ ≤ (1 + R₁) * (M₁ * Real.exp (M₂ * R₁ ^ 2)) := by gcongr
      exact h1.trans h2
    have hG_pow : G_gr ^ (L₁ + L₂) = M₁ ^ (L₁ + L₂) * Real.exp (M₂ * ((L₁ : ℝ) + L₂) * R₁ ^ 2) := by
      dsimp [G_gr]
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    calc ‖Φ w‖
        ≤ ∑ n ∈ P.support, ‖∑ m ∈ (P.coeff n).support,
            (P.coeff n).coeff m *
              (ellipticPsi L w ^ n * (ellipticTheta L w ^ 2) ^ (L₁ - n)) *
              (zetaTwistPsi L w ^ m * (ellipticTheta L w ^ 2) ^ (L₂ - m))‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ P.support, ∑ m ∈ (P.coeff n).support,
            ‖(P.coeff n).coeff m *
              (ellipticPsi L w ^ n * (ellipticTheta L w ^ 2) ^ (L₁ - n)) *
              (zetaTwistPsi L w ^ m * (ellipticTheta L w ^ 2) ^ (L₂ - m))‖ :=
          Finset.sum_le_sum fun n _ => norm_sum_le _ _
      _ ≤ ∑ n ∈ P.support, ∑ m ∈ (P.coeff n).support,
            ‖(P.coeff n).coeff m‖ * ((1 + R₁) ^ L₂ * G_gr ^ (L₁ + L₂)) := by
          refine Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun m hm => ?_
          have hn_le : n ≤ L₁ := Polynomial.le_natDegree_of_mem_supp n hn
          have hm_le : m ≤ L₂ := le_degU_of_mem_support hm
          have h1 : ‖ellipticPsi L w ^ n * (ellipticTheta L w ^ 2) ^ (L₁ - n)‖ ≤ G_gr ^ L₁ := by
            rw [norm_mul, norm_pow, norm_pow]
            have hexp : n + (L₁ - n) = L₁ := by omega
            calc ‖ellipticPsi L w‖ ^ n * ‖ellipticTheta L w ^ 2‖ ^ (L₁ - n)
                ≤ G_gr ^ n * G_gr ^ (L₁ - n) := by gcongr
              _ = G_gr ^ (n + (L₁ - n)) := (pow_add G_gr n (L₁ - n)).symm
              _ = G_gr ^ L₁ := by rw [hexp]
          have h2 : ‖zetaTwistPsi L w ^ m * (ellipticTheta L w ^ 2) ^ (L₂ - m)‖ ≤
              (1 + R₁) ^ L₂ * G_gr ^ L₂ := by
            rw [norm_mul, norm_pow, norm_pow]
            have hexp : m + (L₂ - m) = L₂ := by omega
            calc ‖zetaTwistPsi L w‖ ^ m * ‖ellipticTheta L w ^ 2‖ ^ (L₂ - m)
                ≤ ((1 + R₁) * G_gr) ^ m * G_gr ^ (L₂ - m) := by gcongr
              _ = (1 + R₁) ^ m * (G_gr ^ m * G_gr ^ (L₂ - m)) := by rw [mul_pow]; ring
              _ = (1 + R₁) ^ m * G_gr ^ L₂ := by rw [← pow_add, hexp]
              _ ≤ (1 + R₁) ^ L₂ * G_gr ^ L₂ := by gcongr
          rw [norm_mul, norm_mul]
          calc ‖(P.coeff n).coeff m‖ *
                ‖ellipticPsi L w ^ n * (ellipticTheta L w ^ 2) ^ (L₁ - n)‖ *
                ‖zetaTwistPsi L w ^ m * (ellipticTheta L w ^ 2) ^ (L₂ - m)‖
              ≤ ‖(P.coeff n).coeff m‖ * G_gr ^ L₁ * ((1 + R₁) ^ L₂ * G_gr ^ L₂) := by gcongr
            _ = ‖(P.coeff n).coeff m‖ * ((1 + R₁) ^ L₂ * (G_gr ^ L₁ * G_gr ^ L₂)) := by ring
            _ = ‖(P.coeff n).coeff m‖ * ((1 + R₁) ^ L₂ * G_gr ^ (L₁ + L₂)) := by rw [← pow_add]
      _ = B := by
          simp only [← Finset.sum_mul, hG_pow]
          dsimp [B, S_P]
          ring
  let z₀ : ℂ := rowPt L k₀
  let S_zeros : Finset ℂ :=
    (Finset.range K ×ˢ Finset.Icc (-(H : ℤ)) (H : ℤ)).image (fun p : ℕ × ℤ => rowGridPt L p.1 p.2)
  let S_pts : Finset ℂ := insert z₀ S_zeros
  let μ : ℂ → ℕ := fun z => if z = z₀ then t₀ else T
  have hS_norm : ∀ c ∈ S_pts, ‖c‖ ≤ r := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc_img
    · have hbase : ‖rowGridPt L k₀ 0‖ ≤ ((k₀ : ℝ) + 1 / 2) * ‖L.ω₂‖ + |(0 : ℤ)| * ‖L.ω₁‖ :=
        rowGridPt_norm_le L k₀ 0
      have hz₀_le : ‖z₀‖ ≤ ((k₀ : ℝ) + 1 / 2) * ‖L.ω₂‖ := by
        simpa [z₀, rowGridPt] using hbase
      have hle1 : (k₀ : ℝ) + 1 / 2 ≤ (K : ℝ) + k₀ + H + 1 := by
        have hnn : (0 : ℝ) ≤ (K : ℝ) + H := by positivity
        linarith
      have hle2 : ‖L.ω₂‖ ≤ δ := by
        dsimp [δ]
        linarith [norm_nonneg L.ω₁]
      calc ‖z₀‖
          ≤ ((k₀ : ℝ) + 1 / 2) * ‖L.ω₂‖ := hz₀_le
        _ ≤ ((K : ℝ) + k₀ + H + 1) * δ := mul_le_mul hle1 hle2 (norm_nonneg _) (by positivity)
    · obtain ⟨⟨k, h⟩, hk_mem, rfl⟩ := Finset.mem_image.mp hc_img
      obtain ⟨hk_rng, hh_icc⟩ := Finset.mem_product.mp hk_mem
      have hk_lt : k < K := Finset.mem_range.mp hk_rng
      have hk_le : (k : ℝ) ≤ K := (Nat.cast_lt.mpr hk_lt).le
      obtain ⟨hh_lo, hh_hi⟩ := Finset.mem_Icc.mp hh_icc
      have hh_abs : |(h : ℝ)| ≤ (H : ℝ) := by
        refine abs_le.mpr ⟨?_, ?_⟩
        · exact_mod_cast hh_lo
        · exact_mod_cast hh_hi
      have hbase := rowGridPt_norm_le L k h
      have h1 : (k : ℝ) + 1 / 2 ≤ (K : ℝ) + k₀ + H + 1 := by
        have hnn : (0 : ℝ) ≤ (k₀ : ℝ) + H := by positivity
        linarith
      have h2 : |(h : ℝ)| ≤ (K : ℝ) + k₀ + H + 1 := by
        have hnn : (0 : ℝ) ≤ (K : ℝ) + k₀ := by positivity
        linarith
      have ha : ((k : ℝ) + 1 / 2) * ‖L.ω₂‖ ≤ ((K : ℝ) + k₀ + H + 1) * ‖L.ω₂‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      have hb : |(h : ℝ)| * ‖L.ω₁‖ ≤ ((K : ℝ) + k₀ + H + 1) * ‖L.ω₁‖ :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      calc ‖rowGridPt L k h‖
          ≤ ((k : ℝ) + 1 / 2) * ‖L.ω₂‖ + |(h : ℝ)| * ‖L.ω₁‖ := hbase
        _ ≤ ((K : ℝ) + k₀ + H + 1) * ‖L.ω₂‖ + ((K : ℝ) + k₀ + H + 1) * ‖L.ω₁‖ := add_le_add ha hb
        _ = r := by dsimp [r, δ]; ring
  have hΦ_loc_notMem : ∀ c : ℂ, c ∉ L.lattice → Φ =ᶠ[𝓝 c] fun z => Θ_tot z * F z := by
    intro c hc
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hc] with z hz
    exact hΦ_eq z hz
  have hS_zero : ∀ c ∈ S_pts, ∀ t < μ c, iteratedDeriv t Φ c = 0 := by
    intro c hc t ht
    by_cases hcz₀ : c = z₀
    · subst hcz₀
      have hμ : μ z₀ = t₀ := by simp [μ]
      rw [hμ] at ht
      have hc_not : z₀ ∉ L.lattice := rowPt_notMem_lattice L k₀
      have hmul := (iteratedDeriv_mul_of_vanish (hΘ_tot_diff.analyticAt z₀)
        (analyticAt_evalEval_zetaTwist_weierstrassP L P hc_not) t₀ hvan0).1 t ht
      rwa [eventuallyEq_iteratedDeriv_eq t (hΦ_loc_notMem z₀ hc_not)]
    · have hc_img : c ∈ S_zeros := (Finset.mem_insert.mp hc).resolve_left hcz₀
      obtain ⟨⟨k, h⟩, hk_mem, rfl⟩ := Finset.mem_image.mp hc_img
      have hk_lt : k < K := Finset.mem_range.mp (Finset.mem_product.mp hk_mem).1
      have hμ : μ (rowGridPt L k h) = T := by simp [μ, hcz₀]
      rw [hμ] at ht
      have hc_not : rowGridPt L k h ∉ L.lattice := rowGridPt_notMem_lattice L k h
      have hvan_c : ∀ j < T, iteratedDeriv j F (rowGridPt L k h) = 0 := by
        intro j hj
        dsimp only [F, rowGridPt]
        rw [iteratedDeriv_evalEval_add_int_mul_omega1 L P h (rowPt_notMem_lattice L k) j]
        exact hvanK k hk_lt j hj
      have hmul := (iteratedDeriv_mul_of_vanish (hΘ_tot_diff.analyticAt (rowGridPt L k h))
        (analyticAt_evalEval_zetaTwist_weierstrassP L P hc_not) T hvan_c).1 t ht
      rwa [eventuallyEq_iteratedDeriv_eq t (hΦ_loc_notMem (rowGridPt L k h) hc_not)]
  have hr_lt_R₁ : r < R₁ := by linarith
  have hsch := schwarz_mult_iteratedDeriv_bound Φ hΦ_diff S_pts μ r R₁ B
    hr_pos.le hr_lt_R₁ hS_norm hS_zero hΦ_circle z₀ (Finset.mem_insert_self z₀ S_zeros)
  have hz₀_not : z₀ ∉ L.lattice := rowPt_notMem_lattice L k₀
  have hΦ_lead : iteratedDeriv t₀ Φ z₀ = Θ_tot z₀ * iteratedDeriv t₀ F z₀ := by
    have hmul := (iteratedDeriv_mul_of_vanish (hΘ_tot_diff.analyticAt z₀)
      (analyticAt_evalEval_zetaTwist_weierstrassP L P hz₀_not) t₀ hvan0).2
    rwa [eventuallyEq_iteratedDeriv_eq t₀ (hΦ_loc_notMem z₀ hz₀_not)]
  have hμ_z₀ : μ z₀ = t₀ := by simp [μ]
  rw [hμ_z₀, hΦ_lead, norm_mul] at hsch
  have hR₁sub_pos : 0 < R₁ - r := sub_pos.mpr hr_lt_R₁
  have hratio_le : (2 * r) / (R₁ - r) ≤ 3 * r / R := by
    rw [div_le_div_iff₀ hR₁sub_pos hR_pos]
    have hR_sub : R - r ≤ R₁ - r := sub_le_sub_right hR_le_R₁ r
    have hrem : 0 ≤ r * (R - 3 * r) := mul_nonneg hr_pos.le (by linarith)
    have h2rR : 2 * r * R ≤ 3 * r * (R - r) := by
      have hdiff : 3 * r * (R - r) - 2 * r * R = r * (R - 3 * r) := by ring
      linarith
    have h3r : 3 * r * (R - r) ≤ 3 * r * (R₁ - r) :=
      mul_le_mul_of_nonneg_left hR_sub (by positivity)
    exact h2rR.trans h3r
  have hinv_le : 1 / (R₁ - r) ≤ 3 * r / R := by
    rw [div_le_div_iff₀ hR₁sub_pos hR_pos]
    have hαr : 1 ≤ α * r := by
      have hr_ge_δ : δ ≤ r := by
        dsimp [r]
        have hge1 : (1 : ℝ) ≤ (K : ℝ) + k₀ + H + 1 := by
          have hnn : (0 : ℝ) ≤ (K : ℝ) + k₀ + H := by positivity
          linarith
        calc δ = 1 * δ := (one_mul δ).symm
          _ ≤ ((K : ℝ) + k₀ + H + 1) * δ := mul_le_mul_of_nonneg_right hge1 hδ_pos.le
      calc (1 : ℝ) ≤ α * δ := hαδ
        _ ≤ α * r := mul_le_mul_of_nonneg_left hr_ge_δ (by positivity)
    have hR₁_sub : (3 / 4) * R₁ ≤ R₁ - r := by
      have h1 : 4 * r ≤ R₁ := by linarith
      linarith
    have h94 : (9 / 4 : ℝ) * (α * r) * R ≤ 3 * r * (R₁ - r) := by
      have h1 : (9 / 4 : ℝ) * (α * r) * R = 3 * r * ((3 / 4) * R₁) := by
        dsimp [R₁]
        ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hR₁_sub (by positivity)
    have h94' : R ≤ (9 / 4 : ℝ) * (α * r) * R := by
      calc R = 1 * 1 * R := by ring
        _ ≤ (9 / 4 : ℝ) * (α * r) * R := by
          gcongr
          norm_num
    linarith
  have hratio_le1 : 3 * r / R ≤ 1 := by
    rw [div_le_one hR_pos]
    linarith
  have hS_zeros_card : S_zeros.card = K * (2 * H + 1) := by
    dsimp [S_zeros]
    rw [Finset.card_image_of_injective _ (rowGridPt_injective L),
      Finset.card_product, Finset.card_range, Int.card_Icc]
    congr 1
    omega
  have hzeros_ge : T * K * (2 * H + 1) ≤ ∑ c ∈ S_pts, μ c := by
    have hterm_ge : ∀ c ∈ S_zeros, T ≤ μ c := by
      intro c hc
      rcases hcase with hKk₀ | hTt₀
      · obtain ⟨⟨k, h⟩, hk_mem, rfl⟩ := Finset.mem_image.mp hc
        have hk_lt : k < K := Finset.mem_range.mp (Finset.mem_product.mp hk_mem).1
        have hkne : k ≠ k₀ := by omega
        have hcne : rowGridPt L k h ≠ z₀ := by
          intro heq
          have hz₀_eq : z₀ = rowGridPt L k₀ 0 := by
            dsimp [z₀, rowGridPt]
            simp
          rw [hz₀_eq] at heq
          have hinj : (k, h) = (k₀, 0) :=
            rowGridPt_injective L (a₁ := (k, h)) (a₂ := (k₀, 0)) heq
          exact hkne (congrArg Prod.fst hinj)
        simp [μ, hcne]
      · dsimp [μ]
        split_ifs
        · exact hTt₀
        · exact le_rfl
    have hsub_le : ∑ c ∈ S_zeros, μ c ≤ ∑ c ∈ S_pts, μ c :=
      Finset.sum_le_sum_of_subset (Finset.subset_insert z₀ S_zeros)
    calc T * K * (2 * H + 1)
        = T * S_zeros.card := by rw [hS_zeros_card, mul_assoc]
      _ = ∑ _c ∈ S_zeros, T := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ S_zeros, μ c := Finset.sum_le_sum hterm_ge
      _ ≤ ∑ c ∈ S_pts, μ c := hsub_le
  have hpow_quot :
      (2 * r) ^ (∑ c ∈ S_pts.erase z₀, μ c) / (R₁ - r) ^ (∑ c ∈ S_pts, μ c) ≤
        (3 * r / R) ^ (T * K * (2 * H + 1)) := by
    have hsum_split : ∑ c ∈ S_pts, μ c = t₀ + ∑ c ∈ S_pts.erase z₀, μ c := by
      have h1 := (Finset.add_sum_erase S_pts μ (Finset.mem_insert_self z₀ S_zeros)).symm
      rwa [hμ_z₀] at h1
    calc (2 * r) ^ (∑ c ∈ S_pts.erase z₀, μ c) / (R₁ - r) ^ (∑ c ∈ S_pts, μ c)
        = ((2 * r) / (R₁ - r)) ^ (∑ c ∈ S_pts.erase z₀, μ c) * (1 / (R₁ - r)) ^ t₀ := by
          rw [hsum_split, pow_add, div_pow, one_div, inv_pow]
          ring
      _ ≤ (3 * r / R) ^ (∑ c ∈ S_pts.erase z₀, μ c) * (3 * r / R) ^ t₀ := by gcongr
      _ = (3 * r / R) ^ (∑ c ∈ S_pts, μ c) := by
          rw [← pow_add, hsum_split, add_comm]
      _ ≤ (3 * r / R) ^ (T * K * (2 * H + 1)) :=
          pow_le_pow_of_le_one (by positivity) hratio_le1 hzeros_ge
  have hΘ_low : (c₁ ^ 2) ^ (L₁ + L₂) *
      Real.exp (-(2 * c₂ * ((L₁ : ℝ) + L₂) * ((k₀ : ℝ) + 1) ^ 2)) ≤ ‖Θ_tot z₀‖ := by
    have hlow := hth_low k₀
    have hsq_low : c₁ ^ 2 * Real.exp (-(2 * c₂ * ((k₀ : ℝ) + 1) ^ 2)) ≤ ‖ellipticTheta L z₀ ^ 2‖ := by
      rw [norm_pow]
      have hpow := pow_le_pow_left₀ (by positivity) hlow 2
      have haux : (c₁ * Real.exp (-c₂ * ((k₀ : ℝ) + 1) ^ 2)) ^ 2 =
          c₁ ^ 2 * Real.exp (-(2 * c₂ * ((k₀ : ℝ) + 1) ^ 2)) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring
      rwa [haux] at hpow
    dsimp [Θ_tot]
    rw [norm_pow]
    have hpow := pow_le_pow_left₀ (by positivity) hsq_low (L₁ + L₂)
    have haux : (c₁ ^ 2 * Real.exp (-(2 * c₂ * ((k₀ : ℝ) + 1) ^ 2))) ^ (L₁ + L₂) =
        (c₁ ^ 2) ^ (L₁ + L₂) * Real.exp (-(2 * c₂ * ((L₁ : ℝ) + L₂) * ((k₀ : ℝ) + 1) ^ 2)) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    rwa [haux] at hpow
  have hΘ_pos : 0 < ‖Θ_tot z₀‖ := by
    have hpos_low : 0 < (c₁ ^ 2) ^ (L₁ + L₂) *
        Real.exp (-(2 * c₂ * ((L₁ : ℝ) + L₂) * ((k₀ : ℝ) + 1) ^ 2)) := by positivity
    linarith
  have hsch_clean : ‖Θ_tot z₀‖ * ‖iteratedDeriv t₀ F z₀‖ ≤
      (t₀.factorial : ℝ) * B * (3 * r / R) ^ (T * K * (2 * H + 1)) := by
    have hB_nn : 0 ≤ B := by
      have hS_P_nn : 0 ≤ S_P := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
      positivity
    calc ‖Θ_tot z₀‖ * ‖iteratedDeriv t₀ F z₀‖
        ≤ (t₀.factorial : ℝ) * B * (2 * r) ^ (∑ c ∈ S_pts.erase z₀, μ c) /
            (R₁ - r) ^ (∑ c ∈ S_pts, μ c) := hsch
      _ = (t₀.factorial : ℝ) * B *
            ((2 * r) ^ (∑ c ∈ S_pts.erase z₀, μ c) / (R₁ - r) ^ (∑ c ∈ S_pts, μ c)) := by ring
      _ ≤ (t₀.factorial : ℝ) * B * (3 * r / R) ^ (T * K * (2 * H + 1)) := by gcongr
  have hk₀_le : ((k₀ : ℝ) + 1) ^ 2 ≤ R ^ 2 / δ ^ 2 := by
    have h1 : ((k₀ : ℝ) + 1) * δ ≤ r := by
      dsimp [r]
      have hnn : (0 : ℝ) ≤ (K : ℝ) + H := by positivity
      gcongr
      linarith
    have h2 : (k₀ : ℝ) + 1 ≤ R / δ := by
      rw [le_div_iff₀ hδ_pos]
      linarith
    have h3 : ((k₀ : ℝ) + 1) ^ 2 ≤ (R / δ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    rwa [div_pow] at h3
  have hB_div : B / ‖Θ_tot z₀‖ ≤
      S_P * A ^ (L₁ + L₂ + 1) * (1 + R) ^ L₂ * Real.exp (A * ((L₁ : ℝ) + L₂) * R ^ 2) := by
    have hS_P_nn : 0 ≤ S_P := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h1R_ge1 : 1 ≤ 1 + R := by linarith
    have h1R₁_le : 1 + R₁ ≤ α * (1 + R) := by
      dsimp [R₁]
      calc 1 + α * R ≤ α + α * R := by linarith [hα_ge1]
        _ = α * (1 + R) := by ring
    have hpow_1R : (1 + R₁) ^ L₂ ≤ α ^ (L₁ + L₂) * (1 + R) ^ L₂ := by
      have h1 : (1 + R₁) ^ L₂ ≤ (α * (1 + R)) ^ L₂ := pow_le_pow_left₀ (by positivity) h1R₁_le L₂
      have h2 : α ^ L₂ ≤ α ^ (L₁ + L₂) := pow_le_pow_right₀ hα_ge1 (Nat.le_add_left L₂ L₁)
      rw [mul_pow] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    have hpow_A : M₁ ^ (L₁ + L₂) * α ^ (L₁ + L₂) / (c₁ ^ 2) ^ (L₁ + L₂) ≤ A ^ (L₁ + L₂ + 1) := by
      have h1 : M₁ ^ (L₁ + L₂) * α ^ (L₁ + L₂) / (c₁ ^ 2) ^ (L₁ + L₂) =
          (M₁ * α / c₁ ^ 2) ^ (L₁ + L₂) := by
        rw [← mul_pow, ← div_pow]
      have h2 : (M₁ * α / c₁ ^ 2) ^ (L₁ + L₂) ≤ A ^ (L₁ + L₂) :=
        pow_le_pow_left₀ (by positivity) hA_base (L₁ + L₂)
      have h3 : A ^ (L₁ + L₂) ≤ A ^ (L₁ + L₂ + 1) :=
        pow_le_pow_right₀ hA_ge1 (Nat.le_succ (L₁ + L₂))
      rw [h1]
      exact h2.trans h3
    have hexp_le : M₂ * ((L₁ : ℝ) + L₂) * R₁ ^ 2 + 2 * c₂ * ((L₁ : ℝ) + L₂) * ((k₀ : ℝ) + 1) ^ 2 ≤
        A * ((L₁ : ℝ) + L₂) * R ^ 2 := by
      have hR₁_sq : R₁ ^ 2 = α ^ 2 * R ^ 2 := by
        dsimp [R₁]
        ring
      have hnn : 0 ≤ ((L₁ : ℝ) + L₂) * R ^ 2 := by positivity
      calc M₂ * ((L₁ : ℝ) + L₂) * R₁ ^ 2 + 2 * c₂ * ((L₁ : ℝ) + L₂) * ((k₀ : ℝ) + 1) ^ 2
          ≤ M₂ * ((L₁ : ℝ) + L₂) * (α ^ 2 * R ^ 2) +
              2 * c₂ * ((L₁ : ℝ) + L₂) * (R ^ 2 / δ ^ 2) := by
            rw [hR₁_sq]
            gcongr
        _ = (M₂ * α ^ 2 + 2 * c₂ / δ ^ 2) * (((L₁ : ℝ) + L₂) * R ^ 2) := by ring
        _ ≤ A * (((L₁ : ℝ) + L₂) * R ^ 2) := mul_le_mul_of_nonneg_right hA_exp hnn
        _ = A * ((L₁ : ℝ) + L₂) * R ^ 2 := by ring
    have hlow_inv : (‖Θ_tot z₀‖)⁻¹ ≤
        ((c₁ ^ 2) ^ (L₁ + L₂))⁻¹ * Real.exp (2 * c₂ * ((L₁ : ℝ) + L₂) * ((k₀ : ℝ) + 1) ^ 2) := by
      rw [inv_eq_one_div, div_le_iff₀ hΘ_pos]
      calc (1 : ℝ) = ((c₁ ^ 2) ^ (L₁ + L₂))⁻¹ * (c₁ ^ 2) ^ (L₁ + L₂) *
              (Real.exp (2 * c₂ * ((L₁ : ℝ) + L₂) * ((k₀ : ℝ) + 1) ^ 2) *
                Real.exp (-(2 * c₂ * ((L₁ : ℝ) + L₂) * ((k₀ : ℝ) + 1) ^ 2))) := by
            rw [inv_mul_cancel₀ (by positivity), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ = ((c₁ ^ 2) ^ (L₁ + L₂))⁻¹ * Real.exp (2 * c₂ * ((L₁ : ℝ) + L₂) * ((k₀ : ℝ) + 1) ^ 2) *
              ((c₁ ^ 2) ^ (L₁ + L₂) * Real.exp (-(2 * c₂ * ((L₁ : ℝ) + L₂) * ((k₀ : ℝ) + 1) ^ 2))) := by
            ring
        _ ≤ ((c₁ ^ 2) ^ (L₁ + L₂))⁻¹ * Real.exp (2 * c₂ * ((L₁ : ℝ) + L₂) * ((k₀ : ℝ) + 1) ^ 2) *
              ‖Θ_tot z₀‖ := by gcongr
    have hB_nn : 0 ≤ B := by positivity
    calc B / ‖Θ_tot z₀‖
        = B * (‖Θ_tot z₀‖)⁻¹ := div_eq_mul_inv B _
      _ ≤ B * (((c₁ ^ 2) ^ (L₁ + L₂))⁻¹ * Real.exp (2 * c₂ * ((L₁ : ℝ) + L₂) * ((k₀ : ℝ) + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left hlow_inv hB_nn
      _ = S_P * (M₁ ^ (L₁ + L₂) * (1 + R₁) ^ L₂ / (c₁ ^ 2) ^ (L₁ + L₂)) *
            Real.exp (M₂ * ((L₁ : ℝ) + L₂) * R₁ ^ 2 +
              2 * c₂ * ((L₁ : ℝ) + L₂) * ((k₀ : ℝ) + 1) ^ 2) := by
          dsimp [B]
          rw [Real.exp_add]
          ring
      _ ≤ S_P * (M₁ ^ (L₁ + L₂) * (α ^ (L₁ + L₂) * (1 + R) ^ L₂) / (c₁ ^ 2) ^ (L₁ + L₂)) *
            Real.exp (A * ((L₁ : ℝ) + L₂) * R ^ 2) := by
          gcongr
      _ = S_P * (M₁ ^ (L₁ + L₂) * α ^ (L₁ + L₂) / (c₁ ^ 2) ^ (L₁ + L₂)) * (1 + R) ^ L₂ *
            Real.exp (A * ((L₁ : ℝ) + L₂) * R ^ 2) := by ring
      _ ≤ S_P * A ^ (L₁ + L₂ + 1) * (1 + R) ^ L₂ *
            Real.exp (A * ((L₁ : ℝ) + L₂) * R ^ 2) := by gcongr
  have hdiv : ‖iteratedDeriv t₀ F z₀‖ ≤
      (t₀.factorial : ℝ) * (B / ‖Θ_tot z₀‖) * (3 * r / R) ^ (T * K * (2 * H + 1)) := by
    rw [← le_div_iff₀' hΘ_pos] at hsch_clean
    refine hsch_clean.trans_eq ?_
    ring
  calc ‖iteratedDeriv t₀ F z₀‖
      ≤ (t₀.factorial : ℝ) * (B / ‖Θ_tot z₀‖) * (3 * r / R) ^ (T * K * (2 * H + 1)) := hdiv
    _ ≤ (t₀.factorial : ℝ) *
          (S_P * A ^ (L₁ + L₂ + 1) * (1 + R) ^ L₂ * Real.exp (A * ((L₁ : ℝ) + L₂) * R ^ 2)) *
          (3 * r / R) ^ (T * K * (2 * H + 1)) := by gcongr
    _ = (t₀.factorial : ℝ) * S_P * A ^ (L₁ + L₂ + 1) * (1 + R) ^ L₂ *
          Real.exp (A * ((L₁ : ℝ) + L₂) * R ^ 2) *
          (3 * ((K : ℝ) + k₀ + H + 1) * (‖L.ω₁‖ + ‖L.ω₂‖) / R) ^ (T * K * (2 * H + 1)) := by
        dsimp [r, δ]
        ring

end MainTheorem

section O3Controls

/-- O3 non-vacuous control for `chudnovsky_row_extrapolation_bound`: at `P = 1`, `K = 0`,
and `t₀ = 0`, the LHS evaluates to `1` and satisfies the bound with `1 ≤ A`. -/
theorem o3_chudnovsky_row_extrapolation_at_one :
    ∀ L : PeriodPair, ∃ A : ℝ, 1 ≤ A ∧
      ∀ (T H k₀ : ℕ) (R : ℝ),
        4 * ((0 : ℝ) + k₀ + H + 1) * (‖L.ω₁‖ + ‖L.ω₂‖) ≤ R →
        ‖iteratedDeriv 0
            (fun z => (1 : ℂ[X][Y]).evalEval (zetaTwist L z) (PeriodPair.weierstrassP L z))
            (rowPt L k₀)‖ = 1 ∧
          (1 : ℝ) ≤
            A ^ ((1 : ℂ[X][Y]).natDegree + degU (1 : ℂ[X][Y]) + 1) *
              (1 + R) ^ (degU (1 : ℂ[X][Y])) *
              Real.exp (A * (((1 : ℂ[X][Y]).natDegree : ℝ) + degU (1 : ℂ[X][Y])) * R ^ 2) *
              (3 * ((0 : ℝ) + k₀ + H + 1) * (‖L.ω₁‖ + ‖L.ω₂‖) / R) ^ (T * 0 * (2 * H + 1)) := by
  intro L
  obtain ⟨A, hA1, hbound⟩ := chudnovsky_row_extrapolation_bound L
  refine ⟨A, hA1, ?_⟩
  intro T H k₀ R hR4
  have hb := hbound 0 T H k₀ 0 (1 : ℂ[X][Y])
    (fun k hk => absurd hk (Nat.not_lt_zero k))
    (fun t ht => absurd ht (Nat.not_lt_zero t))
    R hR4
  have h1_supp : (1 : ℂ[X][Y]).support = {0} := by
    rw [← Polynomial.C_1]
    exact Polynomial.support_C one_ne_zero
  have h1_c0 : ((1 : ℂ[X][Y]).coeff 0).support = {0} := by
    rw [← Polynomial.C_1, Polynomial.coeff_C_zero, ← Polynomial.C_1]
    exact Polynomial.support_C one_ne_zero
  have hlhs : ‖iteratedDeriv 0
      (fun z => (1 : ℂ[X][Y]).evalEval (zetaTwist L z) (PeriodPair.weierstrassP L z))
      (rowPt L k₀)‖ = 1 := by
    simp [iteratedDeriv_zero]
  have hsum : ∑ n ∈ (1 : ℂ[X][Y]).support,
      ∑ m ∈ ((1 : ℂ[X][Y]).coeff n).support, ‖((1 : ℂ[X][Y]).coeff n).coeff m‖ = 1 := by
    rw [h1_supp, Finset.sum_singleton, h1_c0, Finset.sum_singleton]
    simp
  rw [hlhs, hsum] at hb
  refine ⟨hlhs, ?_⟩
  simpa using hb

end O3Controls

end

end PiTower.Staging.W25CH6ChudnovskyRowExtrapolation
