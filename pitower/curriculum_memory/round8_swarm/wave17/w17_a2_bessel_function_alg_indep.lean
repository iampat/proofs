import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.CancelLeads
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import PiTower.Verified.Round8SiegelBesselKernelAndOrder

/-
# Function-Level Algebraic Independence of `(z, J_0(z), J_1(z))` over `ℂ`

Formalizes the Siegel-Shidlovskii function-level algebraic independence of
`z`, `Complex.besselJ 0 z`, and `Complex.besselJ 1 z` over `ℂ`, together
with the imaginary-axis superpolynomial growth lower bound, transcendence of
`J_0(z)` over `ℂ[z]`, and the trigonometric algebraic dependence control.
-/

noncomputable section

namespace PiTower.Staging.W17A2BesselFunctionAlgIndep

open PiTower.Round8SiegelBesselKernelAndOrder
  (besselD besselD_C besselD_add besselD_mul besselD_homog_eigen_eq_zero)

/- ## Section 1: Bessel Series Representation and Imaginary-Axis Growth -/

private lemma regularizedHGFunCoeff_zero_singleton_nat (r n : ℕ) :
    Complex.regularizedHGFunCoeff 0 {((r : ℂ) + 1)} n =
      1 / ((n.factorial : ℂ) * ((r + n).factorial : ℂ)) := by
  have hgamma : Complex.Gamma (((r : ℂ) + 1) + (n : ℂ)) = (((r + n).factorial : ℕ) : ℂ) := by
    have harg : ((r : ℂ) + 1) + (n : ℂ) = (((r + n : ℕ) : ℂ) + 1) := by push_cast; ring
    rw [harg, Complex.Gamma_nat_eq_factorial]
  simp only [Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton, hgamma, one_div]

private lemma besselJ0_eq_regularized (z : ℂ) :
    Complex.besselJ 0 z = Complex.regularizedHGFun 0 {1} (-(z / 2) ^ 2) := by
  simp [Complex.besselJ_def]

private lemma besselJ1_eq_regularized (z : ℂ) :
    Complex.besselJ 1 z = (z / 2) * Complex.regularizedHGFun 0 {2} (-(z / 2) ^ 2) := by
  simp [Complex.besselJ_def, one_add_one_eq_two]

private lemma summable_imag_bessel_term (x : ℝ) :
    Summable (fun n : ℕ => x ^ n / (n.factorial : ℝ) ^ 2) := by
  refine (Real.summable_pow_div_factorial |x|).of_norm_bounded fun n => ?_
  have h1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h2 : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (n.factorial : ℝ) ^ 2), sq]
  exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg x) n) h2
    (le_mul_of_one_le_right h2.le h1)

private lemma besselJ0_imag_axis_eq_ofReal (t : ℝ) :
    Complex.besselJ 0 (Complex.I * (t : ℂ)) =
      ((∑' n : ℕ, ((t / 2) ^ 2) ^ n / (n.factorial : ℝ) ^ 2 : ℝ) : ℂ) := by
  rw [besselJ0_eq_regularized]
  have harg : -((Complex.I * (t : ℂ)) / 2) ^ 2 = ((((t / 2) ^ 2 : ℝ)) : ℂ) := by
    calc -((Complex.I * (t : ℂ)) / 2) ^ 2
        = -(Complex.I ^ 2) * (((t : ℂ) / 2) ^ 2) := by ring
      _ = ((((t / 2) ^ 2 : ℝ)) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
  rw [harg]
  have hterm : ∀ n : ℕ,
      Complex.regularizedHGFunCoeff 0 {1} n * ((((t / 2) ^ 2 : ℝ) : ℂ) ^ n) =
        (((((t / 2) ^ 2) ^ n / (n.factorial : ℝ) ^ 2 : ℝ) : ℂ)) := by
    intro n
    have hcoeff := regularizedHGFunCoeff_zero_singleton_nat 0 n
    simp only [Nat.cast_zero, zero_add] at hcoeff
    rw [hcoeff]
    push_cast
    ring
  have hsum_eq : Complex.regularizedHGFun 0 {1} ((((t / 2) ^ 2 : ℝ) : ℂ)) =
      ∑' n : ℕ, (((((t / 2) ^ 2) ^ n / (n.factorial : ℝ) ^ 2 : ℝ) : ℂ)) := by
    simp only [Complex.regularizedHGFun, Complex.regularizedHGFunSeries,
      FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    exact tsum_congr hterm
  rw [hsum_eq]
  exact (Complex.ofRealCLM.map_tsum (summable_imag_bessel_term ((t / 2) ^ 2))).symm

theorem besselJ0_imag_axis_superpoly :
    ∀ k : ℕ, ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
      t ^ k ≤ ‖Complex.besselJ 0 (Complex.I * (t : ℂ))‖ := by
  intro k
  set C : ℝ := (2 : ℝ) ^ (2 * k + 2) * (((k + 1).factorial : ℝ) ^ 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨max 1 C, fun t ht => ?_⟩
  have ht1 : 1 ≤ t := (le_max_left 1 C).trans ht
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have hCt : C ≤ t := (le_max_right 1 C).trans ht
  have hnonneg : ∀ n : ℕ, 0 ≤ ((t / 2) ^ 2) ^ n / (n.factorial : ℝ) ^ 2 := fun n => by positivity
  have htsum_nonneg : 0 ≤ ∑' n : ℕ, ((t / 2) ^ 2) ^ n / (n.factorial : ℝ) ^ 2 :=
    tsum_nonneg hnonneg
  rw [besselJ0_imag_axis_eq_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htsum_nonneg]
  have hle : ((t / 2) ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ) ^ 2 ≤
      ∑' n : ℕ, ((t / 2) ^ 2) ^ n / (n.factorial : ℝ) ^ 2 :=
    (summable_imag_bessel_term ((t / 2) ^ 2)).le_tsum (k + 1) (fun n _ => hnonneg n)
  have hterm_eq : ((t / 2) ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ) ^ 2 =
      t ^ (2 * k + 2) / C := by
    dsimp [C]
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul, show 2 * (k + 1) = 2 * k + 2 by omega]
    ring
  have hpow : t ^ k * C ≤ t ^ (2 * k + 2) := by
    have ht_pow : C ≤ t ^ (k + 2) :=
      calc C ≤ t := hCt
        _ = t ^ 1 := (pow_one t).symm
        _ ≤ t ^ (k + 2) := pow_le_pow_right₀ ht1 (by omega)
    calc t ^ k * C ≤ t ^ k * t ^ (k + 2) := mul_le_mul_of_nonneg_left ht_pow (pow_nonneg ht0 k)
      _ = t ^ (2 * k + 2) := by rw [← pow_add]; congr 1; omega
  calc t ^ k ≤ t ^ (2 * k + 2) / C := (le_div_iff₀ hC_pos).mpr hpow
    _ = ((t / 2) ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ) ^ 2 := hterm_eq.symm
    _ ≤ ∑' n : ℕ, ((t / 2) ^ 2) ^ n / (n.factorial : ℝ) ^ 2 := hle

/- ## Section 2: Transcendence of `J_0(z)` over `ℂ[z]` -/

private def besselVec2 (z : ℂ) : Fin 2 → ℂ :=
  fun i => if i = 0 then z else Complex.besselJ 0 z

private def besselEval2 (P : MvPolynomial (Fin 2) ℂ) (z : ℂ) : ℂ :=
  MvPolynomial.eval (besselVec2 z) P

private def toPoly2 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial (Polynomial ℂ) :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then Polynomial.C Polynomial.X else Polynomial.X)

private def fromPoly2 : Polynomial (Polynomial ℂ) →+* MvPolynomial (Fin 2) ℂ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.X 1)

private lemma fromPoly2_toPoly2 (P : MvPolynomial (Fin 2) ℂ) :
    fromPoly2 (toPoly2 P) = P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp [toPoly2, fromPoly2, IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (Polynomial (Polynomial ℂ))]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    fin_cases i <;> simp [toPoly2, fromPoly2]

private lemma eval₂_toPoly2 (P : MvPolynomial (Fin 2) ℂ) (z w : ℂ) :
    Polynomial.eval₂ (Polynomial.evalRingHom z) w (toPoly2 P) =
      MvPolynomial.eval (fun i : Fin 2 => if i = 0 then z else w) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp [toPoly2, IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (Polynomial (Polynomial ℂ))]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval₂_mul, MvPolynomial.eval_mul, hp]
    fin_cases i <;> simp [toPoly2]

private lemma poly_eval_norm_le (q : Polynomial ℂ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖q.eval z‖ ≤ (∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖) * ‖z‖ ^ q.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  calc ‖∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * z ^ i‖
      ≤ ∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i * z ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖ * ‖z‖ ^ q.natDegree := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [norm_mul, norm_pow]
        have hi_le : i ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz hi_le) (norm_nonneg _)
    _ = (∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖) * ‖z‖ ^ q.natDegree := by
        rw [Finset.sum_mul]

private lemma poly_eval_norm_ge_const {q : Polynomial ℂ} (hq : q ≠ 0) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ z : ℂ, T ≤ ‖z‖ → ‖q.leadingCoeff‖ / 2 ≤ ‖q.eval z‖ := by
  cases hdeg : q.natDegree with
  | zero =>
    refine ⟨1, le_rfl, fun z _ => ?_⟩
    have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    rw [Polynomial.leadingCoeff, hdeg]
    conv_rhs => rw [hqC, Polynomial.eval_C]
    linarith [norm_nonneg (q.coeff 0)]
  | succ n =>
    set a : ℝ := ‖q.leadingCoeff‖
    have ha : 0 < a := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq)
    set B : ℝ := ∑ i ∈ Finset.range (n + 1), ‖q.coeff i‖
    have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
    set T : ℝ := max 1 (2 * B / a)
    refine ⟨T, le_max_left _ _, fun z hz => ?_⟩
    have hz1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
    have hzB : 2 * B / a ≤ ‖z‖ := (le_max_right _ _).trans hz
    have htail : ‖∑ i ∈ Finset.range (n + 1), q.coeff i * z ^ i‖ ≤ (a / 2) * ‖z‖ ^ (n + 1) := by
      have h1 : ‖∑ i ∈ Finset.range (n + 1), q.coeff i * z ^ i‖ ≤ B * ‖z‖ ^ n := by
        calc ‖∑ i ∈ Finset.range (n + 1), q.coeff i * z ^ i‖
            ≤ ∑ i ∈ Finset.range (n + 1), ‖q.coeff i * z ^ i‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ Finset.range (n + 1), ‖q.coeff i‖ * ‖z‖ ^ n := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [norm_mul, norm_pow]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hz1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
                (norm_nonneg _)
          _ = B * ‖z‖ ^ n := by rw [Finset.sum_mul]
      have h2 : B ≤ (a / 2) * ‖z‖ := by
        have hba : 2 * B ≤ ‖z‖ * a := (div_le_iff₀ ha).mp hzB
        linarith
      calc ‖∑ i ∈ Finset.range (n + 1), q.coeff i * z ^ i‖
          ≤ B * ‖z‖ ^ n := h1
        _ ≤ ((a / 2) * ‖z‖) * ‖z‖ ^ n := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (a / 2) * ‖z‖ ^ (n + 1) := by rw [pow_succ']; ring
    have heval : q.eval z =
        (∑ i ∈ Finset.range (n + 1), q.coeff i * z ^ i) + q.leadingCoeff * z ^ (n + 1) := by
      rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, Polynomial.leadingCoeff, hdeg]
    have htri : ‖q.leadingCoeff * z ^ (n + 1)‖ -
        ‖∑ i ∈ Finset.range (n + 1), q.coeff i * z ^ i‖ ≤ ‖q.eval z‖ := by
      have hsub := norm_sub_le (q.leadingCoeff * z ^ (n + 1) +
        ∑ i ∈ Finset.range (n + 1), q.coeff i * z ^ i)
        (∑ i ∈ Finset.range (n + 1), q.coeff i * z ^ i)
      rw [add_sub_cancel_right] at hsub
      have hcomm : (∑ i ∈ Finset.range (n + 1), q.coeff i * z ^ i) +
          q.leadingCoeff * z ^ (n + 1) =
          q.leadingCoeff * z ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), q.coeff i * z ^ i :=
        add_comm _ _
      rw [heval, hcomm]
      linarith
    have hlead : ‖q.leadingCoeff * z ^ (n + 1)‖ = a * ‖z‖ ^ (n + 1) := by
      rw [norm_mul, norm_pow]
    have hpow1 : 1 ≤ ‖z‖ ^ (n + 1) := one_le_pow₀ hz1
    calc a / 2 ≤ (a / 2) * ‖z‖ ^ (n + 1) := le_mul_of_one_le_right (by positivity) hpow1
      _ = a * ‖z‖ ^ (n + 1) - (a / 2) * ‖z‖ ^ (n + 1) := by ring
      _ ≤ ‖q.leadingCoeff * z ^ (n + 1)‖ -
            ‖∑ i ∈ Finset.range (n + 1), q.coeff i * z ^ i‖ := by linarith [hlead, htail]
      _ ≤ ‖q.eval z‖ := htri

theorem besselJ0_transcendental_over_poly :
    ∀ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 →
      ∃ z : ℂ, MvPolynomial.eval (fun i : Fin 2 => if i = 0 then z else Complex.besselJ 0 z) P ≠ 0 := by
  intro P hP
  by_contra hzero
  push Not at hzero
  set Q : Polynomial (Polynomial ℂ) := toPoly2 P
  have hQ : Q ≠ 0 := by
    intro h0
    apply hP
    rw [← fromPoly2_toPoly2 P]
    simp [Q, h0]
  set d : ℕ := Q.natDegree
  have hQd : Q.coeff d ≠ 0 := by
    simpa [d] using Polynomial.leadingCoeff_ne_zero.mpr hQ
  have hsum_zero : ∀ z : ℂ,
      ∑ j ∈ Finset.range (d + 1), (Q.coeff j).eval z * (Complex.besselJ 0 z) ^ j = 0 := by
    intro z
    have h1 := eval₂_toPoly2 P z (Complex.besselJ 0 z)
    rw [Polynomial.eval₂_eq_sum_range] at h1
    change ∑ j ∈ Finset.range (d + 1), (Q.coeff j).eval z * (Complex.besselJ 0 z) ^ j = _ at h1
    exact h1.trans (hzero z)
  cases hd : d with
  | zero =>
    apply hQd
    exact Polynomial.funext fun z => by
      have hz := hsum_zero z
      simpa [hd] using hz
  | succ d' =>
    have hQd' : Q.coeff (d' + 1) ≠ 0 := hd ▸ hQd
    set c : ℝ := ‖(Q.coeff (d' + 1)).leadingCoeff‖ / 2
    have hc : 0 < c := by
      dsimp [c]
      exact half_pos (norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQd'))
    obtain ⟨T_lead, _, hlead_bd⟩ := poly_eval_norm_ge_const hQd'
    set M : ℕ := (Finset.range (d' + 1)).sup (fun j => (Q.coeff j).natDegree)
    set K : ℝ := ∑ j ∈ Finset.range (d' + 1),
      ∑ i ∈ Finset.range ((Q.coeff j).natDegree + 1), ‖(Q.coeff j).coeff i‖
    obtain ⟨T_super, hsuper⟩ := besselJ0_imag_axis_superpoly (M + 1)
    set t : ℝ := max (max T_lead T_super) (max 2 ((K + 1) / c + 1))
    have ht_lead : T_lead ≤ t := (le_max_left _ _).trans (le_max_left _ _)
    have ht_super : T_super ≤ t := (le_max_right _ _).trans (le_max_left _ _)
    have ht2 : 2 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
    have htKc : (K + 1) / c + 1 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
    have ht1 : 1 ≤ t := by linarith
    have ht0 : 0 ≤ t := by linarith
    set z : ℂ := Complex.I * (t : ℂ)
    have hz_norm : ‖z‖ = t := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    have hJ_ge : t ^ (M + 1) ≤ ‖Complex.besselJ 0 z‖ := hsuper t ht_super
    have hJ1 : 1 ≤ ‖Complex.besselJ 0 z‖ := (one_le_pow₀ ht1).trans hJ_ge
    have hJ0 : 0 < ‖Complex.besselJ 0 z‖ := lt_of_lt_of_le zero_lt_one hJ1
    have hlead_z : c ≤ ‖(Q.coeff (d' + 1)).eval z‖ := hlead_bd z (hz_norm.symm ▸ ht_lead)
    have hlow_norm : ‖∑ j ∈ Finset.range (d' + 1),
        (Q.coeff j).eval z * (Complex.besselJ 0 z) ^ j‖ ≤
        K * t ^ M * ‖Complex.besselJ 0 z‖ ^ d' := by
      calc ‖∑ j ∈ Finset.range (d' + 1), (Q.coeff j).eval z * (Complex.besselJ 0 z) ^ j‖
          ≤ ∑ j ∈ Finset.range (d' + 1),
              ‖(Q.coeff j).eval z * (Complex.besselJ 0 z) ^ j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (d' + 1),
              ((∑ i ∈ Finset.range ((Q.coeff j).natDegree + 1), ‖(Q.coeff j).coeff i‖) * t ^ M) *
                ‖Complex.besselJ 0 z‖ ^ d' := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_le : j ≤ d' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hdeg_le : (Q.coeff j).natDegree ≤ M :=
              Finset.le_sup (f := fun j => (Q.coeff j).natDegree) hj
            have h1 := poly_eval_norm_le (Q.coeff j) (hz_norm.symm ▸ ht1)
            rw [hz_norm] at h1
            have h2 : (∑ i ∈ Finset.range ((Q.coeff j).natDegree + 1), ‖(Q.coeff j).coeff i‖) *
                t ^ (Q.coeff j).natDegree ≤
                (∑ i ∈ Finset.range ((Q.coeff j).natDegree + 1), ‖(Q.coeff j).coeff i‖) *
                  t ^ M :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 hdeg_le)
                (Finset.sum_nonneg fun _ _ => norm_nonneg _)
            rw [norm_mul, norm_pow]
            exact mul_le_mul (h1.trans h2) (pow_le_pow_right₀ hJ1 hj_le) (by positivity) (by positivity)
        _ = K * t ^ M * ‖Complex.besselJ 0 z‖ ^ d' := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hstrict : K * t ^ M < c * ‖Complex.besselJ 0 z‖ := by
      have hdiv : (K + 1) / c ≤ t := by linarith
      have hKc : K + 1 ≤ t * c := (div_le_iff₀ hc).mp hdiv
      have hlt_K : K * t ^ M < (K + 1) * t ^ M := by
        have : 0 < t ^ M := pow_pos (by linarith) M
        nlinarith
      calc K * t ^ M < (K + 1) * t ^ M := hlt_K
        _ ≤ (c * t) * t ^ M := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = c * t ^ (M + 1) := by rw [pow_succ']; ring
        _ ≤ c * ‖Complex.besselJ 0 z‖ := mul_le_mul_of_nonneg_left hJ_ge hc.le
    have hsplit : (∑ j ∈ Finset.range (d' + 1), (Q.coeff j).eval z * (Complex.besselJ 0 z) ^ j) +
        (Q.coeff (d' + 1)).eval z * (Complex.besselJ 0 z) ^ (d' + 1) = 0 := by
      have h := hsum_zero z
      rw [hd, Finset.sum_range_succ] at h
      exact h
    have heq_norm : ‖(Q.coeff (d' + 1)).eval z * (Complex.besselJ 0 z) ^ (d' + 1)‖ =
        ‖∑ j ∈ Finset.range (d' + 1), (Q.coeff j).eval z * (Complex.besselJ 0 z) ^ j‖ := by
      rw [eq_neg_of_add_eq_zero_right hsplit, norm_neg]
    have hge_top : c * ‖Complex.besselJ 0 z‖ * ‖Complex.besselJ 0 z‖ ^ d' ≤
        ‖(Q.coeff (d' + 1)).eval z * (Complex.besselJ 0 z) ^ (d' + 1)‖ := by
      rw [norm_mul, norm_pow, pow_succ']
      calc c * ‖Complex.besselJ 0 z‖ * ‖Complex.besselJ 0 z‖ ^ d'
          = c * (‖Complex.besselJ 0 z‖ * ‖Complex.besselJ 0 z‖ ^ d') := by ring
        _ ≤ ‖(Q.coeff (d' + 1)).eval z‖ * (‖Complex.besselJ 0 z‖ * ‖Complex.besselJ 0 z‖ ^ d') :=
            mul_le_mul_of_nonneg_right hlead_z (by positivity)
    have hlt_prod : K * t ^ M * ‖Complex.besselJ 0 z‖ ^ d' <
        c * ‖Complex.besselJ 0 z‖ * ‖Complex.besselJ 0 z‖ ^ d' :=
      mul_lt_mul_of_pos_right hstrict (pow_pos hJ0 d')
    linarith

/- ## Section 3: Analytic Derivative Identities and `besselD` Chain Rule -/

private lemma hasDerivAt_regularizedHGFun_nat (r : ℕ) (z : ℂ) :
    HasDerivAt (Complex.regularizedHGFun 0 {((r : ℂ) + 1)})
      (Complex.regularizedHGFun 0 {(((r + 1 : ℕ) : ℂ) + 1)} z) z := by
  let g : ℕ → ℂ → ℂ := fun n w => w ^ n * Complex.regularizedHGFunCoeff 0 {((r : ℂ) + 1)} n
  let g' : ℕ → ℂ → ℂ := fun n w => match n with
    | 0 => 0
    | k + 1 => w ^ k * Complex.regularizedHGFunCoeff 0 {(((r + 1 : ℕ) : ℂ) + 1)} k
  let u : ℕ → ℝ := fun n => match n with
    | 0 => 0
    | k + 1 => (‖z‖ + 1) ^ k / (k.factorial : ℝ)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    simpa [u] using Real.summable_pow_div_factorial (‖z‖ + 1)
  have hg : ∀ n y, y ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    cases n with
    | zero =>
      simpa [g, g'] using hasDerivAt_const y (Complex.regularizedHGFunCoeff 0 {((r : ℂ) + 1)} 0)
    | succ k =>
      have hd := (hasDerivAt_pow (k + 1) y).mul_const
        (Complex.regularizedHGFunCoeff 0 {((r : ℂ) + 1)} (k + 1))
      have hcoeff : ((k + 1 : ℕ) : ℂ) * Complex.regularizedHGFunCoeff 0 {((r : ℂ) + 1)} (k + 1) =
          Complex.regularizedHGFunCoeff 0 {(((r + 1 : ℕ) : ℂ) + 1)} k := by
        rw [regularizedHGFunCoeff_zero_singleton_nat, regularizedHGFunCoeff_zero_singleton_nat]
        have hk1 : ((k + 1).factorial : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hidx : r + (k + 1) = (r + 1) + k := by omega
        have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hf_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hrf_ne : (((r + 1) + k).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hidx, hk1]
        field_simp
      refine hd.congr_deriv ?_
      dsimp [g']
      rw [← hcoeff]
      push_cast
      ring
  have hg' : ∀ n y, y ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) → ‖g' n y‖ ≤ u n := by
    intro n y hy
    cases n with
    | zero => simp [g', u]
    | succ k =>
      have hy_lt : ‖y‖ < ‖z‖ + 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
      dsimp [g', u]
      rw [norm_mul, norm_pow, regularizedHGFunCoeff_zero_singleton_nat, one_div, norm_inv,
        norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have hrf_ge : (1 : ℝ) ≤ ((r + 1 + k).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (r + 1 + k)
      have hcoeff_le : ((k.factorial : ℝ) * ((r + 1 + k).factorial : ℝ))⁻¹ ≤
          (k.factorial : ℝ)⁻¹ := by
        rw [inv_le_inv₀ (by positivity) hk_pos]
        exact le_mul_of_one_le_right hk_pos.le hrf_ge
      calc ‖y‖ ^ k * ((k.factorial : ℝ) * ((r + 1 + k).factorial : ℝ))⁻¹
          ≤ (‖z‖ + 1) ^ k * (k.factorial : ℝ)⁻¹ :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hy_lt.le k) hcoeff_le (by positivity)
              (by positivity)
        _ = (‖z‖ + 1) ^ k / (k.factorial : ℝ) := by rw [div_eq_mul_inv]
  have hz_mem : z ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) := by
    simp [Metric.mem_ball, dist_zero_right]
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) := by
    simp only [Metric.mem_ball, dist_self]
    positivity
  have hg0 : Summable fun n => g n 0 := by
    simpa [g] using Complex.summable_pow_mul_regularizedHGFunCoeff_zero (b := {((r : ℂ) + 1)}) 0
  have hmain := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball Metric.isPreconnected_ball
    hg hg' h0_mem hg0 hz_mem
  have hg'_summ : Summable fun n => g' n z := Summable.of_norm_bounded hu (fun n => hg' n z hz_mem)
  have hderiv_eq : ∑' n, g' n z = Complex.regularizedHGFun 0 {(((r + 1 : ℕ) : ℂ) + 1)} z := by
    rw [hg'_summ.tsum_eq_zero_add]
    simp [g', Complex.regularizedHGFun, Complex.regularizedHGFunSeries,
      FormalMultilinearSeries.sum]
  have hfun_eq : (fun w => ∑' n, g n w) = Complex.regularizedHGFun 0 {((r : ℂ) + 1)} := by
    ext w
    simp [g, Complex.regularizedHGFun, Complex.regularizedHGFunSeries, FormalMultilinearSeries.sum]
  rwa [hfun_eq, hderiv_eq] at hmain

private lemma hasDerivAt_quad (z : ℂ) :
    HasDerivAt (fun w : ℂ => -(w / 2) ^ 2) (-(z / 2)) z :=
  (((hasDerivAt_id' z).div_const 2).pow 2).neg.congr_deriv (by ring)

private lemma hasDerivAt_comp_quad {f : ℂ → ℂ} {f' : ℂ} {z : ℂ}
    (hf : HasDerivAt f f' (-(z / 2) ^ 2)) :
    HasDerivAt (fun w : ℂ => f (-(w / 2) ^ 2)) (f' * -(z / 2)) z :=
  HasDerivAt.comp z hf (hasDerivAt_quad z)

private lemma hasDerivAt_besselJ0 (z : ℂ) :
    HasDerivAt (Complex.besselJ 0) (-Complex.besselJ 1 z) z := by
  have hfun : Complex.besselJ 0 = fun w => Complex.regularizedHGFun 0 {1} (-(w / 2) ^ 2) :=
    funext besselJ0_eq_regularized
  rw [hfun]
  have hF := hasDerivAt_regularizedHGFun_nat 0 (-(z / 2) ^ 2)
  have hset0 : ({((0 : ℕ) : ℂ) + 1} : Multiset ℂ) = {1} := by norm_num
  have hset1 : ({(((0 + 1 : ℕ) : ℂ) + 1)} : Multiset ℂ) = {2} := by norm_num
  rw [hset0, hset1] at hF
  refine (hasDerivAt_comp_quad hF).congr_deriv ?_
  rw [besselJ1_eq_regularized]; ring

private lemma hasDerivAt_besselJ1 (z : ℂ) :
    HasDerivAt (Complex.besselJ 1)
      ((1 / 2 : ℂ) * Complex.regularizedHGFun 0 {2} (-(z / 2) ^ 2) +
        (-(z / 2) ^ 2) * Complex.regularizedHGFun 0 {3} (-(z / 2) ^ 2)) z := by
  have hfun : Complex.besselJ 1 =
      fun w => (w / 2) * Complex.regularizedHGFun 0 {2} (-(w / 2) ^ 2) :=
    funext besselJ1_eq_regularized
  rw [hfun]
  have hF := hasDerivAt_regularizedHGFun_nat 1 (-(z / 2) ^ 2)
  have hset1 : ({((1 : ℕ) : ℂ) + 1} : Multiset ℂ) = {2} := by norm_num
  have hset2 : ({(((1 + 1 : ℕ) : ℂ) + 1)} : Multiset ℂ) = {3} := by norm_num
  rw [hset1, hset2] at hF
  exact (((hasDerivAt_id' z).div_const 2).mul (hasDerivAt_comp_quad hF)).congr_deriv (by ring)

private lemma z_mul_deriv_besselJ1 (z : ℂ) :
    z * deriv (Complex.besselJ 1) z = z * Complex.besselJ 0 z - Complex.besselJ 1 z := by
  rw [(hasDerivAt_besselJ1 z).deriv, besselJ0_eq_regularized, besselJ1_eq_regularized]
  have hrec := Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul (1 : ℂ) (-(z / 2) ^ 2)
  have h2 : (1 : ℂ) + 1 = 2 := by norm_num
  have h3 : (1 : ℂ) + 2 = 3 := by norm_num
  rw [h2, h3] at hrec
  linear_combination -z * hrec

private def besselVec (z : ℂ) : Fin 3 → ℂ :=
  fun i => if i = 0 then z else if i = 1 then Complex.besselJ 0 z else Complex.besselJ 1 z

private def besselEval (P : MvPolynomial (Fin 3) ℂ) (z : ℂ) : ℂ :=
  MvPolynomial.eval (besselVec z) P

private lemma hasDerivAt_besselEval (P : MvPolynomial (Fin 3) ℂ) (z : ℂ) :
    HasDerivAt (besselEval P)
      (besselEval (MvPolynomial.pderiv 0 P) z +
        besselEval (MvPolynomial.pderiv 1 P) z * (-Complex.besselJ 1 z) +
        besselEval (MvPolynomial.pderiv 2 P) z * deriv (Complex.besselJ 1) z) z := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hc : besselEval (MvPolynomial.C c) = fun _ => c := by ext w; simp [besselEval]
    rw [hc]
    refine (hasDerivAt_const z c).congr_deriv ?_
    simp [besselEval]
  | add p q hp hq =>
    have hadd : besselEval (p + q) = fun w => besselEval p w + besselEval q w := by
      ext w; simp [besselEval]
    rw [hadd]
    refine (hp.add hq).congr_deriv ?_
    simp only [map_add, besselEval]
    ring
  | mul_X p i hp =>
    have hmul : besselEval (p * MvPolynomial.X i) = fun w => besselEval p w * besselVec w i := by
      ext w; simp [besselEval]
    rw [hmul]
    fin_cases i
    · have hi : HasDerivAt (fun w => besselVec w 0) 1 z := by
        simpa [besselVec] using hasDerivAt_id' z
      refine (hp.mul hi).congr_deriv ?_
      simp [besselEval, besselVec]
      ring
    · have hi : HasDerivAt (fun w => besselVec w 1) (-Complex.besselJ 1 z) z := by
        simpa [besselVec] using hasDerivAt_besselJ0 z
      refine (hp.mul hi).congr_deriv ?_
      simp [besselEval, besselVec]
      ring
    · have hi : HasDerivAt (fun w => besselVec w 2) (deriv (Complex.besselJ 1) z) z := by
        simpa [besselVec] using (hasDerivAt_besselJ1 z).differentiableAt.hasDerivAt
      refine (hp.mul hi).congr_deriv ?_
      simp [besselEval, besselVec]
      ring

private lemma z_mul_deriv_besselEval (P : MvPolynomial (Fin 3) ℂ) (z : ℂ) :
    z * deriv (besselEval P) z = besselEval (besselD P) z := by
  rw [(hasDerivAt_besselEval P z).deriv]
  have hD : besselEval (besselD P) z =
      z * besselEval (MvPolynomial.pderiv 0 P) z -
        z * Complex.besselJ 1 z * besselEval (MvPolynomial.pderiv 1 P) z +
        (z * Complex.besselJ 0 z - Complex.besselJ 1 z) *
          besselEval (MvPolynomial.pderiv 2 P) z := by
    simp [besselD, besselEval, besselVec]
  rw [hD, ← z_mul_deriv_besselJ1 z]
  ring

private lemma besselEval_besselD_eq_zero {P : MvPolynomial (Fin 3) ℂ}
    (h : ∀ z : ℂ, besselEval P z = 0) : ∀ z : ℂ, besselEval (besselD P) z = 0 := by
  intro z
  have hfun : besselEval P = fun _ => 0 := funext h
  have hd : deriv (besselEval P) z = 0 := by rw [hfun]; simp
  rw [← z_mul_deriv_besselEval P z, hd, mul_zero]

private lemma analyticOnNhd_besselEval2 (P : MvPolynomial (Fin 2) ℂ) :
    AnalyticOnNhd ℂ (besselEval2 P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hc : besselEval2 (MvPolynomial.C c) = fun _ => c := by ext z; simp [besselEval2]
    rw [hc]
    exact analyticOnNhd_const
  | add p q hp hq =>
    have hadd : besselEval2 (p + q) = fun z => besselEval2 p z + besselEval2 q z := by
      ext z; simp [besselEval2]
    rw [hadd]
    exact hp.add hq
  | mul_X p i hp =>
    have hmul : besselEval2 (p * MvPolynomial.X i) =
        fun z => besselEval2 p z * besselVec2 z i := by
      ext z; simp [besselEval2]
    rw [hmul]
    refine hp.mul ?_
    fin_cases i
    · simpa [besselVec2] using analyticOnNhd_id
    · simpa [besselVec2] using Complex.analyticOnNhd_besselJ_int 0

private lemma analyticOnNhd_besselEval (P : MvPolynomial (Fin 3) ℂ) :
    AnalyticOnNhd ℂ (besselEval P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hc : besselEval (MvPolynomial.C c) = fun _ => c := by ext z; simp [besselEval]
    rw [hc]
    exact analyticOnNhd_const
  | add p q hp hq =>
    have hadd : besselEval (p + q) = fun z => besselEval p z + besselEval q z := by
      ext z; simp [besselEval]
    rw [hadd]
    exact hp.add hq
  | mul_X p i hp =>
    have hmul : besselEval (p * MvPolynomial.X i) =
        fun z => besselEval p z * besselVec z i := by
      ext z; simp [besselEval]
    rw [hmul]
    refine hp.mul ?_
    fin_cases i
    · simpa [besselVec] using analyticOnNhd_id
    · simpa [besselVec] using Complex.analyticOnNhd_besselJ_int 0
    · simpa [besselVec] using Complex.analyticOnNhd_besselJ_int 1

/- ## Section 4: Minimal `X 2`-Degree Semi-Invariant and Gauss Divisibility -/

private def cycle3 : Fin 3 ≃ Fin 3 where
  toFun := fun i => if i = 0 then 1 else if i = 1 then 2 else 0
  invFun := fun i => if i = 0 then 2 else if i = 1 then 0 else 1
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def splitX2 : MvPolynomial (Fin 3) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin 2) ℂ) :=
  (MvPolynomial.renameEquiv ℂ cycle3).trans (MvPolynomial.finSuccEquiv ℂ 2)

private def embed23 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then MvPolynomial.X 0 else MvPolynomial.X 1)

private lemma splitX2_C (c : ℂ) :
    splitX2 (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
  rfl

private lemma splitX2_X0 : splitX2 (MvPolynomial.X 0) = Polynomial.C (MvPolynomial.X 0) := by
  change (MvPolynomial.finSuccEquiv ℂ 2) ((MvPolynomial.renameEquiv ℂ cycle3) (MvPolynomial.X 0)) =
    Polynomial.C (MvPolynomial.X (0 : Fin 2))
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  change (MvPolynomial.finSuccEquiv ℂ 2) (MvPolynomial.X (0 : Fin 2).succ) = _
  exact MvPolynomial.finSuccEquiv_X_succ

private lemma splitX2_X1 : splitX2 (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 1) := by
  change (MvPolynomial.finSuccEquiv ℂ 2) ((MvPolynomial.renameEquiv ℂ cycle3) (MvPolynomial.X 1)) =
    Polynomial.C (MvPolynomial.X (1 : Fin 2))
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  change (MvPolynomial.finSuccEquiv ℂ 2) (MvPolynomial.X (1 : Fin 2).succ) = _
  exact MvPolynomial.finSuccEquiv_X_succ

private lemma splitX2_X2 : splitX2 (MvPolynomial.X 2) = Polynomial.X := by
  change (MvPolynomial.finSuccEquiv ℂ 2) ((MvPolynomial.renameEquiv ℂ cycle3) (MvPolynomial.X 2)) =
    Polynomial.X
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  change (MvPolynomial.finSuccEquiv ℂ 2) (MvPolynomial.X 0) = Polynomial.X
  exact MvPolynomial.finSuccEquiv_X_zero

private lemma splitX2_embed23 (r : MvPolynomial (Fin 2) ℂ) :
    splitX2 (embed23 r) = Polynomial.C r := by
  induction r using MvPolynomial.induction_on with
  | C c =>
    rw [embed23, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, splitX2_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [embed23, map_mul, map_mul]
    change splitX2 (embed23 p) * splitX2 ((MvPolynomial.aeval _) (MvPolynomial.X i)) = _
    rw [hp, MvPolynomial.aeval_X]
    fin_cases i
    · simp [splitX2_X0]
    · simp [splitX2_X1]

private lemma splitX2_symm_C (r : MvPolynomial (Fin 2) ℂ) :
    splitX2.symm (Polynomial.C r) = embed23 r := by
  rw [← splitX2_embed23 r, AlgEquiv.symm_apply_apply]

private lemma besselEval_embed23 (r : MvPolynomial (Fin 2) ℂ) (z : ℂ) :
    besselEval (embed23 r) z = besselEval2 r z := by
  induction r using MvPolynomial.induction_on with
  | C c => simp [embed23, besselEval, besselEval2]
  | add p q hp hq =>
    rw [map_add]
    simp only [besselEval, besselEval2, MvPolynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    rw [map_mul]
    simp only [besselEval, besselEval2, MvPolynomial.eval_mul] at hp ⊢
    rw [hp]
    fin_cases i <;> simp [embed23, besselVec, besselVec2]

private lemma vanishes_of_C_mul_vanishes {r : MvPolynomial (Fin 2) ℂ} (hr : r ≠ 0)
    {f : Polynomial (MvPolynomial (Fin 2) ℂ)}
    (h : ∀ z : ℂ, besselEval (splitX2.symm (Polynomial.C r * f)) z = 0) :
    ∀ z : ℂ, besselEval (splitX2.symm f) z = 0 := by
  have hmul : ∀ z ∈ (Set.univ : Set ℂ), besselEval2 r z * besselEval (splitX2.symm f) z = 0 := by
    intro z _
    have hz := h z
    rw [map_mul, splitX2_symm_C] at hz
    dsimp [besselEval] at hz
    rw [MvPolynomial.eval_mul] at hz
    change besselEval (embed23 r) z * besselEval (splitX2.symm f) z = 0 at hz
    rw [besselEval_embed23] at hz
    exact hz
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero
      (analyticOnNhd_besselEval2 r) (analyticOnNhd_besselEval (splitX2.symm f))
      hmul isPreconnected_univ with hr_zero | hf_zero
  · exfalso
    obtain ⟨z, hz⟩ := besselJ0_transcendental_over_poly r hr
    exact hz (hr_zero z (Set.mem_univ z))
  · exact fun z => hf_zero z (Set.mem_univ z)

private lemma exists_pseudo_div {R : Type*} [CommRing R] {Q : Polynomial R} (hQ : 0 < Q.natDegree) :
    ∀ G : Polynomial R, ∃ (k : ℕ) (M Rem : Polynomial R),
      Polynomial.C (Q.leadingCoeff ^ k) * G = M * Q + Rem ∧
        (Rem = 0 ∨ Rem.natDegree < Q.natDegree) := by
  intro G
  induction hn : G.natDegree using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_cases hlt : G.natDegree < Q.natDegree
    · refine ⟨0, 0, G, by simp, Or.inr hlt⟩
    · have hle : Q.natDegree ≤ G.natDegree := Nat.le_of_not_lt hlt
      have hG_pos : 0 < G.natDegree := lt_of_lt_of_le hQ hle
      have hred : (Q.cancelLeads G).natDegree < G.natDegree :=
        Polynomial.natDegree_cancelLeads_lt_of_natDegree_le_natDegree hle hG_pos
      obtain ⟨k, M, Rem, heq, hrem⟩ :=
        ih (Q.cancelLeads G).natDegree (hn ▸ hred) (Q.cancelLeads G) rfl
      have hcl : Q.cancelLeads G =
          Polynomial.C Q.leadingCoeff * G -
            Polynomial.C G.leadingCoeff * Polynomial.X ^ (G.natDegree - Q.natDegree) * Q := by
        rw [Polynomial.cancelLeads, tsub_eq_zero_iff_le.mpr hle, pow_zero, mul_one]
      refine ⟨k + 1, M + Polynomial.C (Q.leadingCoeff ^ k) *
          (Polynomial.C G.leadingCoeff * Polynomial.X ^ (G.natDegree - Q.natDegree)), Rem, ?_, hrem⟩
      calc Polynomial.C (Q.leadingCoeff ^ (k + 1)) * G
          = Polynomial.C (Q.leadingCoeff ^ k) * (Polynomial.C Q.leadingCoeff * G) := by
            rw [pow_succ, map_mul]; ring
        _ = Polynomial.C (Q.leadingCoeff ^ k) * (Q.cancelLeads G +
              Polynomial.C G.leadingCoeff * Polynomial.X ^ (G.natDegree - Q.natDegree) * Q) := by
            rw [hcl]; ring
        _ = (M * Q + Rem) + Polynomial.C (Q.leadingCoeff ^ k) *
              (Polynomial.C G.leadingCoeff * Polynomial.X ^ (G.natDegree - Q.natDegree)) * Q := by
            rw [mul_add, heq]; ring
        _ = _ := by ring

private lemma exists_semi_invariant {P₀ : MvPolynomial (Fin 3) ℂ} (hP₀ : P₀ ≠ 0)
    (hvan₀ : ∀ z : ℂ, besselEval P₀ z = 0) :
    ∃ Q M : MvPolynomial (Fin 3) ℂ,
      Q ≠ 0 ∧ 0 < (splitX2 Q).natDegree ∧ besselD Q = M * Q := by
  classical
  let _inst : NormalizedGCDMonoid (MvPolynomial (Fin 2) ℂ) := Classical.arbitrary _
  have hex : ∃ d : ℕ, ∃ f : Polynomial (MvPolynomial (Fin 2) ℂ),
      f ≠ 0 ∧ f.natDegree = d ∧ ∀ z : ℂ, besselEval (splitX2.symm f) z = 0 := by
    refine ⟨(splitX2 P₀).natDegree, splitX2 P₀, ?_, rfl, ?_⟩
    · exact fun h => hP₀ (splitX2.injective (by simpa using h))
    · simpa [AlgEquiv.symm_apply_apply] using hvan₀
  let d_min : ℕ := Nat.find hex
  obtain ⟨f₁, hf₁_ne, hf₁_deg, hf₁_van⟩ := Nat.find_spec hex
  let q : Polynomial (MvPolynomial (Fin 2) ℂ) := f₁.primPart
  let Q : MvPolynomial (Fin 3) ℂ := splitX2.symm q
  have hq_prim : q.IsPrimitive := f₁.isPrimitive_primPart
  have hq_ne : q ≠ 0 := hq_prim.ne_zero
  have hQ_ne : Q ≠ 0 := fun h => hq_ne (splitX2.symm.injective (by simpa [Q] using h))
  have hq_deg : q.natDegree = d_min := by rw [Polynomial.natDegree_primPart, hf₁_deg]
  have hQ_van : ∀ z : ℂ, besselEval Q z = 0 := by
    have hcont : f₁.content ≠ 0 := by rwa [Ne, Polynomial.content_eq_zero_iff]
    refine vanishes_of_C_mul_vanishes hcont ?_
    simpa [q, ← f₁.eq_C_content_mul_primPart] using hf₁_van
  have hpos : 0 < q.natDegree := by
    by_contra hnot
    have hdeg0 : q.natDegree = 0 := Nat.eq_zero_of_not_pos hnot
    have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hcoeff0 : q.coeff 0 ≠ 0 := fun h => hq_ne (by rw [hqC, h, map_zero])
    obtain ⟨z, hz⟩ := besselJ0_transcendental_over_poly (q.coeff 0) hcoeff0
    have hQ0 := hQ_van z
    have hQeq : Q = embed23 (q.coeff 0) := by
      dsimp [Q]
      conv_lhs => rw [hqC, splitX2_symm_C]
    rw [hQeq, besselEval_embed23] at hQ0
    exact hz hQ0
  let G : Polynomial (MvPolynomial (Fin 2) ℂ) := splitX2 (besselD Q)
  have hG_van : ∀ z : ℂ, besselEval (splitX2.symm G) z = 0 := by
    simpa [G, AlgEquiv.symm_apply_apply] using besselEval_besselD_eq_zero hQ_van
  obtain ⟨k, M₀, Rem, hdiv, hrem⟩ := exists_pseudo_div hpos G
  have hRem_van : ∀ z : ℂ, besselEval (splitX2.symm Rem) z = 0 := by
    intro z
    have heq_rem : Rem = Polynomial.C (q.leadingCoeff ^ k) * G - M₀ * q := eq_sub_of_add_eq' hdiv.symm
    have heval := congrArg (fun x => besselEval (splitX2.symm x) z) heq_rem
    simp only [map_sub, map_mul, splitX2_symm_C] at heval
    have hG0 := hG_van z
    have hQ0 := hQ_van z
    change besselEval (splitX2.symm q) z = 0 at hQ0
    simp only [besselEval, MvPolynomial.eval_sub, MvPolynomial.eval_mul] at heval hG0 hQ0 ⊢
    rw [heval, hG0, hQ0, mul_zero, mul_zero, sub_zero]
  have hRem_zero : Rem = 0 := by
    by_contra hR_ne
    rcases hrem with rfl | hR_lt
    · exact hR_ne rfl
    · have hlt' : Rem.natDegree < Nat.find hex := by simpa [d_min, ← hq_deg] using hR_lt
      exact Nat.find_min hex hlt' ⟨Rem, hR_ne, rfl, hRem_van⟩
  rw [hRem_zero, add_zero] at hdiv
  have hq_dvd_G : q ∣ G := by
    by_cases hG0 : G = 0
    · rw [hG0]; exact dvd_zero q
    · have hc0 : q.leadingCoeff ^ k ≠ 0 := pow_ne_zero k (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)
      have hC0 : Polynomial.C (q.leadingCoeff ^ k) ≠ 0 := Polynomial.C_ne_zero.mpr hc0
      have hCG0 : Polynomial.C (q.leadingCoeff ^ k) * G ≠ 0 := mul_ne_zero hC0 hG0
      have hdvd1 : q ∣ (Polynomial.C (q.leadingCoeff ^ k) * G).primPart :=
        (hq_prim.dvd_primPart_iff_dvd hCG0).mpr ⟨M₀, by rw [hdiv, mul_comm]⟩
      have hassoc : Associated (Polynomial.C (q.leadingCoeff ^ k) * G).primPart G.primPart :=
        (Polynomial.associated_primPart_mul hCG0).trans
          (associated_unit_mul_left _ _ (Polynomial.isUnit_primPart_C _))
      exact (hdvd1.trans hassoc.dvd).trans (Polynomial.primPart_dvd G)
  obtain ⟨m_poly, hm_poly⟩ := hq_dvd_G
  refine ⟨Q, splitX2.symm m_poly, hQ_ne, by simpa [Q, AlgEquiv.apply_symm_apply] using hpos, ?_⟩
  have h_apply := congrArg splitX2.symm hm_poly
  rw [map_mul] at h_apply
  simpa [G, Q, AlgEquiv.symm_apply_apply, mul_comm] using h_apply

/- ## Section 5: Joint `(X 1, X 2)`-Degree Weight Parts and Headline Proof -/

private def xyDeg (s : Fin 3 →₀ ℕ) : ℕ := s 1 + s 2

private def zDeg (s : Fin 3 →₀ ℕ) : ℕ := s 0

private lemma xyDeg_add (u v : Fin 3 →₀ ℕ) : xyDeg (u + v) = xyDeg u + xyDeg v := by
  simp [xyDeg]; omega

private lemma zDeg_add (u v : Fin 3 →₀ ℕ) : zDeg (u + v) = zDeg u + zDeg v := by
  simp [zDeg]

private def weightPart (w : (Fin 3 →₀ ℕ) → ℕ) (d : ℕ) (P : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ :=
  ∑ s ∈ P.support.filter (fun s => w s = d), MvPolynomial.monomial s (P.coeff s)

private lemma coeff_weightPart (w : (Fin 3 →₀ ℕ) → ℕ) (d : ℕ) (P : MvPolynomial (Fin 3) ℂ)
    (s : Fin 3 →₀ ℕ) :
    (weightPart w d P).coeff s = if w s = d then P.coeff s else 0 := by
  classical
  simp only [weightPart, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hmem : s ∈ P.support
  · by_cases hw : w s = d
    · simp only [hw, ↓reduceIte]
      trans (if s = s then P.coeff s else 0)
      · refine Finset.sum_eq_single s (fun t _ hts => by simp [hts]) (fun hs => ?_)
        exact (hs (Finset.mem_filter.mpr ⟨hmem, hw⟩)).elim
      · simp
    · simp only [hw, ↓reduceIte]
      refine Finset.sum_eq_zero fun t ht => ?_
      have hne : t ≠ s := fun h => hw (h ▸ (Finset.mem_filter.mp ht).2)
      simp [hne]
  · have hP0 : P.coeff s = 0 := MvPolynomial.notMem_support_iff.mp hmem
    rw [hP0, ite_self]
    refine Finset.sum_eq_zero fun t ht => ?_
    have hne : t ≠ s := fun h => hmem (h ▸ (Finset.mem_filter.mp ht).1)
    simp [hne]

private lemma support_weightPart_subset (w : (Fin 3 →₀ ℕ) → ℕ) (d : ℕ) (P : MvPolynomial (Fin 3) ℂ)
    {s : Fin 3 →₀ ℕ} (hs : s ∈ (weightPart w d P).support) : w s = d := by
  have hnz : (weightPart w d P).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  rw [coeff_weightPart] at hnz
  by_contra hne
  simp [hne] at hnz

private lemma weightPart_eq_self_of_forall {w : (Fin 3 →₀ ℕ) → ℕ} {d : ℕ}
    {P : MvPolynomial (Fin 3) ℂ} (h : ∀ s ∈ P.support, w s = d) :
    weightPart w d P = P := by
  ext s
  rw [coeff_weightPart]
  by_cases hs : s ∈ P.support
  · simp [h s hs]
  · have h0 : P.coeff s = 0 := MvPolynomial.notMem_support_iff.mp hs
    simp [h0]

private lemma weightPart_max_ne_zero (w : (Fin 3 →₀ ℕ) → ℕ) {P : MvPolynomial (Fin 3) ℂ}
    (hP : P ≠ 0) : weightPart w (P.support.sup w) P ≠ 0 := by
  have hne : P.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
  obtain ⟨s, hs_mem, hs_eq⟩ := Finset.exists_mem_eq_sup' hne w
  have hsup : P.support.sup w = w s := by
    rw [← Finset.sup'_eq_sup hne, ← hs_eq]
  intro h0
  have hcoeff := congrArg (fun R : MvPolynomial (Fin 3) ℂ => R.coeff s) h0
  rw [coeff_weightPart, AddMonoidAlgebra.coeff_zero] at hcoeff
  simp [hsup.symm] at hcoeff
  exact MvPolynomial.mem_support_iff.mp hs_mem hcoeff

private lemma weightPart_mul_top {w : (Fin 3 →₀ ℕ) → ℕ}
    (hw : ∀ u v, w (u + v) = w u + w v) {A B : MvPolynomial (Fin 3) ℂ} {dA dB : ℕ}
    (hA : ∀ u ∈ A.support, w u ≤ dA) (hB : ∀ v ∈ B.support, w v ≤ dB) :
    weightPart w (dA + dB) (A * B) = weightPart w dA A * weightPart w dB B := by
  classical
  ext s
  rw [coeff_weightPart, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  by_cases hs : w s = dA + dB
  · simp only [hs, ↓reduceIte]
    refine Finset.sum_congr rfl fun uv huv => ?_
    rcases uv with ⟨u, v⟩
    have huv_sum : u + v = s := Finset.mem_antidiagonal.mp huv
    rw [coeff_weightPart, coeff_weightPart]
    by_cases hu0 : A.coeff u = 0
    · simp [hu0]
    by_cases hv0 : B.coeff v = 0
    · simp [hv0]
    have hu_le : w u ≤ dA := hA u (MvPolynomial.mem_support_iff.mpr hu0)
    have hv_le : w v ≤ dB := hB v (MvPolynomial.mem_support_iff.mpr hv0)
    have hsum_w : w u + w v = dA + dB := by rw [← hw u v, huv_sum, hs]
    have hu_eq : w u = dA := by omega
    have hv_eq : w v = dB := by omega
    simp [hu_eq, hv_eq]
  · simp only [hs, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun uv huv => ?_
    rcases uv with ⟨u, v⟩
    have huv_sum : u + v = s := Finset.mem_antidiagonal.mp huv
    rw [coeff_weightPart, coeff_weightPart]
    split_ifs with hu hv
    · exfalso; apply hs; rw [← huv_sum, hw u v, hu, hv]
    · simp
    · simp
    · simp

private lemma exists_mem_support_mul_weight_eq {w : (Fin 3 →₀ ℕ) → ℕ}
    (hw : ∀ u v, w (u + v) = w u + w v) {A B : MvPolynomial (Fin 3) ℂ}
    (hA : A ≠ 0) (hB : B ≠ 0) :
    ∃ s ∈ (A * B).support, w s = A.support.sup w + B.support.sup w := by
  have hAt : weightPart w (A.support.sup w) A ≠ 0 := weightPart_max_ne_zero w hA
  have hBt : weightPart w (B.support.sup w) B ≠ 0 := weightPart_max_ne_zero w hB
  have hprod : weightPart w (A.support.sup w) A * weightPart w (B.support.sup w) B ≠ 0 :=
    mul_ne_zero hAt hBt
  have htop := weightPart_mul_top hw (A := A) (B := B)
    (dA := A.support.sup w) (dB := B.support.sup w)
    (fun u hu => Finset.le_sup (f := w) hu) (fun v hv => Finset.le_sup (f := w) hv)
  rw [← htop] at hprod
  have hne : (weightPart w (A.support.sup w + B.support.sup w) (A * B)).support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
  obtain ⟨s, hs⟩ := hne
  have hs_w : w s = A.support.sup w + B.support.sup w := support_weightPart_subset w _ _ hs
  have hs_mem : s ∈ (A * B).support := by
    have hnz := MvPolynomial.mem_support_iff.mp hs
    rw [coeff_weightPart] at hnz
    simp only [hs_w, ↓reduceIte] at hnz
    exact MvPolynomial.mem_support_iff.mpr hnz
  exact ⟨s, hs_mem, hs_w⟩

private lemma besselD_sum {ι : Type*} (S : Finset ι) (f : ι → MvPolynomial (Fin 3) ℂ) :
    besselD (∑ i ∈ S, f i) = ∑ i ∈ S, besselD (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using besselD_C 0
  | insert a S ha ih => simp [Finset.sum_insert ha, besselD_add, ih]

private lemma besselD_monomial_support (t : Fin 3 →₀ ℕ) (r : ℂ) {s : Fin 3 →₀ ℕ}
    (hs : s ∈ (besselD (MvPolynomial.monomial t r)).support) :
    xyDeg s = xyDeg t ∧ zDeg s ≤ zDeg t + 1 := by
  have hexp : besselD (MvPolynomial.monomial t r) =
      (MvPolynomial.X 0 * MvPolynomial.pderiv 0 (MvPolynomial.monomial t r) +
        -(MvPolynomial.X 0 * (MvPolynomial.X 2 * MvPolynomial.pderiv 1 (MvPolynomial.monomial t r)))) +
      (MvPolynomial.X 0 * (MvPolynomial.X 1 * MvPolynomial.pderiv 2 (MvPolynomial.monomial t r)) +
        -(MvPolynomial.X 2 * MvPolynomial.pderiv 2 (MvPolynomial.monomial t r))) := by
    unfold besselD; ring
  rw [hexp] at hs
  rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with hs12 | hs34
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hs12) with hs1 | hs2
    · rw [MvPolynomial.X_mul_pderiv_monomial, MvPolynomial.smul_monomial] at hs1
      have hst := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs1)
      subst hst
      exact ⟨rfl, Nat.le_succ _⟩
    · simp only [MvPolynomial.support_neg, MvPolynomial.pderiv_monomial, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial] at hs2
      have hne0 : r * (t 1 : ℂ) ≠ 0 := fun h0 => by
        have heq : MvPolynomial.monomial
            (Finsupp.single 0 1 + (Finsupp.single 2 1 + (t - Finsupp.single 1 1)))
            (1 * (1 * (r * (t 1 : ℂ)))) = 0 := by simp [h0]
        rw [heq, MvPolynomial.support_zero] at hs2
        exact Finset.notMem_empty s hs2
      have ht1_pos : 1 ≤ t 1 := Nat.pos_of_ne_zero fun h0 => hne0 (by simp [h0])
      have hst := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs2)
      subst hst
      simp only [xyDeg, zDeg, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2), Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1)]
      omega
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hs34) with hs3 | hs4
    · simp only [MvPolynomial.pderiv_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial] at hs3
      have hne0 : r * (t 2 : ℂ) ≠ 0 := fun h0 => by
        have heq : MvPolynomial.monomial
            (Finsupp.single 0 1 + (Finsupp.single 1 1 + (t - Finsupp.single 2 1)))
            (1 * (1 * (r * (t 2 : ℂ)))) = 0 := by simp [h0]
        rw [heq, MvPolynomial.support_zero] at hs3
        exact Finset.notMem_empty s hs3
      have ht2_pos : 1 ≤ t 2 := Nat.pos_of_ne_zero fun h0 => hne0 (by simp [h0])
      have hst := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs3)
      subst hst
      simp only [xyDeg, zDeg, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2), Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1)]
      omega
    · rw [MvPolynomial.support_neg, MvPolynomial.X_mul_pderiv_monomial,
        MvPolynomial.smul_monomial] at hs4
      have hst := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs4)
      subst hst
      exact ⟨rfl, Nat.le_succ _⟩

private lemma besselD_support_bounds (P : MvPolynomial (Fin 3) ℂ) {s : Fin 3 →₀ ℕ}
    (hs : s ∈ (besselD P).support) :
    ∃ t ∈ P.support, xyDeg s = xyDeg t ∧ zDeg s ≤ zDeg t + 1 := by
  conv_lhs at hs => rw [MvPolynomial.as_sum P, besselD_sum]
  obtain ⟨t, ht, hst⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
  exact ⟨t, ht, besselD_monomial_support t (P.coeff t) hst⟩

private lemma besselD_weightPart_xy (k : ℕ) (P : MvPolynomial (Fin 3) ℂ) :
    besselD (weightPart xyDeg k P) = weightPart xyDeg k (besselD P) := by
  classical
  let R : MvPolynomial (Fin 3) ℂ :=
    ∑ t ∈ P.support.filter (fun t => xyDeg t ≠ k), MvPolynomial.monomial t (P.coeff t)
  have hsum : weightPart xyDeg k P + R = P := by
    dsimp [weightPart, R]
    rw [Finset.sum_filter_add_sum_filter_not]
    exact (MvPolynomial.as_sum P).symm
  have hD_add : besselD (weightPart xyDeg k P) + besselD R = besselD P := by
    rw [← besselD_add, hsum]
  have hR_zero : ∀ s : Fin 3 →₀ ℕ, xyDeg s = k → (besselD R).coeff s = 0 := by
    intro s hs_k
    rw [← MvPolynomial.notMem_support_iff]
    intro hs_mem
    obtain ⟨t, ht_mem, hxy, _⟩ := besselD_support_bounds R hs_mem
    have ht_ne : xyDeg t ≠ k := by
      have hsub : R.support ⊆ P.support.filter (fun t => xyDeg t ≠ k) := by
        intro u hu
        obtain ⟨v, hv, huv⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hu)
        have huv_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset huv)
        exact huv_eq ▸ hv
      exact (Finset.mem_filter.mp (hsub ht_mem)).2
    exact ht_ne (hxy ▸ hs_k)
  have hW_zero : ∀ s : Fin 3 →₀ ℕ, xyDeg s ≠ k → (besselD (weightPart xyDeg k P)).coeff s = 0 := by
    intro s hs_ne
    rw [← MvPolynomial.notMem_support_iff]
    intro hs_mem
    obtain ⟨t, ht_mem, hxy, _⟩ := besselD_support_bounds (weightPart xyDeg k P) hs_mem
    exact hs_ne (hxy.trans (support_weightPart_subset xyDeg k P ht_mem))
  ext s
  rw [coeff_weightPart]
  by_cases hs : xyDeg s = k
  · have hc := congrArg (fun X : MvPolynomial (Fin 3) ℂ => X.coeff s) hD_add
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hR_zero s hs, add_zero] at hc
    simp [hs, hc]
  · simp [hs, hW_zero s hs]

private lemma eq_linear_X0_of_besselD_mul {Q M : MvPolynomial (Fin 3) ℂ} (hQ : Q ≠ 0)
    (hEig : besselD Q = M * Q) :
    ∃ a b : ℂ, M = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b := by
  by_cases hM : M = 0
  · refine ⟨0, 0, by simp [hM]⟩
  · obtain ⟨s_xy, hs_xy, hxy_eq⟩ := exists_mem_support_mul_weight_eq xyDeg_add hM hQ
    rw [← hEig] at hs_xy
    obtain ⟨t_xy, ht_xy, hxy_t, _⟩ := besselD_support_bounds Q hs_xy
    have ht_xy_le : xyDeg t_xy ≤ Q.support.sup xyDeg := Finset.le_sup (f := xyDeg) ht_xy
    have hM_xy0 : M.support.sup xyDeg = 0 := by omega
    obtain ⟨s_z, hs_z, hz_eq⟩ := exists_mem_support_mul_weight_eq zDeg_add hM hQ
    rw [← hEig] at hs_z
    obtain ⟨t_z, ht_z, _, hz_t⟩ := besselD_support_bounds Q hs_z
    have ht_z_le : zDeg t_z ≤ Q.support.sup zDeg := Finset.le_sup (f := zDeg) ht_z
    have hM_z1 : M.support.sup zDeg ≤ 1 := by omega
    have hM_supp : ∀ u ∈ M.support, u 0 ≤ 1 ∧ u 1 = 0 ∧ u 2 = 0 := by
      intro u hu
      have h1 : xyDeg u ≤ 0 := hM_xy0 ▸ Finset.le_sup (f := xyDeg) hu
      have h2 : zDeg u ≤ 1 := (Finset.le_sup (f := zDeg) hu).trans hM_z1
      dsimp [xyDeg, zDeg] at h1 h2
      omega
    set a : ℂ := M.coeff (Finsupp.single 0 1)
    set b : ℂ := M.coeff 0
    refine ⟨a, b, ?_⟩
    rw [MvPolynomial.C_mul_X_eq_monomial]
    ext u
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_C]
    by_cases hu0 : u = 0
    · subst hu0
      have hne : Finsupp.single (0 : Fin 3) 1 ≠ 0 := (Finsupp.single_ne_zero).mpr one_ne_zero
      simp [a, b, hne]
    · by_cases hu1 : u = Finsupp.single (0 : Fin 3) 1
      · subst hu1
        have hne : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 0 1 :=
          ((Finsupp.single_ne_zero).mpr one_ne_zero).symm
        simp [a, b, hne]
      · have hnot : u ∉ M.support := by
          intro hmem
          obtain ⟨h0, h1, h2⟩ := hM_supp u hmem
          rcases (by omega : u 0 = 0 ∨ u 0 = 1) with h0' | h1'
          · exact hu0 (by ext i; fin_cases i <;> simp [h0', h1, h2])
          · exact hu1 (by ext i; fin_cases i <;> simp [h1', h1, h2])
        rw [MvPolynomial.notMem_support_iff.mp hnot]
        simp [Ne.symm hu0, Ne.symm hu1]

private lemma one_le_maxXYDeg_of_natDegree_pos {Q : MvPolynomial (Fin 3) ℂ}
    (hpos : 0 < (splitX2 Q).natDegree) : 1 ≤ Q.support.sup xyDeg := by
  by_contra hnot
  have h0 : Q.support.sup xyDeg = 0 := Nat.eq_zero_of_not_pos hnot
  have hs2 : ∀ s ∈ Q.support, s 2 = 0 := fun s hs => by
    have hle : xyDeg s ≤ 0 := h0 ▸ Finset.le_sup (f := xyDeg) hs
    dsimp [xyDeg] at hle; omega
  have hsum_deg : ∀ S : Finset (Fin 3 →₀ ℕ), (∀ s ∈ S, s 2 = 0) →
      (splitX2 (∑ s ∈ S, MvPolynomial.monomial s (Q.coeff s))).natDegree ≤ 0 := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | insert s S hs ih =>
      rw [Finset.sum_insert hs, map_add]
      refine (Polynomial.natDegree_add_le _ _).trans
        (max_le ?_ (ih fun t ht => hS t (Finset.mem_insert_of_mem ht)))
      have hs_eq : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) + Finsupp.single 2 (s 2) := by
        ext i; fin_cases i <;> simp
      have hdecomp : MvPolynomial.monomial s (Q.coeff s) =
          MvPolynomial.C (Q.coeff s) * MvPolynomial.X 0 ^ (s 0) * MvPolynomial.X 1 ^ (s 1) *
            MvPolynomial.X 2 ^ (s 2) := by
        nth_rw 1 [hs_eq]
        simp only [MvPolynomial.C_apply, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, mul_one, zero_add]
      rw [hdecomp, hS s (Finset.mem_insert_self s S), pow_zero, mul_one, map_mul, map_mul,
        map_pow, map_pow, splitX2_C, splitX2_X0, splitX2_X1, ← map_pow, ← map_pow,
        ← map_mul, ← map_mul, Polynomial.natDegree_C]
  have hdeg_le : (splitX2 Q).natDegree ≤ 0 := by
    conv_lhs => rw [MvPolynomial.as_sum Q]
    exact hsum_deg Q.support hs2
  omega

theorem bessel_function_algIndep :
    ∀ P : MvPolynomial (Fin 3) ℂ, P ≠ 0 →
      ∃ z : ℂ,
        MvPolynomial.eval (fun i : Fin 3 =>
          if i = 0 then z else if i = 1 then Complex.besselJ 0 z else Complex.besselJ 1 z) P ≠ 0 := by
  intro P hP
  by_contra hvan_neg
  push Not at hvan_neg
  have hvan : ∀ z : ℂ, besselEval P z = 0 := hvan_neg
  obtain ⟨Q, M, hQ_ne, hpos, hEig⟩ := exists_semi_invariant hP hvan
  obtain ⟨a, b, hM⟩ := eq_linear_X0_of_besselD_mul hQ_ne hEig
  set m : ℕ := Q.support.sup xyDeg
  have hm : 1 ≤ m := one_le_maxXYDeg_of_natDegree_pos hpos
  set Q_top : MvPolynomial (Fin 3) ℂ := weightPart xyDeg m Q
  have hQ_top_ne : Q_top ≠ 0 := weightPart_max_ne_zero xyDeg hQ_ne
  have hQ_top_hom : ∀ s ∈ Q_top.support, s 1 + s 2 = m :=
    fun s hs => support_weightPart_subset xyDeg m Q hs
  have hM_xy : ∀ u ∈ M.support, xyDeg u ≤ 0 := by
    intro u hu
    rw [hM, MvPolynomial.C_mul_X_eq_monomial] at hu
    rcases Finset.mem_union.mp (MvPolynomial.support_add hu) with hu1 | hu2
    · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hu1)]
      dsimp [xyDeg]; simp
    · rw [MvPolynomial.C_apply] at hu2
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hu2)]
      dsimp [xyDeg]; simp
  have hM_part : weightPart xyDeg 0 M = M :=
    weightPart_eq_self_of_forall fun u hu => Nat.eq_zero_of_le_zero (hM_xy u hu)
  have hQ_top_eig :
      besselD Q_top = (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b) * Q_top := by
    calc besselD Q_top
        = weightPart xyDeg m (besselD Q) := besselD_weightPart_xy m Q
      _ = weightPart xyDeg (0 + m) (M * Q) := by rw [zero_add, hEig]
      _ = weightPart xyDeg 0 M * weightPart xyDeg m Q :=
          weightPart_mul_top xyDeg_add hM_xy (fun v hv => Finset.le_sup (f := xyDeg) hv)
      _ = (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b) * Q_top := by
          rw [hM_part, ← hM]
  exact hQ_top_ne (besselD_homog_eigen_eq_zero m hm a b Q_top hQ_top_hom hQ_top_eig)

/- ## Section 6: O3 Control for `(z, cos z, sin z)` -/

theorem o3_cos_sin_alg_dependent :
    ∃ P : MvPolynomial (Fin 3) ℂ, P ≠ 0 ∧
      ∀ z : ℂ,
        MvPolynomial.eval (fun i : Fin 3 =>
          if i = 0 then z else if i = 1 then Complex.cos z else Complex.sin z) P = 0 := by
  refine ⟨MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 - 1, ?_, fun z => ?_⟩
  · intro h0
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (0 : ℂ))) h0
    simp at hev
  · simp [Complex.cos_sq_add_sin_sq z]

end PiTower.Staging.W17A2BesselFunctionAlgIndep
