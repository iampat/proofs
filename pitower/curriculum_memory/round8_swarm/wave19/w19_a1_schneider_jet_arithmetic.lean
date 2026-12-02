import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8SchneiderEllipticFoundation
import PiTower.Verified.Round8WeierstrassDifferentialRing
import PiTower.Verified.SchneiderEngine

/-
# Slot W19-A1: Schneider Elliptic Jet Arithmetic

Formalizes the differential ring evaluation identity for bivariate polynomials in
`(z, ℘[L](z))`, the Siegel auxiliary polynomial construction at half-period translates
`ω₁ / 2 + k * ω₁` with uniform `jetE0` coefficient bounds and `jetE1` Liouville
alternatives, and O3 necessity controls.
-/

noncomputable section

namespace PiTower.Staging.W19A1SchneiderJetArithmetic

open scoped NumberField
open Complex Filter Topology
open PiTower.Round8SchneiderEllipticFoundation (isAlgebraic_weierstrassP_half_omega1)
open PiTower.Round8WeierstrassDifferentialRing
  (weierDZ weierPt iteratedDeriv_aeval_weierPt weierDZ_iterate_weight_bound
   weierDZ_iterate_l1_norm_le half_period_shift_notMem_lattice
   weierstrassP_half_period_shift derivWeierstrassP_half_period_shift)
open PiTower.SchneiderEngine
  (exists_pos_nat_mul_isIntegral one_le_norm_algebraNorm_of_ne_zero exists_siegel_const_numberField)

def jetE0 (C : ℝ) (n S M L₀ : ℕ) : ℝ := C ^ (L₀ + n + M) * ((S : ℝ) + 1) ^ L₀ * ((L₀ + 6 * n + 3 * M : ℕ) : ℝ) ^ M

def jetE1 (C : ℝ) (n S M L₀ t : ℕ) : ℝ := C ^ (L₀ + n + t) * ((S : ℝ) + 1) ^ L₀ * jetE0 C n S M L₀ * ((L₀ + 6 * n + 3 * t : ℕ) : ℝ) ^ t

def SchneiderJetArithmetic : Prop := ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → IsAlgebraic ℚ L.ω₁ → ∃ (d : ℕ) (C : ℝ), 1 ≤ d ∧ 1 ≤ C ∧ ∀ n S M L₀ : ℕ, 1 ≤ S → 1 ≤ M → 2 * (S * M) ≤ (n + 1) * L₀ → ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧ P.degreeOf 0 < L₀ ∧ P.degreeOf 1 ≤ n ∧ (∑ a ∈ P.support, ‖P.coeff a‖) ≤ jetE0 C n S M L₀ ∧ (∀ k < S, ∀ t < M, iteratedDeriv t (fun w => MvPolynomial.eval (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P) (L.ω₁ / 2 + (k : ℂ) * L.ω₁) = 0) ∧ ∀ k < S, ∀ t : ℕ, iteratedDeriv t (fun w => MvPolynomial.eval (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P) (L.ω₁ / 2 + (k : ℂ) * L.ω₁) = 0 ∨ 1 ≤ ‖iteratedDeriv t (fun w => MvPolynomial.eval (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P) (L.ω₁ / 2 + (k : ℂ) * L.ω₁)‖ * jetE1 C n S M L₀ t ^ d

section DifferentialGate

private lemma analyticOnNhd_iteratedDeriv {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (t : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv t f) U := by
  induction t with
  | zero =>
    simpa [iteratedDeriv_zero] using hf
  | succ t ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

private lemma iteratedDeriv_const_mul_analyticOnNhd {U : Set ℂ} (hU : IsOpen U) (c : ℂ)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ t z, z ∈ U → iteratedDeriv t (fun w => c * f w) z = c * iteratedDeriv t f z := by
  intro t
  induction t with
  | zero =>
    intro z _
    simp
  | succ t ih =>
    intro z hz
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : iteratedDeriv t (fun w => c * f w) =ᶠ[𝓝 z] fun w => c * iteratedDeriv t f w := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact ih w hw
    rw [hev.deriv_eq]
    have hdiff : DifferentiableAt ℂ (iteratedDeriv t f) z :=
      (analyticOnNhd_iteratedDeriv hf t z hz).differentiableAt
    exact deriv_const_mul c hdiff

private lemma iteratedDeriv_finset_sum_analyticOnNhd {ι : Type*} {U : Set ℂ} (hU : IsOpen U)
    (s : Finset ι) (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) U) :
    ∀ t z, z ∈ U → iteratedDeriv t (fun w => ∑ i ∈ s, f i w) z = ∑ i ∈ s, iteratedDeriv t (f i) z := by
  intro t
  induction t with
  | zero =>
    intro z _
    simp
  | succ t ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv t (fun w => ∑ i ∈ s, f i w) =ᶠ[𝓝 z]
        fun w => ∑ i ∈ s, iteratedDeriv t (f i) w := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact ih w hw
    rw [hev.deriv_eq]
    have hdiff : ∀ i ∈ s, DifferentiableAt ℂ (iteratedDeriv t (f i)) z := fun i hi =>
      (analyticOnNhd_iteratedDeriv (hf i hi) t z hz).differentiableAt
    rw [deriv_fun_sum hdiff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedDeriv_succ]

theorem iteratedDeriv_eval_weierstrassP_eq_sum_weierDZ
    (L : PeriodPair) (P : MvPolynomial (Fin 2) ℂ) (t : ℕ) (z : ℂ) (hz : z ∉ L.lattice) :
    iteratedDeriv t (fun w => MvPolynomial.eval (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P) z =
      ∑ a ∈ P.support, P.coeff a * MvPolynomial.aeval (weierPt L z) (weierDZ^[t] (MvPolynomial.X 0 ^ a 0 * MvPolynomial.X 1 ^ a 1)) := by
  let g : (Fin 2 →₀ ℕ) → ℂ → ℂ := fun a w =>
    P.coeff a * MvPolynomial.aeval (weierPt L w)
      ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ a 0 * MvPolynomial.X 1 ^ a 1)
  have hfun : (fun w => MvPolynomial.eval
      (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P) =
      fun w => ∑ a ∈ P.support, g a w := by
    ext w
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun a _ => ?_
    have hprod : (∏ i : Fin 2, (if i = 0 then w else PeriodPair.weierstrassP L w) ^ a i) =
        MvPolynomial.aeval (weierPt L w)
          ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ a 0 * MvPolynomial.X 1 ^ a 1) := by
      rw [Fin.prod_univ_two]
      simp [weierPt]
    rw [hprod]
  have hbase_an : ∀ a : Fin 2 →₀ ℕ,
      AnalyticOnNhd ℂ (fun w => MvPolynomial.aeval (weierPt L w)
        ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ a 0 * MvPolynomial.X 1 ^ a 1))
        (L.lattice : Set ℂ)ᶜ := by
    intro a w hw
    have hmon : (fun u => MvPolynomial.aeval (weierPt L u)
        ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ a 0 * MvPolynomial.X 1 ^ a 1)) =
        fun u => u ^ a 0 * PeriodPair.weierstrassP L u ^ a 1 := by
      ext u
      simp [weierPt]
    rw [hmon]
    exact (analyticAt_id.pow (a 0)).mul ((L.analyticOnNhd_weierstrassP w hw).pow (a 1))
  have hg_an : ∀ a ∈ P.support, AnalyticOnNhd ℂ (g a) (L.lattice : Set ℂ)ᶜ := by
    intro a _ w hw
    exact analyticAt_const.mul (hbase_an a w hw)
  rw [hfun, iteratedDeriv_finset_sum_analyticOnNhd L.isClosed_lattice.isOpen_compl P.support g hg_an t z hz]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [iteratedDeriv_const_mul_analyticOnNhd L.isClosed_lattice.isOpen_compl (P.coeff a)
    (hbase_an a) t z hz,
    iteratedDeriv_aeval_weierPt L
      ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ a 0 * MvPolynomial.X 1 ^ a 1) t z hz]

end DifferentialGate

section AlgebraicHelpers

private def mon2 (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

@[simp]
private lemma mon2_0 (i j : ℕ) : mon2 i j 0 = i := by simp [mon2]

@[simp]
private lemma mon2_1 (i j : ℕ) : mon2 i j 1 = j := by simp [mon2]

private lemma mon2_eq_iff {i₁ j₁ i₂ j₂ : ℕ} (h : mon2 i₁ j₁ = mon2 i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
  have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
  simp only [mon2_0, mon2_1] at h0 h1
  exact ⟨h0, h1⟩

private def polyFromGrid {L₀ n : ℕ} (c : Fin L₀ × Fin (n + 1) → ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ p : Fin L₀ × Fin (n + 1), MvPolynomial.monomial (mon2 p.1.1 p.2.1) (c p)

private lemma polyFromGrid_coeff {L₀ n : ℕ} (c : Fin L₀ × Fin (n + 1) → ℂ)
    (p : Fin L₀ × Fin (n + 1)) :
    (polyFromGrid c).coeff (mon2 p.1.1 p.2.1) = c p := by
  unfold polyFromGrid
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single p]
  · simp [MvPolynomial.coeff_monomial]
  · intro q _ hqp
    rw [MvPolynomial.coeff_monomial]
    split_ifs with hEq
    · exfalso
      have hpair := mon2_eq_iff hEq
      apply hqp
      exact Prod.ext (Fin.ext hpair.1) (Fin.ext hpair.2)
    · rfl
  · intro hp
    exact absurd (Finset.mem_univ p) hp

private lemma polyFromGrid_support_bounds {L₀ n : ℕ} (c : Fin L₀ × Fin (n + 1) → ℂ) :
    ∀ a ∈ (polyFromGrid c).support, a 0 < L₀ ∧ a 1 < n + 1 := by
  intro a ha
  unfold polyFromGrid at ha
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ha)
  have ha_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hp)
  subst ha_eq
  simp only [mon2_0, mon2_1]
  exact ⟨p.1.isLt, p.2.isLt⟩

private lemma polyFromGrid_sum_support {α : Type*} [AddCommMonoid α]
    {L₀ n : ℕ} (c : Fin L₀ × Fin (n + 1) → ℂ)
    (f : (Fin 2 →₀ ℕ) → ℂ → α) (hf0 : ∀ a, f a 0 = 0) :
    (∑ a ∈ (polyFromGrid c).support, f a ((polyFromGrid c).coeff a)) =
      ∑ p : Fin L₀ × Fin (n + 1), f (mon2 p.1.1 p.2.1) (c p) := by
  classical
  let g : Fin L₀ × Fin (n + 1) → (Fin 2 →₀ ℕ) := fun p => mon2 p.1.1 p.2.1
  have hg_inj : Function.Injective g := by
    intro p q hpq
    have hpair := mon2_eq_iff hpq
    exact Prod.ext (Fin.ext hpair.1) (Fin.ext hpair.2)
  have hsub : (polyFromGrid c).support ⊆ Finset.univ.image g := by
    intro a ha
    have hbd := polyFromGrid_support_bounds c a ha
    refine Finset.mem_image.mpr ⟨(⟨a 0, hbd.1⟩, ⟨a 1, hbd.2⟩), Finset.mem_univ _, ?_⟩
    ext k
    fin_cases k <;> simp [g]
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun p _ q _ hpq => hg_inj hpq)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [polyFromGrid_coeff]
  · intro a _ ha_not
    rw [MvPolynomial.notMem_support_iff.mp ha_not, hf0]

private lemma nat_add_one_le_two_pow : ∀ m : ℕ, m + 1 ≤ 2 ^ m
  | 0 => by decide
  | m + 1 => by
    have ih := nat_add_one_le_two_pow m
    rw [pow_succ']
    omega

private lemma isAlgebraic_div_two {x : ℂ} (hx : IsAlgebraic ℚ x) : IsAlgebraic ℚ (x / 2) := by
  have hhalf : IsAlgebraic ℚ (2⁻¹ : ℂ) := by
    rw [show (2⁻¹ : ℂ) = algebraMap ℚ ℂ (1 / 2 : ℚ) by norm_num]
    exact isAlgebraic_algebraMap (1 / 2 : ℚ)
  rw [div_eq_mul_inv]
  exact hx.mul hhalf

private def evalScaledInt {K : Type*} [Field K] [NumberField K]
    (D : ℕ) (w : Fin 4 → 𝓞 K) (N : ℕ) (Q : MvPolynomial (Fin 4) ℤ) : 𝓞 K :=
  ∑ a ∈ Q.support, (Q.coeff a : 𝓞 K) *
    (D : 𝓞 K) ^ (N - (a 0 + a 1 + a 2 + a 3)) *
    w 0 ^ a 0 * w 1 ^ a 1 * w 2 ^ a 2 * w 3 ^ a 3

private lemma evalScaledInt_map {K : Type*} [Field K] [NumberField K]
    (ι : K →+* ℂ) (D : ℕ) (w : Fin 4 → 𝓞 K) (pt : Fin 4 → ℂ)
    (hw : ∀ r : Fin 4, ι ((algebraMap (𝓞 K) K) (w r)) = (D : ℂ) * pt r)
    (N : ℕ) (Q : MvPolynomial (Fin 4) ℤ)
    (hwt : ∀ a ∈ Q.support, a 0 + a 1 + a 2 + a 3 ≤ N) :
    ι ((algebraMap (𝓞 K) K) (evalScaledInt D w N Q)) =
      (D : ℂ) ^ N * MvPolynomial.aeval pt Q := by
  unfold evalScaledInt
  conv_rhs => rw [Q.as_sum, map_sum, Finset.mul_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle := hwt a ha
  have hprod : MvPolynomial.aeval pt (MvPolynomial.monomial a (Q.coeff a)) =
      (Q.coeff a : ℂ) * (pt 0 ^ a 0 * pt 1 ^ a 1 * pt 2 ^ a 2 * pt 3 ^ a 3) := by
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_four]
    simp only [eq_intCast]
  rw [hprod]
  simp only [map_mul, map_pow, map_intCast, map_natCast, hw 0, hw 1, hw 2, hw 3]
  have hDexp : (D : ℂ) ^ (N - (a 0 + a 1 + a 2 + a 3)) *
      ((D : ℂ) ^ a 0 * (D : ℂ) ^ a 1 * (D : ℂ) ^ a 2 * (D : ℂ) ^ a 3) = (D : ℂ) ^ N := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  rw [mul_pow, mul_pow, mul_pow, mul_pow]
  calc (Q.coeff a : ℂ) * (D : ℂ) ^ (N - (a 0 + a 1 + a 2 + a 3)) *
        ((D : ℂ) ^ a 0 * pt 0 ^ a 0) * ((D : ℂ) ^ a 1 * pt 1 ^ a 1) *
        ((D : ℂ) ^ a 2 * pt 2 ^ a 2) * ((D : ℂ) ^ a 3 * pt 3 ^ a 3)
      = (Q.coeff a : ℂ) *
          ((D : ℂ) ^ (N - (a 0 + a 1 + a 2 + a 3)) *
            ((D : ℂ) ^ a 0 * (D : ℂ) ^ a 1 * (D : ℂ) ^ a 2 * (D : ℂ) ^ a 3)) *
          (pt 0 ^ a 0 * pt 1 ^ a 1 * pt 2 ^ a 2 * pt 3 ^ a 3) := by ring
    _ = (D : ℂ) ^ N * ((Q.coeff a : ℂ) * (pt 0 ^ a 0 * pt 1 ^ a 1 * pt 2 ^ a 2 * pt 3 ^ a 3)) := by
        rw [hDexp]; ring

private lemma evalScaledInt_house_le {K : Type*} [Field K] [NumberField K]
    (D : ℕ) (w : Fin 4 → 𝓞 K) (N L₀ : ℕ) (Q : MvPolynomial (Fin 4) ℤ)
    {H₀ B₀ : ℝ} (hH₀ : 1 ≤ H₀) (hD : (D : ℝ) ≤ H₀) (hB₀ : 1 ≤ B₀)
    (hw0 : NumberField.house ((algebraMap (𝓞 K) K) (w 0)) ≤ B₀ * H₀)
    (hw1 : NumberField.house ((algebraMap (𝓞 K) K) (w 1)) ≤ H₀)
    (hw2 : NumberField.house ((algebraMap (𝓞 K) K) (w 2)) ≤ H₀)
    (hw3 : NumberField.house ((algebraMap (𝓞 K) K) (w 3)) ≤ H₀)
    (ha0 : ∀ a ∈ Q.support, a 0 ≤ L₀)
    (hwt : ∀ a ∈ Q.support, a 0 + a 1 + a 2 + a 3 ≤ N) :
    NumberField.house ((algebraMap (𝓞 K) K) (evalScaledInt D w N Q)) ≤
      (∑ a ∈ Q.support, |(Q.coeff a : ℝ)|) * B₀ ^ L₀ * H₀ ^ N := by
  unfold evalScaledInt
  rw [map_sum]
  refine (NumberField.house_sum_le_sum_house _ _).trans ?_
  calc ∑ a ∈ Q.support, NumberField.house ((algebraMap (𝓞 K) K)
        ((Q.coeff a : 𝓞 K) * (D : 𝓞 K) ^ (N - (a 0 + a 1 + a 2 + a 3)) *
          w 0 ^ a 0 * w 1 ^ a 1 * w 2 ^ a 2 * w 3 ^ a 3))
      ≤ ∑ a ∈ Q.support, |(Q.coeff a : ℝ)| * B₀ ^ L₀ * H₀ ^ N := by
        refine Finset.sum_le_sum fun a ha => ?_
        have ha0_le := ha0 a ha
        have hwt_le := hwt a ha
        have hH₀_nn : 0 ≤ H₀ := by linarith
        have hB₀_nn : 0 ≤ B₀ := by linarith
        have hnn : ∀ x : K, 0 ≤ NumberField.house x := NumberField.house_nonneg
        have hc : NumberField.house ((Q.coeff a : ℤ) : K) = |(Q.coeff a : ℝ)| := by
          simp
        have hD_house : NumberField.house ((D : ℤ) : K) = (D : ℝ) := by
          simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D)] using
            NumberField.house_intCast (K := K) (D : ℤ)
        simp only [map_mul, map_pow, map_intCast, map_natCast]
        have hmul_bd :
            NumberField.house (((Q.coeff a : ℤ) : K) * ((D : ℤ) : K) ^ (N - (a 0 + a 1 + a 2 + a 3)) *
              ((algebraMap (𝓞 K) K) (w 0)) ^ a 0 * ((algebraMap (𝓞 K) K) (w 1)) ^ a 1 *
              ((algebraMap (𝓞 K) K) (w 2)) ^ a 2 * ((algebraMap (𝓞 K) K) (w 3)) ^ a 3) ≤
            NumberField.house ((Q.coeff a : ℤ) : K) *
              NumberField.house ((D : ℤ) : K) ^ (N - (a 0 + a 1 + a 2 + a 3)) *
              NumberField.house ((algebraMap (𝓞 K) K) (w 0)) ^ a 0 *
              NumberField.house ((algebraMap (𝓞 K) K) (w 1)) ^ a 1 *
              NumberField.house ((algebraMap (𝓞 K) K) (w 2)) ^ a 2 *
              NumberField.house ((algebraMap (𝓞 K) K) (w 3)) ^ a 3 := by
          have m1 := NumberField.house_mul_le
            (((Q.coeff a : ℤ) : K) * ((D : ℤ) : K) ^ (N - (a 0 + a 1 + a 2 + a 3)) *
              ((algebraMap (𝓞 K) K) (w 0)) ^ a 0 * ((algebraMap (𝓞 K) K) (w 1)) ^ a 1 *
              ((algebraMap (𝓞 K) K) (w 2)) ^ a 2)
            (((algebraMap (𝓞 K) K) (w 3)) ^ a 3)
          have m2 := NumberField.house_mul_le
            (((Q.coeff a : ℤ) : K) * ((D : ℤ) : K) ^ (N - (a 0 + a 1 + a 2 + a 3)) *
              ((algebraMap (𝓞 K) K) (w 0)) ^ a 0 * ((algebraMap (𝓞 K) K) (w 1)) ^ a 1)
            (((algebraMap (𝓞 K) K) (w 2)) ^ a 2)
          have m3 := NumberField.house_mul_le
            (((Q.coeff a : ℤ) : K) * ((D : ℤ) : K) ^ (N - (a 0 + a 1 + a 2 + a 3)) *
              ((algebraMap (𝓞 K) K) (w 0)) ^ a 0)
            (((algebraMap (𝓞 K) K) (w 1)) ^ a 1)
          have m4 := NumberField.house_mul_le
            (((Q.coeff a : ℤ) : K) * ((D : ℤ) : K) ^ (N - (a 0 + a 1 + a 2 + a 3)))
            (((algebraMap (𝓞 K) K) (w 0)) ^ a 0)
          have m5 := NumberField.house_mul_le
            ((Q.coeff a : ℤ) : K)
            (((D : ℤ) : K) ^ (N - (a 0 + a 1 + a 2 + a 3)))
          calc _ ≤ _ := m1
            _ ≤ _ := mul_le_mul_of_nonneg_right m2 (hnn _)
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m3 (hnn _)) (hnn _)
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right m4 (hnn _)) (hnn _)) (hnn _)
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m5 (hnn _))
                  (hnn _)) (hnn _)) (hnn _)
            _ = _ := by simp only [NumberField.house_pow]
        have hm_nat : (D : K) = ((D : ℤ) : K) := by push_cast; rfl
        rw [hm_nat]
        refine hmul_bd.trans ?_
        rw [hc, hD_house]
        have b1 : (D : ℝ) ^ (N - (a 0 + a 1 + a 2 + a 3)) ≤ H₀ ^ (N - (a 0 + a 1 + a 2 + a 3)) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hD _
        have b2 : NumberField.house ((algebraMap (𝓞 K) K) (w 0)) ^ a 0 ≤ (B₀ * H₀) ^ a 0 :=
          pow_le_pow_left₀ (hnn _) hw0 _
        have b3 : NumberField.house ((algebraMap (𝓞 K) K) (w 1)) ^ a 1 ≤ H₀ ^ a 1 :=
          pow_le_pow_left₀ (hnn _) hw1 _
        have b4 : NumberField.house ((algebraMap (𝓞 K) K) (w 2)) ^ a 2 ≤ H₀ ^ a 2 :=
          pow_le_pow_left₀ (hnn _) hw2 _
        have b5 : NumberField.house ((algebraMap (𝓞 K) K) (w 3)) ^ a 3 ≤ H₀ ^ a 3 :=
          pow_le_pow_left₀ (hnn _) hw3 _
        have hprod1 :
            |(Q.coeff a : ℝ)| * (D : ℝ) ^ (N - (a 0 + a 1 + a 2 + a 3)) *
              NumberField.house ((algebraMap (𝓞 K) K) (w 0)) ^ a 0 *
              NumberField.house ((algebraMap (𝓞 K) K) (w 1)) ^ a 1 *
              NumberField.house ((algebraMap (𝓞 K) K) (w 2)) ^ a 2 *
              NumberField.house ((algebraMap (𝓞 K) K) (w 3)) ^ a 3 ≤
            |(Q.coeff a : ℝ)| * H₀ ^ (N - (a 0 + a 1 + a 2 + a 3)) * (B₀ * H₀) ^ a 0 *
              H₀ ^ a 1 * H₀ ^ a 2 * H₀ ^ a 3 := by
          have hp0 : 0 ≤ NumberField.house ((algebraMap (𝓞 K) K) (w 0)) ^ a 0 :=
            pow_nonneg (hnn _) _
          have hp1 : 0 ≤ NumberField.house ((algebraMap (𝓞 K) K) (w 1)) ^ a 1 :=
            pow_nonneg (hnn _) _
          have hp2 : 0 ≤ NumberField.house ((algebraMap (𝓞 K) K) (w 2)) ^ a 2 :=
            pow_nonneg (hnn _) _
          have hp3 : 0 ≤ NumberField.house ((algebraMap (𝓞 K) K) (w 3)) ^ a 3 :=
            pow_nonneg (hnn _) _
          exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul
            (mul_le_mul_of_nonneg_left b1 (abs_nonneg _))
            b2 hp0 (by positivity))
            b3 hp1 (by positivity))
            b4 hp2 (by positivity))
            b5 hp3 (by positivity)
        refine hprod1.trans ?_
        rw [mul_pow]
        have hBpow : B₀ ^ a 0 ≤ B₀ ^ L₀ := pow_le_pow_right₀ hB₀ ha0_le
        have hHpow : H₀ ^ (N - (a 0 + a 1 + a 2 + a 3)) * H₀ ^ a 0 * H₀ ^ a 1 * H₀ ^ a 2 * H₀ ^ a 3 =
            H₀ ^ N := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
          congr 1
          omega
        calc |(Q.coeff a : ℝ)| * H₀ ^ (N - (a 0 + a 1 + a 2 + a 3)) * (B₀ ^ a 0 * H₀ ^ a 0) *
              H₀ ^ a 1 * H₀ ^ a 2 * H₀ ^ a 3
            = |(Q.coeff a : ℝ)| * B₀ ^ a 0 *
                (H₀ ^ (N - (a 0 + a 1 + a 2 + a 3)) * H₀ ^ a 0 * H₀ ^ a 1 * H₀ ^ a 2 * H₀ ^ a 3) := by ring
          _ = |(Q.coeff a : ℝ)| * B₀ ^ a 0 * H₀ ^ N := by rw [hHpow]
          _ ≤ |(Q.coeff a : ℝ)| * B₀ ^ L₀ * H₀ ^ N := by gcongr
    _ = (∑ a ∈ Q.support, |(Q.coeff a : ℝ)|) * B₀ ^ L₀ * H₀ ^ N := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]

end AlgebraicHelpers

section MainTheorem

theorem schneider_jet_arithmetic : SchneiderJetArithmetic := by
  classical
  intro L hg₂ hg₃ hω₁
  let ωh : ℂ := L.ω₁ / 2
  let e₁ : ℂ := PeriodPair.weierstrassP L (L.ω₁ / 2)
  let g₂h : ℂ := L.g₂ / 2
  have hωh_alg : IsAlgebraic ℚ ωh := isAlgebraic_div_two hω₁
  have he₁_alg : IsAlgebraic ℚ e₁ := isAlgebraic_weierstrassP_half_omega1 L hg₂ hg₃
  have hg₂h_alg : IsAlgebraic ℚ g₂h := isAlgebraic_div_two hg₂
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({ωh, e₁, g₂h} : Set ℂ)
  have hfin_K : FiniteDimensional ℚ K := by
    refine IntermediateField.finiteDimensional_adjoin (S := ({ωh, e₁, g₂h} : Set ℂ)) ?_
    rintro x (rfl | rfl | rfl)
    · exact hωh_alg.isIntegral
    · exact he₁_alg.isIntegral
    · exact hg₂h_alg.isIntegral
  have : FiniteDimensional ℚ K := hfin_K
  have : NumberField K := NumberField.mk
  let ι_C : K →+* ℂ := K.val.toRingHom
  let d : ℕ := Module.finrank ℚ K
  have hd_ge1 : 1 ≤ d := Module.finrank_pos
  let ωhK : K := ⟨ωh, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let e₁K : K := ⟨e₁, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let g₂hK : K := ⟨g₂h, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  obtain ⟨q₀, hq₀_ge1, hωh_int⟩ := exists_pos_nat_mul_isIntegral ωhK hωh_alg
  obtain ⟨q₁, hq₁_ge1, he₁_int⟩ := exists_pos_nat_mul_isIntegral e₁K he₁_alg
  obtain ⟨q₃, hq₃_ge1, hg₂h_int⟩ := exists_pos_nat_mul_isIntegral g₂hK hg₂h_alg
  let D : ℕ := q₀ * q₁ * q₃
  have hD_ge1 : 1 ≤ D := Nat.mul_pos (Nat.mul_pos hq₀_ge1 hq₁_ge1) hq₃_ge1
  let α₀_0 : 𝓞 K := ⟨(q₀ : K) * ωhK, hωh_int⟩
  let α₁_0 : 𝓞 K := ⟨(q₁ : K) * e₁K, he₁_int⟩
  let α₃_0 : 𝓞 K := ⟨(q₃ : K) * g₂hK, hg₂h_int⟩
  let α₀ : 𝓞 K := ((q₁ * q₃ : ℕ) : 𝓞 K) * α₀_0
  let α₁ : 𝓞 K := ((q₀ * q₃ : ℕ) : 𝓞 K) * α₁_0
  let α₃ : 𝓞 K := ((q₀ * q₁ : ℕ) : 𝓞 K) * α₃_0
  have hα₀_val : ι_C ((algebraMap (𝓞 K) K) α₀) = (D : ℂ) * ωh := by
    change (((q₁ * q₃ : ℕ) : ℂ) * ((q₀ : ℂ) * ωh)) = ((q₀ * q₁ * q₃ : ℕ) : ℂ) * ωh
    push_cast
    ring
  have hα₁_val : ι_C ((algebraMap (𝓞 K) K) α₁) = (D : ℂ) * e₁ := by
    change (((q₀ * q₃ : ℕ) : ℂ) * ((q₁ : ℂ) * e₁)) = ((q₀ * q₁ * q₃ : ℕ) : ℂ) * e₁
    push_cast
    ring
  have hα₃_val : ι_C ((algebraMap (𝓞 K) K) α₃) = (D : ℂ) * g₂h := by
    change (((q₀ * q₁ : ℕ) : ℂ) * ((q₃ : ℂ) * g₂h)) = ((q₀ * q₁ * q₃ : ℕ) : ℂ) * g₂h
    push_cast
    ring
  obtain ⟨C_K, hCK_ge1, hSiegel⟩ := exists_siegel_const_numberField K
  let H₀ : ℝ := max 1 (max (D : ℝ) (max (NumberField.house (α₀ : K))
    (max (NumberField.house (α₁ : K)) (NumberField.house (α₃ : K)))))
  have hH₀_ge1 : 1 ≤ H₀ := le_max_left _ _
  have hD_le_H₀ : (D : ℝ) ≤ H₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hhα₀_le : NumberField.house (α₀ : K) ≤ H₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hhα₁_le : NumberField.house (α₁ : K) ≤ H₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hhα₃_le : NumberField.house (α₃ : K) ≤ H₀ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  let C : ℝ := 8 * C_K ^ 2 * H₀
  have hC_ge1 : 1 ≤ C := by
    have h1 : (1 : ℝ) ≤ C_K ^ 2 := one_le_pow₀ hCK_ge1
    dsimp [C]
    nlinarith
  refine ⟨d, C, hd_ge1, hC_ge1, ?_⟩
  intro n S M L₀ hS hM hcount
  have hL₀_ge1 : 1 ≤ L₀ := by
    by_contra h0
    have hL0 : L₀ = 0 := by omega
    have hSM : 1 ≤ S * M := Nat.mul_pos hS hM
    rw [hL0, mul_zero] at hcount
    omega
  let wInt : ℕ → Fin 4 → 𝓞 K := fun k r =>
    if r = 0 then ((2 * k + 1 : ℕ) : 𝓞 K) * α₀
    else if r = 1 then α₁
    else if r = 2 then 0
    else α₃
  have hwInt_map : ∀ k r,
      ι_C ((algebraMap (𝓞 K) K) (wInt k r)) =
        (D : ℂ) * weierPt L (L.ω₁ / 2 + (k : ℂ) * L.ω₁) r := by
    intro k r
    fin_cases r
    · change ι_C ((algebraMap (𝓞 K) K) (((2 * k + 1 : ℕ) : 𝓞 K) * α₀)) =
        (D : ℂ) * (L.ω₁ / 2 + (k : ℂ) * L.ω₁)
      rw [map_mul, map_mul, map_natCast, map_natCast, hα₀_val]
      dsimp [ωh]
      push_cast
      ring
    · change ι_C ((algebraMap (𝓞 K) K) α₁) =
        (D : ℂ) * PeriodPair.weierstrassP L (L.ω₁ / 2 + (k : ℂ) * L.ω₁)
      rw [hα₁_val, weierstrassP_half_period_shift L k]
    · change ι_C ((algebraMap (𝓞 K) K) 0) =
        (D : ℂ) * PeriodPair.derivWeierstrassP L (L.ω₁ / 2 + (k : ℂ) * L.ω₁)
      rw [map_zero, map_zero, derivWeierstrassP_half_period_shift L k, mul_zero]
    · change ι_C ((algebraMap (𝓞 K) K) α₃) = (D : ℂ) * (L.g₂ / 2)
      exact hα₃_val
  let entry : ℕ → ℕ → ℕ → ℕ → 𝓞 K := fun k t i j =>
    evalScaledInt D (wInt k) (L₀ + n + t)
      (weierDZ^[t] ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ i * MvPolynomial.X 1 ^ j))
  have hentry_wt : ∀ (t i j : ℕ), i < L₀ → j ≤ n →
      ∀ b ∈ (weierDZ^[t] ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ i * MvPolynomial.X 1 ^ j)).support,
        b 0 ≤ L₀ ∧ b 0 + b 1 + b 2 + b 3 ≤ L₀ + n + t := by
    intro t i j hi hj b hb
    have hbd := weierDZ_iterate_weight_bound i j t b hb
    omega
  have hentry_map : ∀ (k t i j : ℕ), i < L₀ → j ≤ n →
      ι_C ((algebraMap (𝓞 K) K) (entry k t i j)) =
        (D : ℂ) ^ (L₀ + n + t) *
          MvPolynomial.aeval (weierPt L (L.ω₁ / 2 + (k : ℂ) * L.ω₁))
            (weierDZ^[t] ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ i * MvPolynomial.X 1 ^ j)) := by
    intro k t i j hi hj
    exact evalScaledInt_map ι_C D (wInt k) (weierPt L (L.ω₁ / 2 + (k : ℂ) * L.ω₁))
      (hwInt_map k) (L₀ + n + t) _ (fun b hb => (hentry_wt t i j hi hj b hb).2)
  have hentry_house : ∀ (k t i j : ℕ), k < S → i < L₀ → j ≤ n →
      NumberField.house ((algebraMap (𝓞 K) K) (entry k t i j)) ≤
        (2 * H₀) ^ (L₀ + n + t) * ((S : ℝ) + 1) ^ L₀ * ((L₀ + 6 * n + 3 * t : ℕ) : ℝ) ^ t := by
    intro k t i j hk hi hj
    let B₀ : ℝ := 2 * ((S : ℝ) + 1)
    have hB₀_ge1 : 1 ≤ B₀ := by dsimp [B₀]; linarith [Nat.cast_nonneg (α := ℝ) S]
    have hw0_bd : NumberField.house ((algebraMap (𝓞 K) K) (wInt k 0)) ≤ B₀ * H₀ := by
      simp only [wInt, ↓reduceIte, map_mul, map_natCast]
      have hk_le : ((2 * k + 1 : ℕ) : ℝ) ≤ B₀ := by
        have hk_nat : 2 * k + 1 ≤ 2 * (S + 1) := by omega
        have hk_r : ((2 * k + 1 : ℕ) : ℝ) ≤ ((2 * (S + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hk_nat
        push_cast at hk_r
        simpa [B₀] using hk_r
      have hnat : NumberField.house ((2 * k + 1 : ℕ) : K) = ((2 * k + 1 : ℕ) : ℝ) := by
        have h1 : NumberField.house (((2 * k + 1 : ℕ) : ℤ) : K) = |((2 * k + 1 : ℕ) : ℝ)| := by
          simpa using NumberField.house_intCast (K := K) ((2 * k + 1 : ℕ) : ℤ)
        rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (2 * k + 1))] at h1
        simpa using h1
      calc NumberField.house (((2 * k + 1 : ℕ) : K) * (α₀ : K))
          ≤ NumberField.house ((2 * k + 1 : ℕ) : K) * NumberField.house (α₀ : K) :=
            NumberField.house_mul_le _ _
        _ = ((2 * k + 1 : ℕ) : ℝ) * NumberField.house (α₀ : K) := by rw [hnat]
        _ ≤ B₀ * H₀ := mul_le_mul hk_le hhα₀_le (NumberField.house_nonneg _) (by linarith)
    have hw1_bd : NumberField.house ((algebraMap (𝓞 K) K) (wInt k 1)) ≤ H₀ := by
      simpa [wInt] using hhα₁_le
    have hw2_bd : NumberField.house ((algebraMap (𝓞 K) K) (wInt k 2)) ≤ H₀ := by
      have h0 : NumberField.house (0 : K) = 0 := by simpa using NumberField.house_intCast (K := K) 0
      simpa [wInt, h0] using (show (0 : ℝ) ≤ H₀ by linarith)
    have hw3_bd : NumberField.house ((algebraMap (𝓞 K) K) (wInt k 3)) ≤ H₀ := by
      simpa [wInt] using hhα₃_le
    have hmain := evalScaledInt_house_le D (wInt k) (L₀ + n + t) L₀
      (weierDZ^[t] ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ i * MvPolynomial.X 1 ^ j))
      hH₀_ge1 hD_le_H₀ hB₀_ge1 hw0_bd hw1_bd hw2_bd hw3_bd
      (fun b hb => (hentry_wt t i j hi hj b hb).1)
      (fun b hb => (hentry_wt t i j hi hj b hb).2)
    have hl1_Z := weierDZ_iterate_l1_norm_le i j t
    have hl1_R :
        (∑ b ∈ (weierDZ^[t] ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ i * MvPolynomial.X 1 ^ j)).support,
          |(weierDZ^[t] ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ i * MvPolynomial.X 1 ^ j)).coeff b| : ℝ) ≤
        ((L₀ + 6 * n + 3 * t : ℕ) : ℝ) ^ t := by
      have hcast :
          (∑ b ∈ (weierDZ^[t] ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ i * MvPolynomial.X 1 ^ j)).support,
            |((weierDZ^[t] ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ i * MvPolynomial.X 1 ^ j)).coeff b : ℝ)|) ≤
          ((i + 6 * j + 3 * t : ℕ) : ℝ) ^ t := by
        exact_mod_cast hl1_Z
      refine hcast.trans ?_
      have hmon : (i + 6 * j + 3 * t : ℕ) ≤ L₀ + 6 * n + 3 * t := by omega
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hmon) t
    have hl1_R' :
        (∑ b ∈ (weierDZ^[t] ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ i * MvPolynomial.X 1 ^ j)).support,
          |((weierDZ^[t] ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ i * MvPolynomial.X 1 ^ j)).coeff b : ℝ)|) ≤
        ((L₀ + 6 * n + 3 * t : ℕ) : ℝ) ^ t := hl1_R
    have hS_nn : 0 ≤ (S : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) S]
    have h2pow : (2 : ℝ) ^ L₀ ≤ (2 : ℝ) ^ (L₀ + n + t) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc NumberField.house ((algebraMap (𝓞 K) K) (entry k t i j))
        ≤ (∑ b ∈ (weierDZ^[t] ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ i * MvPolynomial.X 1 ^ j)).support,
            |((weierDZ^[t] ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ i * MvPolynomial.X 1 ^ j)).coeff b : ℝ)|) *
            B₀ ^ L₀ * H₀ ^ (L₀ + n + t) := hmain
      _ ≤ ((L₀ + 6 * n + 3 * t : ℕ) : ℝ) ^ t * (2 * ((S : ℝ) + 1)) ^ L₀ * H₀ ^ (L₀ + n + t) := by
          gcongr
      _ = (2 : ℝ) ^ L₀ * H₀ ^ (L₀ + n + t) * ((S : ℝ) + 1) ^ L₀ * ((L₀ + 6 * n + 3 * t : ℕ) : ℝ) ^ t := by
          rw [mul_pow]; ring
      _ ≤ (2 : ℝ) ^ (L₀ + n + t) * H₀ ^ (L₀ + n + t) * ((S : ℝ) + 1) ^ L₀ *
            ((L₀ + 6 * n + 3 * t : ℕ) : ℝ) ^ t := by
          gcongr
      _ = (2 * H₀) ^ (L₀ + n + t) * ((S : ℝ) + 1) ^ L₀ * ((L₀ + 6 * n + 3 * t : ℕ) : ℝ) ^ t := by
          rw [mul_pow]
  let a : Matrix (Fin S × Fin M) (Fin L₀ × Fin (n + 1)) (𝓞 K) :=
    fun kt ij => entry kt.1.1 kt.2.1 ij.1.1 ij.2.1
  have ha_ne : a ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 (⟨0, hS⟩, ⟨0, hM⟩)) (⟨0, hL₀_ge1⟩, ⟨0, Nat.succ_pos n⟩)
    have hval := congrArg (fun x : 𝓞 K => ι_C ((algebraMap (𝓞 K) K) x)) h00
    have hm := hentry_map 0 0 0 0 hL₀_ge1 (Nat.zero_le n)
    simp only [a, Matrix.zero_apply, map_zero, pow_zero, mul_one, Function.iterate_zero, id_eq,
      map_one] at hval hm
    rw [hm] at hval
    have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact pow_ne_zero _ hD_ne hval
  let A_bd : ℝ :=
    (2 * H₀) ^ (L₀ + n + M) * ((S : ℝ) + 1) ^ L₀ * ((L₀ + 6 * n + 3 * M : ℕ) : ℝ) ^ M
  have hA_ge1 : 1 ≤ A_bd := by
    have h1 : 1 ≤ (2 * H₀) ^ (L₀ + n + M) := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ ((S : ℝ) + 1) ^ L₀ := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) S])
    have h3 : 1 ≤ ((L₀ + 6 * n + 3 * M : ℕ) : ℝ) ^ M := by
      refine one_le_pow₀ ?_
      have : (1 : ℕ) ≤ L₀ + 6 * n + 3 * M := by omega
      exact_mod_cast this
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have habs_a : ∀ kt ij, NumberField.house ((algebraMap (𝓞 K) K) (a kt ij)) ≤ A_bd := by
    intro kt ij
    have hbd := hentry_house kt.1.1 kt.2.1 ij.1.1 ij.2.1 kt.1.isLt ij.1.isLt (Nat.lt_succ_iff.mp ij.2.isLt)
    have h1 : (2 * H₀) ^ (L₀ + n + kt.2.1) ≤ (2 * H₀) ^ (L₀ + n + M) :=
      pow_le_pow_right₀ (by linarith) (by have := kt.2.isLt; omega)
    have h2 : ((L₀ + 6 * n + 3 * kt.2.1 : ℕ) : ℝ) ^ kt.2.1 ≤
        ((L₀ + 6 * n + 3 * M : ℕ) : ℝ) ^ M := by
      have hbase : ((L₀ + 6 * n + 3 * kt.2.1 : ℕ) : ℝ) ≤ ((L₀ + 6 * n + 3 * M : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by have := kt.2.isLt; omega)
      have hge1 : (1 : ℝ) ≤ ((L₀ + 6 * n + 3 * M : ℕ) : ℝ) := by
        have : 1 ≤ L₀ + 6 * n + 3 * M := by omega
        exact_mod_cast this
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase kt.2.1).trans
        (pow_le_pow_right₀ hge1 kt.2.isLt.le)
    calc NumberField.house ((algebraMap (𝓞 K) K) (a kt ij))
        ≤ (2 * H₀) ^ (L₀ + n + kt.2.1) * ((S : ℝ) + 1) ^ L₀ *
            ((L₀ + 6 * n + 3 * kt.2.1 : ℕ) : ℝ) ^ kt.2.1 := hbd
      _ ≤ (2 * H₀) ^ (L₀ + n + M) * ((S : ℝ) + 1) ^ L₀ *
            ((L₀ + 6 * n + 3 * M : ℕ) : ℝ) ^ M := by gcongr
  have hSM_pos : 0 < S * M := Nat.mul_pos hS hM
  have hpq : S * M < L₀ * (n + 1) := by
    have : (n + 1) * L₀ = L₀ * (n + 1) := mul_comm _ _
    omega
  obtain ⟨ξ, hξ_ne, hξ_mul, hξ_bd⟩ := hSiegel a ha_ne (p := S * M) (q := L₀ * (n + 1))
    hSM_pos hpq (by simp) (by simp) hA_ge1 habs_a
  have hξ_house : ∀ ij,
      NumberField.house ((algebraMap (𝓞 K) K) (ξ ij)) ≤
        C_K ^ 2 * ((L₀ * (n + 1) : ℕ) : ℝ) * A_bd := by
    intro ij
    have hq_ge1 : (1 : ℝ) ≤ ((L₀ * (n + 1) : ℕ) : ℝ) := by
      have : 1 ≤ L₀ * (n + 1) := Nat.mul_pos hL₀_ge1 (Nat.succ_pos n)
      exact_mod_cast this
    have hbase_ge1 : 1 ≤ C_K * ((L₀ * (n + 1) : ℕ) : ℝ) * A_bd :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCK_ge1 hq_ge1) hA_ge1
    have hexp_le : ((S * M : ℕ) : ℝ) / (((L₀ * (n + 1) : ℕ) : ℝ) - ((S * M : ℕ) : ℝ)) ≤ 1 := by
      have hden_pos : (0 : ℝ) < ((L₀ * (n + 1) : ℕ) : ℝ) - ((S * M : ℕ) : ℝ) := by
        have hlt : ((S * M : ℕ) : ℝ) < ((L₀ * (n + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr hpq
        linarith
      rw [div_le_one hden_pos]
      have hle_nat : 2 * (S * M) ≤ L₀ * (n + 1) := by nlinarith
      have hle_R : (2 : ℝ) * ((S * M : ℕ) : ℝ) ≤ ((L₀ * (n + 1) : ℕ) : ℝ) := by
        exact_mod_cast hle_nat
      linarith
    have hpow_le :
        (C_K * ((L₀ * (n + 1) : ℕ) : ℝ) * A_bd) ^
            (((S * M : ℕ) : ℝ) / (((L₀ * (n + 1) : ℕ) : ℝ) - ((S * M : ℕ) : ℝ))) ≤
          C_K * ((L₀ * (n + 1) : ℕ) : ℝ) * A_bd := by
      calc (C_K * ((L₀ * (n + 1) : ℕ) : ℝ) * A_bd) ^
              (((S * M : ℕ) : ℝ) / (((L₀ * (n + 1) : ℕ) : ℝ) - ((S * M : ℕ) : ℝ)))
          ≤ (C_K * ((L₀ * (n + 1) : ℕ) : ℝ) * A_bd) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le
        _ = C_K * ((L₀ * (n + 1) : ℕ) : ℝ) * A_bd := Real.rpow_one _
    calc NumberField.house ((algebraMap (𝓞 K) K) (ξ ij))
        ≤ C_K * (C_K * ((L₀ * (n + 1) : ℕ) : ℝ) * A_bd) ^
            (((S * M : ℕ) : ℝ) / (((L₀ * (n + 1) : ℕ) : ℝ) - ((S * M : ℕ) : ℝ))) := hξ_bd ij
      _ ≤ C_K * (C_K * ((L₀ * (n + 1) : ℕ) : ℝ) * A_bd) := by
          gcongr
      _ = C_K ^ 2 * ((L₀ * (n + 1) : ℕ) : ℝ) * A_bd := by ring
  have habsorb :
      ((L₀ * (n + 1) : ℕ) : ℝ) * (C_K ^ 2 * ((L₀ * (n + 1) : ℕ) : ℝ) * A_bd) ≤
        jetE0 C n S M L₀ := by
    have hL₀_pow : L₀ ≤ 2 ^ L₀ := by
      have := nat_add_one_le_two_pow L₀
      omega
    have hn_pow : n + 1 ≤ 2 ^ n := nat_add_one_le_two_pow n
    have hprod_pow : L₀ * (n + 1) ≤ 2 ^ (L₀ + n) := by
      rw [pow_add]
      exact Nat.mul_le_mul hL₀_pow hn_pow
    have hsq_le : ((L₀ * (n + 1) : ℕ) : ℝ) ^ 2 ≤ (4 : ℝ) ^ (L₀ + n + M) := by
      have h1 : ((L₀ * (n + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (L₀ + n) := by exact_mod_cast hprod_pow
      have h2 : ((L₀ * (n + 1) : ℕ) : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (L₀ + n)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      have h3 : ((2 : ℝ) ^ (L₀ + n)) ^ 2 = (4 : ℝ) ^ (L₀ + n) := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have h4 : (4 : ℝ) ^ (L₀ + n) ≤ (4 : ℝ) ^ (L₀ + n + M) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
      linarith
    have hCK_pow : C_K ^ 2 ≤ (C_K ^ 2) ^ (L₀ + n + M) := by
      have h1 : 1 ≤ L₀ + n + M := by omega
      exact le_self_pow₀ (one_le_pow₀ hCK_ge1) (by omega)
    have hCK_ge0 : 0 ≤ C_K ^ 2 := by positivity
    have hpowC : (4 : ℝ) ^ (L₀ + n + M) * (C_K ^ 2) ^ (L₀ + n + M) * (2 * H₀) ^ (L₀ + n + M) =
        C ^ (L₀ + n + M) := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      dsimp [C]
      ring
    calc ((L₀ * (n + 1) : ℕ) : ℝ) * (C_K ^ 2 * ((L₀ * (n + 1) : ℕ) : ℝ) * A_bd)
        = C_K ^ 2 * ((L₀ * (n + 1) : ℕ) : ℝ) ^ 2 * A_bd := by ring
      _ ≤ (C_K ^ 2) ^ (L₀ + n + M) * (4 : ℝ) ^ (L₀ + n + M) * A_bd := by
          gcongr
      _ = ((4 : ℝ) ^ (L₀ + n + M) * (C_K ^ 2) ^ (L₀ + n + M) * (2 * H₀) ^ (L₀ + n + M)) *
            ((S : ℝ) + 1) ^ L₀ * ((L₀ + 6 * n + 3 * M : ℕ) : ℝ) ^ M := by
          dsimp [A_bd]; ring
      _ = jetE0 C n S M L₀ := by
          rw [hpowC]
          rfl
  let cP : Fin L₀ × Fin (n + 1) → ℂ := fun ij => ι_C ((algebraMap (𝓞 K) K) (ξ ij))
  let P : MvPolynomial (Fin 2) ℂ := polyFromGrid cP
  have hP_ne : P ≠ 0 := by
    have hex : ∃ ij, ξ ij ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hξ_ne (funext hall)
    rcases hex with ⟨ij, hij⟩
    intro hP0
    have hc0 := congrArg (fun Q : MvPolynomial (Fin 2) ℂ => Q.coeff (mon2 ij.1.1 ij.2.1)) hP0
    rw [AddMonoidAlgebra.coeff_zero] at hc0
    change (polyFromGrid cP).coeff (mon2 ij.1.1 ij.2.1) = 0 at hc0
    rw [polyFromGrid_coeff] at hc0
    have hK0 : ((algebraMap (𝓞 K) K) (ξ ij)) = 0 := ι_C.injective (by simpa [cP] using hc0)
    exact hij (Subtype.ext hK0)
  have hP_deg0 : P.degreeOf 0 < L₀ := by
    have hle : P.degreeOf 0 ≤ L₀ - 1 := by
      rw [MvPolynomial.degreeOf_le_iff]
      intro b hb
      have hbd := (polyFromGrid_support_bounds cP b hb).1
      omega
    omega
  have hP_deg1 : P.degreeOf 1 ≤ n := by
    rw [MvPolynomial.degreeOf_le_iff]
    intro b hb
    have hbd := (polyFromGrid_support_bounds cP b hb).2
    omega
  have hP_norm : (∑ b ∈ P.support, ‖P.coeff b‖) ≤ jetE0 C n S M L₀ := by
    change (∑ b ∈ (polyFromGrid cP).support, ‖(polyFromGrid cP).coeff b‖) ≤ jetE0 C n S M L₀
    rw [polyFromGrid_sum_support cP (fun _ z => ‖z‖) (fun _ => norm_zero)]
    calc ∑ ij : Fin L₀ × Fin (n + 1), ‖cP ij‖
        ≤ ∑ ij : Fin L₀ × Fin (n + 1), NumberField.house ((algebraMap (𝓞 K) K) (ξ ij)) :=
          Finset.sum_le_sum fun ij _ =>
            NumberField.norm_embedding_le_house ((algebraMap (𝓞 K) K) (ξ ij)) ι_C
      _ ≤ ∑ _ij : Fin L₀ × Fin (n + 1), C_K ^ 2 * ((L₀ * (n + 1) : ℕ) : ℝ) * A_bd :=
          Finset.sum_le_sum fun ij _ => hξ_house ij
      _ = ((L₀ * (n + 1) : ℕ) : ℝ) * (C_K ^ 2 * ((L₀ * (n + 1) : ℕ) : ℝ) * A_bd) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ jetE0 C n S M L₀ := habsorb
  let η : ℕ → ℕ → 𝓞 K := fun k t =>
    ∑ ij : Fin L₀ × Fin (n + 1), ξ ij * entry k t ij.1.1 ij.2.1
  have hη_map : ∀ k t : ℕ,
      ι_C ((algebraMap (𝓞 K) K) (η k t)) =
        (D : ℂ) ^ (L₀ + n + t) *
          iteratedDeriv t (fun w => MvPolynomial.eval
            (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
            (L.ω₁ / 2 + (k : ℂ) * L.ω₁) := by
    intro k t
    rw [iteratedDeriv_eval_weierstrassP_eq_sum_weierDZ L P t
      (L.ω₁ / 2 + (k : ℂ) * L.ω₁) (half_period_shift_notMem_lattice L k)]
    change ι_C ((algebraMap (𝓞 K) K) (η k t)) =
      (D : ℂ) ^ (L₀ + n + t) *
        ∑ b ∈ (polyFromGrid cP).support, (polyFromGrid cP).coeff b *
          MvPolynomial.aeval (weierPt L (L.ω₁ / 2 + (k : ℂ) * L.ω₁))
            (weierDZ^[t] ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ b 0 * MvPolynomial.X 1 ^ b 1))
    rw [polyFromGrid_sum_support cP
      (fun b c => c * MvPolynomial.aeval (weierPt L (L.ω₁ / 2 + (k : ℂ) * L.ω₁))
        (weierDZ^[t] ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ b 0 * MvPolynomial.X 1 ^ b 1)))
      (fun _ => zero_mul _)]
    simp only [η, map_sum, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    simp only [mon2_0, mon2_1, cP]
    rw [hentry_map k t ij.1.1 ij.2.1 ij.1.isLt (Nat.lt_succ_iff.mp ij.2.isLt)]
    ring
  have hvan : ∀ k < S, ∀ t < M,
      iteratedDeriv t (fun w => MvPolynomial.eval
        (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
        (L.ω₁ / 2 + (k : ℂ) * L.ω₁) = 0 := by
    intro k hk t ht
    have hrow := congrFun hξ_mul (⟨k, hk⟩, ⟨t, ht⟩)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
    have hη_zero : η k t = 0 := by
      have hcomm : ∀ ij : Fin L₀ × Fin (n + 1),
          ξ ij * entry k t ij.1.1 ij.2.1 = a (⟨k, hk⟩, ⟨t, ht⟩) ij * ξ ij := fun ij =>
        mul_comm _ _
      simp only [η, hcomm]
      exact hrow
    have hm := hη_map k t
    rw [hη_zero, map_zero, map_zero] at hm
    have hD_ne : (D : ℂ) ^ (L₀ + n + t) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
    exact (mul_eq_zero.mp hm.symm).resolve_left hD_ne
  have hliouville : ∀ k < S, ∀ t : ℕ,
      iteratedDeriv t (fun w => MvPolynomial.eval
        (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
        (L.ω₁ / 2 + (k : ℂ) * L.ω₁) = 0 ∨
      1 ≤ ‖iteratedDeriv t (fun w => MvPolynomial.eval
        (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
        (L.ω₁ / 2 + (k : ℂ) * L.ω₁)‖ * jetE1 C n S M L₀ t ^ d := by
    intro k hk t
    by_cases hval : iteratedDeriv t (fun w => MvPolynomial.eval
        (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
        (L.ω₁ / 2 + (k : ℂ) * L.ω₁) = 0
    · exact Or.inl hval
    · right
      have hη_K_ne : ((algebraMap (𝓞 K) K) (η k t)) ≠ 0 := by
        intro h0
        have h1 := congrArg ι_C h0
        rw [map_zero, hη_map k t] at h1
        have hD_ne : (D : ℂ) ^ (L₀ + n + t) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
        exact hval ((mul_eq_zero.mp h1).resolve_left hD_ne)
      have hliouv := (one_le_norm_algebraNorm_of_ne_zero (η k t) hη_K_ne).trans
        (NumberField.norm_norm_le_norm_mul_house_pow ((algebraMap (𝓞 K) K) (η k t)) ι_C)
      have hnorm_η : ‖ι_C ((algebraMap (𝓞 K) K) (η k t))‖ =
          (D : ℝ) ^ (L₀ + n + t) *
            ‖iteratedDeriv t (fun w => MvPolynomial.eval
              (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
              (L.ω₁ / 2 + (k : ℂ) * L.ω₁)‖ := by
        rw [hη_map k t, norm_mul, norm_pow, Complex.norm_natCast]
      have hhouse_η :
          NumberField.house ((algebraMap (𝓞 K) K) (η k t)) ≤ jetE1 C n S M L₀ t := by
        let E_t : ℝ := (2 * H₀) ^ (L₀ + n + t) * ((S : ℝ) + 1) ^ L₀ *
          ((L₀ + 6 * n + 3 * t : ℕ) : ℝ) ^ t
        have hE_t_nn : 0 ≤ E_t := by dsimp [E_t]; positivity
        have h2HC : 2 * H₀ ≤ C := by
          have h1 : (1 : ℝ) ≤ C_K ^ 2 := one_le_pow₀ hCK_ge1
          dsimp [C]
          nlinarith
        have hpowC : (2 * H₀) ^ (L₀ + n + t) ≤ C ^ (L₀ + n + t) :=
          pow_le_pow_left₀ (by linarith) h2HC _
        calc NumberField.house ((algebraMap (𝓞 K) K) (η k t))
            ≤ ∑ ij : Fin L₀ × Fin (n + 1),
                NumberField.house ((algebraMap (𝓞 K) K) (ξ ij * entry k t ij.1.1 ij.2.1)) := by
              dsimp [η]
              rw [map_sum]
              exact NumberField.house_sum_le_sum_house _ _
          _ ≤ ∑ ij : Fin L₀ × Fin (n + 1),
                NumberField.house ((algebraMap (𝓞 K) K) (ξ ij)) *
                  NumberField.house ((algebraMap (𝓞 K) K) (entry k t ij.1.1 ij.2.1)) := by
              refine Finset.sum_le_sum fun ij _ => ?_
              rw [map_mul]
              exact NumberField.house_mul_le _ _
          _ ≤ ∑ _ij : Fin L₀ × Fin (n + 1),
                (C_K ^ 2 * ((L₀ * (n + 1) : ℕ) : ℝ) * A_bd) * E_t := by
              refine Finset.sum_le_sum fun ij _ => ?_
              exact mul_le_mul (hξ_house ij)
                (hentry_house k t ij.1.1 ij.2.1 hk ij.1.isLt (Nat.lt_succ_iff.mp ij.2.isLt))
                (NumberField.house_nonneg _) (by positivity)
          _ = (((L₀ * (n + 1) : ℕ) : ℝ) * (C_K ^ 2 * ((L₀ * (n + 1) : ℕ) : ℝ) * A_bd)) * E_t := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          _ ≤ jetE0 C n S M L₀ * E_t := mul_le_mul_of_nonneg_right habsorb hE_t_nn
          _ ≤ jetE0 C n S M L₀ *
                (C ^ (L₀ + n + t) * ((S : ℝ) + 1) ^ L₀ * ((L₀ + 6 * n + 3 * t : ℕ) : ℝ) ^ t) := by
              have hj_nn : 0 ≤ jetE0 C n S M L₀ := by
                dsimp [jetE0]
                positivity
              refine mul_le_mul_of_nonneg_left ?_ hj_nn
              dsimp [E_t]
              gcongr
          _ = jetE1 C n S M L₀ t := by
              dsimp [jetE1]
              ring
      have hD_le_jet : (D : ℝ) ^ (L₀ + n + t) ≤ jetE1 C n S M L₀ t := by
        have hDC : (D : ℝ) ≤ C := by
          have h1 : (1 : ℝ) ≤ C_K ^ 2 := one_le_pow₀ hCK_ge1
          dsimp [C]
          nlinarith
        have hDpow : (D : ℝ) ^ (L₀ + n + t) ≤ C ^ (L₀ + n + t) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hDC _
        have hS1 : 1 ≤ ((S : ℝ) + 1) ^ L₀ :=
          one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) S])
        have hE0_ge1 : 1 ≤ jetE0 C n S M L₀ := by
          dsimp [jetE0]
          have ha1 : 1 ≤ C ^ (L₀ + n + M) := one_le_pow₀ hC_ge1
          have ha2 : 1 ≤ ((L₀ + 6 * n + 3 * M : ℕ) : ℝ) ^ M := by
            refine one_le_pow₀ ?_
            have : 1 ≤ L₀ + 6 * n + 3 * M := by omega
            exact_mod_cast this
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha1 hS1) ha2
        have hT1 : 1 ≤ ((L₀ + 6 * n + 3 * t : ℕ) : ℝ) ^ t := by
          refine one_le_pow₀ ?_
          have : 1 ≤ L₀ + 6 * n + 3 * t := by omega
          exact_mod_cast this
        calc (D : ℝ) ^ (L₀ + n + t)
            ≤ C ^ (L₀ + n + t) := hDpow
          _ = C ^ (L₀ + n + t) * 1 * 1 * 1 := by ring
          _ ≤ C ^ (L₀ + n + t) * ((S : ℝ) + 1) ^ L₀ * jetE0 C n S M L₀ *
                ((L₀ + 6 * n + 3 * t : ℕ) : ℝ) ^ t := by
              gcongr
          _ = jetE1 C n S M L₀ t := rfl
      rw [hnorm_η] at hliouv
      calc (1 : ℝ)
          ≤ ((D : ℝ) ^ (L₀ + n + t) *
              ‖iteratedDeriv t (fun w => MvPolynomial.eval
                (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
                (L.ω₁ / 2 + (k : ℂ) * L.ω₁)‖) *
              NumberField.house ((algebraMap (𝓞 K) K) (η k t)) ^ (d - 1) := hliouv
        _ ≤ (jetE1 C n S M L₀ t *
              ‖iteratedDeriv t (fun w => MvPolynomial.eval
                (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
                (L.ω₁ / 2 + (k : ℂ) * L.ω₁)‖) *
              jetE1 C n S M L₀ t ^ (d - 1) := by
            have hpow_house :
                NumberField.house ((algebraMap (𝓞 K) K) (η k t)) ^ (d - 1) ≤
                  jetE1 C n S M L₀ t ^ (d - 1) :=
              pow_le_pow_left₀ (NumberField.house_nonneg _) hhouse_η (d - 1)
            have hmul_left :
                (D : ℝ) ^ (L₀ + n + t) *
                  ‖iteratedDeriv t (fun w => MvPolynomial.eval
                    (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
                    (L.ω₁ / 2 + (k : ℂ) * L.ω₁)‖ ≤
                jetE1 C n S M L₀ t *
                  ‖iteratedDeriv t (fun w => MvPolynomial.eval
                    (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
                    (L.ω₁ / 2 + (k : ℂ) * L.ω₁)‖ :=
              mul_le_mul_of_nonneg_right hD_le_jet (norm_nonneg _)
            exact mul_le_mul hmul_left hpow_house
              (pow_nonneg (NumberField.house_nonneg _) _)
              (mul_nonneg (by dsimp [jetE1, jetE0]; positivity) (norm_nonneg _))
        _ = ‖iteratedDeriv t (fun w => MvPolynomial.eval
              (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
              (L.ω₁ / 2 + (k : ℂ) * L.ω₁)‖ *
              (jetE1 C n S M L₀ t * jetE1 C n S M L₀ t ^ (d - 1)) := by ring
        _ = ‖iteratedDeriv t (fun w => MvPolynomial.eval
              (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
              (L.ω₁ / 2 + (k : ℂ) * L.ω₁)‖ * jetE1 C n S M L₀ t ^ d := by
            rw [← pow_succ', Nat.sub_add_cancel hd_ge1]
  exact ⟨P, hP_ne, hP_deg0, hP_deg1, hP_norm, hvan, hliouville⟩

end MainTheorem

section Controls

theorem o3_constant_poly_violates_liouville (L : PeriodPair) (E : ℝ) (hE : 0 < E) (k : ℕ) :
    let P : MvPolynomial (Fin 2) ℂ := MvPolynomial.C ((1 / (2 * E) : ℝ) : ℂ)
    let val : ℂ := iteratedDeriv 0 (fun w => MvPolynomial.eval
      (fun i : Fin 2 => if i = 0 then w else PeriodPair.weierstrassP L w) P)
      (L.ω₁ / 2 + (k : ℂ) * L.ω₁)
    val ≠ 0 ∧ ¬ (1 ≤ ‖val‖ * E) := by
  intro P val
  have hval : val = ((1 / (2 * E) : ℝ) : ℂ) := by
    simp [val, P, iteratedDeriv_zero]
  rw [hval]
  refine ⟨?_, ?_⟩
  · have hpos : (0 : ℝ) < 1 / (2 * E) := by positivity
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hhalf : 1 / (2 * E) * E = 1 / 2 := by
      field_simp [hE.ne']
    linarith

theorem o3_jetE0_and_jetE1_ge_one (C : ℝ) (n S M L₀ t : ℕ) (hC : 1 ≤ C) (hL₀ : 1 ≤ L₀) :
    1 ≤ jetE0 C n S M L₀ ∧ 1 ≤ jetE1 C n S M L₀ t := by
  have hS1 : 1 ≤ ((S : ℝ) + 1) ^ L₀ := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) S])
  have hE0 : 1 ≤ jetE0 C n S M L₀ := by
    dsimp [jetE0]
    have h1 : 1 ≤ C ^ (L₀ + n + M) := one_le_pow₀ hC
    have h2 : 1 ≤ ((L₀ + 6 * n + 3 * M : ℕ) : ℝ) ^ M := by
      refine one_le_pow₀ ?_
      have : 1 ≤ L₀ + 6 * n + 3 * M := by omega
      exact_mod_cast this
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hS1) h2
  refine ⟨hE0, ?_⟩
  dsimp [jetE1]
  have h1 : 1 ≤ C ^ (L₀ + n + t) := one_le_pow₀ hC
  have h2 : 1 ≤ ((L₀ + 6 * n + 3 * t : ℕ) : ℝ) ^ t := by
    refine one_le_pow₀ ?_
    have : 1 ≤ L₀ + 6 * n + 3 * t := by omega
    exact_mod_cast this
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hS1) hE0) h2

end Controls

end PiTower.Staging.W19A1SchneiderJetArithmetic
