import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8BetaIntegralsAndGammaQuarter
import PiTower.Verified.Round8EllipticValenceAndComplexMultiplication
import PiTower.Verified.Round8LemniscatePeriodIntegral
import PiTower.Verified.Round8SchneiderEllipticFoundation
import PiTower.Verified.Round8SchneiderLatticePeriods
import PiTower.Verified.Round8WeierstrassDifferentialRing
import PiTower.Verified.Round8WeierstrassZetaAndLegendre

/-
CM Quasi-Periods on Square Lattices and the Chudnovsky Reduction for `{π, Γ(1/4)}`.

Proves:
1. CM transformation `weierstrassZeta L (i * z) = -i * weierstrassZeta L z` for any square lattice
   `L.ω₂ = i * L.ω₁`.
2. Square-lattice quasi-period ratio `weierstrassEta2 L = -i * weierstrassEta1 L` and exact
   Legendre identity `weierstrassEta1 L * L.ω₁ = π`.
3. Exact Chudnovsky reduction: algebraic independence over `ℚ` of `(L.ω₁, weierstrassEta1 L)` on the
   `g₂ = 4, g₃ = 0` square lattice implies algebraic independence of `(π, Γ(1/4))` and
   transcendence of `Γ(1/4)`.
4. O3 numerical bracket `3/4 < (weierstrassEta1 L).re < 2` and necessity of the square-lattice
   condition for `weierstrassEta1 L * L.ω₁ = π`.
-/

namespace PiTower.Round8CMQuasiPeriodsAndChudnovskyReduction

open Complex Filter Topology
open PiTower.Round8BetaIntegralsAndGammaQuarter
  (gamma_quarter_sq_div_sqrt_pi_eq)
open PiTower.Round8EllipticValenceAndComplexMultiplication
  (periodPairHomothety periodPairHomothety_weierstrassP periodPair_weierstrassP_eq_of_lattice_eq
   half_sum_notMem)
open PiTower.Round8LemniscatePeriodIntegral
  (omega1_eq_two_mul_lemniscate_integral o3_lemniscate_integral_bracket)
open PiTower.Round8SchneiderEllipticFoundation
  (omega1_ne_zero)
open PiTower.Round8SchneiderLatticePeriods
  (squarePeriodPair periodPairSL2 periodPairSL2_lattice_eq)
open PiTower.Round8WeierstrassDifferentialRing
  (isPreconnected_compl_lattice)
open PiTower.Round8WeierstrassZetaAndLegendre
  (weierstrassZeta weierstrassEta1 weierstrassEta2 hasDerivAt_weierstrassZeta
   weierstrassZeta_neg weierstrassZeta_add_omega1 weierstrassZeta_add_omega2 legendre_relation)

noncomputable section

private lemma mul_I_mem_lattice (L : PeriodPair) (hω₂ : L.ω₂ = Complex.I * L.ω₁)
    {z : ℂ} (hz : z ∈ L.lattice) : Complex.I * z ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
  refine PeriodPair.mem_lattice.mpr ⟨-n, m, ?_⟩
  rw [hω₂]
  push_cast
  calc
    (-(n : ℂ)) * L.ω₁ + (m : ℂ) * (Complex.I * L.ω₁)
        = (m : ℂ) * Complex.I * L.ω₁ + (n : ℂ) * (-1) * L.ω₁ := by ring
    _ = (m : ℂ) * Complex.I * L.ω₁ + (n : ℂ) * (Complex.I ^ 2) * L.ω₁ := by rw [Complex.I_sq]
    _ = Complex.I * ((m : ℂ) * L.ω₁ + (n : ℂ) * (Complex.I * L.ω₁)) := by ring

private lemma mul_I_mem_lattice_iff (L : PeriodPair) (hω₂ : L.ω₂ = Complex.I * L.ω₁) (z : ℂ) :
    Complex.I * z ∈ L.lattice ↔ z ∈ L.lattice := by
  refine ⟨fun hz => ?_, mul_I_mem_lattice L hω₂⟩
  have hneg : -z ∈ L.lattice := by
    have hmul : Complex.I * (Complex.I * z) = -z := by
      rw [← mul_assoc, ← sq, Complex.I_sq, neg_one_mul]
    rw [← hmul]
    exact mul_I_mem_lattice L hω₂ hz
  simpa using L.lattice.neg_mem hneg

private lemma weierstrassP_mul_I_of_square (L : PeriodPair) (hω₂ : L.ω₂ = Complex.I * L.ω₁)
    (z : ℂ) :
    PeriodPair.weierstrassP L (Complex.I * z) = -PeriodPair.weierstrassP L z := by
  let L' : PeriodPair := periodPairHomothety L Complex.I Complex.I_ne_zero
  have hlat : L'.lattice = L.lattice := by
    refine le_antisymm ?_ ?_
    · rw [PeriodPair.lattice, Submodule.span_le]
      rintro x (rfl | rfl)
      · exact PeriodPair.mem_lattice.mpr ⟨0, 1, by simp [L', periodPairHomothety, hω₂]⟩
      · refine PeriodPair.mem_lattice.mpr ⟨-1, 0, ?_⟩
        simp only [L', periodPairHomothety, hω₂, Int.cast_neg, Int.cast_one, Int.cast_zero,
          neg_mul, one_mul, zero_mul, add_zero]
        calc
          -L.ω₁ = Complex.I ^ 2 * L.ω₁ := by rw [Complex.I_sq, neg_one_mul]
          _ = Complex.I * (Complex.I * L.ω₁) := by ring
    · rw [PeriodPair.lattice, Submodule.span_le]
      rintro x (rfl | rfl)
      · refine PeriodPair.mem_lattice.mpr ⟨0, -1, ?_⟩
        simp only [L', periodPairHomothety, hω₂, Int.cast_zero, Int.cast_neg, Int.cast_one,
          zero_mul, zero_add, neg_mul, one_mul]
        calc
          -(Complex.I * (Complex.I * L.ω₁)) = -(Complex.I ^ 2 * L.ω₁) := by ring
          _ = L.ω₁ := by rw [Complex.I_sq, neg_one_mul, neg_neg]
      · exact PeriodPair.mem_lattice.mpr ⟨1, 0, by simp [L', periodPairHomothety, hω₂]⟩
  rw [← periodPair_weierstrassP_eq_of_lattice_eq L' L hlat (Complex.I * z)]
  change PeriodPair.weierstrassP (periodPairHomothety L Complex.I Complex.I_ne_zero)
      (Complex.I * z) = -PeriodPair.weierstrassP L z
  rw [periodPairHomothety_weierstrassP, Complex.I_sq, div_neg, div_one]

/-- CM transformation of `weierstrassZeta` on any square lattice `L.ω₂ = Complex.I * L.ω₁`. -/
theorem weierstrassZeta_mul_I_of_square :
    ∀ L : PeriodPair, L.ω₂ = Complex.I * L.ω₁ → ∀ z : ℂ, z ∉ L.lattice →
      weierstrassZeta L (Complex.I * z) = -Complex.I * weierstrassZeta L z := by
  intro L hω₂ z hz
  let H : ℂ → ℂ := fun w => weierstrassZeta L (Complex.I * w) + Complex.I * weierstrassZeta L w
  have hderiv : ∀ w ∈ (L.lattice : Set ℂ)ᶜ, HasDerivAt H 0 w := by
    intro w hw
    have hw_not : w ∉ L.lattice := hw
    have hIw_not : Complex.I * w ∉ L.lattice := (mul_I_mem_lattice_iff L hω₂ w).not.mpr hw_not
    have h1 : HasDerivAt (fun x : ℂ => weierstrassZeta L (Complex.I * x))
        ((-PeriodPair.weierstrassP L (Complex.I * w)) * (Complex.I * 1)) w :=
      (hasDerivAt_weierstrassZeta L (Complex.I * w) hIw_not).comp w
        ((hasDerivAt_id' w).const_mul Complex.I)
    have h2 : HasDerivAt (fun x : ℂ => Complex.I * weierstrassZeta L x)
        (Complex.I * (-PeriodPair.weierstrassP L w)) w :=
      (hasDerivAt_weierstrassZeta L w hw_not).const_mul Complex.I
    refine (h1.add h2).congr_deriv ?_
    rw [weierstrassP_mul_I_of_square L hω₂ w]
    ring
  have hdiff : DifferentiableOn ℂ H (L.lattice : Set ℂ)ᶜ := fun w hw =>
    (hderiv w hw).differentiableAt.differentiableWithinAt
  have heq : Set.EqOn H (fun _ => H z) (L.lattice : Set ℂ)ᶜ := by
    refine IsOpen.eqOn_of_deriv_eq L.isClosed_lattice.isOpen_compl
      (isPreconnected_compl_lattice L) hdiff (differentiableOn_const (H z))
      (fun w hw => ?_) hz rfl
    rw [(hderiv w hw).deriv, deriv_const]
  have hneg_not : -z ∈ (L.lattice : Set ℂ)ᶜ := fun hm =>
    hz (by simpa using L.lattice.neg_mem hm)
  have hconst : H (-z) = H z := heq hneg_not
  have hodd : H (-z) = -H z := by
    dsimp [H]
    rw [mul_neg, weierstrassZeta_neg, weierstrassZeta_neg]
    ring
  have hHz : H z = 0 := by
    have h0 : H z = -H z := hconst.symm.trans hodd
    linear_combination h0 / 2
  dsimp [H] at hHz
  linear_combination hHz

/-- On any square lattice `L.ω₂ = Complex.I * L.ω₁`, the second quasi-period satisfies
`weierstrassEta2 L = -Complex.I * weierstrassEta1 L`. -/
theorem weierstrassEta2_eq_neg_I_mul_eta1_of_square :
    ∀ L : PeriodPair, L.ω₂ = Complex.I * L.ω₁ →
      weierstrassEta2 L = -Complex.I * weierstrassEta1 L := by
  intro L hω₂
  unfold weierstrassEta2 weierstrassEta1
  have hhalf : L.ω₂ / 2 = Complex.I * (L.ω₁ / 2) := by
    rw [hω₂]
    ring
  rw [hhalf, weierstrassZeta_mul_I_of_square L hω₂ (L.ω₁ / 2) L.ω₁_div_two_notMem_lattice]
  ring

/-- On any square lattice `L.ω₂ = Complex.I * L.ω₁`, `weierstrassEta1 L * L.ω₁ = Real.pi`. -/
theorem weierstrassEta1_mul_omega1_eq_pi_of_square :
    ∀ L : PeriodPair, L.ω₂ = Complex.I * L.ω₁ →
      weierstrassEta1 L * L.ω₁ = (Real.pi : ℂ) := by
  intro L hω₂
  have hω₁ : L.ω₁ ≠ 0 := omega1_ne_zero L
  have hdiv : L.ω₂ / L.ω₁ = Complex.I := by
    rw [hω₂]
    field_simp [hω₁]
  have him : 0 < (L.ω₂ / L.ω₁).im := by
    rw [hdiv, Complex.I_im]
    exact zero_lt_one
  have hleg := legendre_relation L
  simp only [him, ↓reduceIte] at hleg
  rw [weierstrassEta2_eq_neg_I_mul_eta1_of_square L hω₂, hω₂] at hleg
  have hmul : (2 * Complex.I) * (weierstrassEta1 L * L.ω₁) = (2 * Complex.I) * (Real.pi : ℂ) := by
    calc
      (2 * Complex.I) * (weierstrassEta1 L * L.ω₁)
          = weierstrassEta1 L * (Complex.I * L.ω₁) - (-Complex.I * weierstrassEta1 L) * L.ω₁ := by
            ring
      _ = 2 * (Real.pi : ℂ) * Complex.I := hleg
      _ = (2 * Complex.I) * (Real.pi : ℂ) := by ring
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero) hmul

private lemma algIndep_pair_iff_transcendental (a b : ℝ) :
    AlgebraicIndependent ℚ (Matrix.vecCons a (Matrix.vecCons b Matrix.vecEmpty)) ↔
      Transcendental ℚ a ∧ Transcendental (Algebra.adjoin ℚ ({a} : Set ℝ)) b := by
  let x : Fin 2 → ℝ := Matrix.vecCons a (Matrix.vecCons b Matrix.vecEmpty)
  change AlgebraicIndependent ℚ x ↔ _
  rw [AlgebraicIndependent.iff_transcendental_adjoin_image (i := (1 : Fin 2))]
  have : Subsingleton {j : Fin 2 // j ≠ 1} := by
    refine ⟨fun j₁ j₂ => ?_⟩
    rcases j₁ with ⟨j₁, hj₁⟩
    rcases j₂ with ⟨j₂, hj₂⟩
    fin_cases j₁ <;> fin_cases j₂ <;> simp at hj₁ hj₂ ⊢
  let j₀ : {j : Fin 2 // j ≠ 1} := ⟨0, by decide⟩
  have h1 : AlgebraicIndependent ℚ (fun j : {j : Fin 2 // j ≠ 1} => x j) ↔ Transcendental ℚ a := by
    rw [algebraicIndependent_singleton_iff j₀]
    rfl
  have himg : x '' ({(1 : Fin 2)}ᶜ : Set (Fin 2)) = ({a} : Set ℝ) := by
    ext y
    constructor
    · rintro ⟨j, hj, rfl⟩
      fin_cases j
      · exact Set.mem_singleton a
      · exfalso
        exact hj rfl
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨0, by decide, rfl⟩
  rw [h1, himg]
  rfl

private lemma gamma_quarter_pow_four_eq (L : PeriodPair) (hg₂ : L.g₂ = 4) (hg₃ : L.g₃ = 0)
    (ϖ : ℝ) (hϖ : 0 < ϖ) (hω₁ : L.ω₁ = (ϖ : ℂ)) (hω₂ : L.ω₂ = Complex.I * L.ω₁) :
    Real.Gamma (1 / 4) ^ 4 = 8 * Real.pi * ϖ ^ 2 := by
  have hlem := omega1_eq_two_mul_lemniscate_integral L hg₂ hg₃ ϖ hϖ hω₁ hω₂
  have hbg := gamma_quarter_sq_div_sqrt_pi_eq
  have hdiv : Real.Gamma (1 / 4) ^ 2 / Real.sqrt Real.pi = 2 * Real.sqrt 2 * ϖ := by
    rw [hbg, hlem]
    ring
  have hsq := congrArg (fun x : ℝ => x ^ 2) hdiv
  rw [div_pow, ← pow_mul, Real.sq_sqrt Real.pi_pos.le, mul_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi_ne] at hsq
  linarith

/-- Exact Chudnovsky reduction from `(Real.pi, L.ω₁)`: algebraic independence over `ℚ` of
`(Real.pi, L.ω₁)` on the `g₂ = 4, g₃ = 0` square lattice implies algebraic independence of
`(Real.pi, Real.Gamma (1 / 4))`. -/
theorem algIndep_pi_gamma_quarter_of_algIndep_pi_omega1 :
    ∀ L : PeriodPair, L.g₂ = 4 → L.g₃ = 0 → (∃ ϖ : ℝ, 0 < ϖ ∧ L.ω₁ = (ϖ : ℂ)) → L.ω₂ = Complex.I * L.ω₁ →
      AlgebraicIndependent ℚ (Matrix.vecCons (Real.pi : ℂ) (Matrix.vecCons L.ω₁ Matrix.vecEmpty)) →
      AlgebraicIndependent ℚ (Matrix.vecCons Real.pi (Matrix.vecCons (Real.Gamma (1 / 4)) Matrix.vecEmpty)) := by
  rintro L hg₂ hg₃ ⟨ϖ, hϖ, hω₁⟩ hω₂ hind
  let x : Fin 2 → ℝ := Matrix.vecCons Real.pi (Matrix.vecCons ϖ Matrix.vecEmpty)
  have hcomp : Complex.ofRealHom ∘ x =
      Matrix.vecCons (Real.pi : ℂ) (Matrix.vecCons L.ω₁ Matrix.vecEmpty) := by
    ext j
    fin_cases j
    · simp [x]
    · simp [x, hω₁]
  have h3 : AlgebraicIndependent ℚ x := by
    refine AlgebraicIndependent.of_ringHom_of_comp_eq (RingHom.id ℚ) Complex.ofRealHom ?_
      Function.injective_id (by ext q; simp)
    rw [hcomp]
    exact hind
  obtain ⟨hpi_tr, hϖ_tr_pi⟩ := (algIndep_pair_iff_transcendental Real.pi ϖ).mp h3
  let R_pi : Subalgebra ℚ ℝ := Algebra.adjoin ℚ ({Real.pi} : Set ℝ)
  let c : R_pi := ⟨8 * Real.pi, R_pi.mul_mem (R_pi.natCast_mem 8)
    (Algebra.subset_adjoin (Set.mem_singleton Real.pi))⟩
  have hc_nzd : c ∈ nonZeroDivisors R_pi := by
    refine mem_nonZeroDivisors_of_ne_zero ?_
    intro hc0
    have hc_val : 8 * Real.pi = 0 := congrArg Subtype.val hc0
    linarith [Real.pi_pos]
  have hG4_eq := gamma_quarter_pow_four_eq L hg₂ hg₃ ϖ hϖ hω₁ hω₂
  have hG_tr_pi : Transcendental R_pi (Real.Gamma (1 / 4)) := by
    intro hG_alg
    apply hϖ_tr_pi
    have hG4_alg : IsAlgebraic R_pi (c • (ϖ ^ 2)) := by
      have hsmul : c • (ϖ ^ 2) = Real.Gamma (1 / 4) ^ 4 := by
        change 8 * Real.pi * ϖ ^ 2 = Real.Gamma (1 / 4) ^ 4
        exact hG4_eq.symm
      rw [hsmul]
      exact hG_alg.pow 4
    exact (hG4_alg.of_smul hc_nzd).of_pow (by decide : 0 < 2)
  exact (algIndep_pair_iff_transcendental Real.pi (Real.Gamma (1 / 4))).mpr ⟨hpi_tr, hG_tr_pi⟩

/-- On any square lattice with positive real `L.ω₁`, algebraic independence over `ℚ` of
`(Real.pi / L.ω₁, weierstrassEta1 L / L.ω₁)` implies algebraic independence of
`(L.ω₁, weierstrassEta1 L)`. -/
theorem algIndep_omega1_eta1_of_algIndep_pi_div_omega1_eta1_div_omega1 :
    ∀ L : PeriodPair, (∃ ϖ : ℝ, 0 < ϖ ∧ L.ω₁ = (ϖ : ℂ)) → L.ω₂ = Complex.I * L.ω₁ →
      AlgebraicIndependent ℚ
        (Matrix.vecCons ((Real.pi : ℂ) / L.ω₁)
          (Matrix.vecCons (weierstrassEta1 L / L.ω₁) Matrix.vecEmpty)) →
      AlgebraicIndependent ℚ
        (Matrix.vecCons L.ω₁ (Matrix.vecCons (weierstrassEta1 L) Matrix.vecEmpty)) := by
  rintro L ⟨ϖ, hϖ, hω₁⟩ hω₂ hind
  have hη₁_mul := weierstrassEta1_mul_omega1_eq_pi_of_square L hω₂
  have hϖC : (ϖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ.ne'
  have hη₁ : weierstrassEta1 L = ((Real.pi / ϖ : ℝ) : ℂ) := by
    rw [hω₁] at hη₁_mul
    rw [Complex.ofReal_div]
    exact eq_div_of_mul_eq hϖC hη₁_mul
  set a : ℝ := Real.pi / ϖ
  set b : ℝ := Real.pi / ϖ ^ 2
  have ha_ne : a ≠ 0 := div_ne_zero Real.pi_pos.ne' hϖ.ne'
  have hba : ϖ * b = a := by
    dsimp [a, b]
    field_simp [hϖ.ne']
  let y : Fin 2 → ℝ := Matrix.vecCons a (Matrix.vecCons b Matrix.vecEmpty)
  have hcomp_y : Complex.ofRealHom ∘ y =
      Matrix.vecCons ((Real.pi : ℂ) / L.ω₁)
        (Matrix.vecCons (weierstrassEta1 L / L.ω₁) Matrix.vecEmpty) := by
    ext j
    fin_cases j
    · simp [y, a, hω₁]
    · simp only [Function.comp_apply, y, b, hη₁, hω₁]
      change ((Real.pi / ϖ ^ 2 : ℝ) : ℂ) = ((Real.pi / ϖ : ℝ) : ℂ) / (ϖ : ℂ)
      push_cast
      field_simp [hϖC]
  have hy_ind : AlgebraicIndependent ℚ y := by
    refine AlgebraicIndependent.of_ringHom_of_comp_eq (RingHom.id ℚ) Complex.ofRealHom ?_
      Function.injective_id (by ext q; simp)
    rw [hcomp_y]
    exact hind
  obtain ⟨ha_tr, hb_tr⟩ := (algIndep_pair_iff_transcendental a b).mp hy_ind
  let R_a : Subalgebra ℚ ℝ := Algebra.adjoin ℚ ({a} : Set ℝ)
  let aR : R_a := ⟨a, Algebra.subset_adjoin (Set.mem_singleton a)⟩
  have hϖ_tr_a : Transcendental R_a ϖ := by
    rintro ⟨p, hp0, hpeval⟩
    apply hb_tr
    let d : ℕ := p.natDegree
    let q : Polynomial R_a :=
      ∑ i ∈ Finset.range (d + 1), Polynomial.C (p.coeff i * aR ^ i) * Polynomial.X ^ (d - i)
    refine ⟨q, ?_, ?_⟩
    · intro hq0
      have hcoeff0 : q.coeff 0 = 0 := by rw [hq0, Polynomial.coeff_zero]
      have hq_c0 : q.coeff 0 = p.coeff d * aR ^ d := by
        dsimp [q]
        rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single d]
        · rw [Nat.sub_self, pow_zero, mul_one, Polynomial.lcoeff_apply, Polynomial.coeff_C_zero]
        · intro i hi hid
          have hi_lt : i < d := by
            have := Finset.mem_range.mp hi
            omega
          have hdsub : d - i ≠ 0 := by omega
          simp [Polynomial.lcoeff_apply, hdsub.symm]
        · intro hd_not
          exact False.elim (hd_not (Finset.mem_range.mpr (Nat.lt_succ_self d)))
      rw [hq_c0] at hcoeff0
      have hval0 : (p.coeff d : ℝ) * a ^ d = 0 := by
        have hv := congrArg Subtype.val hcoeff0
        simpa [Subalgebra.coe_mul, aR] using hv
      rcases mul_eq_zero.mp hval0 with hpd | had
      · apply Polynomial.leadingCoeff_ne_zero.mpr hp0
        exact Subtype.ext (by exact hpd)
      · exact pow_ne_zero d ha_ne had
    · dsimp [q]
      rw [map_sum]
      have hterm : ∀ i ∈ Finset.range (d + 1),
          (Polynomial.aeval b) (Polynomial.C (p.coeff i * aR ^ i) * Polynomial.X ^ (d - i)) =
            b ^ d * ((p.coeff i : ℝ) * ϖ ^ i) := by
        intro i hi
        have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        let ci : ℝ := (p.coeff i : ℝ)
        change ci * a ^ i * b ^ (d - i) = b ^ d * (ci * ϖ ^ i)
        rw [← hba, mul_pow]
        calc
          ci * (ϖ ^ i * b ^ i) * b ^ (d - i)
              = (b ^ i * b ^ (d - i)) * (ci * ϖ ^ i) := by ring
          _ = b ^ d * (ci * ϖ ^ i) := by rw [← pow_add, Nat.add_sub_cancel' hi_le]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hsum_eval : ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℝ) * ϖ ^ i = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self d)] at hpeval
        simpa [d] using hpeval
      rw [hsum_eval, mul_zero]
  have haϖ : AlgebraicIndependent ℚ (Matrix.vecCons a (Matrix.vecCons ϖ Matrix.vecEmpty)) :=
    (algIndep_pair_iff_transcendental a ϖ).mpr ⟨ha_tr, hϖ_tr_a⟩
  have hϖa : AlgebraicIndependent ℚ (Matrix.vecCons ϖ (Matrix.vecCons a Matrix.vecEmpty)) := by
    have hswap := haϖ.comp (Equiv.swap (0 : Fin 2) 1) (Equiv.injective _)
    have heq : Matrix.vecCons a (Matrix.vecCons ϖ Matrix.vecEmpty) ∘
        Equiv.swap (0 : Fin 2) 1 =
        Matrix.vecCons ϖ (Matrix.vecCons a Matrix.vecEmpty) := by
      ext j
      fin_cases j <;> simp
    rwa [heq] at hswap
  have hcomp_out : (IsScalarTower.toAlgHom ℚ ℝ ℂ) ∘ Matrix.vecCons ϖ (Matrix.vecCons a Matrix.vecEmpty) =
      Matrix.vecCons L.ω₁ (Matrix.vecCons (weierstrassEta1 L) Matrix.vecEmpty) := by
    ext j
    fin_cases j
    · simp [hω₁]
    · simp [a, hη₁]
  rw [← hcomp_out]
  exact hϖa.map' (f := IsScalarTower.toAlgHom ℚ ℝ ℂ) Complex.ofReal_injective

/-- Exact Chudnovsky reduction: algebraic independence over `ℚ` of `(L.ω₁, weierstrassEta1 L)`
on the `g₂ = 4, g₃ = 0` square lattice implies algebraic independence of `(Real.pi, Real.Gamma (1 / 4))`. -/
theorem algIndep_pi_gamma_quarter_of_algIndep_omega1_eta1 :
    ∀ L : PeriodPair, L.g₂ = 4 → L.g₃ = 0 → (∃ ϖ : ℝ, 0 < ϖ ∧ L.ω₁ = (ϖ : ℂ)) → L.ω₂ = Complex.I * L.ω₁ →
      AlgebraicIndependent ℚ (Matrix.vecCons L.ω₁ (Matrix.vecCons (weierstrassEta1 L) Matrix.vecEmpty)) →
      AlgebraicIndependent ℚ (Matrix.vecCons Real.pi (Matrix.vecCons (Real.Gamma (1 / 4)) Matrix.vecEmpty)) := by
  rintro L hg₂ hg₃ ⟨ϖ, hϖ, hω₁⟩ hω₂ hind
  have hη₁_mul := weierstrassEta1_mul_omega1_eq_pi_of_square L hω₂
  have hη₁ : weierstrassEta1 L = ((Real.pi / ϖ : ℝ) : ℂ) := by
    have hϖC : (ϖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ.ne'
    rw [hω₁] at hη₁_mul
    rw [Complex.ofReal_div]
    exact eq_div_of_mul_eq hϖC hη₁_mul
  let x : Fin 2 → ℝ := Matrix.vecCons ϖ (Matrix.vecCons (Real.pi / ϖ) Matrix.vecEmpty)
  have hcomp : Complex.ofRealHom ∘ x =
      Matrix.vecCons L.ω₁ (Matrix.vecCons (weierstrassEta1 L) Matrix.vecEmpty) := by
    ext j
    fin_cases j
    · simp [x, hω₁]
    · simp [x, hη₁]
  have h1 : AlgebraicIndependent ℚ x := by
    refine AlgebraicIndependent.of_ringHom_of_comp_eq (RingHom.id ℚ) Complex.ofRealHom ?_
      Function.injective_id (by ext q; simp)
    rw [hcomp]
    exact hind
  obtain ⟨hϖ_tr, hdiv_tr⟩ := (algIndep_pair_iff_transcendental ϖ (Real.pi / ϖ)).mp h1
  let R_ϖ : Subalgebra ℚ ℝ := Algebra.adjoin ℚ ({ϖ} : Set ℝ)
  let w : R_ϖ := ⟨ϖ, Algebra.subset_adjoin (Set.mem_singleton ϖ)⟩
  have hw_nzd : w ∈ nonZeroDivisors R_ϖ := by
    refine mem_nonZeroDivisors_of_ne_zero ?_
    intro hw0
    apply hϖ.ne'
    exact congrArg Subtype.val hw0
  have hpi_tr_ϖ : Transcendental R_ϖ Real.pi := by
    intro hpi_alg
    apply hdiv_tr
    have hsmul : w • (Real.pi / ϖ) = Real.pi := by
      change ϖ * (Real.pi / ϖ) = Real.pi
      exact mul_div_cancel₀ Real.pi hϖ.ne'
    have hpi_alg' : IsAlgebraic R_ϖ (w • (Real.pi / ϖ)) := by
      rw [hsmul]
      exact hpi_alg
    exact hpi_alg'.of_smul hw_nzd
  have h2 : AlgebraicIndependent ℚ (Matrix.vecCons ϖ (Matrix.vecCons Real.pi Matrix.vecEmpty)) :=
    (algIndep_pair_iff_transcendental ϖ Real.pi).mpr ⟨hϖ_tr, hpi_tr_ϖ⟩
  have h3 : AlgebraicIndependent ℚ (Matrix.vecCons Real.pi (Matrix.vecCons ϖ Matrix.vecEmpty)) := by
    have hswap := h2.comp (Equiv.swap (0 : Fin 2) 1) (Equiv.injective _)
    have heq : Matrix.vecCons ϖ (Matrix.vecCons Real.pi Matrix.vecEmpty) ∘
        Equiv.swap (0 : Fin 2) 1 =
        Matrix.vecCons Real.pi (Matrix.vecCons ϖ Matrix.vecEmpty) := by
      ext j
      fin_cases j <;> simp
    rwa [heq] at hswap
  obtain ⟨hpi_tr, hϖ_tr_pi⟩ := (algIndep_pair_iff_transcendental Real.pi ϖ).mp h3
  let R_pi : Subalgebra ℚ ℝ := Algebra.adjoin ℚ ({Real.pi} : Set ℝ)
  let c : R_pi := ⟨8 * Real.pi, R_pi.mul_mem (R_pi.natCast_mem 8)
    (Algebra.subset_adjoin (Set.mem_singleton Real.pi))⟩
  have hc_nzd : c ∈ nonZeroDivisors R_pi := by
    refine mem_nonZeroDivisors_of_ne_zero ?_
    intro hc0
    have hc_val : 8 * Real.pi = 0 := congrArg Subtype.val hc0
    linarith [Real.pi_pos]
  have hG4_eq := gamma_quarter_pow_four_eq L hg₂ hg₃ ϖ hϖ hω₁ hω₂
  have hG_tr_pi : Transcendental R_pi (Real.Gamma (1 / 4)) := by
    intro hG_alg
    apply hϖ_tr_pi
    have hG4_alg : IsAlgebraic R_pi (c • (ϖ ^ 2)) := by
      have hsmul : c • (ϖ ^ 2) = Real.Gamma (1 / 4) ^ 4 := by
        change 8 * Real.pi * ϖ ^ 2 = Real.Gamma (1 / 4) ^ 4
        exact hG4_eq.symm
      rw [hsmul]
      exact hG_alg.pow 4
    exact (hG4_alg.of_smul hc_nzd).of_pow (by decide : 0 < 2)
  exact (algIndep_pair_iff_transcendental Real.pi (Real.Gamma (1 / 4))).mpr ⟨hpi_tr, hG_tr_pi⟩

/-- Direct Chudnovsky reduction from `(Real.pi / L.ω₁, weierstrassEta1 L / L.ω₁)` on the
`g₂ = 4, g₃ = 0` square lattice to algebraic independence of `(Real.pi, Real.Gamma (1 / 4))`. -/
theorem algIndep_pi_gamma_quarter_of_algIndep_pi_div_omega1_eta1_div_omega1 :
    ∀ L : PeriodPair, L.g₂ = 4 → L.g₃ = 0 → (∃ ϖ : ℝ, 0 < ϖ ∧ L.ω₁ = (ϖ : ℂ)) → L.ω₂ = Complex.I * L.ω₁ →
      AlgebraicIndependent ℚ
        (Matrix.vecCons ((Real.pi : ℂ) / L.ω₁)
          (Matrix.vecCons (weierstrassEta1 L / L.ω₁) Matrix.vecEmpty)) →
      AlgebraicIndependent ℚ
        (Matrix.vecCons Real.pi (Matrix.vecCons (Real.Gamma (1 / 4)) Matrix.vecEmpty)) :=
  fun L hg₂ hg₃ hϖ hω₂ hind =>
    algIndep_pi_gamma_quarter_of_algIndep_omega1_eta1 L hg₂ hg₃ hϖ hω₂
      (algIndep_omega1_eta1_of_algIndep_pi_div_omega1_eta1_div_omega1 L hϖ hω₂ hind)

/-- Transcendence of `Real.Gamma (1 / 4)` follows immediately from algebraic independence of
`(L.ω₁, weierstrassEta1 L)` on the `g₂ = 4, g₃ = 0` square lattice. -/
theorem transcendental_gamma_quarter_of_algIndep_omega1_eta1 :
    ∀ L : PeriodPair, L.g₂ = 4 → L.g₃ = 0 → (∃ ϖ : ℝ, 0 < ϖ ∧ L.ω₁ = (ϖ : ℂ)) → L.ω₂ = Complex.I * L.ω₁ →
      AlgebraicIndependent ℚ (Matrix.vecCons L.ω₁ (Matrix.vecCons (weierstrassEta1 L) Matrix.vecEmpty)) →
      Transcendental ℚ (Real.Gamma (1 / 4)) := by
  intro L hg₂ hg₃ hϖ hω₂ hind
  exact (algIndep_pi_gamma_quarter_of_algIndep_omega1_eta1 L hg₂ hg₃ hϖ hω₂ hind).transcendental
    (1 : Fin 2)

/-- O3 numerical bracket: on the `g₂ = 4, g₃ = 0` square lattice, `(weierstrassEta1 L).re` lies
strictly between `3 / 4` and `2`. -/
theorem o3_square_eta1_bracket :
    ∀ L : PeriodPair, L.g₂ = 4 → L.g₃ = 0 → (∃ ϖ : ℝ, 0 < ϖ ∧ L.ω₁ = (ϖ : ℂ)) → L.ω₂ = Complex.I * L.ω₁ →
      (3 : ℝ) / 4 < (weierstrassEta1 L).re ∧ (weierstrassEta1 L).re < 2 := by
  rintro L hg₂ hg₃ ⟨ϖ, hϖ, hω₁⟩ hω₂
  have hlem := omega1_eq_two_mul_lemniscate_integral L hg₂ hg₃ ϖ hϖ hω₁ hω₂
  obtain ⟨hI_gt1, hI_lt2⟩ := o3_lemniscate_integral_bracket
  have hϖ_gt2 : 2 < ϖ := by linarith
  have hϖ_lt4 : ϖ < 4 := by linarith
  have hη₁_mul := weierstrassEta1_mul_omega1_eq_pi_of_square L hω₂
  have hη₁ : weierstrassEta1 L = ((Real.pi / ϖ : ℝ) : ℂ) := by
    have hϖC : (ϖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ.ne'
    rw [hω₁] at hη₁_mul
    rw [Complex.ofReal_div]
    exact eq_div_of_mul_eq hϖC hη₁_mul
  have hre : (weierstrassEta1 L).re = Real.pi / ϖ := by
    rw [hη₁, Complex.ofReal_re]
  rw [hre]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hϖ]
    nlinarith [Real.pi_gt_three, hϖ_lt4]
  · rw [div_lt_iff₀ hϖ]
    nlinarith [Real.pi_lt_four, hϖ_gt2]

private lemma weierstrassZeta_eq_of_lattice_eq (L₁ L₂ : PeriodPair) (h : L₁.lattice = L₂.lattice)
    (z : ℂ) : weierstrassZeta L₁ z = weierstrassZeta L₂ z := by
  classical
  by_cases hz : z ∈ L₁.lattice
  · have hz₂ : z ∈ L₂.lattice := h ▸ hz
    simp [weierstrassZeta, hz, hz₂]
  · let H : ℂ → ℂ := fun w => weierstrassZeta L₁ w - weierstrassZeta L₂ w
    have hderiv : ∀ w ∈ (L₁.lattice : Set ℂ)ᶜ, HasDerivAt H 0 w := by
      intro w hw
      have hw₁ : w ∉ L₁.lattice := hw
      have hw₂ : w ∉ L₂.lattice := by rwa [← h]
      have h1 := hasDerivAt_weierstrassZeta L₁ w hw₁
      have h2 := hasDerivAt_weierstrassZeta L₂ w hw₂
      refine (h1.sub h2).congr_deriv ?_
      rw [periodPair_weierstrassP_eq_of_lattice_eq L₁ L₂ h w, sub_self]
    have hdiff : DifferentiableOn ℂ H (L₁.lattice : Set ℂ)ᶜ := fun w hw =>
      (hderiv w hw).differentiableAt.differentiableWithinAt
    have heq : Set.EqOn H (fun _ => H z) (L₁.lattice : Set ℂ)ᶜ := by
      refine IsOpen.eqOn_of_deriv_eq L₁.isClosed_lattice.isOpen_compl
        (isPreconnected_compl_lattice L₁) hdiff (differentiableOn_const (H z))
        (fun w hw => ?_) hz rfl
      rw [(hderiv w hw).deriv, deriv_const]
    have hneg_not : -z ∈ (L₁.lattice : Set ℂ)ᶜ := fun hm =>
      hz (by simpa using L₁.lattice.neg_mem hm)
    have hconst : H (-z) = H z := heq hneg_not
    have hodd : H (-z) = -H z := by
      dsimp [H]
      rw [weierstrassZeta_neg, weierstrassZeta_neg]
      ring
    have hHz : H z = 0 := by
      have h0 : H z = -H z := hconst.symm.trans hodd
      linear_combination h0 / 2
    exact sub_eq_zero.mp hHz

/-- O3 necessity control: the square-lattice identity `weierstrassEta1 L * L.ω₁ = Real.pi` fails
for general `PeriodPair` bases (even on `ℤ + ℤ i` with the non-orthogonal basis `(1 + i, i)`). -/
theorem o3_eta1_mul_omega1_eq_pi_needs_square :
    ∃ L : PeriodPair, weierstrassEta1 L * L.ω₁ ≠ (Real.pi : ℂ) := by
  let L : PeriodPair := squarePeriodPair
  let L' : PeriodPair := periodPairSL2 L 1 1 0 1 (by decide)
  have hsq : L.ω₂ = Complex.I * L.ω₁ := by simp [L, squarePeriodPair]
  have hlat : L'.lattice = L.lattice := periodPairSL2_lattice_eq L 1 1 0 1 (by decide)
  have hω₁' : L'.ω₁ = L.ω₁ + L.ω₂ := by
    simp [L', periodPairSL2]
  have hz_not : (L.ω₁ + L.ω₂) / 2 ∉ L.lattice := half_sum_notMem L
  have hnz_not : -((L.ω₁ + L.ω₂) / 2) ∉ L.lattice := fun hm =>
    hz_not (by simpa using L.lattice.neg_mem hm)
  have hnz1_not : -((L.ω₁ + L.ω₂) / 2) + L.ω₁ ∉ L.lattice := fun hm =>
    hnz_not (by simpa using L.lattice.sub_mem hm L.ω₁_mem_lattice)
  have hadd1 := weierstrassZeta_add_omega1 L (-((L.ω₁ + L.ω₂) / 2)) hnz_not
  have hadd2 := weierstrassZeta_add_omega2 L (-((L.ω₁ + L.ω₂) / 2) + L.ω₁) hnz1_not
  have harg : -((L.ω₁ + L.ω₂) / 2) + L.ω₁ + L.ω₂ = (L.ω₁ + L.ω₂) / 2 := by ring
  rw [harg, hadd1, weierstrassZeta_neg] at hadd2
  have hη₁' : weierstrassEta1 L' = weierstrassEta1 L + weierstrassEta2 L := by
    change 2 * weierstrassZeta L' (L'.ω₁ / 2) = weierstrassEta1 L + weierstrassEta2 L
    rw [hω₁', weierstrassZeta_eq_of_lattice_eq L' L hlat]
    linear_combination hadd2
  have hprod : weierstrassEta1 L' * L'.ω₁ = 2 * (Real.pi : ℂ) := by
    rw [hη₁', hω₁', weierstrassEta2_eq_neg_I_mul_eta1_of_square L hsq, hsq]
    calc
      (weierstrassEta1 L + -Complex.I * weierstrassEta1 L) * (L.ω₁ + Complex.I * L.ω₁)
          = (1 - Complex.I ^ 2) * (weierstrassEta1 L * L.ω₁) := by ring
      _ = (1 - (-1 : ℂ)) * (Real.pi : ℂ) := by
          rw [Complex.I_sq, weierstrassEta1_mul_omega1_eq_pi_of_square L hsq]
      _ = 2 * (Real.pi : ℂ) := by ring
  refine ⟨L', ?_⟩
  rw [hprod]
  intro heq
  have hpi0 : (Real.pi : ℂ) = 0 := by linear_combination heq
  exact (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') hpi0

end

end PiTower.Round8CMQuasiPeriodsAndChudnovskyReduction
