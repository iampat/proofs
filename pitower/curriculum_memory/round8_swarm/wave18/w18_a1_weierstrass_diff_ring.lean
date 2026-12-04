import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8SchneiderEllipticFoundation

/-
# Weierstrass Differential Ring and Half-Period Lemmas

Formalizes the differential ring structure for the Weierstrass elliptic function `℘`,
explicit weight and L1 coefficient bounds for iterated derivatives of polynomials in
`(z, ℘(z), ℘'(z), g₂ / 2)`, nonvanishing of `℘''` at the half-period `ω₁ / 2`,
and multiplicity vanishing at half-period translates `ω₁ / 2 + m * ω₁`.
-/

namespace PiTower.Staging.W18A1WeierstrassDiffRing

open Complex Filter Topology
open PiTower.Round8SchneiderEllipticFoundation
  (omega1_ne_zero derivWeierstrassP_half_omega1 weierstrassP_alg_indep)

noncomputable section

/-- Differential operator on `ℤ[X₀, X₁, X₂, X₃]` representing `d/dz` at
`(z, ℘(z), ℘'(z), g₂ / 2)`. -/
def weierDZ (P : MvPolynomial (Fin 4) ℤ) : MvPolynomial (Fin 4) ℤ :=
  MvPolynomial.pderiv 0 P + MvPolynomial.X 2 * MvPolynomial.pderiv 1 P +
    (6 * MvPolynomial.X 1 ^ 2 - MvPolynomial.X 3) * MvPolynomial.pderiv 2 P

/-- Evaluation tuple `(z, ℘(z), ℘'(z), g₂ / 2)` for `PeriodPair`. -/
def weierPt (L : PeriodPair) (z : ℂ) : Fin 4 → ℂ :=
  fun i =>
    if i = 0 then z
    else if i = 1 then PeriodPair.weierstrassP L z
    else if i = 2 then PeriodPair.derivWeierstrassP L z
    else L.g₂ / 2

section SecondDerivative

private lemma isPreconnected_compl_lattice (L : PeriodPair) :
    IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  (Set.Countable.isConnected_compl_of_one_lt_rank (by simp : 1 < Module.rank ℝ ℂ)
    (countable_of_Lindelof_of_discrete (X := L.lattice))).isPreconnected

private lemma hasDerivAt_weierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (PeriodPair.weierstrassP L) (PeriodPair.derivWeierstrassP L z) z := by
  have hdiff : DifferentiableAt ℂ (PeriodPair.weierstrassP L) z :=
    L.differentiableOn_weierstrassP.differentiableAt (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
  simpa [L.deriv_weierstrassP] using hdiff.hasDerivAt

private lemma exists_notMem_lattice_derivWeierstrassP_ne_zero (L : PeriodPair) :
    ∃ z ∉ L.lattice, PeriodPair.derivWeierstrassP L z ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hconst : Set.EqOn (PeriodPair.weierstrassP L)
      (fun _ => PeriodPair.weierstrassP L (L.ω₁ / 2)) (L.lattice : Set ℂ)ᶜ := by
    refine IsOpen.eqOn_of_deriv_eq L.isClosed_lattice.isOpen_compl (isPreconnected_compl_lattice L)
      L.differentiableOn_weierstrassP (differentiableOn_const _) (fun w hw => ?_)
      L.ω₁_div_two_notMem_lattice rfl
    rw [deriv_const, (hasDerivAt_weierstrassP L hw).deriv, hcon w hw]
  let P : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.X 1 - MvPolynomial.C (PeriodPair.weierstrassP L (L.ω₁ / 2))
  have hP_ne : P ≠ 0 := by
    intro h0
    have he := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (0 : ℂ) else
      PeriodPair.weierstrassP L (L.ω₁ / 2) + 1)) h0
    simp [P] at he
  obtain ⟨z, hz, hne⟩ := weierstrassP_alg_indep L P hP_ne
  apply hne
  have heq := hconst hz
  simp [P, heq]

private lemma deriv_derivWeierstrassP_mul_derivWeierstrassP (L : PeriodPair) {z : ℂ}
    (hz : z ∉ L.lattice) :
    PeriodPair.derivWeierstrassP L z *
      (deriv (PeriodPair.derivWeierstrassP L) z - (6 * PeriodPair.weierstrassP L z ^ 2 - L.g₂ / 2)) = 0 := by
  have hnhds : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 z := L.isClosed_lattice.isOpen_compl.mem_nhds hz
  have hev : (fun w => PeriodPair.derivWeierstrassP L w ^ 2) =ᶠ[𝓝 z]
      (fun w => 4 * PeriodPair.weierstrassP L w ^ 3 - L.g₂ * PeriodPair.weierstrassP L w - L.g₃) := by
    filter_upwards [hnhds] with w hw
    exact L.derivWeierstrassP_sq w hw
  have hd_lhs : HasDerivAt (fun w => PeriodPair.derivWeierstrassP L w ^ 2)
      (2 * PeriodPair.derivWeierstrassP L z * deriv (PeriodPair.derivWeierstrassP L) z) z := by
    have hdiff : DifferentiableAt ℂ (PeriodPair.derivWeierstrassP L) z :=
      L.differentiableOn_derivWeierstrassP.differentiableAt hnhds
    simpa [mul_assoc, mul_comm, mul_left_comm] using (hdiff.hasDerivAt.fun_pow 2)
  have hp := hasDerivAt_weierstrassP L hz
  have hd_rhs : HasDerivAt
      (fun w => 4 * PeriodPair.weierstrassP L w ^ 3 - L.g₂ * PeriodPair.weierstrassP L w - L.g₃)
      (4 * (3 * PeriodPair.weierstrassP L z ^ 2 * PeriodPair.derivWeierstrassP L z) -
        L.g₂ * PeriodPair.derivWeierstrassP L z) z := by
    have h1 := ((hp.fun_pow 3).const_mul 4).fun_sub (hp.const_mul L.g₂)
    simpa using h1.sub_const L.g₃
  have hder := (hd_lhs.congr_of_eventuallyEq hev.symm).deriv.symm.trans hd_rhs.deriv
  linear_combination hder / 2

theorem hasDerivAt_derivWeierstrassP :
    ∀ (L : PeriodPair) (z : ℂ), z ∉ L.lattice →
      HasDerivAt (PeriodPair.derivWeierstrassP L)
        (6 * PeriodPair.weierstrassP L z ^ 2 - L.g₂ / 2) z := by
  intro L z hz
  have hnhds : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 z := L.isClosed_lattice.isOpen_compl.mem_nhds hz
  have hdiff : DifferentiableAt ℂ (PeriodPair.derivWeierstrassP L) z :=
    L.differentiableOn_derivWeierstrassP.differentiableAt hnhds
  let g : ℂ → ℂ := fun w =>
    deriv (PeriodPair.derivWeierstrassP L) w - (6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2)
  have hg_eq : g z = 0 := by
    by_contra hgz
    have hg_an : AnalyticOnNhd ℂ g (L.lattice : Set ℂ)ᶜ := by
      intro w hw
      have h1 : AnalyticAt ℂ (deriv (PeriodPair.derivWeierstrassP L)) w :=
        L.analyticOnNhd_derivWeierstrassP.deriv w hw
      have h2 : AnalyticAt ℂ (PeriodPair.weierstrassP L) w :=
        L.analyticOnNhd_weierstrassP w hw
      dsimp [g]
      fun_prop
    have hg_cont : ContinuousAt g z := (hg_an z hz).continuousAt
    have hne_nhds : ∀ᶠ w in 𝓝 z, g w ≠ 0 := hg_cont.eventually_ne hgz
    have hzero_nhds : PeriodPair.derivWeierstrassP L =ᶠ[𝓝 z] 0 := by
      filter_upwards [hnhds, hne_nhds] with w hw hgw
      have hprod := deriv_derivWeierstrassP_mul_derivWeierstrassP L hw
      exact (mul_eq_zero.mp hprod).resolve_right hgw
    have hall : Set.EqOn (PeriodPair.derivWeierstrassP L) 0 (L.lattice : Set ℂ)ᶜ :=
      L.analyticOnNhd_derivWeierstrassP.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (isPreconnected_compl_lattice L) hz hzero_nhds
    obtain ⟨w, hw, hwne⟩ := exists_notMem_lattice_derivWeierstrassP_ne_zero L
    exact hwne (hall hw)
  have hder : deriv (PeriodPair.derivWeierstrassP L) z =
      6 * PeriodPair.weierstrassP L z ^ 2 - L.g₂ / 2 := sub_eq_zero.mp hg_eq
  rw [← hder]
  exact hdiff.hasDerivAt

end SecondDerivative

section DifferentialRing

private lemma weierDZ_C (c : ℤ) : weierDZ (MvPolynomial.C c) = 0 := by
  simp [weierDZ]

private lemma weierDZ_add (P Q : MvPolynomial (Fin 4) ℤ) :
    weierDZ (P + Q) = weierDZ P + weierDZ Q := by
  simp only [weierDZ, map_add, mul_add]
  ring

private lemma weierDZ_sub (P Q : MvPolynomial (Fin 4) ℤ) :
    weierDZ (P - Q) = weierDZ P - weierDZ Q := by
  simp only [weierDZ, map_sub, mul_sub]
  ring

private lemma weierDZ_mul (P Q : MvPolynomial (Fin 4) ℤ) :
    weierDZ (P * Q) = weierDZ P * Q + P * weierDZ Q := by
  simp only [weierDZ, Derivation.leibniz, smul_eq_mul]
  ring

private lemma weierDZ_sum {ι : Type*} (S : Finset ι) (f : ι → MvPolynomial (Fin 4) ℤ) :
    weierDZ (∑ s ∈ S, f s) = ∑ s ∈ S, weierDZ (f s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using weierDZ_C 0
  | insert s S hs ih => simp [Finset.sum_insert hs, weierDZ_add, ih]

private lemma weierDZ_X0 : weierDZ (MvPolynomial.X 0) = 1 := by
  simp [weierDZ, MvPolynomial.pderiv_X]

private lemma weierDZ_X1 : weierDZ (MvPolynomial.X 1) = MvPolynomial.X 2 := by
  simp [weierDZ, MvPolynomial.pderiv_X]

private lemma weierDZ_X2 :
    weierDZ (MvPolynomial.X 2) = 6 * MvPolynomial.X 1 ^ 2 - MvPolynomial.X 3 := by
  simp [weierDZ, MvPolynomial.pderiv_X]

private lemma weierDZ_X3 : weierDZ (MvPolynomial.X 3) = 0 := by
  simp [weierDZ, MvPolynomial.pderiv_X]

private lemma hasDerivAt_weierPt (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) (i : Fin 4) :
    HasDerivAt (fun w => weierPt L w i)
      (MvPolynomial.aeval (weierPt L z) (weierDZ (MvPolynomial.X i))) z := by
  fin_cases i
  · simpa [weierPt, weierDZ_X0] using hasDerivAt_id' z
  · simpa [weierPt, weierDZ_X1] using hasDerivAt_weierstrassP L hz
  · simpa [weierPt, weierDZ_X2] using hasDerivAt_derivWeierstrassP L z hz
  · simpa [weierPt, weierDZ_X3] using hasDerivAt_const z (L.g₂ / 2)

private lemma hasDerivAt_aeval_weierPt (L : PeriodPair) (P : MvPolynomial (Fin 4) ℤ)
    {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (fun w => MvPolynomial.aeval (weierPt L w) P)
      (MvPolynomial.aeval (weierPt L z) (weierDZ P)) z := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hfun : (fun w => MvPolynomial.aeval (weierPt L w) (MvPolynomial.C c)) =
        fun _ => (c : ℂ) := by
      ext w
      simp
    rw [hfun, weierDZ_C, map_zero]
    exact hasDerivAt_const z (c : ℂ)
  | add p q hp hq =>
    have hfun : (fun w => MvPolynomial.aeval (weierPt L w) (p + q)) =
        fun w => MvPolynomial.aeval (weierPt L w) p + MvPolynomial.aeval (weierPt L w) q := by
      ext w
      simp [map_add]
    rw [hfun, weierDZ_add, map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have hfun : (fun w => MvPolynomial.aeval (weierPt L w) (p * MvPolynomial.X i)) =
        fun w => MvPolynomial.aeval (weierPt L w) p * weierPt L w i := by
      ext w
      simp [map_mul]
    rw [hfun, weierDZ_mul, map_add, map_mul, map_mul]
    simpa using hp.fun_mul (hasDerivAt_weierPt L hz i)

theorem iteratedDeriv_aeval_weierPt :
    ∀ (L : PeriodPair) (P : MvPolynomial (Fin 4) ℤ) (t : ℕ) (z : ℂ), z ∉ L.lattice →
      iteratedDeriv t (fun w => MvPolynomial.aeval (weierPt L w) P) z =
        MvPolynomial.aeval (weierPt L z) (weierDZ^[t] P) := by
  intro L P t
  induction t generalizing P with
  | zero =>
    intro z _
    simp
  | succ t ih =>
    intro z hz
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hnhds : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 z := L.isClosed_lattice.isOpen_compl.mem_nhds hz
    have hev : iteratedDeriv t (fun w => MvPolynomial.aeval (weierPt L w) P) =ᶠ[𝓝 z]
        (fun w => MvPolynomial.aeval (weierPt L w) (weierDZ^[t] P)) := by
      filter_upwards [hnhds] with w hw
      exact ih P w hw
    rw [hev.deriv_eq]
    exact (hasDerivAt_aeval_weierPt L (weierDZ^[t] P) hz).deriv

end DifferentialRing

section WeightAndNormBounds

private lemma weierDZ_monomial_eq (b : Fin 4 →₀ ℕ) (c : ℤ) :
    weierDZ (MvPolynomial.monomial b c) =
      MvPolynomial.monomial (b - Finsupp.single 0 1) (c * (b 0 : ℤ)) +
        MvPolynomial.monomial (Finsupp.single 2 1 + (b - Finsupp.single 1 1)) (c * (b 1 : ℤ)) +
        MvPolynomial.monomial (Finsupp.single 1 2 + (b - Finsupp.single 2 1)) (6 * (c * (b 2 : ℤ))) -
        MvPolynomial.monomial (Finsupp.single 3 1 + (b - Finsupp.single 2 1)) (c * (b 2 : ℤ)) := by
  have hmul : ∀ (k r : Fin 4) (s : ℕ) (d : ℤ),
      MvPolynomial.X k ^ s * MvPolynomial.monomial (b - Finsupp.single r 1) d =
        MvPolynomial.monomial (Finsupp.single k s + (b - Finsupp.single r 1)) d := by
    intro k r s d
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
  have h1 : MvPolynomial.X (2 : Fin 4) * MvPolynomial.pderiv 1 (MvPolynomial.monomial b c) =
      MvPolynomial.monomial (Finsupp.single 2 1 + (b - Finsupp.single 1 1)) (c * (b 1 : ℤ)) := by
    rw [MvPolynomial.pderiv_monomial]
    simpa [pow_one] using hmul 2 1 1 (c * (b 1 : ℤ))
  have h2 : (6 * MvPolynomial.X (1 : Fin 4) ^ 2 - MvPolynomial.X 3) *
      MvPolynomial.pderiv 2 (MvPolynomial.monomial b c) =
      MvPolynomial.monomial (Finsupp.single 1 2 + (b - Finsupp.single 2 1)) (6 * (c * (b 2 : ℤ))) -
        MvPolynomial.monomial (Finsupp.single 3 1 + (b - Finsupp.single 2 1)) (c * (b 2 : ℤ)) := by
    rw [MvPolynomial.pderiv_monomial, sub_mul, mul_assoc, hmul 1 2 2 (c * (b 2 : ℤ)),
      ← pow_one (MvPolynomial.X 3), hmul 3 2 1 (c * (b 2 : ℤ))]
    have h6 : (6 : MvPolynomial (Fin 4) ℤ) *
        MvPolynomial.monomial (Finsupp.single 1 2 + (b - Finsupp.single 2 1)) (c * (b 2 : ℤ)) =
        MvPolynomial.monomial (Finsupp.single 1 2 + (b - Finsupp.single 2 1)) (6 * (c * (b 2 : ℤ))) := by
      rw [show (6 : MvPolynomial (Fin 4) ℤ) = MvPolynomial.C 6 from rfl,
        MvPolynomial.C_mul_monomial]
    rw [h6]
  unfold weierDZ
  rw [MvPolynomial.pderiv_monomial, h1, h2]
  abel

private lemma weierDZ_monomial_weight (b : Fin 4 →₀ ℕ) (c : ℤ) {a : Fin 4 →₀ ℕ}
    (ha : a ∈ (weierDZ (MvPolynomial.monomial b c)).support) :
    a 0 ≤ b 0 ∧ 2 * a 1 + 3 * a 2 + 4 * a 3 ≤ 2 * b 1 + 3 * b 2 + 4 * b 3 + 1 := by
  rw [weierDZ_monomial_eq, sub_eq_add_neg] at ha
  rcases Finset.mem_union.mp (MvPolynomial.support_add ha) with h123 | h4
  · rcases Finset.mem_union.mp (MvPolynomial.support_add h123) with h12 | h3
    · rcases Finset.mem_union.mp (MvPolynomial.support_add h12) with h1 | h2
      · have hne : c * (b 0 : ℤ) ≠ 0 := by
          intro h0
          rw [h0, MvPolynomial.monomial_zero, MvPolynomial.support_zero] at h1
          exact Finset.notMem_empty a h1
        have hb0 : 1 ≤ b 0 := Nat.pos_of_ne_zero fun h0 => hne (by simp [h0])
        have ha_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1)
        subst ha_eq
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
        omega
      · have hne : c * (b 1 : ℤ) ≠ 0 := by
          intro h0
          rw [h0, MvPolynomial.monomial_zero, MvPolynomial.support_zero] at h2
          exact Finset.notMem_empty a h2
        have hb1 : 1 ≤ b 1 := Nat.pos_of_ne_zero fun h0 => hne (by simp [h0])
        have ha_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h2)
        subst ha_eq
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply, Fin.isValue, show (2 : Fin 4) ≠ 0 by decide,
          show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
          show (2 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 2 by decide,
          show (1 : Fin 4) ≠ 3 by decide, ite_true, ite_false]
        omega
    · have hne : 6 * (c * (b 2 : ℤ)) ≠ 0 := by
        intro h0
        rw [h0, MvPolynomial.monomial_zero, MvPolynomial.support_zero] at h3
        exact Finset.notMem_empty a h3
      have hb2 : 1 ≤ b 2 := Nat.pos_of_ne_zero fun h0 => hne (by simp [h0])
      have ha_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h3)
      subst ha_eq
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply, Fin.isValue, show (1 : Fin 4) ≠ 0 by decide,
        show (2 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide,
        show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 1 by decide,
        show (2 : Fin 4) ≠ 3 by decide, ite_true, ite_false]
      omega
  · rw [MvPolynomial.support_neg] at h4
    have hne : c * (b 2 : ℤ) ≠ 0 := by
      intro h0
      rw [h0, MvPolynomial.monomial_zero, MvPolynomial.support_zero] at h4
      exact Finset.notMem_empty a h4
    have hb2 : 1 ≤ b 2 := Nat.pos_of_ne_zero fun h0 => hne (by simp [h0])
    have ha_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h4)
    subst ha_eq
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply, Fin.isValue, show (3 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
      show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide,
      show (2 : Fin 4) ≠ 3 by decide, ite_true, ite_false]
    omega

private lemma weierDZ_weight_step {P : MvPolynomial (Fin 4) ℤ} {i W : ℕ}
    (hP : ∀ b ∈ P.support, b 0 ≤ i ∧ 2 * b 1 + 3 * b 2 + 4 * b 3 ≤ W) :
    ∀ a ∈ (weierDZ P).support, a 0 ≤ i ∧ 2 * a 1 + 3 * a 2 + 4 * a 3 ≤ W + 1 := by
  intro a ha
  conv_lhs at ha => rw [P.as_sum, weierDZ_sum]
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ha)
  have h1 := weierDZ_monomial_weight b (P.coeff b) hab
  have h2 := hP b hb
  omega

theorem weierDZ_iterate_weight_bound :
    ∀ (i j t : ℕ) (a : Fin 4 →₀ ℕ),
      a ∈ (weierDZ^[t] (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j)).support →
        a 0 ≤ i ∧ 2 * a 1 + 3 * a 2 + 4 * a 3 ≤ 2 * j + t := by
  intro i j t
  induction t with
  | zero =>
    intro a ha
    have hmon : (MvPolynomial.X (0 : Fin 4) ^ i * MvPolynomial.X 1 ^ j : MvPolynomial (Fin 4) ℤ) =
        MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 j) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul]
    rw [Function.iterate_zero, id_eq, hmon] at ha
    have ha_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha)
    subst ha_eq
    simp
  | succ t ih =>
    intro a ha
    rw [Function.iterate_succ_apply'] at ha
    exact weierDZ_weight_step ih a ha

private def intL1 (P : MvPolynomial (Fin 4) ℤ) : ℤ :=
  ∑ a ∈ P.support, |P.coeff a|

private lemma intL1_nonneg (P : MvPolynomial (Fin 4) ℤ) : 0 ≤ intL1 P :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma intL1_add_le (P Q : MvPolynomial (Fin 4) ℤ) :
    intL1 (P + Q) ≤ intL1 P + intL1 Q := by
  classical
  have hsub : ∀ R : MvPolynomial (Fin 4) ℤ, R.support ⊆ P.support ∪ Q.support →
      (∑ a ∈ P.support ∪ Q.support, |R.coeff a|) = intL1 R := fun R hs =>
    (Finset.sum_subset hs fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]).symm
  unfold intL1
  calc ∑ a ∈ (P + Q).support, |(P + Q).coeff a|
      ≤ ∑ a ∈ P.support ∪ Q.support, |(P + Q).coeff a| :=
        Finset.sum_le_sum_of_subset_of_nonneg MvPolynomial.support_add fun _ _ _ => abs_nonneg _
    _ ≤ ∑ a ∈ P.support ∪ Q.support, (|P.coeff a| + |Q.coeff a|) :=
        Finset.sum_le_sum fun a _ => by
          rw [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
          exact abs_add_le (P.coeff a) (Q.coeff a)
    _ = intL1 P + intL1 Q := by
        rw [Finset.sum_add_distrib, hsub P Finset.subset_union_left,
          hsub Q Finset.subset_union_right]

private lemma intL1_neg (P : MvPolynomial (Fin 4) ℤ) : intL1 (-P) = intL1 P := by
  simp [intL1]

private lemma intL1_sub_le (P Q : MvPolynomial (Fin 4) ℤ) :
    intL1 (P - Q) ≤ intL1 P + intL1 Q := by
  rw [sub_eq_add_neg]
  exact (intL1_add_le P (-Q)).trans (by rw [intL1_neg])

private lemma intL1_sum_le {ι : Type*} (S : Finset ι) (f : ι → MvPolynomial (Fin 4) ℤ) :
    intL1 (∑ s ∈ S, f s) ≤ ∑ s ∈ S, intL1 (f s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [intL1]
  | insert s S hs ih =>
    rw [Finset.sum_insert hs, Finset.sum_insert hs]
    exact (intL1_add_le _ _).trans (add_le_add le_rfl ih)

private lemma intL1_monomial_le (b : Fin 4 →₀ ℕ) (c : ℤ) :
    intL1 (MvPolynomial.monomial b c) ≤ |c| := by
  by_cases hc : c = 0 <;> simp [intL1, MvPolynomial.support_monomial, hc]

private lemma intL1_weierDZ_monomial_le (b : Fin 4 →₀ ℕ) (c : ℤ) :
    intL1 (weierDZ (MvPolynomial.monomial b c)) ≤ |c| * ((b 0 + b 1 + 7 * b 2 : ℕ) : ℤ) := by
  rw [weierDZ_monomial_eq]
  have h1 := intL1_sub_le
    (MvPolynomial.monomial (b - Finsupp.single 0 1) (c * (b 0 : ℤ)) +
      MvPolynomial.monomial (Finsupp.single 2 1 + (b - Finsupp.single 1 1)) (c * (b 1 : ℤ)) +
      MvPolynomial.monomial (Finsupp.single 1 2 + (b - Finsupp.single 2 1)) (6 * (c * (b 2 : ℤ))))
    (MvPolynomial.monomial (Finsupp.single 3 1 + (b - Finsupp.single 2 1)) (c * (b 2 : ℤ)))
  have h2 := intL1_add_le
    (MvPolynomial.monomial (b - Finsupp.single 0 1) (c * (b 0 : ℤ)) +
      MvPolynomial.monomial (Finsupp.single 2 1 + (b - Finsupp.single 1 1)) (c * (b 1 : ℤ)))
    (MvPolynomial.monomial (Finsupp.single 1 2 + (b - Finsupp.single 2 1)) (6 * (c * (b 2 : ℤ))))
  have h3 := intL1_add_le
    (MvPolynomial.monomial (b - Finsupp.single 0 1) (c * (b 0 : ℤ)))
    (MvPolynomial.monomial (Finsupp.single 2 1 + (b - Finsupp.single 1 1)) (c * (b 1 : ℤ)))
  have hm0 := intL1_monomial_le (b - Finsupp.single 0 1) (c * (b 0 : ℤ))
  have hm1 := intL1_monomial_le (Finsupp.single 2 1 + (b - Finsupp.single 1 1)) (c * (b 1 : ℤ))
  have hm2 := intL1_monomial_le (Finsupp.single 1 2 + (b - Finsupp.single 2 1)) (6 * (c * (b 2 : ℤ)))
  have hm3 := intL1_monomial_le (Finsupp.single 3 1 + (b - Finsupp.single 2 1)) (c * (b 2 : ℤ))
  simp only [abs_mul, Int.abs_natCast, show |(6 : ℤ)| = 6 by decide] at hm0 hm1 hm2 hm3
  push_cast
  linarith

private lemma intL1_weierDZ_le {P : MvPolynomial (Fin 4) ℤ} {i W : ℕ}
    (hP : ∀ b ∈ P.support, b 0 ≤ i ∧ 2 * b 1 + 3 * b 2 + 4 * b 3 ≤ W) :
    intL1 (weierDZ P) ≤ intL1 P * ((i + 3 * W : ℕ) : ℤ) := by
  calc intL1 (weierDZ P)
      = intL1 (∑ b ∈ P.support, weierDZ (MvPolynomial.monomial b (P.coeff b))) := by
        conv_lhs => rw [P.as_sum, weierDZ_sum]
    _ ≤ ∑ b ∈ P.support, intL1 (weierDZ (MvPolynomial.monomial b (P.coeff b))) := intL1_sum_le _ _
    _ ≤ ∑ b ∈ P.support, |P.coeff b| * ((b 0 + b 1 + 7 * b 2 : ℕ) : ℤ) :=
        Finset.sum_le_sum fun b _ => intL1_weierDZ_monomial_le b (P.coeff b)
    _ ≤ ∑ b ∈ P.support, |P.coeff b| * ((i + 3 * W : ℕ) : ℤ) := by
        refine Finset.sum_le_sum fun b hb => ?_
        have hbd := hP b hb
        have hnat : b 0 + b 1 + 7 * b 2 ≤ i + 3 * W := by omega
        exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hnat) (abs_nonneg _)
    _ = intL1 P * ((i + 3 * W : ℕ) : ℤ) := by
        rw [← Finset.sum_mul]
        rfl

theorem weierDZ_iterate_l1_norm_le :
    ∀ i j t : ℕ,
      ∑ a ∈ (weierDZ^[t] (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j)).support,
        |(weierDZ^[t] (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j)).coeff a| ≤
          ((i + 6 * j + 3 * t : ℕ) : ℤ) ^ t := by
  intro i j t
  change intL1 (weierDZ^[t] (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j)) ≤
    ((i + 6 * j + 3 * t : ℕ) : ℤ) ^ t
  induction t with
  | zero =>
    have hmon : (MvPolynomial.X (0 : Fin 4) ^ i * MvPolynomial.X 1 ^ j : MvPolynomial (Fin 4) ℤ) =
        MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 j) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul]
    rw [Function.iterate_zero, id_eq, hmon, pow_zero]
    exact intL1_monomial_le _ 1
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hstep := intL1_weierDZ_le (weierDZ_iterate_weight_bound i j t)
    have hmul : ((i + 3 * (2 * j + t) : ℕ) : ℤ) = ((i + 6 * j + 3 * t : ℕ) : ℤ) := by
      congr 1; omega
    rw [hmul] at hstep
    have hmono : ((i + 6 * j + 3 * t : ℕ) : ℤ) ^ t ≤
        ((i + 6 * j + 3 * (t + 1) : ℕ) : ℤ) ^ t := by
      refine pow_le_pow_left₀ (Int.natCast_nonneg _) (Int.ofNat_le.mpr (by omega)) t
    have hpos1 : (0 : ℤ) ≤ ((i + 6 * j + 3 * t : ℕ) : ℤ) := Int.natCast_nonneg _
    have hpos2 : (0 : ℤ) ≤ ((i + 6 * j + 3 * (t + 1) : ℕ) : ℤ) ^ t :=
      pow_nonneg (Int.natCast_nonneg _) t
    calc intL1 (weierDZ (weierDZ^[t] (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j)))
        ≤ intL1 (weierDZ^[t] (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j)) *
            ((i + 6 * j + 3 * t : ℕ) : ℤ) := hstep
      _ ≤ ((i + 6 * j + 3 * t : ℕ) : ℤ) ^ t * ((i + 6 * j + 3 * t : ℕ) : ℤ) :=
          mul_le_mul_of_nonneg_right ih hpos1
      _ ≤ ((i + 6 * j + 3 * (t + 1) : ℕ) : ℤ) ^ t * ((i + 6 * j + 3 * (t + 1) : ℕ) : ℤ) :=
          mul_le_mul hmono (Int.ofNat_le.mpr (by omega)) hpos1 hpos2
      _ = ((i + 6 * j + 3 * (t + 1) : ℕ) : ℤ) ^ (t + 1) := (pow_succ _ t).symm

end WeightAndNormBounds

section HalfPeriodSecondDerivNonvanishing

private def InHalfPeriodIdeal (Q : MvPolynomial (Fin 4) ℤ) : Prop :=
  ∃ A B : MvPolynomial (Fin 4) ℤ,
    Q = A * MvPolynomial.X 2 + B * (6 * MvPolynomial.X 1 ^ 2 - MvPolynomial.X 3)

private lemma weierDZ_cubic_gen :
    weierDZ (6 * MvPolynomial.X 1 ^ 2 - MvPolynomial.X 3) =
      12 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
  have h1sq : weierDZ (MvPolynomial.X 1 ^ 2) = 2 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
    rw [sq, weierDZ_mul, weierDZ_X1]
    ring
  rw [weierDZ_sub, show (6 : MvPolynomial (Fin 4) ℤ) * MvPolynomial.X 1 ^ 2 =
      MvPolynomial.C 6 * MvPolynomial.X 1 ^ 2 from rfl,
    weierDZ_mul, weierDZ_C, zero_mul, zero_add, h1sq, weierDZ_X3]
  change MvPolynomial.C 6 * (2 * MvPolynomial.X 1 * MvPolynomial.X 2) - 0 =
    12 * MvPolynomial.X 1 * MvPolynomial.X 2
  rw [show MvPolynomial.C (6 : ℤ) = 6 from rfl]
  ring

private lemma weierDZ_inHalfPeriodIdeal {Q : MvPolynomial (Fin 4) ℤ}
    (hQ : InHalfPeriodIdeal Q) : InHalfPeriodIdeal (weierDZ Q) := by
  rcases hQ with ⟨A, B, rfl⟩
  refine ⟨weierDZ A + 12 * B * MvPolynomial.X 1, A + weierDZ B, ?_⟩
  rw [weierDZ_add, weierDZ_mul, weierDZ_mul, weierDZ_X2, weierDZ_cubic_gen]
  ring

private lemma weierDZ_iterate_X2_inHalfPeriodIdeal (t : ℕ) :
    InHalfPeriodIdeal (weierDZ^[t] (MvPolynomial.X 2)) := by
  induction t with
  | zero => exact ⟨1, 0, by simp⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact weierDZ_inHalfPeriodIdeal ih

private lemma aeval_inHalfPeriodIdeal_eq_zero {L : PeriodPair}
    (h2 : 6 * PeriodPair.weierstrassP L (L.ω₁ / 2) ^ 2 - L.g₂ / 2 = 0)
    {Q : MvPolynomial (Fin 4) ℤ} (hQ : InHalfPeriodIdeal Q) :
    MvPolynomial.aeval (weierPt L (L.ω₁ / 2)) Q = 0 := by
  rcases hQ with ⟨A, B, rfl⟩
  have h1 : weierPt L (L.ω₁ / 2) 1 = PeriodPair.weierstrassP L (L.ω₁ / 2) := rfl
  have h2pt : weierPt L (L.ω₁ / 2) 2 = 0 := by
    simp [weierPt, derivWeierstrassP_half_omega1 L]
  have h3pt : weierPt L (L.ω₁ / 2) 3 = L.g₂ / 2 := by simp [weierPt]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X,
    h1, h2pt, h3pt, h2, mul_zero, add_zero]

private lemma eventually_eq_zero_of_iteratedDeriv_eq_zero (f : ℂ → ℂ) (z₀ : ℂ)
    (hf : AnalyticAt ℂ f z₀) (h : ∀ t : ℕ, iteratedDeriv t f z₀ = 0) :
    ∀ᶠ z in 𝓝 z₀, f z = 0 := by
  rw [← analyticOrderAt_eq_top]
  cases hord : analyticOrderAt f z₀ with
  | top => rfl
  | coe n =>
    exfalso
    have hle : ((n + 1 : ℕ) : ENat) ≤ analyticOrderAt f z₀ := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf]
      intro i _
      exact h i
    rw [hord] at hle
    exact Nat.not_succ_le_self n (ENat.natCast_le_natCast.mp hle)

theorem weierstrassP_second_deriv_half_omega1_ne_zero :
    ∀ L : PeriodPair, 6 * PeriodPair.weierstrassP L (L.ω₁ / 2) ^ 2 - L.g₂ / 2 ≠ 0 := by
  intro L h0
  have hall_deriv : ∀ t : ℕ, iteratedDeriv t (PeriodPair.derivWeierstrassP L) (L.ω₁ / 2) = 0 := by
    intro t
    have hev : PeriodPair.derivWeierstrassP L =
        fun w => MvPolynomial.aeval (weierPt L w) (MvPolynomial.X 2 : MvPolynomial (Fin 4) ℤ) := by
      ext w
      simp [weierPt]
    rw [hev, iteratedDeriv_aeval_weierPt L (MvPolynomial.X 2) t (L.ω₁ / 2)
      L.ω₁_div_two_notMem_lattice]
    exact aeval_inHalfPeriodIdeal_eq_zero h0 (weierDZ_iterate_X2_inHalfPeriodIdeal t)
  have hloc : ∀ᶠ z in 𝓝 (L.ω₁ / 2), PeriodPair.derivWeierstrassP L z = 0 :=
    eventually_eq_zero_of_iteratedDeriv_eq_zero (PeriodPair.derivWeierstrassP L) (L.ω₁ / 2)
      (L.analyticOnNhd_derivWeierstrassP (L.ω₁ / 2) L.ω₁_div_two_notMem_lattice) hall_deriv
  have hall : Set.EqOn (PeriodPair.derivWeierstrassP L) 0 (L.lattice : Set ℂ)ᶜ :=
    L.analyticOnNhd_derivWeierstrassP.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (isPreconnected_compl_lattice L) L.ω₁_div_two_notMem_lattice hloc
  obtain ⟨w, hw, hwne⟩ := exists_notMem_lattice_derivWeierstrassP_ne_zero L
  exact hwne (hall hw)

end HalfPeriodSecondDerivNonvanishing

section HalfPeriodMultiplicityVanishing

private def mon2 (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

@[simp]
private lemma mon2_0 (i j : ℕ) : mon2 i j 0 = i := by simp [mon2]

@[simp]
private lemma mon2_1 (i j : ℕ) : mon2 i j 1 = j := by simp [mon2]

private lemma mon2_of_finsupp (s : Fin 2 →₀ ℕ) : mon2 (s 0) (s 1) = s := by
  ext a
  fin_cases a <;> simp [mon2]

private lemma monomial_mon2_eq (i j : ℕ) (c : ℂ) :
    MvPolynomial.monomial (mon2 i j) c =
      MvPolynomial.C c * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j := by
  simp only [mon2, MvPolynomial.C_apply, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, zero_add, mul_one]

private lemma geom_sub_X1 (e₁ : ℂ) : ∀ j : ℕ,
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ j - MvPolynomial.C (e₁ ^ j) =
      (MvPolynomial.X 1 - MvPolynomial.C e₁) *
        ∑ r ∈ Finset.range j, MvPolynomial.C (e₁ ^ (j - 1 - r)) * MvPolynomial.X 1 ^ r
  | 0 => by simp
  | j + 1 => by
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, map_one, one_mul]
    have ih := geom_sub_X1 e₁ j
    have hrew : (∑ r ∈ Finset.range j,
        MvPolynomial.C (e₁ ^ (j - r)) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ r) =
        MvPolynomial.C e₁ * ∑ r ∈ Finset.range j,
          MvPolynomial.C (e₁ ^ (j - 1 - r)) * MvPolynomial.X 1 ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hlt : r < j := Finset.mem_range.mp hr
      have hexp : j - r = (j - 1 - r) + 1 := by omega
      rw [hexp, pow_succ', map_mul, mul_assoc]
    rw [hrew, pow_succ' (MvPolynomial.X 1), pow_succ' e₁, map_mul]
    linear_combination MvPolynomial.C e₁ * ih

private def remPoly (e₁ : ℂ) (P : MvPolynomial (Fin 2) ℂ) : Polynomial ℂ :=
  ∑ s ∈ P.support, Polynomial.C (P.coeff s * e₁ ^ (s 1)) * Polynomial.X ^ (s 0)

private def quotPoly (e₁ : ℂ) (P : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ s ∈ P.support, ∑ r ∈ Finset.range (s 1),
    MvPolynomial.monomial (mon2 (s 0) r) (P.coeff s * e₁ ^ (s 1 - 1 - r))

private lemma decomp_X1_sub_C (e₁ : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    P = Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (remPoly e₁ P) +
      (MvPolynomial.X 1 - MvPolynomial.C e₁) * quotPoly e₁ P := by
  conv_lhs => rw [MvPolynomial.as_sum P]
  unfold remPoly quotPoly
  rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs_mon : MvPolynomial.monomial s (P.coeff s) =
      MvPolynomial.C (P.coeff s) * MvPolynomial.X 0 ^ (s 0) * MvPolynomial.X 1 ^ (s 1) := by
    rw [← monomial_mon2_eq, mon2_of_finsupp]
  rw [hs_mon]
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    MvPolynomial.algebraMap_eq]
  have hsum : (∑ r ∈ Finset.range (s 1),
      MvPolynomial.monomial (mon2 (s 0) r) (P.coeff s * e₁ ^ (s 1 - 1 - r))) =
      MvPolynomial.C (P.coeff s) * MvPolynomial.X 0 ^ (s 0) *
        ∑ r ∈ Finset.range (s 1), MvPolynomial.C e₁ ^ (s 1 - 1 - r) * MvPolynomial.X 1 ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [monomial_mon2_eq, map_mul, map_pow]
    ring
  rw [hsum]
  have hgeom := geom_sub_X1 e₁ (s 1)
  simp only [map_pow] at hgeom
  linear_combination MvPolynomial.C (P.coeff s) * MvPolynomial.X 0 ^ (s 0) * hgeom

private lemma quotPoly_support_bounds (e₁ : ℂ) (P : MvPolynomial (Fin 2) ℂ) {L₀ L₁ : ℕ}
    (hP : ∀ s ∈ P.support, s 0 < L₀ ∧ s 1 < L₁ + 1) :
    ∀ a ∈ (quotPoly e₁ P).support, a 0 < L₀ ∧ a 1 < L₁ := by
  intro a ha
  unfold quotPoly at ha
  obtain ⟨s, hs, hsa⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ha)
  obtain ⟨r, hr, hra⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hsa)
  have ha_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hra)
  subst ha_eq
  have hs_bd := hP s hs
  have hr_lt : r < s 1 := Finset.mem_range.mp hr
  simp only [mon2_0, mon2_1]
  omega

private lemma poly_coeff_finset_sum {ι : Type*} (S : Finset ι) (f : ι → Polynomial ℂ) (n : ℕ) :
    (∑ s ∈ S, f s).coeff n = ∑ s ∈ S, (f s).coeff n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert s S hs ih => rw [Finset.sum_insert hs, Polynomial.coeff_add, ih, Finset.sum_insert hs]

private lemma remPoly_coeff_eq_zero (e₁ : ℂ) (P : MvPolynomial (Fin 2) ℂ) {L₀ : ℕ}
    (hP : ∀ s ∈ P.support, s 0 < L₀) {n : ℕ} (hn : L₀ ≤ n) :
    (remPoly e₁ P).coeff n = 0 := by
  unfold remPoly
  rw [poly_coeff_finset_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hlt := hP s hs
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · omega
  · rfl

private lemma polynomial_eq_zero_of_coeff_eq_zero_of_eval_grid
    {q : Polynomial ℂ} {L₀ : ℕ} {z₀ ω₁ : ℂ} (hω₁ : ω₁ ≠ 0)
    (hdeg : ∀ n, L₀ ≤ n → q.coeff n = 0)
    (heval : ∀ m < L₀, q.eval (z₀ + (m : ℂ) * ω₁) = 0) :
    q = 0 := by
  by_contra hq
  have hlt : q.natDegree < L₀ := by
    by_contra hge
    exact Polynomial.leadingCoeff_ne_zero.mpr hq (hdeg q.natDegree (not_lt.mp hge))
  let f : ℕ → ℂ := fun m => z₀ + (m : ℂ) * ω₁
  have hinj : Function.Injective f := by
    intro m₁ m₂ hm
    have h1 : ((m₁ : ℂ) - (m₂ : ℂ)) * ω₁ = 0 := by
      dsimp [f] at hm
      linear_combination hm
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact Nat.cast_injective (sub_eq_zero.mp h2)
    · exact False.elim (hω₁ h2)
  have hsub : (Finset.range L₀).image f ⊆ q.roots.toFinset := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨m, hm, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr (heval m (Finset.mem_range.mp hm)))
  have hcard1 : L₀ ≤ q.roots.toFinset.card := by
    calc L₀ = (Finset.range L₀).card := (Finset.card_range L₀).symm
      _ = ((Finset.range L₀).image f).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ q.roots.toFinset.card := Finset.card_le_card hsub
  have hcard2 : q.roots.toFinset.card ≤ q.natDegree :=
    (Multiset.toFinset_card_le q.roots).trans (Polynomial.card_roots' q)
  omega

private lemma order_two_div_iteratedDeriv_eq_zero (g h : ℂ → ℂ) (z₀ : ℂ) (k : ℕ)
    (hg : AnalyticAt ℂ g z₀) (hh : AnalyticAt ℂ h z₀)
    (hg0 : g z₀ = 0) (hg1 : deriv g z₀ = 0) (hg2 : iteratedDeriv 2 g z₀ ≠ 0)
    (hgh : ∀ t < 2 * (k + 1), iteratedDeriv t (fun z => g z * h z) z₀ = 0) :
    ∀ t < 2 * k, iteratedDeriv t h z₀ = 0 := by
  rw [← natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hh]
  have h2le : ((2 : ℕ) : ENat) ≤ analyticOrderAt g z₀ := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg]
    intro i hi
    interval_cases i
    · simpa using hg0
    · simpa using hg1
  have hnot3 : ¬ (((3 : ℕ) : ENat) ≤ analyticOrderAt g z₀) := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg]
    intro hall
    exact hg2 (hall 2 (by omega))
  have hg_ord : analyticOrderAt g z₀ = 2 := by
    cases hord : analyticOrderAt g z₀ with
    | top =>
      exfalso
      apply hnot3
      rw [hord]
      exact le_top
    | coe n =>
      rw [hord] at h2le hnot3
      have h1 : 2 ≤ n := ENat.natCast_le_natCast.mp h2le
      have h2 : ¬ (3 ≤ n) := fun h3 => hnot3 (ENat.natCast_le_natCast.mpr h3)
      have hn : n = 2 := by omega
      subst hn
      rfl
  have hmul_le : ((2 * (k + 1) : ℕ) : ENat) ≤ analyticOrderAt (g * h) z₀ := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hg.mul hh)]
    exact hgh
  rw [analyticOrderAt_mul hg hh, hg_ord] at hmul_le
  cases hord_h : analyticOrderAt h z₀ with
  | top => exact le_top
  | coe m =>
    rw [hord_h] at hmul_le
    have hle : 2 * (k + 1) ≤ 2 + m := by exact_mod_cast hmul_le
    exact ENat.natCast_le_natCast.mpr (by omega)

private lemma half_period_shift_notMem_lattice (L : PeriodPair) (m : ℕ) :
    L.ω₁ / 2 + (m : ℂ) * L.ω₁ ∉ L.lattice := by
  intro hmem
  have hm : (m : ℂ) * L.ω₁ ∈ L.lattice := by
    simpa [zsmul_eq_mul] using L.lattice.smul_mem (m : ℤ) L.ω₁_mem_lattice
  have hsub := L.lattice.sub_mem hmem hm
  simp only [add_sub_cancel_right] at hsub
  exact L.ω₁_div_two_notMem_lattice hsub

private lemma weierstrassP_half_period_shift (L : PeriodPair) (m : ℕ) :
    PeriodPair.weierstrassP L (L.ω₁ / 2 + (m : ℂ) * L.ω₁) =
      PeriodPair.weierstrassP L (L.ω₁ / 2) := by
  have hm : (m : ℂ) * L.ω₁ ∈ L.lattice := by
    simpa [zsmul_eq_mul] using L.lattice.smul_mem (m : ℤ) L.ω₁_mem_lattice
  exact L.weierstrassP_add_coe (L.ω₁ / 2) ⟨(m : ℂ) * L.ω₁, hm⟩

private lemma derivWeierstrassP_half_period_shift (L : PeriodPair) (m : ℕ) :
    PeriodPair.derivWeierstrassP L (L.ω₁ / 2 + (m : ℂ) * L.ω₁) = 0 := by
  have hm : (m : ℂ) * L.ω₁ ∈ L.lattice := by
    simpa [zsmul_eq_mul] using L.lattice.smul_mem (m : ℤ) L.ω₁_mem_lattice
  rw [L.derivWeierstrassP_add_coe (L.ω₁ / 2) ⟨(m : ℂ) * L.ω₁, hm⟩]
  exact derivWeierstrassP_half_omega1 L

private lemma analyticAt_eval_weierstrassP (L : PeriodPair) (P : MvPolynomial (Fin 2) ℂ)
    {z : ℂ} (hz : z ∉ L.lattice) :
    AnalyticAt ℂ
      (fun w => MvPolynomial.eval (fun a : Fin 2 => if a = 0 then w else PeriodPair.weierstrassP L w) P) z := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hfun : (fun w => MvPolynomial.eval
        (fun a : Fin 2 => if a = 0 then w else PeriodPair.weierstrassP L w) (MvPolynomial.C c)) =
        fun _ => c := by
      ext w; simp
    rw [hfun]
    exact analyticAt_const
  | add p q hp hq =>
    have hfun : (fun w => MvPolynomial.eval
        (fun a : Fin 2 => if a = 0 then w else PeriodPair.weierstrassP L w) (p + q)) =
        fun w => MvPolynomial.eval
          (fun a : Fin 2 => if a = 0 then w else PeriodPair.weierstrassP L w) p +
          MvPolynomial.eval
            (fun a : Fin 2 => if a = 0 then w else PeriodPair.weierstrassP L w) q := by
      ext w; simp
    rw [hfun]
    exact hp.add hq
  | mul_X p i hp =>
    have hfun : (fun w => MvPolynomial.eval
        (fun a : Fin 2 => if a = 0 then w else PeriodPair.weierstrassP L w) (p * MvPolynomial.X i)) =
        fun w => MvPolynomial.eval
          (fun a : Fin 2 => if a = 0 then w else PeriodPair.weierstrassP L w) p *
          (if i = 0 then w else PeriodPair.weierstrassP L w) := by
      ext w; simp
    rw [hfun]
    refine hp.mul ?_
    by_cases hi : i = 0
    · have h0 : (fun w : ℂ => if i = 0 then w else PeriodPair.weierstrassP L w) = fun w => w := by
        ext w
        simp [hi]
      rw [h0]
      fun_prop
    · have h1 : (fun w : ℂ => if i = 0 then w else PeriodPair.weierstrassP L w) =
          PeriodPair.weierstrassP L := by
        ext w
        simp [hi]
      rw [h1]
      exact L.analyticOnNhd_weierstrassP z hz

private lemma iteratedDeriv_two_weierstrassP_sub (L : PeriodPair) (e₁ : ℂ)
    {z : ℂ} (hz : z ∉ L.lattice) :
    iteratedDeriv 2 (fun w => PeriodPair.weierstrassP L w - e₁) z =
      6 * PeriodPair.weierstrassP L z ^ 2 - L.g₂ / 2 := by
  have hnhds : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 z := L.isClosed_lattice.isOpen_compl.mem_nhds hz
  have h1 : (fun w => deriv (fun u => PeriodPair.weierstrassP L u - e₁) w) =ᶠ[𝓝 z]
      PeriodPair.derivWeierstrassP L := by
    filter_upwards [hnhds] with w hw
    exact ((hasDerivAt_weierstrassP L hw).sub_const e₁).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1.deriv_eq]
  exact (hasDerivAt_derivWeierstrassP L z hz).deriv

theorem elliptic_half_period_vanishing_eq_zero :
    ∀ (L : PeriodPair) (L₀ L₁ : ℕ) (P : MvPolynomial (Fin 2) ℂ),
      (∀ s ∈ P.support, s 0 < L₀ ∧ s 1 < L₁) →
      (∀ m < L₀, ∀ t < 2 * L₁,
        iteratedDeriv t (fun z => MvPolynomial.eval
          (fun a : Fin 2 => if a = 0 then z else PeriodPair.weierstrassP L z) P)
          (L.ω₁ / 2 + (m : ℂ) * L.ω₁) = 0) →
      P = 0 := by
  intro L L₀ L₁
  induction L₁ with
  | zero =>
    intro P hP _
    ext s
    by_contra hnz
    exact absurd (hP s (MvPolynomial.mem_support_iff.mpr hnz)).2 (Nat.not_lt_zero _)
  | succ L₁ ih =>
    intro P hP hvan
    let e₁ : ℂ := PeriodPair.weierstrassP L (L.ω₁ / 2)
    let R : Polynomial ℂ := remPoly e₁ P
    let Q : MvPolynomial (Fin 2) ℂ := quotPoly e₁ P
    have hdec : P = Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) R +
        (MvPolynomial.X 1 - MvPolynomial.C e₁) * Q := decomp_X1_sub_C e₁ P
    have hR_eval : ∀ m < L₀, R.eval (L.ω₁ / 2 + (m : ℂ) * L.ω₁) = 0 := by
      intro m hm
      have h0 := hvan m hm 0 (by omega)
      rw [iteratedDeriv_zero, hdec] at h0
      have hwp : PeriodPair.weierstrassP L (L.ω₁ / 2 + (m : ℂ) * L.ω₁) = e₁ :=
        weierstrassP_half_period_shift L m
      have hev : MvPolynomial.eval
          (fun a : Fin 2 => if a = 0 then L.ω₁ / 2 + (m : ℂ) * L.ω₁
            else PeriodPair.weierstrassP L (L.ω₁ / 2 + (m : ℂ) * L.ω₁))
          (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) R +
            (MvPolynomial.X 1 - MvPolynomial.C e₁) * Q) =
          R.eval (L.ω₁ / 2 + (m : ℂ) * L.ω₁) := by
        simp only [map_add, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
          Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ite_false, hwp, sub_self,
          zero_mul, add_zero]
        clear h0
        induction R using Polynomial.induction_on' with
        | add p q hp hq =>
          simp only [map_add, Polynomial.eval_add] at hp hq ⊢
          rw [hp, hq]
        | monomial n c =>
          simp [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.eval_X]
      exact hev.symm.trans h0
    have hR_zero : R = 0 :=
      polynomial_eq_zero_of_coeff_eq_zero_of_eval_grid (omega1_ne_zero L)
        (fun n hn => remPoly_coeff_eq_zero e₁ P (fun s hs => (hP s hs).1) hn) hR_eval
    have hP_fac : P = (MvPolynomial.X 1 - MvPolynomial.C e₁) * Q := by
      rw [hdec, hR_zero, map_zero, zero_add]
    have hQ_supp : ∀ a ∈ Q.support, a 0 < L₀ ∧ a 1 < L₁ :=
      quotPoly_support_bounds e₁ P hP
    have hQ_van : ∀ m < L₀, ∀ t < 2 * L₁,
        iteratedDeriv t (fun z => MvPolynomial.eval
          (fun a : Fin 2 => if a = 0 then z else PeriodPair.weierstrassP L z) Q)
          (L.ω₁ / 2 + (m : ℂ) * L.ω₁) = 0 := by
      intro m hm
      let zₘ : ℂ := L.ω₁ / 2 + (m : ℂ) * L.ω₁
      have hzₘ : zₘ ∉ L.lattice := half_period_shift_notMem_lattice L m
      let g : ℂ → ℂ := fun z => PeriodPair.weierstrassP L z - e₁
      let h : ℂ → ℂ := fun z => MvPolynomial.eval
        (fun a : Fin 2 => if a = 0 then z else PeriodPair.weierstrassP L z) Q
      have hg_an : AnalyticAt ℂ g zₘ := (L.analyticOnNhd_weierstrassP zₘ hzₘ).sub analyticAt_const
      have hh_an : AnalyticAt ℂ h zₘ := analyticAt_eval_weierstrassP L Q hzₘ
      have hg0 : g zₘ = 0 := by
        dsimp [g, zₘ, e₁]
        rw [weierstrassP_half_period_shift L m, sub_self]
      have hg1 : deriv g zₘ = 0 := by
        dsimp [g, zₘ]
        rw [((hasDerivAt_weierstrassP L hzₘ).sub_const e₁).deriv]
        exact derivWeierstrassP_half_period_shift L m
      have hg2 : iteratedDeriv 2 g zₘ ≠ 0 := by
        dsimp [g]
        rw [iteratedDeriv_two_weierstrassP_sub L e₁ hzₘ, weierstrassP_half_period_shift L m]
        exact weierstrassP_second_deriv_half_omega1_ne_zero L
      have hgh : ∀ t < 2 * (L₁ + 1), iteratedDeriv t (fun z => g z * h z) zₘ = 0 := by
        intro t ht
        have hfun : (fun z => g z * h z) = (fun z => MvPolynomial.eval
            (fun a : Fin 2 => if a = 0 then z else PeriodPair.weierstrassP L z) P) := by
          ext z
          rw [hP_fac]
          simp [g, h]
        rw [hfun]
        exact hvan m hm t ht
      exact order_two_div_iteratedDeriv_eq_zero g h zₘ L₁ hg_an hh_an hg0 hg1 hg2 hgh
    have hQ_zero : Q = 0 := ih Q hQ_supp hQ_van
    rw [hP_fac, hQ_zero, mul_zero]

end HalfPeriodMultiplicityVanishing

section Controls

theorem o3_weierDZ_cubic_eq_zero :
    weierDZ (MvPolynomial.X 2 ^ 2 - 4 * MvPolynomial.X 1 ^ 3 +
      2 * MvPolynomial.X 3 * MvPolynomial.X 1) = 0 := by
  have h1c : weierDZ (MvPolynomial.X 1 ^ 3) = 3 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 := by
    rw [pow_succ, sq, weierDZ_mul, weierDZ_mul, weierDZ_X1]
    ring
  have h2s : weierDZ (MvPolynomial.X 2 ^ 2) =
      2 * MvPolynomial.X 2 * (6 * MvPolynomial.X 1 ^ 2 - MvPolynomial.X 3) := by
    rw [sq, weierDZ_mul, weierDZ_X2]
    ring
  have h31 : weierDZ (MvPolynomial.X 3 * MvPolynomial.X 1) =
      MvPolynomial.X 3 * MvPolynomial.X 2 := by
    rw [weierDZ_mul, weierDZ_X3, weierDZ_X1, zero_mul, zero_add]
  rw [weierDZ_add, weierDZ_sub, h2s,
    show (4 : MvPolynomial (Fin 4) ℤ) * MvPolynomial.X 1 ^ 3 =
      MvPolynomial.C 4 * MvPolynomial.X 1 ^ 3 from rfl,
    show (2 : MvPolynomial (Fin 4) ℤ) * MvPolynomial.X 3 * MvPolynomial.X 1 =
      MvPolynomial.C 2 * (MvPolynomial.X 3 * MvPolynomial.X 1) from by
        rw [show (2 : MvPolynomial (Fin 4) ℤ) = MvPolynomial.C 2 from rfl]; ring,
    weierDZ_mul, weierDZ_mul, h1c, h31]
  simp only [weierDZ_C, zero_mul, zero_add]
  rw [show MvPolynomial.C (4 : ℤ) = 4 from rfl, show MvPolynomial.C (2 : ℤ) = 2 from rfl]
  ring

theorem o3_weierstrassP_not_differentiableAt_zero :
    ∀ L : PeriodPair, ¬ DifferentiableAt ℂ (PeriodPair.weierstrassP L) 0 :=
  fun L hd => L.not_continuousAt_weierstrassP 0 (zero_mem L.lattice) hd.continuousAt

theorem o3_half_period_vanishing_needs_two_L1 :
    ∀ L : PeriodPair, ∃ P : MvPolynomial (Fin 2) ℂ,
      P ≠ 0 ∧ (∀ s ∈ P.support, s 0 < 1 ∧ s 1 < 2) ∧
      ∀ t < 2, iteratedDeriv t (fun z => MvPolynomial.eval
        (fun a : Fin 2 => if a = 0 then z else PeriodPair.weierstrassP L z) P)
        (L.ω₁ / 2) = 0 := by
  intro L
  let e₁ : ℂ := PeriodPair.weierstrassP L (L.ω₁ / 2)
  let P : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1 - MvPolynomial.C e₁
  refine ⟨P, ?_, ?_, ?_⟩
  · intro hP0
    have he := congrArg (MvPolynomial.eval (fun a : Fin 2 => if a = 0 then (0 : ℂ) else e₁ + 1)) hP0
    simp [P] at he
  · intro s hs
    dsimp [P] at hs
    rw [sub_eq_add_neg] at hs
    rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h1 | hC
    · have hs_eq : s = Finsupp.single 1 1 :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1)
      subst hs_eq
      simp
    · rw [MvPolynomial.support_neg, MvPolynomial.C_apply] at hC
      have hs_eq : s = 0 :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hC)
      subst hs_eq
      simp
  · intro t ht
    have hfun : (fun z => MvPolynomial.eval
        (fun a : Fin 2 => if a = 0 then z else PeriodPair.weierstrassP L z) P) =
        fun z => PeriodPair.weierstrassP L z - e₁ := by
      ext z
      simp [P]
    rw [hfun]
    interval_cases t
    · simp [e₁]
    · rw [iteratedDeriv_one, ((hasDerivAt_weierstrassP L L.ω₁_div_two_notMem_lattice).sub_const e₁).deriv]
      exact derivWeierstrassP_half_omega1 L

end Controls

end

end PiTower.Staging.W18A1WeierstrassDiffRing
