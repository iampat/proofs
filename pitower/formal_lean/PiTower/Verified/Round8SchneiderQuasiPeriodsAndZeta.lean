import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Data.Set.Countable
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8EllipticValenceAndComplexMultiplication
import PiTower.Verified.Round8SchneiderEllipticFoundation
import PiTower.Verified.Round8SchneiderLangCardBound
import PiTower.Verified.Round8WeierstrassAdditionAndDuplication
import PiTower.Verified.Round8WeierstrassDifferentialRing
import PiTower.Verified.Round8WeierstrassZetaAndLegendre
import PiTower.Verified.Round8SchneiderLatticePeriods

/-
# Schneider Transcendence for Quasi-Periods and Second-Kind Elliptic Integrals

This module defines the interface `ZetaQuasiPeriodPackage`, shows that `weierstrassZeta` with
`weierstrassEta1` and `weierstrassEta2` satisfies it (`zetaQuasiPeriodPackage_weierstrassZeta`), states every
result below also for these functions without the interface, and derives:
1. Nonvanishing of at least one basic quasi-period linear combination from the Legendre determinant.
2. The addition and duplication laws for the Weierstrass zeta function from the package.
3. Algebraic independence over `ℂ` of `℘(z)` and `α * z + β * ζ(z)` when `(α, β) ≠ (0, 0)`.
4. Transcendence of linear forms in periods and quasi-periods (`schneider_quasi_period_linear_form_of_package`).
5. Transcendence of second-kind elliptic integrals `α * u + β * ζ(u)` (`schneider_second_kind_transcendental_of_package`).
6. Transcendence of `η₁`, `η₂`, `η₁ / ω₁` and `η₂ / ω₂` for algebraic invariants.
7. Hypothesis-necessity controls (`o3_quasi_period_linear_form_needs_*`,
   `o3_second_kind_needs_isAlgebraic_weierstrassP`).
-/

namespace PiTower.Round8SchneiderQuasiPeriodsAndZeta

open Complex Filter Topology
open scoped Polynomial
open PiTower.Round8EllipticValenceAndComplexMultiplication
  (countable_lattice derivWeierstrassP_eq_zero_iff derivWeierstrassP_half half_cubic
   exists_periodPair_algebraic_invariants_transcendental_periods)
open PiTower.Round8SchneiderEllipticFoundation
  (omega1_ne_zero omega2_ne_zero int_comb_mem_lattice polynomial_eq_zero_of_unbounded_roots
   exists_notMem_lattice_norm_weierstrassP_gt ellipticTheta ellipticPsi
   differentiable_ellipticTheta differentiable_ellipticPsi
   ellipticPsi_of_notMem_lattice ellipticTheta_and_ellipticPsi_growth
   exists_ellipticTheta_ne_zero)
open PiTower.Round8SchneiderLangCardBound
  (schneider_lang_card_bound isAlgebraic_derivWeierstrassP_of_isAlgebraic
   weierstrassP_nat_mul_mem)
open PiTower.Round8WeierstrassAdditionAndDuplication
  (weierstrassP_sub_ne_zero weierstrassP_add)
open PiTower.Round8WeierstrassDifferentialRing
  (isPreconnected_compl_lattice hasDerivAt_weierstrassP hasDerivAt_derivWeierstrassP)
open PiTower.Round8SchneiderLatticePeriods
  (squarePeriodPair squarePeriodPair_g3_eq_zero hexagonalPeriodPair hexagonalPeriodPair_g2_eq_zero)
open PiTower.Round8WeierstrassZetaAndLegendre
  (weierstrassZeta weierstrassEta1 weierstrassEta2 ellipticZetaPsi hasDerivAt_weierstrassZeta
   weierstrassZeta_neg weierstrassZeta_sub_inv_tendsto_zero weierstrassZeta_add_omega1
   weierstrassZeta_add_omega2 legendre_det_ne_zero differentiable_ellipticZetaPsi
   ellipticZetaPsi_of_notMem_lattice ellipticZetaPsi_growth)

/-- Interface characterizing a Weierstrass zeta function and its quasi-periods for every period pair. -/
def ZetaQuasiPeriodPackage (ζ : PeriodPair → ℂ → ℂ) (η₁ η₂ : PeriodPair → ℂ) : Prop :=
  ∀ L : PeriodPair,
    (∀ z ∉ L.lattice, HasDerivAt (ζ L) (-PeriodPair.weierstrassP L z) z) ∧
    (∀ z : ℂ, ζ L (-z) = -ζ L z) ∧
    Tendsto (fun z : ℂ => ζ L z - 1 / z) (𝓝[≠] (0 : ℂ)) (𝓝 0) ∧
    (∀ z ∉ L.lattice, ζ L (z + L.ω₁) = ζ L z + η₁ L) ∧
    (∀ z ∉ L.lattice, ζ L (z + L.ω₂) = ζ L z + η₂ L) ∧
    η₁ L * L.ω₂ - η₂ L * L.ω₁ ≠ 0 ∧
    ∃ Ψ_ζ : ℂ → ℂ, Differentiable ℂ Ψ_ζ ∧
      (∀ z ∉ L.lattice, Ψ_ζ z = ellipticTheta L z ^ 2 * ζ L z) ∧
      ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ z : ℂ, ‖Ψ_ζ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ 2)

/-- Nonvanishing of the Legendre determinant forces at least one basic quasi-period linear form to be nonzero. -/
theorem exists_quasi_period_shift_ne_zero (L : PeriodPair) (η₁ η₂ α β : ℂ)
    (hleg : η₁ * L.ω₂ - η₂ * L.ω₁ ≠ 0) (hαβ : α ≠ 0 ∨ β ≠ 0) :
    α * L.ω₁ + β * η₁ ≠ 0 ∨ α * L.ω₂ + β * η₂ ≠ 0 := by
  by_contra hboth
  rcases not_or.mp hboth with ⟨h1_not, h2_not⟩
  have h1 : α * L.ω₁ + β * η₁ = 0 := not_ne_iff.mp h1_not
  have h2 : α * L.ω₂ + β * η₂ = 0 := not_ne_iff.mp h2_not
  rcases hαβ with hα | hβ
  · by_cases hβ0 : β = 0
    · rw [hβ0, zero_mul, add_zero] at h1
      exact mul_ne_zero hα (omega1_ne_zero L) h1
    · have hdet0 : β * (η₁ * L.ω₂ - η₂ * L.ω₁) = 0 := by
        linear_combination L.ω₂ * h1 - L.ω₁ * h2
      exact mul_ne_zero hβ0 hleg hdet0
  · have hdet0 : β * (η₁ * L.ω₂ - η₂ * L.ω₁) = 0 := by
      linear_combination L.ω₂ * h1 - L.ω₁ * h2
    exact mul_ne_zero hβ hleg hdet0

private lemma zeta_add_int_mul_period (L : PeriodPair) (f : ℂ → ℂ) (ω η : ℂ)
    (hω : ω ∈ L.lattice) (hshift : ∀ z ∉ L.lattice, f (z + ω) = f z + η) :
    ∀ (m : ℤ) (z : ℂ), z ∉ L.lattice → f (z + (m : ℂ) * ω) = f z + (m : ℂ) * η := by
  have hsub : ∀ z ∉ L.lattice, f (z - ω) = f z - η := by
    intro z hz
    have hzw : z - ω ∉ L.lattice := fun hm => hz (by simpa using L.lattice.add_mem hm hω)
    have h := hshift (z - ω) hzw
    rw [sub_add_cancel] at h
    linear_combination -h
  intro m
  induction m using Int.induction_on with
  | zero => intro z _; simp
  | succ m ih =>
    intro z hz
    have hzm : z + (m : ℂ) * ω ∉ L.lattice := by
      intro hm
      apply hz
      have hmω : (m : ℂ) * ω ∈ L.lattice := by
        simpa [zsmul_eq_mul] using L.lattice.smul_mem (m : ℤ) hω
      simpa using L.lattice.sub_mem hm hmω
    have h1 := hshift (z + (m : ℂ) * ω) hzm
    have h2 := ih z hz
    push_cast at h2
    have harg : z + ((m + 1 : ℤ) : ℂ) * ω = (z + (m : ℂ) * ω) + ω := by push_cast; ring
    rw [harg, h1, h2]
    push_cast
    ring
  | pred m ih =>
    intro z hz
    have hzm : z + (-(m : ℂ)) * ω ∉ L.lattice := by
      intro hm
      apply hz
      have hmω : (-(m : ℂ)) * ω ∈ L.lattice := by
        simpa [zsmul_eq_mul] using L.lattice.smul_mem (-m : ℤ) hω
      simpa using L.lattice.sub_mem hm hmω
    have h1 := hsub (z + (-(m : ℂ)) * ω) hzm
    have h2 := ih z hz
    push_cast at h2
    have harg : z + ((-m - 1 : ℤ) : ℂ) * ω = (z + (-(m : ℂ)) * ω) - ω := by push_cast; ring
    rw [harg, h1, h2]
    push_cast
    ring

private lemma zeta_add_int_comb {ζ : PeriodPair → ℂ → ℂ} {η₁ η₂ : PeriodPair → ℂ}
    (hpkg : ZetaQuasiPeriodPackage ζ η₁ η₂) (L : PeriodPair) (m n : ℤ) {z : ℂ}
    (hz : z ∉ L.lattice) :
    ζ L (z + ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂)) =
      ζ L z + ((m : ℂ) * η₁ L + (n : ℂ) * η₂ L) := by
  obtain ⟨_, _, _, hshift1, hshift2, _, _⟩ := hpkg L
  have hmω : z + (m : ℂ) * L.ω₁ ∉ L.lattice := by
    intro hm
    apply hz
    have h1 : (m : ℂ) * L.ω₁ ∈ L.lattice := by simpa using int_comb_mem_lattice L m 0
    simpa using L.lattice.sub_mem hm h1
  have h1 := zeta_add_int_mul_period L (ζ L) L.ω₁ (η₁ L) L.ω₁_mem_lattice hshift1 m z hz
  have h2 := zeta_add_int_mul_period L (ζ L) L.ω₂ (η₂ L) L.ω₂_mem_lattice hshift2 n
    (z + (m : ℂ) * L.ω₁) hmω
  have harg : z + ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) = (z + (m : ℂ) * L.ω₁) + (n : ℂ) * L.ω₂ := by
    ring
  rw [harg, h2, h1]
  ring

private lemma zeta_half_period {ζ : PeriodPair → ℂ → ℂ} {η₁ η₂ : PeriodPair → ℂ}
    (hpkg : ZetaQuasiPeriodPackage ζ η₁ η₂) (L : PeriodPair) (m n : ℤ)
    (hnot : ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) / 2 ∉ L.lattice) :
    ζ L (((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) / 2) = ((m : ℂ) * η₁ L + (n : ℂ) * η₂ L) / 2 := by
  obtain ⟨_, hodd, _, _, _, _, _⟩ := hpkg L
  set ω := (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂
  set η := (m : ℂ) * η₁ L + (n : ℂ) * η₂ L
  have hneg : -(ω / 2) ∉ L.lattice := fun h => hnot (by simpa using L.lattice.neg_mem h)
  have hcomb := zeta_add_int_comb hpkg L m n hneg
  have hadd : -(ω / 2) + ω = ω / 2 := by ring
  change ζ L (-(ω / 2) + ω) = ζ L (-(ω / 2)) + η at hcomb
  rw [hadd, hodd (ω / 2)] at hcomb
  linear_combination hcomb / 2

private lemma half_int_comb_notMem_lattice (L : PeriodPair) {m n : ℤ}
    (hodd : m % 2 ≠ 0 ∨ n % 2 ≠ 0) :
    ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) / 2 ∉ L.lattice := by
  intro hmem
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hmem
  have h2 : (2 : ℂ) * ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) =
      (2 : ℂ) * (((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) / 2) := by rw [hab]
  have hreal : ((2 * a - m : ℤ) : ℝ) • L.ω₁ + ((2 * b - n : ℤ) : ℝ) • L.ω₂ = 0 := by
    have h2' : ((2 * a - m : ℤ) : ℂ) * L.ω₁ + ((2 * b - n : ℤ) : ℂ) * L.ω₂ = 0 := by
      push_cast
      linear_combination h2
    simpa [Complex.real_smul] using h2'
  obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.mp L.indep _ _ hreal
  have haZ : 2 * a - m = 0 := by exact_mod_cast ha
  have hbZ : 2 * b - n = 0 := by exact_mod_cast hb
  omega

private lemma exists_odd_pair_of_ne_zero :
    ∀ (s : ℕ) (m n : ℤ), m.natAbs + n.natAbs = s → (m ≠ 0 ∨ n ≠ 0) →
      ∃ (k : ℕ) (m' n' : ℤ), m = (2 : ℤ) ^ k * m' ∧ n = (2 : ℤ) ^ k * n' ∧
        (m' % 2 ≠ 0 ∨ n' % 2 ≠ 0) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro m n hs hmn
    by_cases hodd : m % 2 ≠ 0 ∨ n % 2 ≠ 0
    · exact ⟨0, m, n, by simp, by simp, hodd⟩
    · have hm_even : m % 2 = 0 := by by_contra h; exact hodd (Or.inl h)
      have hn_even : n % 2 = 0 := by by_contra h; exact hodd (Or.inr h)
      have hm2 : m = 2 * (m / 2) := by omega
      have hn2 : n = 2 * (n / 2) := by omega
      have h2abs : (2 : ℤ).natAbs = 2 := rfl
      have hm_abs : m.natAbs = 2 * (m / 2).natAbs := by
        rw [congrArg Int.natAbs hm2, Int.natAbs_mul, h2abs]
      have hn_abs : n.natAbs = 2 * (n / 2).natAbs := by
        rw [congrArg Int.natAbs hn2, Int.natAbs_mul, h2abs]
      have hs_pos : 0 < s := by rcases hmn with hm0 | hn0 <;> omega
      have hs_lt : (m / 2).natAbs + (n / 2).natAbs < s := by omega
      have hmn' : m / 2 ≠ 0 ∨ n / 2 ≠ 0 := by
        rcases hmn with hm0 | hn0 <;> [left; right] <;> omega
      obtain ⟨k, m', n', hk1, hk2, hodd'⟩ := ih _ hs_lt (m / 2) (n / 2) rfl hmn'
      refine ⟨k + 1, m', n', ?_, ?_, hodd'⟩
      · rw [hm2, hk1, pow_succ']; ring
      · rw [hn2, hk2, pow_succ']; ring

private lemma isAlgebraic_of_weierstrass_cubic {g₂ g₃ e : ℂ}
    (hg₂ : IsAlgebraic ℚ g₂) (hg₃ : IsAlgebraic ℚ g₃)
    (h : 4 * e ^ 3 - g₂ * e - g₃ = 0) : IsAlgebraic ℚ e := by
  let G : Set ℂ := {g₂, g₃}
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ G
  have hfin : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin fun x hx => by
      simp only [G, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> [exact hg₂.isIntegral; exact hg₃.isIntegral]
  have : FiniteDimensional ℚ K := hfin
  let a : K := ⟨g₂ / 4, K.div_mem (IntermediateField.subset_adjoin ℚ G (by simp [G])) (by simp)⟩
  let b : K := ⟨g₃ / 4, K.div_mem (IntermediateField.subset_adjoin ℚ G (by simp [G])) (by simp)⟩
  let P : K[X] := Polynomial.X ^ 3 - Polynomial.C a * Polynomial.X - Polynomial.C b
  have hP_monic : P.Monic := by
    dsimp [P]; rw [sub_sub]
    exact Polynomial.monic_X_pow_sub (lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (lt_of_le_of_lt (Polynomial.degree_C_mul_X_le a) (by norm_num))
        (lt_of_le_of_lt Polynomial.degree_C_le (by norm_num))))
  have hP_eval : Polynomial.aeval e P = 0 := by
    dsimp [P]
    simp only [map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    change e ^ 3 - (g₂ / 4) * e - g₃ / 4 = 0
    linear_combination h / 4
  exact (isIntegral_trans _ ⟨P, hP_monic, hP_eval⟩).isAlgebraic

/-- The Weierstrass addition and duplication formulas for any zeta function satisfying `ZetaQuasiPeriodPackage`. -/
theorem zeta_add_and_two_mul_of_package :
    ∀ (ζ : PeriodPair → ℂ → ℂ) (η₁ η₂ : PeriodPair → ℂ), ZetaQuasiPeriodPackage ζ η₁ η₂ → ∀ L : PeriodPair,
      (∀ z w : ℂ, z ∉ L.lattice → w ∉ L.lattice → z + w ∉ L.lattice → z - w ∉ L.lattice →
        ζ L (z + w) = ζ L z + ζ L w + ((PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L w) / (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L w)) / 2) ∧
      (∀ w : ℂ, w ∉ L.lattice → (2 : ℂ) * w ∉ L.lattice →
        ζ L ((2 : ℂ) * w) = 2 * ζ L w + (6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2) / (2 * PeriodPair.derivWeierstrassP L w)) := by
  intro ζ η₁ η₂ hpkg L
  obtain ⟨hderiv, _, hzero, _, _, _, _⟩ := hpkg L
  have hadd : ∀ z w : ℂ, z ∉ L.lattice → w ∉ L.lattice → z + w ∉ L.lattice → z - w ∉ L.lattice →
      ζ L (z + w) = ζ L z + ζ L w +
        ((PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L w) /
          (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L w)) / 2 := by
    intro z w hz hw hzw hzsub
    let H : ℂ → ℂ := fun u =>
      ζ L (u + w) - ζ L u - ζ L w -
        ((PeriodPair.derivWeierstrassP L u - PeriodPair.derivWeierstrassP L w) /
          (PeriodPair.weierstrassP L u - PeriodPair.weierstrassP L w)) / 2
    let B : Set ℂ :=
      (L.lattice : Set ℂ) ∪
        ((fun u : ℂ => u + w) ⁻¹' (L.lattice : Set ℂ)) ∪
        ((fun u : ℂ => u - w) ⁻¹' (L.lattice : Set ℂ))
    let U : Set ℂ := Bᶜ
    have hmemU : ∀ u, u ∈ U ↔ u ∉ L.lattice ∧ u + w ∉ L.lattice ∧ u - w ∉ L.lattice := by
      intro u
      simp only [U, B, Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, SetLike.mem_coe, not_or,
        and_assoc]
    have hU_open : IsOpen U :=
      ((L.isClosed_lattice.union (L.isClosed_lattice.preimage (continuous_id.add continuous_const))).union
        (L.isClosed_lattice.preimage (continuous_id.sub continuous_const))).isOpen_compl
    have hB_count : B.Countable := by
      have hc : (L.lattice : Set ℂ).Countable := countable_lattice L
      refine (hc.union (hc.preimage ?_)).union (hc.preimage ?_) <;>
        intro u₁ u₂ h <;> linear_combination h
    have hU_pre : IsPreconnected U :=
      (Set.Countable.isConnected_compl_of_one_lt_rank (by simp : 1 < Module.rank ℝ ℂ)
        hB_count).isPreconnected
    have hzU : z ∈ U := (hmemU z).mpr ⟨hz, hzw, hzsub⟩
    have hH_deriv_zero : ∀ u ∈ U, HasDerivAt H 0 u := by
      intro u hu
      obtain ⟨hu1, hu2, hu3⟩ := (hmemU u).mp hu
      set p := PeriodPair.weierstrassP L u
      set p' := PeriodPair.derivWeierstrassP L u
      set q := PeriodPair.weierstrassP L w
      set q' := PeriodPair.derivWeierstrassP L w
      set r := PeriodPair.weierstrassP L (u + w)
      have hD : p - q ≠ 0 := weierstrassP_sub_ne_zero L hu1 hw hu3 hu2
      have hzuw : HasDerivAt (fun x => ζ L (x + w)) (-r) u := by
        have h1 : HasDerivAt (fun x : ℂ => x + w) 1 u := (hasDerivAt_id' u).add_const w
        simpa [Function.comp_def, r] using (hderiv (u + w) hu2).comp u h1
      have hzu : HasDerivAt (ζ L) (-p) u := hderiv u hu1
      have hzw_c : HasDerivAt (fun _ : ℂ => ζ L w) 0 u := hasDerivAt_const u (ζ L w)
      have hp := hasDerivAt_weierstrassP L hu1
      have hp' := hasDerivAt_derivWeierstrassP L u hu1
      have hquot : HasDerivAt
          (fun x => ((PeriodPair.derivWeierstrassP L x - q') / (PeriodPair.weierstrassP L x - q)) / 2)
          ((((6 * p ^ 2 - L.g₂ / 2) * (p - q) - (p' - q') * p') / (p - q) ^ 2) / 2) u :=
        ((hp'.sub_const q').fun_div (hp.sub_const q) hD).div_const 2
      refine (((hzuw.sub hzu).sub hzw_c).sub hquot).congr_deriv ?_
      have hwp_add := weierstrassP_add L u w hu1 hw hu2 hu3
      have h1 : 4 * (p - q) ^ 2 * r = 4 * (p - q) ^ 2 * (-p - q) + (p' - q') ^ 2 := by
        have hD' : PeriodPair.weierstrassP L u - PeriodPair.weierstrassP L w ≠ 0 := hD
        dsimp [p, p', q, q', r]
        rw [hwp_add]
        field_simp [hD']
      have h2 : 4 * (p - q) ^ 2 *
          ((((6 * p ^ 2 - L.g₂ / 2) * (p - q) - (p' - q') * p') / (p - q) ^ 2) / 2) =
          2 * ((6 * p ^ 2 - L.g₂ / 2) * (p - q) - (p' - q') * p') := by
        field_simp [hD]
        ring
      have hp_sq := L.derivWeierstrassP_sq u hu1
      have hq_sq := L.derivWeierstrassP_sq w hw
      have hmul : 4 * (p - q) ^ 2 *
          ((-r - -p - 0) -
            (((6 * p ^ 2 - L.g₂ / 2) * (p - q) - (p' - q') * p') / (p - q) ^ 2) / 2) = 0 := by
        linear_combination -h1 - h2 + hp_sq - hq_sq
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hD))
    have hH_diff : DifferentiableOn ℂ H U := fun u hu =>
      (hH_deriv_zero u hu).differentiableAt.differentiableWithinAt
    have hH_const : Set.EqOn H (fun _ => H z) U := by
      refine IsOpen.eqOn_of_deriv_eq hU_open hU_pre hH_diff (differentiableOn_const _)
        (fun u hu => ?_) hzU rfl
      rw [(hH_deriv_zero u hu).deriv, deriv_const]
    have hnearU : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ∈ U := by
      have h1 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ∉ L.lattice := by
        filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
          self_mem_nhdsWithin] with u hu hu0 hmem
        exact hu ⟨hmem, hu0⟩
      have h2 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u + w ∉ L.lattice := by
        have ho : IsOpen {u : ℂ | u + w ∉ L.lattice} :=
          L.isClosed_lattice.isOpen_compl.preimage (continuous_id.add continuous_const)
        exact nhdsWithin_le_nhds (ho.mem_nhds (by simpa using hw))
      have h3 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u - w ∉ L.lattice := by
        have ho : IsOpen {u : ℂ | u - w ∉ L.lattice} :=
          L.isClosed_lattice.isOpen_compl.preimage (continuous_id.sub continuous_const)
        have hnw : (0 : ℂ) - w ∉ L.lattice := fun hm => hw (by simpa using L.lattice.neg_mem hm)
        exact nhdsWithin_le_nhds (ho.mem_nhds hnw)
      filter_upwards [h1, h2, h3] with u hu1 hu2 hu3
      exact (hmemU u).mpr ⟨hu1, hu2, hu3⟩
    have hH_tend_const : Tendsto H (𝓝[≠] (0 : ℂ)) (𝓝 (H z)) :=
      tendsto_const_nhds.congr' (by filter_upwards [hnearU] with u hu; exact (hH_const hu).symm)
    let P₀ : ℂ → ℂ := PeriodPair.weierstrassPExcept L 0
    let Q₀ : ℂ → ℂ := PeriodPair.derivWeierstrassPExcept L 0
    let A : ℂ → ℂ := fun u => Q₀ u - PeriodPair.derivWeierstrassP L w
    let Bfun : ℂ → ℂ := fun u => P₀ u - PeriodPair.weierstrassP L w
    let Rfun : ℂ → ℂ := fun u => (2 * u * Bfun u + u ^ 2 * A u) / (2 * (1 + u ^ 2 * Bfun u))
    let G : ℂ → ℂ := fun u => (ζ L (u + w) - ζ L w) - (ζ L u - 1 / u) - Rfun u
    have hHG : H =ᶠ[𝓝[≠] (0 : ℂ)] G := by
      filter_upwards [hnearU, self_mem_nhdsWithin] with u huU hu0
      have hu0' : u ≠ 0 := hu0
      obtain ⟨hu1, hu2, hu3⟩ := (hmemU u).mp huU
      have hP : PeriodPair.weierstrassP L u = 1 / u ^ 2 + P₀ u := by
        have hpe := L.weierstrassPExcept_add (0 : L.lattice) u
        simpa [P₀, add_comm] using hpe.symm
      have hQ : PeriodPair.derivWeierstrassP L u = -2 / u ^ 3 + Q₀ u := by
        have hqe := L.derivWeierstrassPExcept_sub (0 : L.lattice) u
        have hqe' : Q₀ u - 2 / u ^ 3 = PeriodPair.derivWeierstrassP L u := by simpa [Q₀] using hqe
        linear_combination -hqe'
      have hD_ne : PeriodPair.weierstrassP L u - PeriodPair.weierstrassP L w ≠ 0 :=
        weierstrassP_sub_ne_zero L hu1 hw hu3 hu2
      have hden_eq : PeriodPair.weierstrassP L u - PeriodPair.weierstrassP L w =
          (1 + u ^ 2 * Bfun u) / u ^ 2 := by
        rw [hP]; dsimp [Bfun]; field_simp [hu0']; ring
      have h1B_ne : 1 + u ^ 2 * Bfun u ≠ 0 := fun h0 =>
        hD_ne (by rw [hden_eq, h0, zero_div])
      have hnum_eq : PeriodPair.derivWeierstrassP L u - PeriodPair.derivWeierstrassP L w =
          (-2 + u ^ 3 * A u) / u ^ 3 := by
        rw [hQ]; dsimp [A]; field_simp [hu0']; ring
      have hquot_eq : (PeriodPair.derivWeierstrassP L u - PeriodPair.derivWeierstrassP L w) /
            (PeriodPair.weierstrassP L u - PeriodPair.weierstrassP L w) =
          (-2 + u ^ 3 * A u) / (u * (1 + u ^ 2 * Bfun u)) := by
        rw [hnum_eq, hden_eq]; field_simp [hu0', h1B_ne]
      dsimp [H, G, Rfun]
      rw [hquot_eq]
      field_simp [hu0', h1B_ne]
      ring
    have hP0_cont : ContinuousAt P₀ 0 := (L.analyticAt_weierstrassPExcept 0).continuousAt
    have hQ0_cont : ContinuousAt Q₀ 0 := (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
    have hA_cont : ContinuousAt A 0 := hQ0_cont.sub (continuousAt_const (y := PeriodPair.derivWeierstrassP L w))
    have hB_cont : ContinuousAt Bfun 0 := hP0_cont.sub (continuousAt_const (y := PeriodPair.weierstrassP L w))
    have hzw_cont : Tendsto (fun u => ζ L (u + w) - ζ L w) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have hc : ContinuousAt (fun u => ζ L (u + w)) 0 :=
        (hderiv w hw).continuousAt.comp_of_eq (continuousAt_id.add continuousAt_const) (zero_add w)
      have hc' : Tendsto (fun u => ζ L (u + w) - ζ L w) (𝓝 (0 : ℂ))
          (𝓝 (ζ L ((0 : ℂ) + w) - ζ L w)) :=
        (hc.sub (continuousAt_const (y := ζ L w))).tendsto
      rw [zero_add, sub_self] at hc'
      exact hc'.mono_left nhdsWithin_le_nhds
    have hrem_cont : Tendsto Rfun (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have hid := continuous_id.continuousAt (x := (0 : ℂ))
      have hnum : ContinuousAt (fun u => 2 * u * Bfun u + u ^ 2 * A u) 0 :=
        ((continuousAt_const.mul hid).mul hB_cont).add ((hid.pow 2).mul hA_cont)
      have hden : ContinuousAt (fun u => 2 * (1 + u ^ 2 * Bfun u)) 0 :=
        continuousAt_const.mul (continuousAt_const.add ((hid.pow 2).mul hB_cont))
      have hden_ne : (2 : ℂ) * (1 + (0 : ℂ) ^ 2 * Bfun 0) ≠ 0 := by norm_num
      have hdiv : Tendsto Rfun (𝓝[≠] (0 : ℂ))
          (𝓝 ((2 * (0 : ℂ) * Bfun 0 + (0 : ℂ) ^ 2 * A 0) / (2 * (1 + (0 : ℂ) ^ 2 * Bfun 0)))) :=
        (hnum.div hden hden_ne).tendsto.mono_left nhdsWithin_le_nhds
      have hrem0 : (2 * (0 : ℂ) * Bfun 0 + (0 : ℂ) ^ 2 * A 0) / (2 * (1 + (0 : ℂ) ^ 2 * Bfun 0)) = 0 := by
        ring
      rwa [hrem0] at hdiv
    have hG_tend : Tendsto G (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have ht := (hzw_cont.sub hzero).sub hrem_cont
      rw [show (0 : ℂ) - 0 - 0 = 0 by norm_num] at ht
      exact ht
    have hHz0 : H z = 0 := tendsto_nhds_unique hH_tend_const (hG_tend.congr' hHG.symm)
    dsimp [H] at hHz0
    linear_combination hHz0
  refine ⟨hadd, ?_⟩
  intro w hw h2w
  have hwp'_ne : PeriodPair.derivWeierstrassP L w ≠ 0 :=
    (derivWeierstrassP_eq_zero_iff L w hw).not.mpr h2w
  have hnear : ∀ᶠ z in 𝓝[≠] w, z ∉ L.lattice ∧ z + w ∉ L.lattice ∧ z - w ∉ L.lattice := by
    have h1 : ∀ᶠ z in 𝓝[≠] w, z ∉ L.lattice :=
      nhdsWithin_le_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hw)
    have h2 : ∀ᶠ z in 𝓝[≠] w, z + w ∉ L.lattice := by
      have ho : IsOpen {z : ℂ | z + w ∉ L.lattice} :=
        L.isClosed_lattice.isOpen_compl.preimage (continuous_id.add continuous_const)
      exact nhdsWithin_le_nhds
        (ho.mem_nhds (show w + w ∉ L.lattice by rw [show w + w = (2 : ℂ) * w by ring]; exact h2w))
    have h3 : ∀ᶠ z in 𝓝[≠] w, z - w ∉ L.lattice := by
      have h0 : (fun z : ℂ => z - w) ⁻¹' (L.lattice \ {(0 : ℂ)})ᶜ ∈ 𝓝 w :=
        (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
          (by simpa using L.compl_lattice_sdiff_singleton_mem_nhds 0)
      filter_upwards [nhdsWithin_le_nhds h0, self_mem_nhdsWithin] with z hz hne hmem
      exact hz ⟨hmem, sub_ne_zero.mpr hne⟩
    filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
    exact ⟨hz1, hz2, hz3⟩
  have hEq : (fun z => ζ L (z + w)) =ᶠ[𝓝[≠] w]
      (fun z => ζ L z + ζ L w +
        (slope (PeriodPair.derivWeierstrassP L) w z / slope (PeriodPair.weierstrassP L) w z) / 2) := by
    filter_upwards [hnear, self_mem_nhdsWithin] with z ⟨hz1, hz2, hz3⟩ hz_ne
    rw [hadd z w hz1 hw hz2 hz3]
    simp only [slope_def_field]
    rw [div_div_div_cancel_right₀ (sub_ne_zero.mpr hz_ne)]
  have htw : w + w = (2 : ℂ) * w := by ring
  have hL : Tendsto (fun z => ζ L (z + w)) (𝓝[≠] w) (𝓝 (ζ L ((2 : ℂ) * w))) := by
    have hc : ContinuousAt (fun z => ζ L (z + w)) w :=
      (hderiv ((2 : ℂ) * w) h2w).continuousAt.comp_of_eq
        (continuousAt_id.add continuousAt_const) (by simp [htw])
    have hct : Tendsto (fun z => ζ L (z + w)) (𝓝[≠] w) (𝓝 (ζ L (w + w))) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    rwa [htw] at hct
  have hZ_cont : Tendsto (ζ L) (𝓝[≠] w) (𝓝 (ζ L w)) :=
    (hderiv w hw).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hs1 : Tendsto (slope (PeriodPair.derivWeierstrassP L) w) (𝓝[≠] w)
      (𝓝 (6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2)) :=
    (hasDerivAt_derivWeierstrassP L w hw).tendsto_slope
  have hs2 : Tendsto (slope (PeriodPair.weierstrassP L) w) (𝓝[≠] w)
      (𝓝 (PeriodPair.derivWeierstrassP L w)) :=
    (hasDerivAt_weierstrassP L hw).tendsto_slope
  have hR : Tendsto
      (fun z => ζ L z + ζ L w +
        (slope (PeriodPair.derivWeierstrassP L) w z / slope (PeriodPair.weierstrassP L) w z) / 2)
      (𝓝[≠] w)
      (𝓝 (ζ L w + ζ L w +
        ((6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2) / PeriodPair.derivWeierstrassP L w) / 2)) :=
    (hZ_cont.add tendsto_const_nhds).add ((hs1.div hs2 hwp'_ne).div_const 2)
  have heq := tendsto_nhds_unique (hL.congr' hEq) hR
  rw [heq]
  ring

/-- Algebraic independence of `℘(z)` and `α * z + β * ζ(z)` over `ℂ` when `(α, β) ≠ (0, 0)`. -/
theorem weierstrassP_zeta_linear_alg_indep_of_package :
    ∀ (ζ : PeriodPair → ℂ → ℂ) (η₁ η₂ : PeriodPair → ℂ), ZetaQuasiPeriodPackage ζ η₁ η₂ → ∀ (L : PeriodPair) (α β : ℂ), (α ≠ 0 ∨ β ≠ 0) →
      ∀ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 →
        ∃ z : ℂ, z ∉ L.lattice ∧ MvPolynomial.eval (fun j : Fin 2 => if j = 0 then PeriodPair.weierstrassP L z else α * z + β * ζ L z) P ≠ 0 := by
  intro ζ η₁ η₂ hpkg L α β hαβ P hP
  obtain ⟨_, _, _, hshift1, hshift2, hleg, _⟩ := hpkg L
  have hshift_ex : ∃ ω η : ℂ, ω ∈ L.lattice ∧ α * ω + β * η ≠ 0 ∧
      ∀ z ∉ L.lattice, ζ L (z + ω) = ζ L z + η := by
    rcases exists_quasi_period_shift_ne_zero L (η₁ L) (η₂ L) α β hleg hαβ with h1 | h2
    · exact ⟨L.ω₁, η₁ L, L.ω₁_mem_lattice, h1, hshift1⟩
    · exact ⟨L.ω₂, η₂ L, L.ω₂_mem_lattice, h2, hshift2⟩
  obtain ⟨ω, η, hω_mem, hc_ne, hshift⟩ := hshift_ex
  set c : ℂ := α * ω + β * η
  by_contra hcon
  push Not at hcon
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let P' : MvPolynomial (Fin 2) ℂ := MvPolynomial.renameEquiv ℂ σ P
  have hP' : P' ≠ 0 := fun h =>
    hP ((MvPolynomial.renameEquiv ℂ σ).injective (h.trans (map_zero _).symm))
  have hcon' : ∀ z : ℂ, z ∉ L.lattice →
      MvPolynomial.eval (fun j : Fin 2 => if j = 0 then α * z + β * ζ L z else PeriodPair.weierstrassP L z) P' = 0 := by
    intro z hz
    dsimp [P']
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename]
    have hcomp : (fun j : Fin 2 => if j = 0 then α * z + β * ζ L z else PeriodPair.weierstrassP L z) ∘ σ =
        fun j : Fin 2 => if j = 0 then PeriodPair.weierstrassP L z else α * z + β * ζ L z := by
      ext j
      fin_cases j <;> simp [σ]
    rw [hcomp]
    exact hcon z hz
  let Q : Polynomial (MvPolynomial (Fin 1) ℂ) := MvPolynomial.finSuccEquiv ℂ 1 P'
  have hcons : ∀ (u v : ℂ), (fun j : Fin 2 => if j = 0 then u else v) = Fin.cons u (fun _ : Fin 1 => v) := by
    intro u v; ext j; fin_cases j <;> rfl
  have hcoeff_zero : ∀ (k : ℕ) (z₀ : ℂ), z₀ ∉ L.lattice →
      MvPolynomial.eval (fun _ : Fin 1 => PeriodPair.weierstrassP L z₀) (Q.coeff k) = 0 := by
    intro k z₀ hz₀
    have hpoly_zero : Polynomial.map (MvPolynomial.eval (fun _ : Fin 1 => PeriodPair.weierstrassP L z₀)) Q = 0 := by
      refine polynomial_eq_zero_of_unbounded_roots _ fun B => ?_
      have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
      let u₀ : ℂ := α * z₀ + β * ζ L z₀
      obtain ⟨n, hn⟩ := exists_nat_gt ((B + ‖u₀‖) / ‖c‖)
      have hnω : (n : ℂ) * ω ∈ L.lattice := by
        simpa [zsmul_eq_mul] using L.lattice.smul_mem (n : ℤ) hω_mem
      have hzn : z₀ + (n : ℂ) * ω ∉ L.lattice := fun hm =>
        hz₀ (by simpa using L.lattice.sub_mem hm hnω)
      have hz_lin : α * (z₀ + (n : ℂ) * ω) + β * ζ L (z₀ + (n : ℂ) * ω) = u₀ + (n : ℂ) * c := by
        have hzn_eq := zeta_add_int_mul_period L (ζ L) ω η hω_mem hshift n z₀ hz₀
        simp only [Int.cast_natCast] at hzn_eq
        rw [hzn_eq]; dsimp [u₀, c]; ring
      refine ⟨u₀ + (n : ℂ) * c, ?_, ?_⟩
      · have h1 : B + ‖u₀‖ < (n : ℝ) * ‖c‖ := (div_lt_iff₀ hc_pos).mp hn
        have h2 : (n : ℝ) * ‖c‖ - ‖u₀‖ ≤ ‖u₀ + (n : ℂ) * c‖ := by
          have hsub := norm_sub_norm_le ((n : ℂ) * c) (-u₀)
          simp only [norm_neg, Complex.norm_mul, Complex.norm_natCast, sub_neg_eq_add, add_comm] at hsub
          linarith
        linarith
      · have hev := hcon' (z₀ + (n : ℂ) * ω) hzn
        rw [hz_lin, hcons, MvPolynomial.eval_eq_eval_mv_eval'] at hev
        have hper : PeriodPair.weierstrassP L (z₀ + (n : ℂ) * ω) = PeriodPair.weierstrassP L z₀ :=
          L.weierstrassP_add_coe z₀ ⟨(n : ℂ) * ω, hnω⟩
        simpa [Q, hper] using hev
    have hkc := congrArg (fun q : Polynomial ℂ => q.coeff k) hpoly_zero
    simpa [Polynomial.coeff_map] using hkc
  have hQ_zero : Q = 0 := by
    by_contra hQne
    let k : ℕ := Q.natDegree
    have hlc : Q.coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
    let pk : Polynomial ℂ := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) (Q.coeff k)
    have hpk_zero : pk = 0 := by
      refine polynomial_eq_zero_of_unbounded_roots pk fun B => ?_
      obtain ⟨z₀, hz₀, hB⟩ := exists_notMem_lattice_norm_weierstrassP_gt L B
      refine ⟨PeriodPair.weierstrassP L z₀, hB, ?_⟩
      rw [show Polynomial.eval (PeriodPair.weierstrassP L z₀) pk =
          MvPolynomial.eval (fun _ : Fin 1 => PeriodPair.weierstrassP L z₀) (Q.coeff k) from
        MvPolynomial.eval₂_const_uniqueAlgEquiv]
      exact hcoeff_zero k z₀ hz₀
    exact hlc ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).injective (hpk_zero.trans (map_zero _).symm))
  exact hP' ((MvPolynomial.finSuccEquiv ℂ 1).injective hQ_zero)

private lemma schneider_lang_zeta_contra {ζ : PeriodPair → ℂ → ℂ} {η₁ η₂ : PeriodPair → ℂ}
    (hpkg : ZetaQuasiPeriodPackage ζ η₁ η₂) (L : PeriodPair) (α β : ℂ) (hαβ : α ≠ 0 ∨ β ≠ 0)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hg₂K : L.g₂ ∈ K) (hαK : α ∈ K) (hβK : β ∈ K)
    (seq : ℕ → ℂ) (hseq_inj : Function.Injective seq)
    (hseq_not : ∀ r : ℕ, seq r ∉ L.lattice)
    (hseq_P : ∀ r : ℕ, PeriodPair.weierstrassP L (seq r) ∈ K)
    (hseq_P' : ∀ r : ℕ, PeriodPair.derivWeierstrassP L (seq r) ∈ K)
    (hseq_lin : ∀ r : ℕ, α * seq r + β * ζ L (seq r) ∈ K) : False := by
  obtain ⟨hderiv, _, _, _, _, _, Ψ_ζ, hΨ_diff, hΨ_eq, B₁, B₂, hB₁, hB₂, hΨ_gr⟩ := hpkg L
  let Q : Fin 6 → MvPolynomial (Fin 6) ℤ := fun i =>
    if i = 0 then MvPolynomial.X 2
    else if i = 1 then MvPolynomial.X 4 - MvPolynomial.X 5 * MvPolynomial.X 0
    else if i = 2 then 6 * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 3
    else 0
  let f : Fin 6 → ℂ → ℂ := fun i z =>
    if i = 0 then PeriodPair.weierstrassP L z
    else if i = 1 then α * z + β * ζ L z
    else if i = 2 then PeriodPair.derivWeierstrassP L z
    else if i = 3 then L.g₂ / 2
    else if i = 4 then α
    else β
  have hODE : ∀ z ∈ (L.lattice : Set ℂ)ᶜ, ∀ i : Fin 6,
      HasDerivAt (f i) (MvPolynomial.aeval (fun j : Fin 6 => f j z) (Q i)) z := by
    intro z hz i
    fin_cases i
    · simpa [f, Q] using hasDerivAt_weierstrassP L hz
    · have h1 : HasDerivAt (fun w : ℂ => α * w + β * ζ L w)
          (α * 1 + β * (-PeriodPair.weierstrassP L z)) z :=
        ((hasDerivAt_id' z).const_mul α).add ((hderiv z hz).const_mul β)
      simpa [f, Q, mul_one] using h1.congr_deriv (by ring)
    · simpa [f, Q] using hasDerivAt_derivWeierstrassP L z hz
    · simpa [f, Q] using hasDerivAt_const z (L.g₂ / 2)
    · simpa [f, Q] using hasDerivAt_const z α
    · simpa [f, Q] using hasDerivAt_const z β
  have halg : ∀ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 → ∃ z ∈ (L.lattice : Set ℂ)ᶜ,
      MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P ≠ 0 := by
    intro P hP
    obtain ⟨z, hz, hne⟩ := weierstrassP_zeta_linear_alg_indep_of_package ζ η₁ η₂ hpkg L α β hαβ P hP
    exact ⟨z, hz, by simpa [f] using hne⟩
  obtain ⟨A₁, A₂, hA₁, hA₂, hθ_gr⟩ := ellipticTheta_and_ellipticPsi_growth L
  have hΘ : ∃ Θ Ψ₀ Ψ₁ : ℂ → ℂ, Differentiable ℂ Θ ∧ Differentiable ℂ Ψ₀ ∧ Differentiable ℂ Ψ₁ ∧
      (∃ z : ℂ, Θ z ≠ 0) ∧
      (∀ z ∈ (L.lattice : Set ℂ)ᶜ, Ψ₀ z = Θ z * f 0 z ∧ Ψ₁ z = Θ z * f 1 z) ∧
      ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ z : ℂ,
        ‖Θ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ 2) ∧
        ‖Ψ₀ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ 2) ∧
        ‖Ψ₁ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ 2) := by
    refine ⟨fun z => ellipticTheta L z ^ 2, ellipticPsi L,
      fun z => α * z * ellipticTheta L z ^ 2 + β * Ψ_ζ z,
      (differentiable_ellipticTheta L).pow 2,
      differentiable_ellipticPsi L,
      (((differentiable_const α).mul differentiable_id).mul ((differentiable_ellipticTheta L).pow 2)).add
        ((differentiable_const β).mul hΨ_diff), ?_, ?_, ?_⟩
    · obtain ⟨z, hz⟩ := exists_ellipticTheta_ne_zero L
      exact ⟨z, pow_ne_zero 2 hz⟩
    · intro z hz
      refine ⟨by simpa [f] using ellipticPsi_of_notMem_lattice L hz, ?_⟩
      change α * z * ellipticTheta L z ^ 2 + β * Ψ_ζ z =
        ellipticTheta L z ^ 2 * (α * z + β * ζ L z)
      rw [hΨ_eq z hz]
      ring
    · let C₁ : ℝ := A₁ ^ 2 + A₁ + ‖α‖ * A₁ ^ 2 + ‖β‖ * B₁
      let C₂ : ℝ := max (2 * A₂ + 1) B₂
      have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
      have hC₂ : 0 < C₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
      refine ⟨C₁, C₂, hC₁, hC₂, fun z => ?_⟩
      obtain ⟨hθ, hψ⟩ := hθ_gr z
      have hψζ := hΨ_gr z
      set E : ℝ := Real.exp (A₂ * ‖z‖ ^ 2) with hE
      set X : ℝ := Real.exp (‖z‖ ^ 2) with hX
      set G : ℝ := Real.exp (C₂ * ‖z‖ ^ 2)
      have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
      have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
      have hzX : ‖z‖ ≤ X := by
        have h := Real.add_one_le_exp (‖z‖ ^ 2)
        nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]
      have hEEX_le_G : E * E * X ≤ G := by
        have hEEX : E * E * X = Real.exp ((2 * A₂ + 1) * ‖z‖ ^ 2) := by
          rw [hE, hX, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [hEEX]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      have hB₂_le_G : Real.exp (B₂ * ‖z‖ ^ 2) ≤ G :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
      have hE_le_G : E ≤ G := le_trans (by nlinarith) hEEX_le_G
      have hEE_le_G : E * E ≤ G := le_trans (by nlinarith [sq_nonneg E]) hEEX_le_G
      have hG0 : 0 ≤ G := (Real.exp_pos _).le
      have hθsq : ‖ellipticTheta L z‖ ^ 2 ≤ A₁ ^ 2 * (E * E) := by
        calc ‖ellipticTheta L z‖ ^ 2 ≤ (A₁ * E) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hθ 2
          _ = A₁ ^ 2 * (E * E) := by ring
      have hnn1 : 0 ≤ A₁ := hA₁.le
      have hnn2 : 0 ≤ A₁ ^ 2 := sq_nonneg A₁
      have hnn3 : 0 ≤ ‖α‖ * A₁ ^ 2 := mul_nonneg (norm_nonneg α) hnn2
      have hnn4 : 0 ≤ ‖β‖ * B₁ := mul_nonneg (norm_nonneg β) hB₁.le
      have hsum1 : A₁ ^ 2 ≤ C₁ := by dsimp [C₁]; linarith
      have hsum2 : A₁ ≤ C₁ := by dsimp [C₁]; linarith
      have hsum3 : ‖α‖ * A₁ ^ 2 + ‖β‖ * B₁ ≤ C₁ := by dsimp [C₁]; linarith
      refine ⟨?_, ?_, ?_⟩
      · rw [norm_pow]
        exact le_trans hθsq (le_trans (mul_le_mul_of_nonneg_left hEE_le_G hnn2)
          (mul_le_mul_of_nonneg_right hsum1 hG0))
      · exact le_trans hψ (le_trans (mul_le_mul_of_nonneg_left hE_le_G hnn1)
          (mul_le_mul_of_nonneg_right hsum2 hG0))
      · calc ‖α * z * ellipticTheta L z ^ 2 + β * Ψ_ζ z‖
            ≤ ‖α * z * ellipticTheta L z ^ 2‖ + ‖β * Ψ_ζ z‖ := norm_add_le _ _
          _ = ‖α‖ * ‖z‖ * ‖ellipticTheta L z‖ ^ 2 + ‖β‖ * ‖Ψ_ζ z‖ := by
              rw [norm_mul, norm_mul, norm_pow, norm_mul]
          _ ≤ ‖α‖ * X * (A₁ ^ 2 * (E * E)) + ‖β‖ * (B₁ * Real.exp (B₂ * ‖z‖ ^ 2)) := by
              gcongr
          _ = ‖α‖ * A₁ ^ 2 * (E * E * X) + ‖β‖ * B₁ * Real.exp (B₂ * ‖z‖ ^ 2) := by ring
          _ ≤ ‖α‖ * A₁ ^ 2 * G + ‖β‖ * B₁ * G := by gcongr
          _ = (‖α‖ * A₁ ^ 2 + ‖β‖ * B₁) * G := by ring
          _ ≤ C₁ * G := mul_le_mul_of_nonneg_right hsum3 hG0
  let S : ℕ := (4 * Module.finrank ℚ K + 6) * 2 + 2
  let w : Fin S → ℂ := fun r => seq r.val
  have hw_inj : Function.Injective w := fun a b hab => Fin.ext (hseq_inj hab)
  have hwU : ∀ r : Fin S, w r ∈ (L.lattice : Set ℂ)ᶜ := fun r => hseq_not r.val
  have hwK : ∀ (r : Fin S) (i : Fin 6), f i (w r) ∈ K := by
    intro r i
    have h2 : (2 : ℂ) ∈ K := by simp
    fin_cases i
    · exact hseq_P r.val
    · exact hseq_lin r.val
    · exact hseq_P' r.val
    · exact K.div_mem hg₂K h2
    · exact hαK
    · exact hβK
  have hbound := schneider_lang_card_bound K 4 2 S (by norm_num) Q f (L.lattice : Set ℂ)ᶜ
    L.isClosed_lattice.isOpen_compl (isPreconnected_compl_lattice L) hODE halg hΘ w hw_inj hwU hwK
  omega

/-- Schneider's transcendence theorem for linear combinations of periods and quasi-periods. -/
theorem schneider_quasi_period_linear_form_of_package :
    ∀ (ζ : PeriodPair → ℂ → ℂ) (η₁ η₂ : PeriodPair → ℂ), ZetaQuasiPeriodPackage ζ η₁ η₂ →
      ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ →
        ∀ (m n : ℤ), (m ≠ 0 ∨ n ≠ 0) →
          ∀ α β : ℂ, IsAlgebraic ℚ α → IsAlgebraic ℚ β → (α ≠ 0 ∨ β ≠ 0) →
            Transcendental ℚ (α * ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) + β * ((m : ℂ) * η₁ L + (n : ℂ) * η₂ L)) := by
  intro ζ η₁ η₂ hpkg L hg₂ hg₃ m n hmn α β hα hβ hαβ halg
  obtain ⟨k, m', n', hm_eq, hn_eq, hodd⟩ := exists_odd_pair_of_ne_zero (m.natAbs + n.natAbs) m n rfl hmn
  let ω' : ℂ := (m' : ℂ) * L.ω₁ + (n' : ℂ) * L.ω₂
  let η' : ℂ := (m' : ℂ) * η₁ L + (n' : ℂ) * η₂ L
  let γ : ℂ := α * ω' + β * η'
  have hpow2_ne : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
  have hpow2_alg : IsAlgebraic ℚ ((2 : ℂ) ^ k) := (isAlgebraic_natCast 2).pow k
  have hlin_eq : α * ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) + β * ((m : ℂ) * η₁ L + (n : ℂ) * η₂ L) =
      (2 : ℂ) ^ k * γ := by
    have hmC : (m : ℂ) = (2 : ℂ) ^ k * (m' : ℂ) := by exact_mod_cast hm_eq
    have hnC : (n : ℂ) = (2 : ℂ) ^ k * (n' : ℂ) := by exact_mod_cast hn_eq
    rw [hmC, hnC]; dsimp [γ, ω', η']; ring
  have hγ_alg : IsAlgebraic ℚ γ := by
    have hmul : γ = (α * ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) + β * ((m : ℂ) * η₁ L + (n : ℂ) * η₂ L)) *
        ((2 : ℂ) ^ k)⁻¹ := by rw [hlin_eq]; field_simp [hpow2_ne]
    rw [hmul]
    exact halg.mul hpow2_alg.inv
  have hω'_mem : ω' ∈ L.lattice := int_comb_mem_lattice L m' n'
  have hhalf_not : ω' / 2 ∉ L.lattice := half_int_comb_notMem_lattice L hodd
  have hhalf_ne : ω' / 2 ≠ 0 := fun h0 => hhalf_not (by rw [h0]; exact L.lattice.zero_mem)
  have hphalf_alg : IsAlgebraic ℚ (PeriodPair.weierstrassP L (ω' / 2)) :=
    isAlgebraic_of_weierstrass_cubic hg₂ hg₃ (half_cubic L hω'_mem hhalf_not)
  let G : Set ℂ := {L.g₂, α, β, γ, PeriodPair.weierstrassP L (ω' / 2)}
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ G
  have hfin : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin fun x hx => by
      simp only [G, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      exacts [hg₂.isIntegral, hα.isIntegral, hβ.isIntegral, hγ_alg.isIntegral, hphalf_alg.isIntegral]
  have : FiniteDimensional ℚ K := hfin
  have hg₂K : L.g₂ ∈ K := IntermediateField.subset_adjoin ℚ G (by simp [G])
  have hαK : α ∈ K := IntermediateField.subset_adjoin ℚ G (by simp [G])
  have hβK : β ∈ K := IntermediateField.subset_adjoin ℚ G (by simp [G])
  have hγK : γ ∈ K := IntermediateField.subset_adjoin ℚ G (by simp [G])
  have hpK : PeriodPair.weierstrassP L (ω' / 2) ∈ K :=
    IntermediateField.subset_adjoin ℚ G (by simp [G])
  let seq : ℕ → ℂ := fun r => ((2 * r + 1 : ℕ) : ℂ) * (ω' / 2)
  have hseq_inj : Function.Injective seq := by
    intro a b hab
    have h' : 2 * a + 1 = 2 * b + 1 := by exact_mod_cast (mul_right_cancel₀ hhalf_ne hab)
    omega
  have hl : ∀ r : ℕ, (((r : ℤ) * m' : ℤ) : ℂ) * L.ω₁ + (((r : ℤ) * n' : ℤ) : ℂ) * L.ω₂ ∈ L.lattice :=
    fun r => int_comb_mem_lattice L ((r : ℤ) * m') ((r : ℤ) * n')
  have hseq_split : ∀ r : ℕ,
      seq r = ω' / 2 + ((((r : ℤ) * m' : ℤ) : ℂ) * L.ω₁ + (((r : ℤ) * n' : ℤ) : ℂ) * L.ω₂) := by
    intro r; dsimp [seq, ω']; push_cast; ring
  have hseq_not : ∀ r : ℕ, seq r ∉ L.lattice := fun r hm =>
    hhalf_not (by rw [hseq_split r] at hm; simpa using L.lattice.sub_mem hm (hl r))
  have hseq_P : ∀ r : ℕ, PeriodPair.weierstrassP L (seq r) ∈ K := fun r => by
    rw [hseq_split r, L.weierstrassP_add_coe (ω' / 2) ⟨_, hl r⟩]; exact hpK
  have hseq_P' : ∀ r : ℕ, PeriodPair.derivWeierstrassP L (seq r) ∈ K := fun r => by
    rw [hseq_split r, L.derivWeierstrassP_add_coe (ω' / 2) ⟨_, hl r⟩, derivWeierstrassP_half L hω'_mem]
    exact K.zero_mem
  have hzeta_half : ζ L (ω' / 2) = η' / 2 := zeta_half_period hpkg L m' n' hhalf_not
  have hseq_lin : ∀ r : ℕ, α * seq r + β * ζ L (seq r) ∈ K := by
    intro r
    have hzc := zeta_add_int_comb hpkg L ((r : ℤ) * m') ((r : ℤ) * n') hhalf_not
    rw [← hseq_split r, hzeta_half] at hzc
    have heq : α * seq r + β * ζ L (seq r) = ((2 * r + 1 : ℕ) : ℂ) * (γ / 2) := by
      rw [hzc]; dsimp [seq, γ, ω', η']; push_cast; ring
    rw [heq]
    exact K.mul_mem (natCast_mem K (2 * r + 1)) (K.div_mem hγK (by simp))
  exact schneider_lang_zeta_contra hpkg L α β hαβ K hg₂K hαK hβK seq hseq_inj hseq_not hseq_P hseq_P' hseq_lin

/-- Transcendence of second-kind elliptic integrals `α * u + β * ζ(u)` when `℘(u)` is algebraic and `u` is non-torsion. -/
theorem schneider_second_kind_transcendental_of_package :
    ∀ (ζ : PeriodPair → ℂ → ℂ) (η₁ η₂ : PeriodPair → ℂ), ZetaQuasiPeriodPackage ζ η₁ η₂ →
      ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ →
        ∀ u : ℂ, (∀ m : ℕ, 1 ≤ m → (m : ℂ) * u ∉ L.lattice) →
          IsAlgebraic ℚ (PeriodPair.weierstrassP L u) →
          ∀ α β : ℂ, IsAlgebraic ℚ α → IsAlgebraic ℚ β → (α ≠ 0 ∨ β ≠ 0) →
            Transcendental ℚ (α * u + β * ζ L u) := by
  intro ζ η₁ η₂ hpkg L hg₂ hg₃ u hnot hpu α β hα hβ hαβ halg
  have hu_not : u ∉ L.lattice := by simpa using hnot 1 le_rfl
  have hu_ne : u ≠ 0 := fun h0 => hu_not (by rw [h0]; exact L.lattice.zero_mem)
  have h2u_not : (2 : ℂ) * u ∉ L.lattice := by simpa using hnot 2 (by norm_num)
  have hq_alg : IsAlgebraic ℚ (PeriodPair.derivWeierstrassP L u) :=
    isAlgebraic_derivWeierstrassP_of_isAlgebraic L hg₂ hg₃ u hu_not hpu
  let G : Set ℂ :=
    {L.g₂, α, β, PeriodPair.weierstrassP L u, PeriodPair.derivWeierstrassP L u, α * u + β * ζ L u}
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ G
  have hfin : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin fun x hx => by
      simp only [G, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hg₂.isIntegral, hα.isIntegral, hβ.isIntegral, hpu.isIntegral, hq_alg.isIntegral,
        halg.isIntegral]
  have : FiniteDimensional ℚ K := hfin
  have hg₂K : L.g₂ ∈ K := IntermediateField.subset_adjoin ℚ G (by simp [G])
  have hαK : α ∈ K := IntermediateField.subset_adjoin ℚ G (by simp [G])
  have hβK : β ∈ K := IntermediateField.subset_adjoin ℚ G (by simp [G])
  have hpK : PeriodPair.weierstrassP L u ∈ K := IntermediateField.subset_adjoin ℚ G (by simp [G])
  have hqK : PeriodPair.derivWeierstrassP L u ∈ K := IntermediateField.subset_adjoin ℚ G (by simp [G])
  have hlinK : α * u + β * ζ L u ∈ K := IntermediateField.subset_adjoin ℚ G (by simp [G])
  have hP_mem := weierstrassP_nat_mul_mem L K u hg₂K hpK hqK hnot
  obtain ⟨hzeta_add, hzeta_dup⟩ := zeta_add_and_two_mul_of_package ζ η₁ η₂ hpkg L
  have hlin_mem : ∀ k : ℕ, 1 ≤ k → α * ((k : ℂ) * u) + β * ζ L ((k : ℂ) * u) ∈ K := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simpa using hlinK
    | succ k hk ih =>
      have h2 : (2 : ℂ) ∈ K := by simp
      have h6 : (6 : ℂ) ∈ K := by simp
      rcases Nat.eq_or_lt_of_le hk with rfl | hk2
      · have hdup := hzeta_dup u hu_not h2u_not
        have harg2 : ((1 + 1 : ℕ) : ℂ) * u = (2 : ℂ) * u := by push_cast; ring
        have heq : α * (((1 + 1 : ℕ) : ℂ) * u) + β * ζ L (((1 + 1 : ℕ) : ℂ) * u) =
            2 * (α * u + β * ζ L u) +
              β * ((6 * PeriodPair.weierstrassP L u ^ 2 - L.g₂ / 2) /
                (2 * PeriodPair.derivWeierstrassP L u)) := by
          rw [harg2, hdup]; ring
        rw [heq]
        exact K.add_mem (K.mul_mem h2 hlinK)
          (K.mul_mem hβK (K.div_mem (K.sub_mem (K.mul_mem h6 (K.pow_mem hpK 2)) (K.div_mem hg₂K h2))
            (K.mul_mem h2 hqK)))
      · have hku : (k : ℂ) * u ∉ L.lattice := hnot k hk
        have hku1 : (k : ℂ) * u + u ∉ L.lattice := by
          have := hnot (k + 1) (by omega)
          rwa [show ((k + 1 : ℕ) : ℂ) * u = (k : ℂ) * u + u by push_cast; ring] at this
        have hkusub : (k : ℂ) * u - u ∉ L.lattice := by
          have := hnot (k - 1) (by omega)
          rwa [show ((k - 1 : ℕ) : ℂ) * u = (k : ℂ) * u - u by
            rw [Nat.cast_sub (by omega)]; push_cast; ring] at this
        have hadd := hzeta_add ((k : ℂ) * u) u hku hu_not hku1 hkusub
        obtain ⟨hPk, hQk⟩ := hP_mem k hk
        have harg : ((k + 1 : ℕ) : ℂ) * u = (k : ℂ) * u + u := by push_cast; ring
        have heq : α * (((k + 1 : ℕ) : ℂ) * u) + β * ζ L (((k + 1 : ℕ) : ℂ) * u) =
            (α * ((k : ℂ) * u) + β * ζ L ((k : ℂ) * u)) + (α * u + β * ζ L u) +
              β * (((PeriodPair.derivWeierstrassP L ((k : ℂ) * u) - PeriodPair.derivWeierstrassP L u) /
                (PeriodPair.weierstrassP L ((k : ℂ) * u) - PeriodPair.weierstrassP L u)) / 2) := by
          rw [harg, hadd]; ring
        rw [heq]
        exact K.add_mem (K.add_mem ih hlinK)
          (K.mul_mem hβK (K.div_mem (K.div_mem (K.sub_mem hQk hqK) (K.sub_mem hPk hpK)) h2))
  let seq : ℕ → ℂ := fun r => ((r + 1 : ℕ) : ℂ) * u
  have hseq_inj : Function.Injective seq := by
    intro a b hab
    have h' : a + 1 = b + 1 := by exact_mod_cast (mul_right_cancel₀ hu_ne hab)
    omega
  exact schneider_lang_zeta_contra hpkg L α β hαβ K hg₂K hαK hβK seq hseq_inj
    (fun r => hnot (r + 1) (by omega))
    (fun r => (hP_mem (r + 1) (by omega)).1)
    (fun r => (hP_mem (r + 1) (by omega)).2)
    (fun r => hlin_mem (r + 1) (by omega))

/-- The function `weierstrassZeta` with the quasi-periods `weierstrassEta1` and `weierstrassEta2`
satisfies `ZetaQuasiPeriodPackage`. -/
theorem zetaQuasiPeriodPackage_weierstrassZeta :
    ZetaQuasiPeriodPackage weierstrassZeta weierstrassEta1 weierstrassEta2 := fun L =>
  ⟨fun z hz => hasDerivAt_weierstrassZeta L z hz, weierstrassZeta_neg L,
    weierstrassZeta_sub_inv_tendsto_zero L, fun z hz => weierstrassZeta_add_omega1 L z hz,
    fun z hz => weierstrassZeta_add_omega2 L z hz, legendre_det_ne_zero L,
    ellipticZetaPsi L, differentiable_ellipticZetaPsi L,
    fun z hz => ellipticZetaPsi_of_notMem_lattice L z hz, ellipticZetaPsi_growth L⟩

/-- Quasi-periodicity of `weierstrassZeta L` under every lattice translation `m * ω₁ + n * ω₂`. -/
theorem weierstrassZeta_add_int_comb :
    ∀ (L : PeriodPair) (m n : ℤ) (z : ℂ), z ∉ L.lattice →
      weierstrassZeta L (z + ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂)) =
        weierstrassZeta L z + ((m : ℂ) * weierstrassEta1 L + (n : ℂ) * weierstrassEta2 L) :=
  fun L m n _ hz => zeta_add_int_comb zetaQuasiPeriodPackage_weierstrassZeta L m n hz

/-- Value of `weierstrassZeta L` at a half period `(m * ω₁ + n * ω₂) / 2` off the lattice. -/
theorem weierstrassZeta_half_period (L : PeriodPair) (m n : ℤ)
    (hnot : ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) / 2 ∉ L.lattice) :
    weierstrassZeta L (((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) / 2) =
      ((m : ℂ) * weierstrassEta1 L + (n : ℂ) * weierstrassEta2 L) / 2 :=
  zeta_half_period zetaQuasiPeriodPackage_weierstrassZeta L m n hnot

/-- Addition formula for the Weierstrass zeta function. -/
theorem weierstrassZeta_add :
    ∀ (L : PeriodPair) (z w : ℂ), z ∉ L.lattice → w ∉ L.lattice → z + w ∉ L.lattice → z - w ∉ L.lattice →
      weierstrassZeta L (z + w) = weierstrassZeta L z + weierstrassZeta L w +
        ((PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L w) /
          (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L w)) / 2 :=
  fun L => (zeta_add_and_two_mul_of_package _ _ _ zetaQuasiPeriodPackage_weierstrassZeta L).1

/-- Duplication formula for the Weierstrass zeta function. -/
theorem weierstrassZeta_two_mul :
    ∀ (L : PeriodPair) (w : ℂ), w ∉ L.lattice → (2 : ℂ) * w ∉ L.lattice →
      weierstrassZeta L ((2 : ℂ) * w) = 2 * weierstrassZeta L w +
        (6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2) / (2 * PeriodPair.derivWeierstrassP L w) :=
  fun L => (zeta_add_and_two_mul_of_package _ _ _ zetaQuasiPeriodPackage_weierstrassZeta L).2

/-- Algebraic independence over `ℂ` of `℘ z` and `α * z + β * weierstrassZeta L z` for
`(α, β) ≠ (0, 0)`. -/
theorem weierstrassP_zeta_linear_alg_indep :
    ∀ (L : PeriodPair) (α β : ℂ), (α ≠ 0 ∨ β ≠ 0) → ∀ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 →
      ∃ z : ℂ, z ∉ L.lattice ∧ MvPolynomial.eval (fun j : Fin 2 =>
        if j = 0 then PeriodPair.weierstrassP L z else α * z + β * weierstrassZeta L z) P ≠ 0 :=
  weierstrassP_zeta_linear_alg_indep_of_package _ _ _ zetaQuasiPeriodPackage_weierstrassZeta

/-- Schneider's theorem on periods and quasi-periods: for a period pair with algebraic invariants, a
nonzero period `ω = m * ω₁ + n * ω₂` with quasi-period `η = m * η₁ + n * η₂`, and algebraic
`(α, β) ≠ (0, 0)`, the number `α * ω + β * η` is transcendental. -/
theorem schneider_quasi_period_linear_form :
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → ∀ (m n : ℤ), (m ≠ 0 ∨ n ≠ 0) →
      ∀ α β : ℂ, IsAlgebraic ℚ α → IsAlgebraic ℚ β → (α ≠ 0 ∨ β ≠ 0) →
        Transcendental ℚ (α * ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) +
          β * ((m : ℂ) * weierstrassEta1 L + (n : ℂ) * weierstrassEta2 L)) :=
  schneider_quasi_period_linear_form_of_package _ _ _ zetaQuasiPeriodPackage_weierstrassZeta

/-- Schneider's theorem on elliptic integrals of the second kind: at a non-torsion point `u` with
`℘ u` algebraic, `α * u + β * weierstrassZeta L u` is transcendental for algebraic `(α, β) ≠ (0, 0)`. -/
theorem schneider_second_kind_transcendental :
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ →
      ∀ u : ℂ, (∀ m : ℕ, 1 ≤ m → (m : ℂ) * u ∉ L.lattice) →
        IsAlgebraic ℚ (PeriodPair.weierstrassP L u) →
        ∀ α β : ℂ, IsAlgebraic ℚ α → IsAlgebraic ℚ β → (α ≠ 0 ∨ β ≠ 0) →
          Transcendental ℚ (α * u + β * weierstrassZeta L u) :=
  schneider_second_kind_transcendental_of_package _ _ _ zetaQuasiPeriodPackage_weierstrassZeta

/-- The quasi-period `η₁` of a period pair with algebraic invariants is transcendental. -/
theorem transcendental_weierstrassEta1 :
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → Transcendental ℚ (weierstrassEta1 L) := by
  intro L h2 h3
  have h := schneider_quasi_period_linear_form L h2 h3 1 0 (Or.inl one_ne_zero) 0 1
    (isAlgebraic_zero) (isAlgebraic_one) (Or.inr one_ne_zero)
  simpa using h

/-- The quasi-period `η₂` of a period pair with algebraic invariants is transcendental. -/
theorem transcendental_weierstrassEta2 :
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → Transcendental ℚ (weierstrassEta2 L) := by
  intro L h2 h3
  have h := schneider_quasi_period_linear_form L h2 h3 0 1 (Or.inr one_ne_zero) 0 1
    (isAlgebraic_zero) (isAlgebraic_one) (Or.inr one_ne_zero)
  simpa using h

/-- The quotient `η₁ / ω₁` of a period pair with algebraic invariants is transcendental. -/
theorem transcendental_weierstrassEta1_div_omega1 :
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ →
      Transcendental ℚ (weierstrassEta1 L / L.ω₁) := by
  intro L h2 h3 halg
  have h := schneider_quasi_period_linear_form L h2 h3 1 0 (Or.inl one_ne_zero)
    (-(weierstrassEta1 L / L.ω₁)) 1 halg.neg isAlgebraic_one (Or.inr one_ne_zero)
  refine h ?_
  have h0 : -(weierstrassEta1 L / L.ω₁) * (((1 : ℤ) : ℂ) * L.ω₁ + ((0 : ℤ) : ℂ) * L.ω₂) +
      1 * (((1 : ℤ) : ℂ) * weierstrassEta1 L + ((0 : ℤ) : ℂ) * weierstrassEta2 L) = 0 := by
    have hω : L.ω₁ ≠ 0 := omega1_ne_zero L
    push_cast
    field_simp
    ring
  rw [h0]
  exact isAlgebraic_zero

/-- The quotient `η₂ / ω₂` of a period pair with algebraic invariants is transcendental. -/
theorem transcendental_weierstrassEta2_div_omega2 :
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ →
      Transcendental ℚ (weierstrassEta2 L / L.ω₂) := by
  intro L h2 h3 halg
  have h := schneider_quasi_period_linear_form L h2 h3 0 1 (Or.inr one_ne_zero)
    (-(weierstrassEta2 L / L.ω₂)) 1 halg.neg isAlgebraic_one (Or.inr one_ne_zero)
  refine h ?_
  have h0 : -(weierstrassEta2 L / L.ω₂) * (((0 : ℤ) : ℂ) * L.ω₁ + ((1 : ℤ) : ℂ) * L.ω₂) +
      1 * (((0 : ℤ) : ℂ) * weierstrassEta1 L + ((1 : ℤ) : ℂ) * weierstrassEta2 L) = 0 := by
    have hω : L.ω₂ ≠ 0 := omega2_ne_zero L
    push_cast
    field_simp
    ring
  rw [h0]
  exact isAlgebraic_zero

/-- Non-vacuity: some period pair with algebraic invariants has both quasi-periods transcendental. -/
theorem exists_periodPair_transcendental_quasi_periods :
    ∃ L : PeriodPair, IsAlgebraic ℚ L.g₂ ∧ IsAlgebraic ℚ L.g₃ ∧
      Transcendental ℚ (weierstrassEta1 L) ∧ Transcendental ℚ (weierstrassEta2 L) := by
  obtain ⟨L, hg₂, hg₃, -⟩ := exists_periodPair_algebraic_invariants_transcendental_periods
  exact ⟨L, hg₂, hg₃, transcendental_weierstrassEta1 L hg₂ hg₃,
    transcendental_weierstrassEta2 L hg₂ hg₃⟩

/-- At a non-torsion point `u` with `℘ u` algebraic, on a period pair with algebraic invariants,
`weierstrassZeta L u` is transcendental. -/
theorem transcendental_weierstrassZeta_of_nonTorsion :
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ →
      ∀ u : ℂ, (∀ m : ℕ, 1 ≤ m → (m : ℂ) * u ∉ L.lattice) →
        IsAlgebraic ℚ (PeriodPair.weierstrassP L u) →
        Transcendental ℚ (weierstrassZeta L u) := by
  intro L hg₂ hg₃ u hnot hpu
  simpa using schneider_second_kind_transcendental L hg₂ hg₃ u hnot hpu
    0 1 isAlgebraic_zero isAlgebraic_one (Or.inr one_ne_zero)

/-- O3 control: `g₂` must be algebraic. On the square lattice `g₃ = 0` is algebraic and the period
`ω₁ = 1` is algebraic. -/
theorem o3_quasi_period_linear_form_needs_isAlgebraic_g2 :
    ¬ (∀ L : PeriodPair, IsAlgebraic ℚ L.g₃ → ∀ (m n : ℤ), (m ≠ 0 ∨ n ≠ 0) →
      ∀ α β : ℂ, IsAlgebraic ℚ α → IsAlgebraic ℚ β → (α ≠ 0 ∨ β ≠ 0) →
        Transcendental ℚ (α * ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) +
          β * ((m : ℂ) * weierstrassEta1 L + (n : ℂ) * weierstrassEta2 L))) := by
  intro h
  refine h squarePeriodPair (by rw [squarePeriodPair_g3_eq_zero]; exact isAlgebraic_zero) 1 0
    (Or.inl one_ne_zero) 1 0 isAlgebraic_one isAlgebraic_zero (Or.inl one_ne_zero) ?_
  have hω₁ : squarePeriodPair.ω₁ = 1 := rfl
  have h0 : (1 : ℂ) * (((1 : ℤ) : ℂ) * squarePeriodPair.ω₁ + ((0 : ℤ) : ℂ) * squarePeriodPair.ω₂) +
      0 * (((1 : ℤ) : ℂ) * weierstrassEta1 squarePeriodPair +
        ((0 : ℤ) : ℂ) * weierstrassEta2 squarePeriodPair) = 1 := by
    rw [hω₁]
    push_cast
    ring
  rw [h0]
  exact isAlgebraic_one

/-- O3 control: `g₃` must be algebraic. On the hexagonal lattice `g₂ = 0` is algebraic and the period
`ω₁ = 1` is algebraic. -/
theorem o3_quasi_period_linear_form_needs_isAlgebraic_g3 :
    ¬ (∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → ∀ (m n : ℤ), (m ≠ 0 ∨ n ≠ 0) →
      ∀ α β : ℂ, IsAlgebraic ℚ α → IsAlgebraic ℚ β → (α ≠ 0 ∨ β ≠ 0) →
        Transcendental ℚ (α * ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) +
          β * ((m : ℂ) * weierstrassEta1 L + (n : ℂ) * weierstrassEta2 L))) := by
  intro h
  refine h hexagonalPeriodPair (by rw [hexagonalPeriodPair_g2_eq_zero]; exact isAlgebraic_zero) 1 0
    (Or.inl one_ne_zero) 1 0 isAlgebraic_one isAlgebraic_zero (Or.inl one_ne_zero) ?_
  have hω₁ : hexagonalPeriodPair.ω₁ = 1 := rfl
  have h0 : (1 : ℂ) * (((1 : ℤ) : ℂ) * hexagonalPeriodPair.ω₁ +
      ((0 : ℤ) : ℂ) * hexagonalPeriodPair.ω₂) +
      0 * (((1 : ℤ) : ℂ) * weierstrassEta1 hexagonalPeriodPair +
        ((0 : ℤ) : ℂ) * weierstrassEta2 hexagonalPeriodPair) = 1 := by
    rw [hω₁]
    push_cast
    ring
  rw [h0]
  exact isAlgebraic_one

/-- O3 control: the coefficient `α` must be algebraic. With `α = -η₁ / ω₁` and `β = 1` the linear form
at the period `ω₁` vanishes. -/
theorem o3_quasi_period_linear_form_needs_isAlgebraic_alpha :
    ¬ (∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → ∀ (m n : ℤ), (m ≠ 0 ∨ n ≠ 0) →
      ∀ α β : ℂ, IsAlgebraic ℚ β → (α ≠ 0 ∨ β ≠ 0) →
        Transcendental ℚ (α * ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) +
          β * ((m : ℂ) * weierstrassEta1 L + (n : ℂ) * weierstrassEta2 L))) := by
  intro h
  obtain ⟨L, h2, h3, -⟩ := exists_periodPair_algebraic_invariants_transcendental_periods
  refine h L h2 h3 1 0 (Or.inl one_ne_zero) (-(weierstrassEta1 L / L.ω₁)) 1 isAlgebraic_one
    (Or.inr one_ne_zero) ?_
  have h0 : -(weierstrassEta1 L / L.ω₁) * (((1 : ℤ) : ℂ) * L.ω₁ + ((0 : ℤ) : ℂ) * L.ω₂) +
      1 * (((1 : ℤ) : ℂ) * weierstrassEta1 L + ((0 : ℤ) : ℂ) * weierstrassEta2 L) = 0 := by
    have hω : L.ω₁ ≠ 0 := omega1_ne_zero L
    push_cast
    field_simp
    ring
  rw [h0]
  exact isAlgebraic_zero

/-- O3 control: the coefficient `β` must be algebraic. With `α = 1` and `β = -ω₁ / η₁` the linear form
at the period `ω₁` vanishes (`η₁ ≠ 0` because `η₁` is transcendental). -/
theorem o3_quasi_period_linear_form_needs_isAlgebraic_beta :
    ¬ (∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → ∀ (m n : ℤ), (m ≠ 0 ∨ n ≠ 0) →
      ∀ α β : ℂ, IsAlgebraic ℚ α → (α ≠ 0 ∨ β ≠ 0) →
        Transcendental ℚ (α * ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) +
          β * ((m : ℂ) * weierstrassEta1 L + (n : ℂ) * weierstrassEta2 L))) := by
  intro h
  obtain ⟨L, h2, h3, -⟩ := exists_periodPair_algebraic_invariants_transcendental_periods
  have hη : weierstrassEta1 L ≠ 0 := fun h0 =>
    transcendental_weierstrassEta1 L h2 h3 (h0 ▸ isAlgebraic_zero)
  refine h L h2 h3 1 0 (Or.inl one_ne_zero) 1 (-(L.ω₁ / weierstrassEta1 L)) isAlgebraic_one
    (Or.inl one_ne_zero) ?_
  have h0 : 1 * (((1 : ℤ) : ℂ) * L.ω₁ + ((0 : ℤ) : ℂ) * L.ω₂) +
      -(L.ω₁ / weierstrassEta1 L) * (((1 : ℤ) : ℂ) * weierstrassEta1 L +
        ((0 : ℤ) : ℂ) * weierstrassEta2 L) = 0 := by
    push_cast
    field_simp
    ring
  rw [h0]
  exact isAlgebraic_zero

/-- O3 control: the coefficients must not both vanish. -/
theorem o3_quasi_period_linear_form_needs_nonzero_coeffs :
    ¬ (∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → ∀ (m n : ℤ), (m ≠ 0 ∨ n ≠ 0) →
      ∀ α β : ℂ, IsAlgebraic ℚ α → IsAlgebraic ℚ β →
        Transcendental ℚ (α * ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) +
          β * ((m : ℂ) * weierstrassEta1 L + (n : ℂ) * weierstrassEta2 L))) := by
  intro h
  obtain ⟨L, h2, h3, -⟩ := exists_periodPair_algebraic_invariants_transcendental_periods
  refine h L h2 h3 1 0 (Or.inl one_ne_zero) 0 0 isAlgebraic_zero isAlgebraic_zero ?_
  rw [zero_mul, zero_mul, add_zero]
  exact isAlgebraic_zero

/-- O3 control: the period must be nonzero. With `m = n = 0` the linear form vanishes. -/
theorem o3_quasi_period_linear_form_needs_nonzero_period :
    ¬ (∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → ∀ (m n : ℤ),
      ∀ α β : ℂ, IsAlgebraic ℚ α → IsAlgebraic ℚ β → (α ≠ 0 ∨ β ≠ 0) →
        Transcendental ℚ (α * ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) +
          β * ((m : ℂ) * weierstrassEta1 L + (n : ℂ) * weierstrassEta2 L))) := by
  intro h
  obtain ⟨L, h2, h3, -⟩ := exists_periodPair_algebraic_invariants_transcendental_periods
  refine h L h2 h3 0 0 1 1 isAlgebraic_one isAlgebraic_one (Or.inl one_ne_zero) ?_
  have h0 : (1 : ℂ) * (((0 : ℤ) : ℂ) * L.ω₁ + ((0 : ℤ) : ℂ) * L.ω₂) +
      1 * (((0 : ℤ) : ℂ) * weierstrassEta1 L + ((0 : ℤ) : ℂ) * weierstrassEta2 L) = 0 := by
    push_cast
    ring
  rw [h0]
  exact isAlgebraic_zero

/-- O3 control: in `schneider_second_kind_transcendental` the value `℘ u` must be algebraic. On a
period pair with algebraic invariants and transcendental periods the point `u = 1` is not a torsion
point, and `1 * u + 0 * weierstrassZeta L u = 1`. -/
theorem o3_second_kind_needs_isAlgebraic_weierstrassP :
    ¬ (∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ →
        ∀ u : ℂ, (∀ m : ℕ, 1 ≤ m → (m : ℂ) * u ∉ L.lattice) →
          ∀ α β : ℂ, IsAlgebraic ℚ α → IsAlgebraic ℚ β → (α ≠ 0 ∨ β ≠ 0) →
            Transcendental ℚ (α * u + β * weierstrassZeta L u)) := by
  intro h
  obtain ⟨L, hg₂, hg₃, htr⟩ := exists_periodPair_algebraic_invariants_transcendental_periods
  have hnot : ∀ m : ℕ, 1 ≤ m → (m : ℂ) * (1 : ℂ) ∉ L.lattice := by
    intro m hm hmem
    rw [mul_one] at hmem
    exact htr (m : ℂ) hmem (Nat.cast_ne_zero.mpr (by omega)) (isAlgebraic_natCast m)
  have h1 := h L hg₂ hg₃ 1 hnot 1 0 isAlgebraic_one isAlgebraic_zero (Or.inl one_ne_zero)
  rw [mul_one, zero_mul, add_zero] at h1
  exact h1 isAlgebraic_one

end PiTower.Round8SchneiderQuasiPeriodsAndZeta
