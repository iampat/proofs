import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PiTower.Verified.Round8SchneiderEllipticFoundation
import PiTower.Verified.Round8WeierstrassDifferentialRing
import PiTower.Verified.Round8SchneiderJetArithmetic
import PiTower.Verified.SchneiderEngine
import PiTower.Verified.Round8SchneiderTauExtrapolation

/-
# Schneider Tau Jet Arithmetic (`℘(w)` and `℘(τ * w)` at `ω₁ / 2`)

Formalizes the Leibniz-differential-ring expansion for products `℘(w)^i * ℘(τ * w)^j`,
the Siegel auxiliary polynomial construction at the single half-period `w = ω₁ / 2`
with `τ = ω₂ / ω₁` algebraic, uniform `tauE0` coefficient bounds and `tauE1` Liouville
alternatives, and O3 necessity controls.
-/

namespace PiTower.Round8SchneiderTauJetArithmetic

open scoped NumberField
open Complex Filter Topology
open PiTower.Round8SchneiderEllipticFoundation
  (omega1_ne_zero derivWeierstrassP_half_omega1 isAlgebraic_weierstrassP_half_omega1)
open PiTower.Round8WeierstrassDifferentialRing
  (weierDZ weierPt hasDerivAt_aeval_weierPt iteratedDeriv_aeval_weierPt
   weierDZ_iterate_weight_bound weierDZ_iterate_l1_norm_le)
open PiTower.Round8SchneiderJetArithmetic
  (iteratedDeriv_const_mul_analyticOnNhd iteratedDeriv_finset_sum_analyticOnNhd
   mon2 mon2_0 mon2_1 polyFromGrid polyFromGrid_coeff polyFromGrid_support_bounds
   polyFromGrid_sum_support isAlgebraic_div_two
   evalScaledInt evalScaledInt_map evalScaledInt_house_le)
open PiTower.SchneiderEngine
  (exists_pos_nat_mul_isIntegral one_le_norm_algebraNorm_of_ne_zero exists_siegel_const_numberField)
open PiTower.Round8SchneiderTauExtrapolation (tauEval)

/-- Coefficient budget of the auxiliary polynomial: `C ^ (n + M) * (n + M) ^ M`. -/
def tauE0 (C : ℝ) (n M : ℕ) : ℝ := C ^ (n + M) * ((n + M : ℕ) : ℝ) ^ M

/-- Size budget of the `t`-th jet at `ω₁ / 2`: `C ^ (n + t) * tauE0 C n M * (n + t) ^ t`. -/
def tauE1 (C : ℝ) (n M t : ℕ) : ℝ := C ^ (n + t) * tauE0 C n M * ((n + t : ℕ) : ℝ) ^ t

/-- Jet arithmetic for `tauEval` at `ω₁ / 2` when `g₂`, `g₃` and `ω₂ / ω₁` are algebraic: a nonzero
polynomial with `M` vanishing jets, bounded coefficients, and a Liouville alternative for every jet. -/
def SchneiderTauJetArithmetic : Prop := ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → IsAlgebraic ℚ (L.ω₂ / L.ω₁) → ∃ (d : ℕ) (C : ℝ), 1 ≤ d ∧ 1 ≤ C ∧ ∀ n M : ℕ, 1 ≤ M → 2 * M ≤ (n + 1) * (n + 1) → ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧ P.degreeOf 0 ≤ n ∧ P.degreeOf 1 ≤ n ∧ (∑ a ∈ P.support, ‖P.coeff a‖) ≤ tauE0 C n M ∧ (∀ t < M, iteratedDeriv t (tauEval L P) (L.ω₁ / 2) = 0) ∧ ∀ t : ℕ, iteratedDeriv t (tauEval L P) (L.ω₁ / 2) = 0 ∨ 1 ≤ ‖iteratedDeriv t (tauEval L P) (L.ω₁ / 2)‖ * tauE1 C n M t ^ d

section DifferentialIdentity

lemma iteratedDeriv_aeval_weierPt_comp_const_mul
    (L : PeriodPair) (c : ℂ) (Q : MvPolynomial (Fin 4) ℤ) (k : ℕ) (z : ℂ)
    (hz : c * z ∉ L.lattice) :
    iteratedDeriv k (fun u => MvPolynomial.aeval (weierPt L (c * u)) Q) z =
      c ^ k * MvPolynomial.aeval (weierPt L (c * z)) (weierDZ^[k] Q) := by
  induction k generalizing z with
  | zero =>
    simp
  | succ k ih =>
    have hopen : IsOpen {u : ℂ | c * u ∉ L.lattice} :=
      L.isClosed_lattice.isOpen_compl.preimage (continuous_const.mul continuous_id)
    have hev : iteratedDeriv k (fun u => MvPolynomial.aeval (weierPt L (c * u)) Q) =ᶠ[𝓝 z]
        fun u => c ^ k * MvPolynomial.aeval (weierPt L (c * u)) (weierDZ^[k] Q) := by
      filter_upwards [hopen.mem_nhds hz] with u hu
      exact ih u hu
    rw [iteratedDeriv_succ, Function.iterate_succ_apply', hev.deriv_eq]
    have hlin : HasDerivAt (fun u : ℂ => c * u) c z := by
      simpa using (hasDerivAt_id z).const_mul c
    have hcomp : HasDerivAt (fun u => MvPolynomial.aeval (weierPt L (c * u)) (weierDZ^[k] Q))
        (MvPolynomial.aeval (weierPt L (c * z)) (weierDZ (weierDZ^[k] Q)) * c) z :=
      (hasDerivAt_aeval_weierPt L (weierDZ^[k] Q) hz).comp z hlin
    rw [(hcomp.const_mul (c ^ k)).deriv, pow_succ]
    ring

/-- Leibniz expansion of the jets of `℘ w ^ i * ℘ (τ * w) ^ j` through the differential ring of `℘`. -/
theorem iteratedDeriv_weierstrassP_mul_tau_eq_sum
    (L : PeriodPair) (i j t : ℕ) (w : ℂ)
    (hw1 : w ∉ L.lattice) (hw2 : L.ω₂ / L.ω₁ * w ∉ L.lattice) :
    iteratedDeriv t (fun w => PeriodPair.weierstrassP L w ^ i * PeriodPair.weierstrassP L (L.ω₂ / L.ω₁ * w) ^ j) w =
      ∑ s ∈ Finset.range (t + 1), (t.choose s : ℂ) * (L.ω₂ / L.ω₁) ^ (t - s) *
        MvPolynomial.aeval (weierPt L w) (weierDZ^[s] (MvPolynomial.X 1 ^ i)) *
        MvPolynomial.aeval (weierPt L (L.ω₂ / L.ω₁ * w)) (weierDZ^[t - s] (MvPolynomial.X 1 ^ j)) := by
  let f : ℂ → ℂ := fun u => PeriodPair.weierstrassP L u ^ i
  let g : ℂ → ℂ := fun u => PeriodPair.weierstrassP L (L.ω₂ / L.ω₁ * u) ^ j
  have hf_an : AnalyticAt ℂ f w := (L.analyticOnNhd_weierstrassP w hw1).pow i
  have hg_an : AnalyticAt ℂ g w :=
    ((L.analyticOnNhd_weierstrassP (L.ω₂ / L.ω₁ * w) hw2).fun_comp
      (analyticAt_const.mul analyticAt_id)).pow j
  change iteratedDeriv t (fun u => f u * g u) w = _
  rw [iteratedDeriv_fun_mul (n := t) hf_an.contDiffAt hg_an.contDiffAt]
  have hf_eq : f = fun u =>
      MvPolynomial.aeval (weierPt L u) ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ i) := by
    ext u
    simp [f, weierPt]
  have hg_eq : g = fun u =>
      MvPolynomial.aeval (weierPt L (L.ω₂ / L.ω₁ * u))
        ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ j) := by
    ext u
    simp [g, weierPt]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hf_eq, hg_eq,
    iteratedDeriv_aeval_weierPt L (MvPolynomial.X 1 ^ i) s w hw1,
    iteratedDeriv_aeval_weierPt_comp_const_mul L (L.ω₂ / L.ω₁) (MvPolynomial.X 1 ^ j) (t - s) w hw2]
  ring

lemma iteratedDeriv_tauEval_eq_sum
    (L : PeriodPair) (P : MvPolynomial (Fin 2) ℂ) (t : ℕ) (w : ℂ)
    (hw1 : w ∉ L.lattice) (hw2 : L.ω₂ / L.ω₁ * w ∉ L.lattice) :
    iteratedDeriv t (tauEval L P) w =
      ∑ a ∈ P.support, P.coeff a *
        ∑ s ∈ Finset.range (t + 1), (t.choose s : ℂ) * (L.ω₂ / L.ω₁) ^ (t - s) *
          MvPolynomial.aeval (weierPt L w) (weierDZ^[s] (MvPolynomial.X 1 ^ a 0)) *
          MvPolynomial.aeval (weierPt L (L.ω₂ / L.ω₁ * w)) (weierDZ^[t - s] (MvPolynomial.X 1 ^ a 1)) := by
  let U : Set ℂ := (L.lattice : Set ℂ)ᶜ ∩ {u : ℂ | L.ω₂ / L.ω₁ * u ∉ L.lattice}
  have hU_open : IsOpen U :=
    L.isClosed_lattice.isOpen_compl.inter
      (L.isClosed_lattice.isOpen_compl.preimage (continuous_const.mul continuous_id))
  have hwU : w ∈ U := ⟨hw1, hw2⟩
  let g : (Fin 2 →₀ ℕ) → ℂ → ℂ := fun a u =>
    P.coeff a * (PeriodPair.weierstrassP L u ^ a 0 * PeriodPair.weierstrassP L (L.ω₂ / L.ω₁ * u) ^ a 1)
  have hfun : tauEval L P = fun u => ∑ a ∈ P.support, g a u := by
    ext u
    unfold tauEval
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun a _ => ?_
    have hprod : (∏ i : Fin 2,
        (if i = 0 then PeriodPair.weierstrassP L u else PeriodPair.weierstrassP L (L.ω₂ / L.ω₁ * u)) ^ a i) =
        PeriodPair.weierstrassP L u ^ a 0 * PeriodPair.weierstrassP L (L.ω₂ / L.ω₁ * u) ^ a 1 := by
      rw [Fin.prod_univ_two]
      simp
    rw [hprod]
  have hbase_an : ∀ a : Fin 2 →₀ ℕ,
      AnalyticOnNhd ℂ
        (fun u => PeriodPair.weierstrassP L u ^ a 0 * PeriodPair.weierstrassP L (L.ω₂ / L.ω₁ * u) ^ a 1) U := by
    intro a u hu
    have h1 : AnalyticAt ℂ (fun x => PeriodPair.weierstrassP L x ^ a 0) u :=
      (L.analyticOnNhd_weierstrassP u hu.1).pow (a 0)
    have h2 : AnalyticAt ℂ (fun x => PeriodPair.weierstrassP L (L.ω₂ / L.ω₁ * x) ^ a 1) u :=
      ((L.analyticOnNhd_weierstrassP (L.ω₂ / L.ω₁ * u) hu.2).fun_comp
        (analyticAt_const.mul analyticAt_id)).pow (a 1)
    exact h1.mul h2
  have hg_an : ∀ a ∈ P.support, AnalyticOnNhd ℂ (g a) U := by
    intro a _ u hu
    exact analyticAt_const.mul (hbase_an a u hu)
  rw [hfun, iteratedDeriv_finset_sum_analyticOnNhd hU_open P.support g hg_an t w hwU]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [iteratedDeriv_const_mul_analyticOnNhd hU_open (P.coeff a) (hbase_an a) t w hwU,
    iteratedDeriv_weierstrassP_mul_tau_eq_sum L (a 0) (a 1) t w hw1 hw2]

end DifferentialIdentity

section HalfPeriodAndSupportHelpers

lemma derivWeierstrassP_half_omega2 (L : PeriodPair) :
    PeriodPair.derivWeierstrassP L (L.ω₂ / 2) = 0 := by
  have hper := L.derivWeierstrassP_add_coe (-(L.ω₂ / 2)) ⟨L.ω₂, L.ω₂_mem_lattice⟩
  have hadd : -(L.ω₂ / 2) + L.ω₂ = L.ω₂ / 2 := by ring
  rw [hadd, L.derivWeierstrassP_neg] at hper
  exact CharZero.eq_neg_self_iff.mp hper

lemma weierstrassP_half_omega2_cubic (L : PeriodPair) :
    4 * PeriodPair.weierstrassP L (L.ω₂ / 2) ^ 3 -
      L.g₂ * PeriodPair.weierstrassP L (L.ω₂ / 2) - L.g₃ = 0 := by
  have hsq := L.derivWeierstrassP_sq (L.ω₂ / 2) L.ω₂_div_two_notMem_lattice
  rw [derivWeierstrassP_half_omega2 L, zero_pow (by decide : 2 ≠ 0)] at hsq
  exact hsq.symm

lemma isAlgebraic_weierstrassP_half_omega2 (L : PeriodPair)
    (hg₂ : IsAlgebraic ℚ L.g₂) (hg₃ : IsAlgebraic ℚ L.g₃) :
    IsAlgebraic ℚ (PeriodPair.weierstrassP L (L.ω₂ / 2)) := by
  let qb := algebraicClosure ℚ ℂ
  let g₂_bar : ↥qb := ⟨L.g₂, mem_algebraicClosure_iff.mpr hg₂⟩
  let g₃_bar : ↥qb := ⟨L.g₃, mem_algebraicClosure_iff.mpr hg₃⟩
  let p : Polynomial ↥qb :=
    Polynomial.X ^ 3 - Polynomial.C (g₂_bar / 4) * Polynomial.X - Polynomial.C (g₃_bar / 4)
  have hp_deg : p.natDegree = 3 := by
    have hdeg_lt : (Polynomial.C (g₂_bar / 4) * Polynomial.X + Polynomial.C (g₃_bar / 4)).natDegree <
        (Polynomial.X ^ 3 : Polynomial ↥qb).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      have h1 : (Polynomial.C (g₂_bar / 4) * Polynomial.X).natDegree ≤ 1 := by
        grw [Polynomial.natDegree_mul_le, Polynomial.natDegree_C, Polynomial.natDegree_X]
      have h2 : (Polynomial.C (g₃_bar / 4)).natDegree ≤ 0 := by simp
      exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (by omega)
    have hp_eq : p = Polynomial.X ^ 3 -
        (Polynomial.C (g₂_bar / 4) * Polynomial.X + Polynomial.C (g₃_bar / 4)) := by
      dsimp [p]
      ring
    rw [hp_eq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg_lt, Polynomial.natDegree_X_pow]
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hp_deg
    omega
  have hp_eval : Polynomial.aeval (PeriodPair.weierstrassP L (L.ω₂ / 2)) p = 0 := by
    simp only [p, map_sub, map_pow, Polynomial.aeval_X, map_mul, Polynomial.aeval_C]
    have hg₂_coe : ((algebraMap ↥qb ℂ) (g₂_bar / 4)) = L.g₂ / 4 := by
      change ((g₂_bar / 4 : ↥qb) : ℂ) = L.g₂ / 4
      push_cast
      rfl
    have hg₃_coe : ((algebraMap ↥qb ℂ) (g₃_bar / 4)) = L.g₃ / 4 := by
      change ((g₃_bar / 4 : ↥qb) : ℂ) = L.g₃ / 4
      push_cast
      rfl
    rw [hg₂_coe, hg₃_coe]
    have hcub := weierstrassP_half_omega2_cubic L
    linear_combination hcub / 4
  exact IsAlgebraic.restrictScalars ℚ ⟨p, hp_ne, hp_eval⟩

private lemma weierDZ_iterate_X1_support_bounds (i s : ℕ) (a : Fin 4 →₀ ℕ)
    (ha : a ∈ (weierDZ^[s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ i)).support) :
    a 0 = 0 ∧ a 0 + a 1 + a 2 + a 3 ≤ i + s := by
  have ha' : a ∈ (weierDZ^[s] ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ 0 * MvPolynomial.X 1 ^ i)).support := by
    simpa using ha
  have hbd := weierDZ_iterate_weight_bound 0 i s a ha'
  omega

private lemma weierDZ_iterate_X1_l1_norm_le (i s : ℕ) :
    (∑ a ∈ (weierDZ^[s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ i)).support,
      |((weierDZ^[s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ i)).coeff a : ℝ)|) ≤
      ((6 * i + 3 * s : ℕ) : ℝ) ^ s := by
  have hl1 := weierDZ_iterate_l1_norm_le 0 i s
  simp only [pow_zero, one_mul, zero_add] at hl1
  exact_mod_cast hl1

private lemma aeval_eq_of_support_zero_eq_zero (Q : MvPolynomial (Fin 4) ℤ)
    (p₁ p₂ : Fin 4 → ℂ) (h0 : ∀ a ∈ Q.support, a 0 = 0)
    (h1 : p₁ 1 = p₂ 1) (h2 : p₁ 2 = p₂ 2) (h3 : p₁ 3 = p₂ 3) :
    MvPolynomial.aeval p₁ Q = MvPolynomial.aeval p₂ Q := by
  conv_lhs => rw [Q.as_sum, map_sum]
  conv_rhs => rw [Q.as_sum, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha0 := h0 a ha
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_four, Fin.prod_univ_four, ha0, pow_zero, pow_zero, h1, h2, h3]

private lemma nat_add_one_le_two_pow : ∀ m : ℕ, m + 1 ≤ 2 ^ m
  | 0 => by decide
  | m + 1 => by
    have ih := nat_add_one_le_two_pow m
    rw [pow_succ']
    omega

private lemma one_le_nat_add_pow (a b : ℕ) : (1 : ℝ) ≤ ((a + b : ℕ) : ℝ) ^ b := by
  by_cases hb : b = 0
  · subst hb
    simp
  · refine one_le_pow₀ ?_
    have : 1 ≤ a + b := by omega
    exact_mod_cast this

end HalfPeriodAndSupportHelpers

section MainTheorem

/-- The jet arithmetic statement `SchneiderTauJetArithmetic` holds. -/
theorem schneider_tau_jet_arithmetic : SchneiderTauJetArithmetic := by
  classical
  intro L hg₂ hg₃ hτ
  let τ : ℂ := L.ω₂ / L.ω₁
  let e₁ : ℂ := PeriodPair.weierstrassP L (L.ω₁ / 2)
  let e₂ : ℂ := PeriodPair.weierstrassP L (L.ω₂ / 2)
  let g₂h : ℂ := L.g₂ / 2
  have hτ_half : τ * (L.ω₁ / 2) = L.ω₂ / 2 := by
    have hω₁ : L.ω₁ ≠ 0 := omega1_ne_zero L
    dsimp [τ]
    field_simp
  have he₁_alg : IsAlgebraic ℚ e₁ := isAlgebraic_weierstrassP_half_omega1 L hg₂ hg₃
  have he₂_alg : IsAlgebraic ℚ e₂ := isAlgebraic_weierstrassP_half_omega2 L hg₂ hg₃
  have hg₂h_alg : IsAlgebraic ℚ g₂h := isAlgebraic_div_two hg₂
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({e₁, e₂, g₂h, τ} : Set ℂ)
  have hfin_K : FiniteDimensional ℚ K := by
    refine IntermediateField.finiteDimensional_adjoin (S := ({e₁, e₂, g₂h, τ} : Set ℂ)) ?_
    rintro x (rfl | rfl | rfl | rfl)
    · exact he₁_alg.isIntegral
    · exact he₂_alg.isIntegral
    · exact hg₂h_alg.isIntegral
    · exact hτ.isIntegral
  have : FiniteDimensional ℚ K := hfin_K
  have : NumberField K := NumberField.mk
  let ι_C : K →+* ℂ := K.val.toRingHom
  let d : ℕ := Module.finrank ℚ K
  have hd_ge1 : 1 ≤ d := Module.finrank_pos
  let e₁K : K := ⟨e₁, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let e₂K : K := ⟨e₂, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let g₂hK : K := ⟨g₂h, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let τK : K := ⟨τ, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  obtain ⟨q₁, hq₁_ge1, he₁_int⟩ := exists_pos_nat_mul_isIntegral e₁K he₁_alg
  obtain ⟨q₂, hq₂_ge1, he₂_int⟩ := exists_pos_nat_mul_isIntegral e₂K he₂_alg
  obtain ⟨q₃, hq₃_ge1, hg₂h_int⟩ := exists_pos_nat_mul_isIntegral g₂hK hg₂h_alg
  obtain ⟨q₄, hq₄_ge1, hτ_int⟩ := exists_pos_nat_mul_isIntegral τK hτ
  let D : ℕ := q₁ * q₂ * q₃ * q₄
  have hD_ge1 : 1 ≤ D :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq₁_ge1 hq₂_ge1) hq₃_ge1) hq₄_ge1
  let α₁ : 𝓞 K := ((q₂ * q₃ * q₄ : ℕ) : 𝓞 K) * ⟨(q₁ : K) * e₁K, he₁_int⟩
  let α₂ : 𝓞 K := ((q₁ * q₃ * q₄ : ℕ) : 𝓞 K) * ⟨(q₂ : K) * e₂K, he₂_int⟩
  let α₃ : 𝓞 K := ((q₁ * q₂ * q₄ : ℕ) : 𝓞 K) * ⟨(q₃ : K) * g₂hK, hg₂h_int⟩
  let ατ : 𝓞 K := ((q₁ * q₂ * q₃ : ℕ) : 𝓞 K) * ⟨(q₄ : K) * τK, hτ_int⟩
  have hα₁_val : ι_C ((algebraMap (𝓞 K) K) α₁) = (D : ℂ) * e₁ := by
    change (((q₂ * q₃ * q₄ : ℕ) : ℂ) * ((q₁ : ℂ) * e₁)) = ((q₁ * q₂ * q₃ * q₄ : ℕ) : ℂ) * e₁
    push_cast
    ring
  have hα₂_val : ι_C ((algebraMap (𝓞 K) K) α₂) = (D : ℂ) * e₂ := by
    change (((q₁ * q₃ * q₄ : ℕ) : ℂ) * ((q₂ : ℂ) * e₂)) = ((q₁ * q₂ * q₃ * q₄ : ℕ) : ℂ) * e₂
    push_cast
    ring
  have hα₃_val : ι_C ((algebraMap (𝓞 K) K) α₃) = (D : ℂ) * g₂h := by
    change (((q₁ * q₂ * q₄ : ℕ) : ℂ) * ((q₃ : ℂ) * g₂h)) = ((q₁ * q₂ * q₃ * q₄ : ℕ) : ℂ) * g₂h
    push_cast
    ring
  have hατ_val : ι_C ((algebraMap (𝓞 K) K) ατ) = (D : ℂ) * τ := by
    change (((q₁ * q₂ * q₃ : ℕ) : ℂ) * ((q₄ : ℂ) * τ)) = ((q₁ * q₂ * q₃ * q₄ : ℕ) : ℂ) * τ
    push_cast
    ring
  obtain ⟨C_K, hCK_ge1, hSiegel⟩ := exists_siegel_const_numberField K
  let H₀ : ℝ := max 1 (max (D : ℝ) (max (NumberField.house (α₁ : K))
    (max (NumberField.house (α₂ : K))
      (max (NumberField.house (α₃ : K)) (NumberField.house (ατ : K))))))
  have hH₀_ge1 : 1 ≤ H₀ := le_max_left _ _
  have hD_le_H₀ : (D : ℝ) ≤ H₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hhα₁_le : NumberField.house (α₁ : K) ≤ H₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hhα₂_le : NumberField.house (α₂ : K) ≤ H₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hhα₃_le : NumberField.house (α₃ : K) ≤ H₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  have hhατ_le : NumberField.house (ατ : K) ≤ H₀ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  let C : ℝ := 192 * C_K ^ 2 * H₀ ^ 2
  have hC_ge1 : 1 ≤ C := by
    have h1 : (1 : ℝ) ≤ C_K ^ 2 := one_le_pow₀ hCK_ge1
    have h2 : (1 : ℝ) ≤ H₀ ^ 2 := one_le_pow₀ hH₀_ge1
    dsimp [C]
    nlinarith
  refine ⟨d, C, hd_ge1, hC_ge1, ?_⟩
  intro n M hM hcount
  let pt1 : Fin 4 → ℂ := fun r => if r = 1 then e₁ else if r = 3 then g₂h else 0
  let pt2 : Fin 4 → ℂ := fun r => if r = 1 then e₂ else if r = 3 then g₂h else 0
  let wInt1 : Fin 4 → 𝓞 K := fun r => if r = 1 then α₁ else if r = 3 then α₃ else 0
  let wInt2 : Fin 4 → 𝓞 K := fun r => if r = 1 then α₂ else if r = 3 then α₃ else 0
  have hwInt1_map : ∀ r : Fin 4, ι_C ((algebraMap (𝓞 K) K) (wInt1 r)) = (D : ℂ) * pt1 r := by
    intro r
    fin_cases r
    · simp [wInt1, pt1]
    · simpa [wInt1, pt1] using hα₁_val
    · simp [wInt1, pt1]
    · simpa [wInt1, pt1] using hα₃_val
  have hwInt2_map : ∀ r : Fin 4, ι_C ((algebraMap (𝓞 K) K) (wInt2 r)) = (D : ℂ) * pt2 r := by
    intro r
    fin_cases r
    · simp [wInt2, pt2]
    · simpa [wInt2, pt2] using hα₂_val
    · simp [wInt2, pt2]
    · simpa [wInt2, pt2] using hα₃_val
  let entry : ℕ → ℕ → ℕ → 𝓞 K := fun t i j =>
    ∑ s ∈ Finset.range (t + 1),
      ((t.choose s : ℕ) : 𝓞 K) * (D : 𝓞 K) ^ s * ατ ^ (t - s) *
        evalScaledInt D wInt1 (n + s) (weierDZ^[s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ i)) *
        evalScaledInt D wInt2 (n + (t - s)) (weierDZ^[t - s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ j))
  have hentry_map : ∀ (t i j : ℕ), i ≤ n → j ≤ n →
      ι_C ((algebraMap (𝓞 K) K) (entry t i j)) =
        (D : ℂ) ^ (2 * n + 2 * t) *
          iteratedDeriv t (fun w => PeriodPair.weierstrassP L w ^ i *
            PeriodPair.weierstrassP L (τ * w) ^ j) (L.ω₁ / 2) := by
    intro t i j hi hj
    have hw2_notMem : τ * (L.ω₁ / 2) ∉ L.lattice := by
      rw [hτ_half]
      exact L.ω₂_div_two_notMem_lattice
    rw [iteratedDeriv_weierstrassP_mul_tau_eq_sum L i j t (L.ω₁ / 2)
      L.ω₁_div_two_notMem_lattice hw2_notMem]
    change ι_C ((algebraMap (𝓞 K) K) (entry t i j)) =
      (D : ℂ) ^ (2 * n + 2 * t) *
        ∑ s ∈ Finset.range (t + 1), (t.choose s : ℂ) * τ ^ (t - s) *
          MvPolynomial.aeval (weierPt L (L.ω₁ / 2))
            (weierDZ^[s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ i)) *
          MvPolynomial.aeval (weierPt L (τ * (L.ω₁ / 2)))
            (weierDZ^[t - s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ j))
    dsimp [entry]
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs_le : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hwt1 : ∀ b ∈ (weierDZ^[s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ i)).support,
        b 0 + b 1 + b 2 + b 3 ≤ n + s := by
      intro b hb
      have hbd := (weierDZ_iterate_X1_support_bounds i s b hb).2
      omega
    have hwt2 : ∀ b ∈ (weierDZ^[t - s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ j)).support,
        b 0 + b 1 + b 2 + b 3 ≤ n + (t - s) := by
      intro b hb
      have hbd := (weierDZ_iterate_X1_support_bounds j (t - s) b hb).2
      omega
    have hm1 := evalScaledInt_map ι_C D wInt1 pt1 hwInt1_map (n + s)
      (weierDZ^[s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ i)) hwt1
    have hm2 := evalScaledInt_map ι_C D wInt2 pt2 hwInt2_map (n + (t - s))
      (weierDZ^[t - s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ j)) hwt2
    have haev1 : MvPolynomial.aeval pt1
        (weierDZ^[s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ i)) =
        MvPolynomial.aeval (weierPt L (L.ω₁ / 2))
          (weierDZ^[s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ i)) := by
      refine aeval_eq_of_support_zero_eq_zero _ pt1 (weierPt L (L.ω₁ / 2))
        (fun b hb => (weierDZ_iterate_X1_support_bounds i s b hb).1) ?_ ?_ ?_
      · simp [pt1, weierPt, e₁]
      · simp [pt1, weierPt, derivWeierstrassP_half_omega1 L]
      · simp [pt1, weierPt, g₂h]
    have haev2 : MvPolynomial.aeval pt2
        (weierDZ^[t - s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ j)) =
        MvPolynomial.aeval (weierPt L (τ * (L.ω₁ / 2)))
          (weierDZ^[t - s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ j)) := by
      rw [hτ_half]
      refine aeval_eq_of_support_zero_eq_zero _ pt2 (weierPt L (L.ω₂ / 2))
        (fun b hb => (weierDZ_iterate_X1_support_bounds j (t - s) b hb).1) ?_ ?_ ?_
      · simp [pt2, weierPt, e₂]
      · simp [pt2, weierPt, derivWeierstrassP_half_omega2 L]
      · simp [pt2, weierPt, g₂h]
    simp only [map_mul, map_pow, map_natCast, hατ_val]
    rw [hm1, hm2, haev1, haev2]
    have hDexp : (D : ℂ) ^ s * (D : ℂ) ^ (t - s) * (D : ℂ) ^ (n + s) * (D : ℂ) ^ (n + (t - s)) =
        (D : ℂ) ^ (2 * n + 2 * t) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega
    rw [mul_pow]
    calc (t.choose s : ℂ) * (D : ℂ) ^ s * ((D : ℂ) ^ (t - s) * τ ^ (t - s)) *
          ((D : ℂ) ^ (n + s) * MvPolynomial.aeval (weierPt L (L.ω₁ / 2))
            (weierDZ^[s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ i))) *
          ((D : ℂ) ^ (n + (t - s)) * MvPolynomial.aeval (weierPt L (τ * (L.ω₁ / 2)))
            (weierDZ^[t - s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ j)))
        = ((D : ℂ) ^ s * (D : ℂ) ^ (t - s) * (D : ℂ) ^ (n + s) * (D : ℂ) ^ (n + (t - s))) *
            ((t.choose s : ℂ) * τ ^ (t - s) *
              MvPolynomial.aeval (weierPt L (L.ω₁ / 2))
                (weierDZ^[s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ i)) *
              MvPolynomial.aeval (weierPt L (τ * (L.ω₁ / 2)))
                (weierDZ^[t - s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ j))) := by ring
      _ = _ := by rw [hDexp]
  have hentry_house : ∀ (t i j : ℕ), i ≤ n → j ≤ n →
      NumberField.house ((algebraMap (𝓞 K) K) (entry t i j)) ≤
        (12 * H₀ ^ 2) ^ (n + t) * ((n + t : ℕ) : ℝ) ^ t := by
    intro t i j hi hj
    dsimp [entry]
    rw [map_sum]
    refine (NumberField.house_sum_le_sum_house _ _).trans ?_
    have hterm_le : ∀ s ∈ Finset.range (t + 1),
        NumberField.house ((algebraMap (𝓞 K) K)
          (((t.choose s : ℕ) : 𝓞 K) * (D : 𝓞 K) ^ s * ατ ^ (t - s) *
            evalScaledInt D wInt1 (n + s)
              (weierDZ^[s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ i)) *
            evalScaledInt D wInt2 (n + (t - s))
              (weierDZ^[t - s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ j)))) ≤
        (t.choose s : ℝ) * ((6 : ℝ) ^ t * ((n + t : ℕ) : ℝ) ^ t * (H₀ ^ 2) ^ (n + t)) := by
      intro s hs
      have hs_le : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hnn : ∀ x : K, 0 ≤ NumberField.house x := NumberField.house_nonneg
      let E1 : 𝓞 K := evalScaledInt D wInt1 (n + s)
        (weierDZ^[s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ i))
      let E2 : 𝓞 K := evalScaledInt D wInt2 (n + (t - s))
        (weierDZ^[t - s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ j))
      have hw1_0 : NumberField.house ((algebraMap (𝓞 K) K) (wInt1 0)) ≤ 1 * H₀ := by
        have h0 : NumberField.house (0 : K) = 0 := by simpa using NumberField.house_intCast (K := K) 0
        simpa [wInt1, h0] using (show (0 : ℝ) ≤ 1 * H₀ by linarith)
      have hw1_1 : NumberField.house ((algebraMap (𝓞 K) K) (wInt1 1)) ≤ H₀ := by
        simpa [wInt1] using hhα₁_le
      have hw1_2 : NumberField.house ((algebraMap (𝓞 K) K) (wInt1 2)) ≤ H₀ := by
        have h0 : NumberField.house (0 : K) = 0 := by simpa using NumberField.house_intCast (K := K) 0
        simpa [wInt1, h0] using (show (0 : ℝ) ≤ H₀ by linarith)
      have hw1_3 : NumberField.house ((algebraMap (𝓞 K) K) (wInt1 3)) ≤ H₀ := by
        simpa [wInt1] using hhα₃_le
      have hw2_0 : NumberField.house ((algebraMap (𝓞 K) K) (wInt2 0)) ≤ 1 * H₀ := by
        have h0 : NumberField.house (0 : K) = 0 := by simpa using NumberField.house_intCast (K := K) 0
        simpa [wInt2, h0] using (show (0 : ℝ) ≤ 1 * H₀ by linarith)
      have hw2_1 : NumberField.house ((algebraMap (𝓞 K) K) (wInt2 1)) ≤ H₀ := by
        simpa [wInt2] using hhα₂_le
      have hw2_2 : NumberField.house ((algebraMap (𝓞 K) K) (wInt2 2)) ≤ H₀ := by
        have h0 : NumberField.house (0 : K) = 0 := by simpa using NumberField.house_intCast (K := K) 0
        simpa [wInt2, h0] using (show (0 : ℝ) ≤ H₀ by linarith)
      have hw2_3 : NumberField.house ((algebraMap (𝓞 K) K) (wInt2 3)) ≤ H₀ := by
        simpa [wInt2] using hhα₃_le
      have hE1_base := evalScaledInt_house_le D wInt1 (n + s) 0
        (weierDZ^[s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ i))
        hH₀_ge1 hD_le_H₀ le_rfl hw1_0 hw1_1 hw1_2 hw1_3
        (fun b hb => (weierDZ_iterate_X1_support_bounds i s b hb).1.le)
        (fun b hb => by have hbd := (weierDZ_iterate_X1_support_bounds i s b hb).2; omega)
      have hE2_base := evalScaledInt_house_le D wInt2 (n + (t - s)) 0
        (weierDZ^[t - s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ j))
        hH₀_ge1 hD_le_H₀ le_rfl hw2_0 hw2_1 hw2_2 hw2_3
        (fun b hb => (weierDZ_iterate_X1_support_bounds j (t - s) b hb).1.le)
        (fun b hb => by have hbd := (weierDZ_iterate_X1_support_bounds j (t - s) b hb).2; omega)
      have hE1_bd : NumberField.house ((algebraMap (𝓞 K) K) E1) ≤
          (6 : ℝ) ^ s * ((n + t : ℕ) : ℝ) ^ s * H₀ ^ (n + s) := by
        have hl1 := weierDZ_iterate_X1_l1_norm_le i s
        have hmon : ((6 * i + 3 * s : ℕ) : ℝ) ^ s ≤ (6 : ℝ) ^ s * ((n + t : ℕ) : ℝ) ^ s := by
          have h1 : ((6 * i + 3 * s : ℕ) : ℝ) ≤ (6 : ℝ) * ((n + t : ℕ) : ℝ) := by
            have hnat : 6 * i + 3 * s ≤ 6 * (n + t) := by omega
            calc ((6 * i + 3 * s : ℕ) : ℝ)
                ≤ ((6 * (n + t) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
              _ = (6 : ℝ) * ((n + t : ℕ) : ℝ) := by push_cast; ring
          calc ((6 * i + 3 * s : ℕ) : ℝ) ^ s
              ≤ ((6 : ℝ) * ((n + t : ℕ) : ℝ)) ^ s := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 s
            _ = (6 : ℝ) ^ s * ((n + t : ℕ) : ℝ) ^ s := mul_pow _ _ _
        calc NumberField.house ((algebraMap (𝓞 K) K) E1)
            ≤ (∑ b ∈ (weierDZ^[s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ i)).support,
                |((weierDZ^[s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ i)).coeff b : ℝ)|) *
                (1 : ℝ) ^ 0 * H₀ ^ (n + s) := hE1_base
          _ ≤ ((6 * i + 3 * s : ℕ) : ℝ) ^ s * 1 * H₀ ^ (n + s) := by
              rw [pow_zero]
              gcongr
          _ ≤ ((6 : ℝ) ^ s * ((n + t : ℕ) : ℝ) ^ s) * H₀ ^ (n + s) := by
              rw [mul_one]
              gcongr
          _ = (6 : ℝ) ^ s * ((n + t : ℕ) : ℝ) ^ s * H₀ ^ (n + s) := by ring
      have hE2_bd : NumberField.house ((algebraMap (𝓞 K) K) E2) ≤
          (6 : ℝ) ^ (t - s) * ((n + t : ℕ) : ℝ) ^ (t - s) * H₀ ^ (n + (t - s)) := by
        have hl1 := weierDZ_iterate_X1_l1_norm_le j (t - s)
        have hmon : ((6 * j + 3 * (t - s) : ℕ) : ℝ) ^ (t - s) ≤
            (6 : ℝ) ^ (t - s) * ((n + t : ℕ) : ℝ) ^ (t - s) := by
          have h1 : ((6 * j + 3 * (t - s) : ℕ) : ℝ) ≤ (6 : ℝ) * ((n + t : ℕ) : ℝ) := by
            have hnat : 6 * j + 3 * (t - s) ≤ 6 * (n + t) := by omega
            calc ((6 * j + 3 * (t - s) : ℕ) : ℝ)
                ≤ ((6 * (n + t) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
              _ = (6 : ℝ) * ((n + t : ℕ) : ℝ) := by push_cast; ring
          calc ((6 * j + 3 * (t - s) : ℕ) : ℝ) ^ (t - s)
              ≤ ((6 : ℝ) * ((n + t : ℕ) : ℝ)) ^ (t - s) :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) h1 (t - s)
            _ = (6 : ℝ) ^ (t - s) * ((n + t : ℕ) : ℝ) ^ (t - s) := mul_pow _ _ _
        calc NumberField.house ((algebraMap (𝓞 K) K) E2)
            ≤ (∑ b ∈ (weierDZ^[t - s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ j)).support,
                |((weierDZ^[t - s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ j)).coeff b : ℝ)|) *
                (1 : ℝ) ^ 0 * H₀ ^ (n + (t - s)) := hE2_base
          _ ≤ ((6 * j + 3 * (t - s) : ℕ) : ℝ) ^ (t - s) * 1 * H₀ ^ (n + (t - s)) := by
              rw [pow_zero]
              gcongr
          _ ≤ ((6 : ℝ) ^ (t - s) * ((n + t : ℕ) : ℝ) ^ (t - s)) * H₀ ^ (n + (t - s)) := by
              rw [mul_one]
              gcongr
          _ = (6 : ℝ) ^ (t - s) * ((n + t : ℕ) : ℝ) ^ (t - s) * H₀ ^ (n + (t - s)) := by ring
      have hch_house : NumberField.house ((t.choose s : ℕ) : K) = (t.choose s : ℝ) := by
        have h1 : NumberField.house (((t.choose s : ℕ) : ℤ) : K) = |((t.choose s : ℕ) : ℝ)| := by
          simpa using NumberField.house_intCast (K := K) ((t.choose s : ℕ) : ℤ)
        rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (t.choose s))] at h1
        simpa using h1
      have hD_house : NumberField.house ((D : ℕ) : K) = (D : ℝ) := by
        have h1 : NumberField.house ((D : ℤ) : K) = |(D : ℝ)| := by
          simpa using NumberField.house_intCast (K := K) (D : ℤ)
        rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D)] at h1
        simpa using h1
      have hDpow_bd : NumberField.house (((D : ℕ) : K) ^ s) ≤ H₀ ^ s := by
        rw [NumberField.house_pow, hD_house]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hD_le_H₀ s
      have hατ_bd : NumberField.house ((ατ : K) ^ (t - s)) ≤ H₀ ^ (t - s) := by
        rw [NumberField.house_pow]
        exact pow_le_pow_left₀ (hnn _) hhατ_le (t - s)
      have hmul_bd :
          NumberField.house (((t.choose s : ℕ) : K) * ((D : ℕ) : K) ^ s * (ατ : K) ^ (t - s) *
            ((algebraMap (𝓞 K) K) E1) * ((algebraMap (𝓞 K) K) E2)) ≤
          NumberField.house ((t.choose s : ℕ) : K) *
            NumberField.house (((D : ℕ) : K) ^ s) *
            NumberField.house ((ατ : K) ^ (t - s)) *
            NumberField.house ((algebraMap (𝓞 K) K) E1) *
            NumberField.house ((algebraMap (𝓞 K) K) E2) := by
        have m1 := NumberField.house_mul_le
          (((t.choose s : ℕ) : K) * ((D : ℕ) : K) ^ s * (ατ : K) ^ (t - s) *
            ((algebraMap (𝓞 K) K) E1))
          ((algebraMap (𝓞 K) K) E2)
        have m2 := NumberField.house_mul_le
          (((t.choose s : ℕ) : K) * ((D : ℕ) : K) ^ s * (ατ : K) ^ (t - s))
          ((algebraMap (𝓞 K) K) E1)
        have m3 := NumberField.house_mul_le
          (((t.choose s : ℕ) : K) * ((D : ℕ) : K) ^ s)
          ((ατ : K) ^ (t - s))
        have m4 := NumberField.house_mul_le
          ((t.choose s : ℕ) : K)
          (((D : ℕ) : K) ^ s)
        calc _ ≤ _ := m1
          _ ≤ _ := mul_le_mul_of_nonneg_right m2 (hnn _)
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m3 (hnn _)) (hnn _)
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right m4 (hnn _)) (hnn _)) (hnn _)
      have h6_exp : (6 : ℝ) ^ s * (6 : ℝ) ^ (t - s) = (6 : ℝ) ^ t := by
        rw [← pow_add, Nat.add_sub_of_le hs_le]
      have hnt_exp : ((n + t : ℕ) : ℝ) ^ s * ((n + t : ℕ) : ℝ) ^ (t - s) = ((n + t : ℕ) : ℝ) ^ t := by
        rw [← pow_add, Nat.add_sub_of_le hs_le]
      have hH_exp : H₀ ^ s * H₀ ^ (t - s) * H₀ ^ (n + s) * H₀ ^ (n + (t - s)) = (H₀ ^ 2) ^ (n + t) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_mul]
        congr 1
        omega
      simp only [map_mul, map_pow, map_natCast]
      calc NumberField.house (((t.choose s : ℕ) : K) * ((D : ℕ) : K) ^ s * (ατ : K) ^ (t - s) *
            ((algebraMap (𝓞 K) K) E1) * ((algebraMap (𝓞 K) K) E2))
          ≤ NumberField.house ((t.choose s : ℕ) : K) *
              NumberField.house (((D : ℕ) : K) ^ s) *
              NumberField.house ((ατ : K) ^ (t - s)) *
              NumberField.house ((algebraMap (𝓞 K) K) E1) *
              NumberField.house ((algebraMap (𝓞 K) K) E2) := hmul_bd
        _ ≤ (t.choose s : ℝ) * H₀ ^ s * H₀ ^ (t - s) *
              ((6 : ℝ) ^ s * ((n + t : ℕ) : ℝ) ^ s * H₀ ^ (n + s)) *
              ((6 : ℝ) ^ (t - s) * ((n + t : ℕ) : ℝ) ^ (t - s) * H₀ ^ (n + (t - s))) := by
            rw [hch_house]
            exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hDpow_bd
              (Nat.cast_nonneg _)) hατ_bd (hnn _) (by positivity))
              hE1_bd (hnn _) (by positivity)) hE2_bd (hnn _) (by positivity)
        _ = (t.choose s : ℝ) * (((6 : ℝ) ^ s * (6 : ℝ) ^ (t - s)) *
              (((n + t : ℕ) : ℝ) ^ s * ((n + t : ℕ) : ℝ) ^ (t - s)) *
              (H₀ ^ s * H₀ ^ (t - s) * H₀ ^ (n + s) * H₀ ^ (n + (t - s)))) := by ring
        _ = (t.choose s : ℝ) * ((6 : ℝ) ^ t * ((n + t : ℕ) : ℝ) ^ t * (H₀ ^ 2) ^ (n + t)) := by
            rw [h6_exp, hnt_exp, hH_exp]
    have hsum_choose : (∑ s ∈ Finset.range (t + 1), (t.choose s : ℝ)) = (2 : ℝ) ^ t := by
      exact_mod_cast Nat.sum_range_choose t
    have h12_le : (12 : ℝ) ^ t ≤ (12 : ℝ) ^ (n + t) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_add_left t n)
    calc ∑ s ∈ Finset.range (t + 1), NumberField.house ((algebraMap (𝓞 K) K)
          (((t.choose s : ℕ) : 𝓞 K) * (D : 𝓞 K) ^ s * ατ ^ (t - s) *
            evalScaledInt D wInt1 (n + s)
              (weierDZ^[s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ i)) *
            evalScaledInt D wInt2 (n + (t - s))
              (weierDZ^[t - s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ j))))
        ≤ ∑ s ∈ Finset.range (t + 1),
            (t.choose s : ℝ) * ((6 : ℝ) ^ t * ((n + t : ℕ) : ℝ) ^ t * (H₀ ^ 2) ^ (n + t)) :=
          Finset.sum_le_sum hterm_le
      _ = (∑ s ∈ Finset.range (t + 1), (t.choose s : ℝ)) *
            ((6 : ℝ) ^ t * ((n + t : ℕ) : ℝ) ^ t * (H₀ ^ 2) ^ (n + t)) := by
          rw [← Finset.sum_mul]
      _ = (2 : ℝ) ^ t * ((6 : ℝ) ^ t * ((n + t : ℕ) : ℝ) ^ t * (H₀ ^ 2) ^ (n + t)) := by
          rw [hsum_choose]
      _ = (12 : ℝ) ^ t * (H₀ ^ 2) ^ (n + t) * ((n + t : ℕ) : ℝ) ^ t := by
          rw [show (12 : ℝ) = 2 * 6 by norm_num, mul_pow]
          ring
      _ ≤ (12 : ℝ) ^ (n + t) * (H₀ ^ 2) ^ (n + t) * ((n + t : ℕ) : ℝ) ^ t := by
          gcongr
      _ = (12 * H₀ ^ 2) ^ (n + t) * ((n + t : ℕ) : ℝ) ^ t := by
          rw [mul_pow]
  let a : Matrix (Fin M) (Fin (n + 1) × Fin (n + 1)) (𝓞 K) :=
    fun t ij => entry t.1 ij.1.1 ij.2.1
  have ha_ne : a ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 ⟨0, hM⟩) (⟨0, Nat.succ_pos n⟩, ⟨0, Nat.succ_pos n⟩)
    have hval := congrArg (fun x : 𝓞 K => ι_C ((algebraMap (𝓞 K) K) x)) h00
    have hm := hentry_map 0 0 0 (Nat.zero_le n) (Nat.zero_le n)
    simp only [a, Matrix.zero_apply, map_zero, pow_zero, mul_one, iteratedDeriv_zero] at hval hm
    rw [hm] at hval
    have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact pow_ne_zero _ hD_ne hval
  let A_bd : ℝ := (12 * H₀ ^ 2) ^ (n + M) * ((n + M : ℕ) : ℝ) ^ M
  have h12H : 1 ≤ 12 * H₀ ^ 2 := by
    have h1 : 1 ≤ H₀ ^ 2 := one_le_pow₀ hH₀_ge1
    linarith
  have hA_ge1 : 1 ≤ A_bd := by
    have h1 : 1 ≤ (12 * H₀ ^ 2) ^ (n + M) := one_le_pow₀ h12H
    have h2 : (1 : ℝ) ≤ ((n + M : ℕ) : ℝ) ^ M := one_le_nat_add_pow n M
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have habs_a : ∀ t ij, NumberField.house ((algebraMap (𝓞 K) K) (a t ij)) ≤ A_bd := by
    intro t ij
    have hbd := hentry_house t.1 ij.1.1 ij.2.1
      (Nat.lt_succ_iff.mp ij.1.isLt) (Nat.lt_succ_iff.mp ij.2.isLt)
    have h1 : (12 * H₀ ^ 2) ^ (n + t.1) ≤ (12 * H₀ ^ 2) ^ (n + M) :=
      pow_le_pow_right₀ h12H (by have := t.isLt; omega)
    have h2 : ((n + t.1 : ℕ) : ℝ) ^ t.1 ≤ ((n + M : ℕ) : ℝ) ^ M := by
      have hbase : ((n + t.1 : ℕ) : ℝ) ≤ ((n + M : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by have := t.isLt; omega)
      have hge1 : (1 : ℝ) ≤ ((n + M : ℕ) : ℝ) := by
        have : 1 ≤ n + M := by omega
        exact_mod_cast this
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase t.1).trans
        (pow_le_pow_right₀ hge1 t.isLt.le)
    calc NumberField.house ((algebraMap (𝓞 K) K) (a t ij))
        ≤ (12 * H₀ ^ 2) ^ (n + t.1) * ((n + t.1 : ℕ) : ℝ) ^ t.1 := hbd
      _ ≤ (12 * H₀ ^ 2) ^ (n + M) * ((n + M : ℕ) : ℝ) ^ M := by gcongr
  have hpq : M < (n + 1) * (n + 1) := by omega
  obtain ⟨ξ, hξ_ne, hξ_mul, hξ_bd⟩ := hSiegel a ha_ne (p := M) (q := (n + 1) * (n + 1))
    hM hpq (by simp) (by simp) hA_ge1 habs_a
  have hξ_house : ∀ ij,
      NumberField.house ((algebraMap (𝓞 K) K) (ξ ij)) ≤
        C_K ^ 2 * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd := by
    intro ij
    have hq_ge1 : (1 : ℝ) ≤ (((n + 1) * (n + 1) : ℕ) : ℝ) := by
      have : 1 ≤ (n + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
      exact_mod_cast this
    have hbase_ge1 : 1 ≤ C_K * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCK_ge1 hq_ge1) hA_ge1
    have hexp_le : (M : ℝ) / ((((n + 1) * (n + 1) : ℕ) : ℝ) - (M : ℝ)) ≤ 1 := by
      have hden_pos : (0 : ℝ) < (((n + 1) * (n + 1) : ℕ) : ℝ) - (M : ℝ) := by
        have hlt : (M : ℝ) < (((n + 1) * (n + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr hpq
        linarith
      rw [div_le_one hden_pos]
      have hle_R : (2 : ℝ) * (M : ℝ) ≤ (((n + 1) * (n + 1) : ℕ) : ℝ) := by exact_mod_cast hcount
      linarith
    have hpow_le :
        (C_K * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd) ^
            ((M : ℝ) / ((((n + 1) * (n + 1) : ℕ) : ℝ) - (M : ℝ))) ≤
          C_K * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd := by
      calc (C_K * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd) ^
              ((M : ℝ) / ((((n + 1) * (n + 1) : ℕ) : ℝ) - (M : ℝ)))
          ≤ (C_K * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le
        _ = C_K * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd := Real.rpow_one _
    calc NumberField.house ((algebraMap (𝓞 K) K) (ξ ij))
        ≤ C_K * (C_K * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd) ^
            ((M : ℝ) / ((((n + 1) * (n + 1) : ℕ) : ℝ) - (M : ℝ))) := hξ_bd ij
      _ ≤ C_K * (C_K * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd) := by gcongr
      _ = C_K ^ 2 * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd := by ring
  have habsorb :
      (((n + 1) * (n + 1) : ℕ) : ℝ) * (C_K ^ 2 * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd) ≤
        tauE0 C n M := by
    have hn_pow : n + 1 ≤ 2 ^ n := nat_add_one_le_two_pow n
    have hsq_le : (((n + 1) * (n + 1) : ℕ) : ℝ) ^ 2 ≤ (16 : ℝ) ^ (n + M) := by
      have h1 : (((n + 1) * (n + 1) : ℕ) : ℝ) ≤ (4 : ℝ) ^ n := by
        have hnat : (n + 1) * (n + 1) ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul hn_pow hn_pow
        have hR : (((n + 1) * (n + 1) : ℕ) : ℝ) ≤ ((2 ^ n * 2 ^ n : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        calc (((n + 1) * (n + 1) : ℕ) : ℝ)
            ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n := by simpa using hR
          _ = ((2 : ℝ) * 2) ^ n := (mul_pow 2 2 n).symm
          _ = (4 : ℝ) ^ n := by norm_num
      have h2 : (((n + 1) * (n + 1) : ℕ) : ℝ) ^ 2 ≤ ((4 : ℝ) ^ n) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      have h3 : ((4 : ℝ) ^ n) ^ 2 = (16 : ℝ) ^ n := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have h4 : (16 : ℝ) ^ n ≤ (16 : ℝ) ^ (n + M) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_add_right n M)
      linarith
    have hCK_pow : C_K ^ 2 ≤ (C_K ^ 2) ^ (n + M) :=
      le_self_pow₀ (one_le_pow₀ hCK_ge1) (by omega)
    have hpowC : (16 : ℝ) ^ (n + M) * (C_K ^ 2) ^ (n + M) * (12 * H₀ ^ 2) ^ (n + M) =
        C ^ (n + M) := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      dsimp [C]
      ring
    calc (((n + 1) * (n + 1) : ℕ) : ℝ) * (C_K ^ 2 * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd)
        = C_K ^ 2 * (((n + 1) * (n + 1) : ℕ) : ℝ) ^ 2 * A_bd := by ring
      _ ≤ (C_K ^ 2) ^ (n + M) * (16 : ℝ) ^ (n + M) * A_bd := by gcongr
      _ = ((16 : ℝ) ^ (n + M) * (C_K ^ 2) ^ (n + M) * (12 * H₀ ^ 2) ^ (n + M)) *
            ((n + M : ℕ) : ℝ) ^ M := by dsimp [A_bd]; ring
      _ = tauE0 C n M := by rw [hpowC]; rfl
  let cP : Fin (n + 1) × Fin (n + 1) → ℂ := fun ij => ι_C ((algebraMap (𝓞 K) K) (ξ ij))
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
  have hP_deg0 : P.degreeOf 0 ≤ n := by
    rw [MvPolynomial.degreeOf_le_iff]
    intro b hb
    have hbd := (polyFromGrid_support_bounds cP b hb).1
    omega
  have hP_deg1 : P.degreeOf 1 ≤ n := by
    rw [MvPolynomial.degreeOf_le_iff]
    intro b hb
    have hbd := (polyFromGrid_support_bounds cP b hb).2
    omega
  have hP_norm : (∑ b ∈ P.support, ‖P.coeff b‖) ≤ tauE0 C n M := by
    change (∑ b ∈ (polyFromGrid cP).support, ‖(polyFromGrid cP).coeff b‖) ≤ tauE0 C n M
    rw [polyFromGrid_sum_support cP (fun _ z => ‖z‖) (fun _ => norm_zero)]
    calc ∑ ij : Fin (n + 1) × Fin (n + 1), ‖cP ij‖
        ≤ ∑ ij : Fin (n + 1) × Fin (n + 1), NumberField.house ((algebraMap (𝓞 K) K) (ξ ij)) :=
          Finset.sum_le_sum fun ij _ =>
            NumberField.norm_embedding_le_house ((algebraMap (𝓞 K) K) (ξ ij)) ι_C
      _ ≤ ∑ _ij : Fin (n + 1) × Fin (n + 1), C_K ^ 2 * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd :=
          Finset.sum_le_sum fun ij _ => hξ_house ij
      _ = (((n + 1) * (n + 1) : ℕ) : ℝ) * (C_K ^ 2 * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ tauE0 C n M := habsorb
  let η : ℕ → 𝓞 K := fun t =>
    ∑ ij : Fin (n + 1) × Fin (n + 1), ξ ij * entry t ij.1.1 ij.2.1
  have hη_map : ∀ t : ℕ,
      ι_C ((algebraMap (𝓞 K) K) (η t)) =
        (D : ℂ) ^ (2 * n + 2 * t) * iteratedDeriv t (tauEval L P) (L.ω₁ / 2) := by
    intro t
    have hw2_notMem : L.ω₂ / L.ω₁ * (L.ω₁ / 2) ∉ L.lattice := by
      change τ * (L.ω₁ / 2) ∉ L.lattice
      rw [hτ_half]
      exact L.ω₂_div_two_notMem_lattice
    rw [iteratedDeriv_tauEval_eq_sum L P t (L.ω₁ / 2) L.ω₁_div_two_notMem_lattice hw2_notMem]
    change ι_C ((algebraMap (𝓞 K) K) (η t)) =
      (D : ℂ) ^ (2 * n + 2 * t) *
        ∑ b ∈ (polyFromGrid cP).support, (polyFromGrid cP).coeff b *
          ∑ s ∈ Finset.range (t + 1), (t.choose s : ℂ) * (L.ω₂ / L.ω₁) ^ (t - s) *
            MvPolynomial.aeval (weierPt L (L.ω₁ / 2))
              (weierDZ^[s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ b 0)) *
            MvPolynomial.aeval (weierPt L (L.ω₂ / L.ω₁ * (L.ω₁ / 2)))
              (weierDZ^[t - s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ b 1))
    rw [polyFromGrid_sum_support cP
      (fun b c => c * ∑ s ∈ Finset.range (t + 1), (t.choose s : ℂ) * (L.ω₂ / L.ω₁) ^ (t - s) *
        MvPolynomial.aeval (weierPt L (L.ω₁ / 2))
          (weierDZ^[s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ b 0)) *
        MvPolynomial.aeval (weierPt L (L.ω₂ / L.ω₁ * (L.ω₁ / 2)))
          (weierDZ^[t - s] ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℤ) ^ b 1)))
      (fun _ => zero_mul _)]
    simp only [η, map_sum, map_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    simp only [mon2_0, mon2_1, cP]
    rw [hentry_map t ij.1.1 ij.2.1 (Nat.lt_succ_iff.mp ij.1.isLt) (Nat.lt_succ_iff.mp ij.2.isLt),
      iteratedDeriv_weierstrassP_mul_tau_eq_sum L ij.1.1 ij.2.1 t (L.ω₁ / 2)
        L.ω₁_div_two_notMem_lattice hw2_notMem]
    ring
  have hvan : ∀ t < M, iteratedDeriv t (tauEval L P) (L.ω₁ / 2) = 0 := by
    intro t ht
    have hrow := congrFun hξ_mul ⟨t, ht⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
    have hη_zero : η t = 0 := by
      have hcomm : ∀ ij : Fin (n + 1) × Fin (n + 1),
          ξ ij * entry t ij.1.1 ij.2.1 = a ⟨t, ht⟩ ij * ξ ij := fun ij => mul_comm _ _
      simp only [η, hcomm]
      exact hrow
    have hm := hη_map t
    rw [hη_zero, map_zero, map_zero] at hm
    have hD_ne : (D : ℂ) ^ (2 * n + 2 * t) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
    exact (mul_eq_zero.mp hm.symm).resolve_left hD_ne
  have hliouville : ∀ t : ℕ,
      iteratedDeriv t (tauEval L P) (L.ω₁ / 2) = 0 ∨
      1 ≤ ‖iteratedDeriv t (tauEval L P) (L.ω₁ / 2)‖ * tauE1 C n M t ^ d := by
    intro t
    by_cases hval : iteratedDeriv t (tauEval L P) (L.ω₁ / 2) = 0
    · exact Or.inl hval
    · right
      have hη_K_ne : ((algebraMap (𝓞 K) K) (η t)) ≠ 0 := by
        intro h0
        have h1 := congrArg ι_C h0
        rw [map_zero, hη_map t] at h1
        have hD_ne : (D : ℂ) ^ (2 * n + 2 * t) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
        exact hval ((mul_eq_zero.mp h1).resolve_left hD_ne)
      have hliouv := (one_le_norm_algebraNorm_of_ne_zero (η t) hη_K_ne).trans
        (NumberField.norm_norm_le_norm_mul_house_pow ((algebraMap (𝓞 K) K) (η t)) ι_C)
      have hnorm_η : ‖ι_C ((algebraMap (𝓞 K) K) (η t))‖ =
          (D : ℝ) ^ (2 * n + 2 * t) * ‖iteratedDeriv t (tauEval L P) (L.ω₁ / 2)‖ := by
        rw [hη_map t, norm_mul, norm_pow, Complex.norm_natCast]
      have h12HC : 12 * H₀ ^ 2 ≤ C := by
        have h1 : (1 : ℝ) ≤ C_K ^ 2 := one_le_pow₀ hCK_ge1
        have h2 : (0 : ℝ) ≤ H₀ ^ 2 := sq_nonneg H₀
        dsimp [C]
        nlinarith only [h1, h2]
      have hhouse_η :
          NumberField.house ((algebraMap (𝓞 K) K) (η t)) ≤ tauE1 C n M t := by
        let E_t : ℝ := (12 * H₀ ^ 2) ^ (n + t) * ((n + t : ℕ) : ℝ) ^ t
        have hE_t_nn : 0 ≤ E_t := by dsimp [E_t]; positivity
        have hpowC : (12 * H₀ ^ 2) ^ (n + t) ≤ C ^ (n + t) :=
          pow_le_pow_left₀ (by positivity) h12HC _
        calc NumberField.house ((algebraMap (𝓞 K) K) (η t))
            ≤ ∑ ij : Fin (n + 1) × Fin (n + 1),
                NumberField.house ((algebraMap (𝓞 K) K) (ξ ij * entry t ij.1.1 ij.2.1)) := by
              dsimp [η]
              rw [map_sum]
              exact NumberField.house_sum_le_sum_house _ _
          _ ≤ ∑ ij : Fin (n + 1) × Fin (n + 1),
                NumberField.house ((algebraMap (𝓞 K) K) (ξ ij)) *
                  NumberField.house ((algebraMap (𝓞 K) K) (entry t ij.1.1 ij.2.1)) := by
              refine Finset.sum_le_sum fun ij _ => ?_
              rw [map_mul]
              exact NumberField.house_mul_le _ _
          _ ≤ ∑ _ij : Fin (n + 1) × Fin (n + 1),
                (C_K ^ 2 * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd) * E_t := by
              refine Finset.sum_le_sum fun ij _ => ?_
              exact mul_le_mul (hξ_house ij)
                (hentry_house t ij.1.1 ij.2.1 (Nat.lt_succ_iff.mp ij.1.isLt)
                  (Nat.lt_succ_iff.mp ij.2.isLt))
                (NumberField.house_nonneg _) (by positivity)
          _ = (((n + 1) * (n + 1) : ℕ) : ℝ) *
                (C_K ^ 2 * (((n + 1) * (n + 1) : ℕ) : ℝ) * A_bd) * E_t := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          _ ≤ tauE0 C n M * E_t := mul_le_mul_of_nonneg_right habsorb hE_t_nn
          _ ≤ tauE0 C n M * (C ^ (n + t) * ((n + t : ℕ) : ℝ) ^ t) := by
              have htau0_nn : 0 ≤ tauE0 C n M := by dsimp [tauE0]; positivity
              refine mul_le_mul_of_nonneg_left ?_ htau0_nn
              dsimp [E_t]
              gcongr
          _ = tauE1 C n M t := by dsimp [tauE1]; ring
      have hD_le_tauE1 : (D : ℝ) ^ (2 * n + 2 * t) ≤ tauE1 C n M t := by
        have hDsqC : (D : ℝ) ^ 2 ≤ C := by
          have h1 : (D : ℝ) ^ 2 ≤ H₀ ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD_le_H₀ 2
          have h2 : (1 : ℝ) ≤ C_K ^ 2 := one_le_pow₀ hCK_ge1
          have h3 : (0 : ℝ) ≤ H₀ ^ 2 := sq_nonneg H₀
          dsimp [C]
          nlinarith only [h1, h2, h3]
        have hDpow : (D : ℝ) ^ (2 * n + 2 * t) ≤ C ^ (n + t) := by
          rw [show 2 * n + 2 * t = 2 * (n + t) by omega, pow_mul]
          exact pow_le_pow_left₀ (sq_nonneg _) hDsqC (n + t)
        have hE0_ge1 : 1 ≤ tauE0 C n M := by
          dsimp [tauE0]
          exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC_ge1) (one_le_nat_add_pow n M)
        have hT_ge1 : (1 : ℝ) ≤ ((n + t : ℕ) : ℝ) ^ t := one_le_nat_add_pow n t
        calc (D : ℝ) ^ (2 * n + 2 * t)
            ≤ C ^ (n + t) := hDpow
          _ = C ^ (n + t) * 1 * 1 := by ring
          _ ≤ C ^ (n + t) * tauE0 C n M * ((n + t : ℕ) : ℝ) ^ t := by gcongr
          _ = tauE1 C n M t := rfl
      rw [hnorm_η] at hliouv
      calc (1 : ℝ)
          ≤ ((D : ℝ) ^ (2 * n + 2 * t) * ‖iteratedDeriv t (tauEval L P) (L.ω₁ / 2)‖) *
              NumberField.house ((algebraMap (𝓞 K) K) (η t)) ^ (d - 1) := hliouv
        _ ≤ (tauE1 C n M t * ‖iteratedDeriv t (tauEval L P) (L.ω₁ / 2)‖) *
              tauE1 C n M t ^ (d - 1) := by
            have hpow_house :
                NumberField.house ((algebraMap (𝓞 K) K) (η t)) ^ (d - 1) ≤
                  tauE1 C n M t ^ (d - 1) :=
              pow_le_pow_left₀ (NumberField.house_nonneg _) hhouse_η (d - 1)
            have hmul_left :
                (D : ℝ) ^ (2 * n + 2 * t) * ‖iteratedDeriv t (tauEval L P) (L.ω₁ / 2)‖ ≤
                  tauE1 C n M t * ‖iteratedDeriv t (tauEval L P) (L.ω₁ / 2)‖ :=
              mul_le_mul_of_nonneg_right hD_le_tauE1 (norm_nonneg _)
            exact mul_le_mul hmul_left hpow_house
              (pow_nonneg (NumberField.house_nonneg _) _)
              (mul_nonneg (by dsimp [tauE1, tauE0]; positivity) (norm_nonneg _))
        _ = ‖iteratedDeriv t (tauEval L P) (L.ω₁ / 2)‖ *
              (tauE1 C n M t * tauE1 C n M t ^ (d - 1)) := by ring
        _ = ‖iteratedDeriv t (tauEval L P) (L.ω₁ / 2)‖ * tauE1 C n M t ^ d := by
            rw [← pow_succ', Nat.sub_add_cancel hd_ge1]
  exact ⟨P, hP_ne, hP_deg0, hP_deg1, hP_norm, hvan, hliouville⟩

end MainTheorem

section Controls

/-- O3 control: both size budgets are at least 1 when `1 ≤ C`. -/
theorem o3_tauE0_and_tauE1_ge_one (C : ℝ) (n M t : ℕ) (hC : 1 ≤ C) :
    1 ≤ tauE0 C n M ∧ 1 ≤ tauE1 C n M t := by
  have hE0 : 1 ≤ tauE0 C n M := by
    dsimp [tauE0]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) (one_le_nat_add_pow n M)
  refine ⟨hE0, ?_⟩
  dsimp [tauE1]
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) hE0) (one_le_nat_add_pow n t)

/-- O3 control: a small nonzero constant polynomial violates the Liouville alternative with budget `E`. -/
theorem o3_constant_poly_violates_tau_liouville (L : PeriodPair) (E : ℝ) (hE : 0 < E) :
    iteratedDeriv 0 (tauEval L (MvPolynomial.C ((1 / (2 * E) : ℝ) : ℂ))) (L.ω₁ / 2) ≠ 0 ∧
      ¬ (1 ≤ ‖iteratedDeriv 0 (tauEval L (MvPolynomial.C ((1 / (2 * E) : ℝ) : ℂ))) (L.ω₁ / 2)‖ * E) := by
  have hval :
      iteratedDeriv 0 (tauEval L (MvPolynomial.C ((1 / (2 * E) : ℝ) : ℂ))) (L.ω₁ / 2) =
        ((1 / (2 * E) : ℝ) : ℂ) := by
    simp [tauEval, iteratedDeriv_zero]
  rw [hval]
  refine ⟨?_, ?_⟩
  · have hpos : (0 : ℝ) < 1 / (2 * E) := by positivity
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hhalf : 1 / (2 * E) * E = 1 / 2 := by
      field_simp [hE.ne']
    linarith

end Controls

end PiTower.Round8SchneiderTauJetArithmetic
