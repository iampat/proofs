import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PiTower.Verified.Round8SchneiderTauJetArithmetic
import PiTower.Verified.Round8SchneiderTauAndJInvariant
import PiTower.Verified.Round8PolynomialVectorFieldJets
import PiTower.Verified.Round8WeierstrassDifferentialRing
import PiTower.Verified.Round8SchneiderLatticePeriods
import PiTower.Verified.Round8WeierstrassAdditionAndDuplication
import PiTower.Verified.Round8SchneiderJetArithmetic
import PiTower.Verified.SchneiderEngine
import PiTower.Verified.Round8SchneiderPeriodTheorem

/-
One-variable Schneider-Lang criterion: the cardinality bound from jet arithmetic, extrapolation and a schedule,
the asymptotic schedule theorem `schneider_lang_schedule_bound`, and its applications to the Weierstrass function,
its derivative, and the exponential function.
-/

namespace PiTower.Staging.W22A3SchneiderLangCardBound

open Filter Topology
open scoped Polynomial
open PiTower.Round8SchneiderTauJetArithmetic (tauE0 tauE1 o3_tauE0_and_tauE1_ge_one)
open PiTower.Round8SchneiderTauAndJInvariant
  (tauE0_nonneg tauE1_nonneg tauE0_schedule_bound tauE1_schedule_bound)
open PiTower.Round8PolynomialVectorFieldJets (vecFieldD mvL1)
open PiTower.Round8WeierstrassDifferentialRing (eventually_eq_zero_of_iteratedDeriv_eq_zero)
open PiTower.Round8SchneiderLatticePeriods (schneider_all_nonzero_lattice_periods_transcendental)
open PiTower.Round8SchneiderEllipticFoundation
  (isAlgebraic_weierstrassP_half_omega1 weierstrassP_alg_indep ellipticTheta ellipticPsi
   differentiable_ellipticTheta differentiable_ellipticPsi
   ellipticPsi_of_notMem_lattice ellipticTheta_and_ellipticPsi_growth exists_ellipticTheta_ne_zero)
open PiTower.Round8WeierstrassDifferentialRing
  (weierPt weierDZ hasDerivAt_weierPt isPreconnected_compl_lattice weierDZ_X0 weierDZ_X1 weierDZ_X2 weierDZ_X3)
open PiTower.Round8WeierstrassAdditionAndDuplication
  (weierstrassP_add weierstrassP_two_mul weierstrassP_chord_deriv_law weierstrassP_tangent_deriv_law
   weierstrassP_sub_ne_zero)
open PiTower.Round8EllipticValenceAndComplexMultiplication (derivWeierstrassP_eq_zero_iff)
open PiTower.Round8SchneiderJetArithmetic (mon2 mon2_0 mon2_1 mon2_eq_iff)
open PiTower.SchneiderEngine (exp_poly_ne_zero_somewhere)
open PiTower.Round8SchneiderPeriodTheorem (schneider_period_omega1_transcendental)

/-- Cardinality bound of the one-variable Schneider-Lang theorem: finitely many points where all the functions
take values in a fixed number field. -/
def SchneiderLangCardBound : Prop := ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (N ρ S : ℕ), 1 ≤ ρ → ∀ (Q : Fin (N + 2) → MvPolynomial (Fin (N + 2)) ℤ) (f : Fin (N + 2) → ℂ → ℂ) (U : Set ℂ), IsOpen U → IsPreconnected U → (∀ z ∈ U, ∀ i : Fin (N + 2), HasDerivAt (f i) (MvPolynomial.aeval (fun j : Fin (N + 2) => f j z) (Q i)) z) → (∀ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 → ∃ z ∈ U, MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P ≠ 0) → (∃ Θ Ψ₀ Ψ₁ : ℂ → ℂ, Differentiable ℂ Θ ∧ Differentiable ℂ Ψ₀ ∧ Differentiable ℂ Ψ₁ ∧ (∃ z : ℂ, Θ z ≠ 0) ∧ (∀ z ∈ U, Ψ₀ z = Θ z * f 0 z ∧ Ψ₁ z = Θ z * f 1 z) ∧ ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ z : ℂ, ‖Θ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ ρ) ∧ ‖Ψ₀ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ ρ) ∧ ‖Ψ₁ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ ρ)) → ∀ w : Fin S → ℂ, Function.Injective w → (∀ r : Fin S, w r ∈ U) → (∀ (r : Fin S) (i : Fin (N + 2)), f i (w r) ∈ K) → S ≤ (4 * Module.finrank ℚ K + 6) * ρ + 1

/-- A polynomial in two functions analytic at `z` is analytic at `z`. -/
theorem analyticAt_eval_pair (g₀ g₁ : ℂ → ℂ) (z : ℂ) (h₀ : AnalyticAt ℂ g₀ z) (h₁ : AnalyticAt ℂ g₁ z)
    (P : MvPolynomial (Fin 2) ℂ) :
    AnalyticAt ℂ (fun w => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then g₀ w else g₁ w) P) z := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using analyticAt_const
  | add p q hp hq =>
    exact (hp.add hq).congr (Eventually.of_forall fun w => by simp)
  | mul_X p i hp =>
    have hX : AnalyticAt ℂ (fun w => if i = 0 then g₀ w else g₁ w) z := by
      by_cases hi : i = 0
      · simpa [hi] using h₀
      · simpa [hi] using h₁
    exact (hp.mul hX).congr (Eventually.of_forall fun w => by simp)

/-- The cardinality bound from jet arithmetic, extrapolation and the schedule. -/
theorem schneider_lang_card_bound_of_interfaces
    (hjet : ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (N S : ℕ), 1 ≤ S → ∀ (Q : Fin (N + 2) → MvPolynomial (Fin (N + 2)) ℤ) (f : Fin (N + 2) → ℂ → ℂ) (U : Set ℂ), IsOpen U → (∀ z ∈ U, ∀ i : Fin (N + 2), HasDerivAt (f i) (MvPolynomial.aeval (fun j : Fin (N + 2) => f j z) (Q i)) z) → ∀ w : Fin S → ℂ, (∀ r : Fin S, w r ∈ U) → (∀ (r : Fin S) (i : Fin (N + 2)), f i (w r) ∈ K) → ∃ C : ℝ, 1 ≤ C ∧ ∀ n M : ℕ, 1 ≤ M → 2 * S * M ≤ (n + 1) * (n + 1) → ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧ P.degreeOf 0 ≤ n ∧ P.degreeOf 1 ≤ n ∧ (∑ a ∈ P.support, ‖P.coeff a‖) ≤ tauE0 C n M ∧ (∀ r : Fin S, ∀ t < M, iteratedDeriv t (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P) (w r) = 0) ∧ ∀ (r : Fin S) (t : ℕ), iteratedDeriv t (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P) (w r) = 0 ∨ 1 ≤ ‖iteratedDeriv t (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P) (w r)‖ * tauE1 C n M t ^ (Module.finrank ℚ K))
    (hext : ∀ (ρ S : ℕ), 1 ≤ ρ → 1 ≤ S → ∀ (f₀ f₁ Θ Ψ₀ Ψ₁ : ℂ → ℂ) (U : Set ℂ), IsOpen U → Differentiable ℂ Θ → Differentiable ℂ Ψ₀ → Differentiable ℂ Ψ₁ → (∃ z : ℂ, Θ z ≠ 0) → (∀ z ∈ U, AnalyticAt ℂ f₀ z ∧ AnalyticAt ℂ f₁ z ∧ Ψ₀ z = Θ z * f₀ z ∧ Ψ₁ z = Θ z * f₁ z) → (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ z : ℂ, ‖Θ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ ρ) ∧ ‖Ψ₀ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ ρ) ∧ ‖Ψ₁ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ ρ)) → ∀ w : Fin S → ℂ, Function.Injective w → (∀ r : Fin S, w r ∈ U) → ∃ A w_max : ℝ, 1 ≤ A ∧ 0 < w_max ∧ ∀ (n t₀ : ℕ) (r₀ : Fin S) (P : MvPolynomial (Fin 2) ℂ), P.degreeOf 0 ≤ n → P.degreeOf 1 ≤ n → (∀ r : Fin S, ∀ t < t₀, iteratedDeriv t (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f₀ z else f₁ z) P) (w r) = 0) → ∀ R : ℝ, 2 ≤ R → 4 * w_max ≤ R → ‖iteratedDeriv t₀ (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f₀ z else f₁ z) P) (w r₀)‖ ≤ (t₀.factorial : ℝ) * (∑ a ∈ P.support, ‖P.coeff a‖) * A ^ n * Real.exp (A * (n : ℝ) * R ^ ρ) * (3 * w_max / R) ^ (t₀ * (S - 1)))
    (hsch : ∀ (d ρ S : ℕ) (C A w_max : ℝ), 1 ≤ d → 1 ≤ ρ → (4 * d + 6) * ρ + 2 ≤ S → 1 ≤ C → 1 ≤ A → 0 < w_max → ∃ n M : ℕ, 1 ≤ M ∧ 2 * S * M ≤ (n + 1) * (n + 1) ∧ ∀ t₀ : ℕ, M ≤ t₀ → ∃ R : ℝ, 2 ≤ R ∧ 4 * w_max ≤ R ∧ (t₀.factorial : ℝ) * tauE0 C n M * A ^ n * Real.exp (A * (n : ℝ) * R ^ ρ) * (3 * w_max / R) ^ (t₀ * (S - 1)) * tauE1 C n M t₀ ^ d < 1) :
    SchneiderLangCardBound := by
  intro K _ N ρ S hρ Q f U hU hUc hf halg hΘ w hw hwU hwK
  obtain ⟨Θ, Ψ₀, Ψ₁, hΘd, hΨ₀d, hΨ₁d, hΘne, hrel, hgrowth⟩ := hΘ
  by_contra hS
  have hS2 : (4 * Module.finrank ℚ K + 6) * ρ + 2 ≤ S := by omega
  have hS1 : 1 ≤ S := by omega
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨C, hC, haux⟩ := hjet K N S hS1 Q f U hU hf w hwU hwK
  have hfan : ∀ z ∈ U, ∀ i : Fin (N + 2), AnalyticAt ℂ (f i) z := by
    intro z hz i
    have hdiff : DifferentiableOn ℂ (f i) U :=
      fun y hy => (hf y hy i).differentiableAt.differentiableWithinAt
    exact hdiff.analyticAt (hU.mem_nhds hz)
  obtain ⟨A, wmax, hA, hwmax, hbound⟩ := hext ρ S hρ hS1 (f 0) (f 1) Θ Ψ₀ Ψ₁ U hU hΘd hΨ₀d hΨ₁d hΘne
    (fun z hz => ⟨hfan z hz 0, hfan z hz 1, (hrel z hz).1, (hrel z hz).2⟩) hgrowth w hw hwU
  obtain ⟨n, M, hM, hnM, hsched⟩ := hsch (Module.finrank ℚ K) ρ S C A wmax hd hρ hS2 hC hA hwmax
  obtain ⟨P, hP, hdeg0, hdeg1, hnorm, hvan, hliou⟩ := haux n M hM hnM
  have hall : ∀ t : ℕ, ∀ r : Fin S, iteratedDeriv t (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P) (w r) = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro r
      by_cases htM : t < M
      · exact hvan r t htM
      · have htM' : M ≤ t := Nat.le_of_not_lt htM
        obtain ⟨R, hR2, hRw, hlt⟩ := hsched t htM'
        have hb := hbound n t r P hdeg0 hdeg1 (fun r' s hs => ih s hs r') R hR2 hRw
        rcases hliou r t with h0 | h1
        · exact h0
        · exfalso
          have hRpos : 0 < R := by linarith
          have hA0 : 0 ≤ A := by linarith
          have hE1 : 0 ≤ tauE1 C n M t ^ (Module.finrank ℚ K) :=
            pow_nonneg (le_trans zero_le_one (o3_tauE0_and_tauE1_ge_one C n M t hC).2) _
          have hq : 0 ≤ 3 * wmax / R := by positivity
          have h3 : (t.factorial : ℝ) * (∑ a ∈ P.support, ‖P.coeff a‖) * A ^ n *
                Real.exp (A * (n : ℝ) * R ^ ρ) * (3 * wmax / R) ^ (t * (S - 1)) ≤
              (t.factorial : ℝ) * tauE0 C n M * A ^ n *
                Real.exp (A * (n : ℝ) * R ^ ρ) * (3 * wmax / R) ^ (t * (S - 1)) := by
            gcongr
          have h2 := mul_le_mul_of_nonneg_right hb hE1
          have h4 := mul_le_mul_of_nonneg_right h3 hE1
          linarith
  have han : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P) U :=
    fun z hz => analyticAt_eval_pair (f 0) (f 1) z (hfan z hz 0) (hfan z hz 1) P
  let r₀ : Fin S := ⟨0, by omega⟩
  have hev : ∀ᶠ z in 𝓝 (w r₀), (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P) z = 0 :=
    eventually_eq_zero_of_iteratedDeriv_eq_zero _ (w r₀) (han _ (hwU r₀)) (fun t => hall t r₀)
  have hzero : Set.EqOn (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P) 0 U :=
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc (hwU r₀) hev
  obtain ⟨z, hz, hne⟩ := halg P hP
  exact hne (hzero hz)

/-- Multiples of a nonzero algebraic number avoid the lattice when `g₂`, `g₃` are algebraic. -/
theorem nat_mul_notMem_lattice_of_isAlgebraic :
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ →
      ∀ u : ℂ, IsAlgebraic ℚ u → u ≠ 0 → ∀ k : ℕ, 1 ≤ k → (k : ℂ) * u ∉ L.lattice := by
  intro L hg₂ hg₃ u hu hu0 k hk hmem
  have hk0 : (k : ℂ) ≠ 0 := by
    have : 0 < k := hk
    exact_mod_cast this.ne'
  have htr := schneider_all_nonzero_lattice_periods_transcendental L hg₂ hg₃ _ hmem
    (mul_ne_zero hk0 hu0)
  exact htr ((isAlgebraic_natCast k).mul hu)

/-- `℘' u` is algebraic when `g₂`, `g₃` and `℘ u` are. -/
theorem isAlgebraic_derivWeierstrassP_of_isAlgebraic :
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ →
      ∀ u : ℂ, u ∉ L.lattice → IsAlgebraic ℚ (PeriodPair.weierstrassP L u) →
        IsAlgebraic ℚ (PeriodPair.derivWeierstrassP L u) := by
  intro L hg₂ hg₃ u hu hp
  refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
  rw [L.derivWeierstrassP_sq u hu]
  have h4 : IsAlgebraic ℚ (4 : ℂ) := by
    simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (4 : ℚ)
  exact ((h4.mul (hp.pow 3)).sub (hg₂.mul hp)).sub hg₃

/-- Values of `℘` and `℘'` at the multiples `k * u` stay in every intermediate field that
contains `g₂`, `℘ u` and `℘' u`. -/
theorem weierstrassP_nat_mul_mem :
    ∀ (L : PeriodPair) (K : IntermediateField ℚ ℂ) (u : ℂ),
      L.g₂ ∈ K → PeriodPair.weierstrassP L u ∈ K → PeriodPair.derivWeierstrassP L u ∈ K →
      (∀ k : ℕ, 1 ≤ k → (k : ℂ) * u ∉ L.lattice) →
      ∀ k : ℕ, 1 ≤ k →
        PeriodPair.weierstrassP L ((k : ℂ) * u) ∈ K ∧
          PeriodPair.derivWeierstrassP L ((k : ℂ) * u) ∈ K := by
  intro L K u hg hp hq hnot
  have hu : u ∉ L.lattice := by simpa using hnot 1 le_rfl
  have h2u : (2 : ℂ) * u ∉ L.lattice := by simpa using hnot 2 (by norm_num)
  have hnum : ∀ n : ℕ, (n : ℂ) ∈ K := fun n => natCast_mem K n
  have h2 : (2 : ℂ) ∈ K := by simp
  have h4 : (4 : ℂ) ∈ K := by simp
  have h6 : (6 : ℂ) ∈ K := by simp
  -- the value of `6 ℘² - g₂ / 2` at `u`
  have hT : 6 * PeriodPair.weierstrassP L u ^ 2 - L.g₂ / 2 ∈ K :=
    K.sub_mem (K.mul_mem h6 (K.pow_mem hp 2)) (K.div_mem hg h2)
  have hq0 : PeriodPair.derivWeierstrassP L u ≠ 0 :=
    (derivWeierstrassP_eq_zero_iff L u hu).not.mpr h2u
  -- the case `k = 2`
  have hdup : PeriodPair.weierstrassP L ((2 : ℂ) * u) ∈ K ∧
      PeriodPair.derivWeierstrassP L ((2 : ℂ) * u) ∈ K := by
    have hd := weierstrassP_two_mul L u hu h2u
    have ht := weierstrassP_tangent_deriv_law L u hu h2u
    have hval : PeriodPair.weierstrassP L ((2 : ℂ) * u) =
        (6 * PeriodPair.weierstrassP L u ^ 2 - L.g₂ / 2) ^ 2 /
          (4 * PeriodPair.derivWeierstrassP L u ^ 2) - 2 * PeriodPair.weierstrassP L u := by
      rw [eq_sub_iff_add_eq, eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hq0))]
      linear_combination hd
    have hP2 : PeriodPair.weierstrassP L ((2 : ℂ) * u) ∈ K := by
      rw [hval]
      exact K.sub_mem (K.div_mem (K.pow_mem hT 2) (K.mul_mem h4 (K.pow_mem hq 2))) (K.mul_mem h2 hp)
    have hval' : PeriodPair.derivWeierstrassP L ((2 : ℂ) * u) =
        -PeriodPair.derivWeierstrassP L u -
          (6 * PeriodPair.weierstrassP L u ^ 2 - L.g₂ / 2) *
            (PeriodPair.weierstrassP L ((2 : ℂ) * u) - PeriodPair.weierstrassP L u) /
            PeriodPair.derivWeierstrassP L u := by
      have hX : (6 * PeriodPair.weierstrassP L u ^ 2 - L.g₂ / 2) *
          (PeriodPair.weierstrassP L ((2 : ℂ) * u) - PeriodPair.weierstrassP L u) /
          PeriodPair.derivWeierstrassP L u =
          -(PeriodPair.derivWeierstrassP L ((2 : ℂ) * u) + PeriodPair.derivWeierstrassP L u) := by
        rw [div_eq_iff hq0]
        linear_combination ht
      rw [hX]
      ring
    refine ⟨hP2, ?_⟩
    rw [hval']
    exact K.sub_mem (K.neg_mem hq) (K.div_mem (K.mul_mem hT (K.sub_mem hP2 hp)) hq)
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simpa using And.intro hp hq
  | succ k hk ih =>
    obtain ⟨ihp, ihq⟩ := ih
    rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · simpa using hdup
    · -- `k ≥ 2`: addition law at `z = k u`, `w = u`
      have hz : (k : ℂ) * u ∉ L.lattice := hnot k hk
      have hzw : (k : ℂ) * u + u ∉ L.lattice := by
        have := hnot (k + 1) (by omega)
        rwa [show ((k + 1 : ℕ) : ℂ) * u = (k : ℂ) * u + u by push_cast; ring] at this
      have hsub : (k : ℂ) * u - u ∉ L.lattice := by
        have := hnot (k - 1) (by omega)
        rwa [show ((k - 1 : ℕ) : ℂ) * u = (k : ℂ) * u - u by
          rw [Nat.cast_sub (by omega)]; push_cast; ring] at this
      have hadd := weierstrassP_add L ((k : ℂ) * u) u hz hu hzw hsub
      have hchord := weierstrassP_chord_deriv_law L ((k : ℂ) * u) u hz hu hzw
      have hne := weierstrassP_sub_ne_zero L hz hu hsub hzw
      have harg : ((k + 1 : ℕ) : ℂ) * u = (k : ℂ) * u + u := by push_cast; ring
      rw [harg]
      have hPk1 : PeriodPair.weierstrassP L ((k : ℂ) * u + u) ∈ K := by
        rw [hadd]
        exact K.add_mem (K.sub_mem (K.neg_mem ihp) hp)
          (K.div_mem (K.pow_mem (K.div_mem (K.sub_mem ihq hq) (K.sub_mem ihp hp)) 2) h4)
      refine ⟨hPk1, ?_⟩
      have hval' : PeriodPair.derivWeierstrassP L ((k : ℂ) * u + u) =
          -PeriodPair.derivWeierstrassP L ((k : ℂ) * u) -
            (PeriodPair.derivWeierstrassP L ((k : ℂ) * u) - PeriodPair.derivWeierstrassP L u) *
              (PeriodPair.weierstrassP L ((k : ℂ) * u + u) - PeriodPair.weierstrassP L ((k : ℂ) * u)) /
              (PeriodPair.weierstrassP L ((k : ℂ) * u) - PeriodPair.weierstrassP L u) := by
        have hX : (PeriodPair.derivWeierstrassP L ((k : ℂ) * u) - PeriodPair.derivWeierstrassP L u) *
            (PeriodPair.weierstrassP L ((k : ℂ) * u + u) - PeriodPair.weierstrassP L ((k : ℂ) * u)) /
            (PeriodPair.weierstrassP L ((k : ℂ) * u) - PeriodPair.weierstrassP L u) =
            -(PeriodPair.derivWeierstrassP L ((k : ℂ) * u + u) +
              PeriodPair.derivWeierstrassP L ((k : ℂ) * u)) := by
          rw [div_eq_iff hne]
          linear_combination hchord
        rw [hX]
        ring
      rw [hval']
      exact K.sub_mem (K.neg_mem ihq)
        (K.div_mem (K.mul_mem (K.sub_mem ihq hq) (K.sub_mem hPk1 ihp)) (K.sub_mem ihp hp))

/-- Schneider's theorem on `℘ u` at a nonzero algebraic point, from the cardinality bound. -/
theorem schneider_weierstrassP_transcendental_of_card_bound :
    SchneiderLangCardBound →
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → ∀ u : ℂ, IsAlgebraic ℚ u → u ≠ 0 → Transcendental ℚ (PeriodPair.weierstrassP L u) := by
  intro hcard L hg₂ hg₃ u hu hu0 hp
  have hnot := nat_mul_notMem_lattice_of_isAlgebraic L hg₂ hg₃ u hu hu0
  have hu_not : u ∉ L.lattice := by simpa using hnot 1 le_rfl
  have hq := isAlgebraic_derivWeierstrassP_of_isAlgebraic L hg₂ hg₃ u hu_not hp
  let G : Set ℂ := {L.g₂, u, PeriodPair.weierstrassP L u, PeriodPair.derivWeierstrassP L u}
  have hfin : FiniteDimensional ℚ (IntermediateField.adjoin ℚ G) :=
    IntermediateField.finiteDimensional_adjoin fun x hx => by
      simp only [G, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [hg₂.isIntegral, hu.isIntegral, hp.isIntegral, hq.isIntegral]
  have hmem : ∀ x ∈ G, x ∈ IntermediateField.adjoin ℚ G :=
    fun x hx => IntermediateField.subset_adjoin ℚ _ hx
  have h1 : L.g₂ ∈ IntermediateField.adjoin ℚ G := hmem _ (by simp [G])
  have h3 : u ∈ IntermediateField.adjoin ℚ G := hmem _ (by simp [G])
  have h4 : PeriodPair.weierstrassP L u ∈ IntermediateField.adjoin ℚ G := hmem _ (by simp [G])
  have h5 : PeriodPair.derivWeierstrassP L u ∈ IntermediateField.adjoin ℚ G := hmem _ (by simp [G])
  let Q : Fin 4 → MvPolynomial (Fin 4) ℤ := fun i =>
    if i = 0 then 1 else if i = 1 then MvPolynomial.X 2
    else if i = 2 then 6 * MvPolynomial.X 1 ^ 2 - MvPolynomial.X 3 else 0
  let f : Fin 4 → ℂ → ℂ := fun i z => weierPt L z i
  have hODE : ∀ z ∈ (L.lattice : Set ℂ)ᶜ, ∀ i : Fin 4,
      HasDerivAt (f i) (MvPolynomial.aeval (fun j : Fin 4 => f j z) (Q i)) z := by
    intro z hz i
    have h := hasDerivAt_weierPt L hz i
    have hQ : weierDZ (MvPolynomial.X i) = Q i := by
      fin_cases i <;> simp [Q, weierDZ_X0, weierDZ_X1, weierDZ_X2, weierDZ_X3]
    rw [hQ] at h
    exact h
  have halg : ∀ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 → ∃ z ∈ (L.lattice : Set ℂ)ᶜ,
      MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P ≠ 0 := by
    intro P hP
    obtain ⟨z, hz, hne⟩ := weierstrassP_alg_indep L P hP
    exact ⟨z, hz, by simpa [f, weierPt] using hne⟩
  obtain ⟨C₁, C₂, hC₁, hC₂, hgr⟩ := ellipticTheta_and_ellipticPsi_growth L
  have hΘ : ∃ Θ Ψ₀ Ψ₁ : ℂ → ℂ, Differentiable ℂ Θ ∧ Differentiable ℂ Ψ₀ ∧ Differentiable ℂ Ψ₁ ∧
      (∃ z : ℂ, Θ z ≠ 0) ∧
      (∀ z ∈ (L.lattice : Set ℂ)ᶜ, Ψ₀ z = Θ z * f 0 z ∧ Ψ₁ z = Θ z * f 1 z) ∧
      ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ z : ℂ,
        ‖Θ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ 2) ∧
        ‖Ψ₀ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ 2) ∧
        ‖Ψ₁ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ 2) := by
    refine ⟨fun z => ellipticTheta L z ^ 2, fun z => ellipticTheta L z ^ 2 * z, ellipticPsi L,
      (differentiable_ellipticTheta L).pow 2,
      ((differentiable_ellipticTheta L).pow 2).mul differentiable_id,
      differentiable_ellipticPsi L, ?_, ?_, ?_⟩
    · obtain ⟨z, hz⟩ := exists_ellipticTheta_ne_zero L
      exact ⟨z, pow_ne_zero 2 hz⟩
    · intro z hz
      refine ⟨by simp [f, weierPt], ?_⟩
      simpa [f, weierPt] using ellipticPsi_of_notMem_lattice L hz
    · refine ⟨C₁ ^ 2 + C₁, 2 * C₂ + 1, by positivity, by positivity, fun z => ?_⟩
      obtain ⟨hθ, hψ⟩ := hgr z
      set E : ℝ := Real.exp (C₂ * ‖z‖ ^ 2) with hE
      set X : ℝ := Real.exp (‖z‖ ^ 2) with hX
      have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
      have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
      have hzX : ‖z‖ ≤ X := by
        have h := Real.add_one_le_exp (‖z‖ ^ 2)
        nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]
      have hEEX : Real.exp ((2 * C₂ + 1) * ‖z‖ ^ 2) = E * E * X := by
        rw [hE, hX, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [hEEX]
      have hθ0 : 0 ≤ ‖ellipticTheta L z‖ := norm_nonneg _
      have hθsq : ‖ellipticTheta L z‖ ^ 2 ≤ C₁ ^ 2 * (E * E) := by
        calc ‖ellipticTheta L z‖ ^ 2 ≤ (C₁ * E) ^ 2 := pow_le_pow_left₀ hθ0 hθ 2
          _ = C₁ ^ 2 * (E * E) := by ring
      have hEE : 0 ≤ E * E := by positivity
      have hCEE : 0 ≤ C₁ ^ 2 * (E * E) := by positivity
      have hCX : 0 ≤ C₁ * (E * E * X) := by positivity
      have hEX : E * E ≤ E * E * X := by nlinarith
      have hE_le : E ≤ E * E * X := by nlinarith
      refine ⟨?_, ?_, ?_⟩
      · rw [norm_pow]
        nlinarith
      · rw [norm_mul, norm_pow]
        have h2 : ‖ellipticTheta L z‖ ^ 2 * ‖z‖ ≤ C₁ ^ 2 * (E * E) * X :=
          mul_le_mul hθsq hzX (norm_nonneg z) hCEE
        nlinarith
      · have h2 : C₁ * E ≤ C₁ * (E * E * X) := mul_le_mul_of_nonneg_left hE_le hC₁.le
        nlinarith [sq_nonneg C₁, mul_nonneg (sq_nonneg C₁) (mul_nonneg hEE (le_trans zero_le_one hX1))]
  let w : Fin ((4 * Module.finrank ℚ (IntermediateField.adjoin ℚ G) + 6) * 2 + 2) → ℂ :=
    fun r => ((r.val + 1 : ℕ) : ℂ) * u
  have hw_inj : Function.Injective w := by
    intro a b hab
    have h := mul_right_cancel₀ hu0 hab
    have h' : a.val + 1 = b.val + 1 := by exact_mod_cast h
    exact Fin.ext (by omega)
  have hwU : ∀ r, w r ∈ (L.lattice : Set ℂ)ᶜ := fun r => hnot (r.val + 1) (by omega)
  have hwK : ∀ r (i : Fin 4), f i (w r) ∈ IntermediateField.adjoin ℚ G := by
    intro r i
    obtain ⟨hP, hQ'⟩ := weierstrassP_nat_mul_mem L _ u h1 h4 h5 hnot (r.val + 1) (by omega)
    have h2 : (2 : ℂ) ∈ IntermediateField.adjoin ℚ G := by simp
    fin_cases i
    · exact (IntermediateField.adjoin ℚ G).mul_mem (natCast_mem _ _) h3
    · exact hP
    · exact hQ'
    · exact (IntermediateField.adjoin ℚ G).div_mem h1 h2
  have hbound := hcard (IntermediateField.adjoin ℚ G) 2 2 _ (by norm_num) Q f (L.lattice : Set ℂ)ᶜ
    L.isClosed_lattice.isOpen_compl (isPreconnected_compl_lattice L) hODE halg hΘ w hw_inj hwU hwK
  omega

/-- The functions `z` and `exp z` are algebraically independent. -/
theorem exp_alg_indep (P : MvPolynomial (Fin 2) ℂ) (hP : P ≠ 0) :
    ∃ z : ℂ, MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z else Complex.exp z) P ≠ 0 := by
  classical
  obtain ⟨a₀, ha₀⟩ := MvPolynomial.ne_zero_iff.mp hP
  have hsup : a₀ ∈ P.support := MvPolynomial.mem_support_iff.mpr ha₀
  let c : Fin (P.degreeOf 0 + 1) × Fin (P.degreeOf 1 + 1) → ℂ := fun p => P.coeff (mon2 p.1.1 p.2.1)
  have hmon : ∀ a : Fin 2 →₀ ℕ, mon2 (a 0) (a 1) = a := by
    intro a
    ext k
    fin_cases k <;> simp
  have hc_ne : ∃ p : Fin (P.degreeOf 0 + 1) × Fin (P.degreeOf 1 + 1), c p ≠ 0 :=
    ⟨(⟨a₀ 0, Nat.lt_succ_of_le (MvPolynomial.monomial_le_degreeOf 0 hsup)⟩,
      ⟨a₀ 1, Nat.lt_succ_of_le (MvPolynomial.monomial_le_degreeOf 1 hsup)⟩), by
      simpa [c, hmon] using ha₀⟩
  obtain ⟨z₀, hz₀⟩ := exp_poly_ne_zero_somewhere (lam := 1) one_ne_zero c hc_ne
  refine ⟨z₀, ?_⟩
  have heval : MvPolynomial.eval (fun j : Fin 2 => if j = 0 then z₀ else Complex.exp z₀) P =
      ∑ j : Fin (P.degreeOf 0 + 1), ∑ k : Fin (P.degreeOf 1 + 1),
        c (j, k) * z₀ ^ j.1 * Complex.exp ((k.1 : ℂ) * 1 * z₀) := by
    rw [MvPolynomial.eval_eq']
    let g : Fin (P.degreeOf 0 + 1) × Fin (P.degreeOf 1 + 1) → (Fin 2 →₀ ℕ) :=
      fun p => mon2 p.1.1 p.2.1
    have hg_inj : Function.Injective g := fun p q hpq => by
      have h := mon2_eq_iff hpq
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    have hsub : P.support ⊆ Finset.univ.image g := by
      intro a ha
      refine Finset.mem_image.mpr
        ⟨(⟨a 0, Nat.lt_succ_of_le (MvPolynomial.monomial_le_degreeOf 0 ha)⟩,
          ⟨a 1, Nat.lt_succ_of_le (MvPolynomial.monomial_le_degreeOf 1 ha)⟩), Finset.mem_univ _, ?_⟩
      exact hmon a
    rw [Finset.sum_subset hsub
      (fun a _ ha => by rw [MvPolynomial.notMem_support_iff.mp ha, zero_mul])]
    rw [Finset.sum_image (fun p _ q _ hpq => hg_inj hpq), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [g, c, Fin.prod_univ_two, mon2_0, mon2_1, mul_one, Complex.exp_nat_mul]
    simp [mul_assoc]
  rw [heval]
  exact hz₀

/-- The Hermite-Lindemann theorem from the cardinality bound. -/
theorem hermite_lindemann_of_schneider_lang :
    SchneiderLangCardBound →
    ∀ α : ℂ, α ≠ 0 → IsAlgebraic ℚ α → Transcendental ℚ (Complex.exp α) := by
  intro hcard α hα0 hα hexp
  let G : Set ℂ := {α, Complex.exp α}
  have hfin : FiniteDimensional ℚ (IntermediateField.adjoin ℚ G) :=
    IntermediateField.finiteDimensional_adjoin fun x hx => by
      simp only [G, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      exacts [hα.isIntegral, hexp.isIntegral]
  have h1 : α ∈ IntermediateField.adjoin ℚ G := IntermediateField.subset_adjoin ℚ _ (by simp [G])
  have h2 : Complex.exp α ∈ IntermediateField.adjoin ℚ G :=
    IntermediateField.subset_adjoin ℚ _ (by simp [G])
  let Q : Fin 2 → MvPolynomial (Fin 2) ℤ := fun i => if i = 0 then 1 else MvPolynomial.X 1
  let f : Fin 2 → ℂ → ℂ := fun i z => if i = 0 then z else Complex.exp z
  have hODE : ∀ z ∈ (Set.univ : Set ℂ), ∀ i : Fin 2,
      HasDerivAt (f i) (MvPolynomial.aeval (fun j : Fin 2 => f j z) (Q i)) z := by
    intro z _ i
    fin_cases i
    · simpa [f, Q] using hasDerivAt_id' z
    · simpa [f, Q] using Complex.hasDerivAt_exp z
  have halg : ∀ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 → ∃ z ∈ (Set.univ : Set ℂ),
      MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P ≠ 0 := by
    intro P hP
    obtain ⟨z, hz⟩ := exp_alg_indep P hP
    exact ⟨z, Set.mem_univ z, by simpa [f] using hz⟩
  have hΘ : ∃ Θ Ψ₀ Ψ₁ : ℂ → ℂ, Differentiable ℂ Θ ∧ Differentiable ℂ Ψ₀ ∧ Differentiable ℂ Ψ₁ ∧
      (∃ z : ℂ, Θ z ≠ 0) ∧
      (∀ z ∈ (Set.univ : Set ℂ), Ψ₀ z = Θ z * f 0 z ∧ Ψ₁ z = Θ z * f 1 z) ∧
      ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ z : ℂ,
        ‖Θ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ 1) ∧
        ‖Ψ₀ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ 1) ∧
        ‖Ψ₁ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ 1) := by
    refine ⟨fun _ => 1, fun z => z, Complex.exp, differentiable_const 1, differentiable_id,
      Complex.differentiable_exp, ⟨0, one_ne_zero⟩, fun z _ => ⟨by simp [f], by simp [f]⟩,
      1, 1, one_pos, one_pos, fun z => ?_⟩
    have hx : ‖z‖ ≤ Real.exp ‖z‖ := by
      have := Real.add_one_le_exp ‖z‖
      linarith
    have h1e : 1 ≤ Real.exp ‖z‖ := Real.one_le_exp (norm_nonneg z)
    refine ⟨by simp, by simpa using hx, ?_⟩
    rw [Complex.norm_exp]
    simpa using Real.exp_le_exp.mpr (Complex.re_le_norm z)
  let w : Fin ((4 * Module.finrank ℚ (IntermediateField.adjoin ℚ G) + 6) * 1 + 2) → ℂ :=
    fun r => ((r.val + 1 : ℕ) : ℂ) * α
  have hw_inj : Function.Injective w := by
    intro a b hab
    have h := mul_right_cancel₀ hα0 hab
    have h' : a.val + 1 = b.val + 1 := by exact_mod_cast h
    exact Fin.ext (by omega)
  have hwK : ∀ r (i : Fin 2), f i (w r) ∈ IntermediateField.adjoin ℚ G := by
    intro r i
    fin_cases i
    · exact (IntermediateField.adjoin ℚ G).mul_mem (natCast_mem _ _) h1
    · show Complex.exp (((r.val + 1 : ℕ) : ℂ) * α) ∈ IntermediateField.adjoin ℚ G
      rw [Complex.exp_nat_mul]
      exact pow_mem h2 _
  have hbound := hcard (IntermediateField.adjoin ℚ G) 0 1 _ le_rfl Q f Set.univ isOpen_univ
    isPreconnected_univ hODE halg hΘ w hw_inj (fun r => Set.mem_univ _) hwK
  omega

/-- O3 control: the statement of the theorem returns Schneider's period theorem for `ω₁`. -/
theorem period_theorem_of_weierstrassP_statement :
    (∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ →
      ∀ u : ℂ, IsAlgebraic ℚ u → u ≠ 0 → Transcendental ℚ (PeriodPair.weierstrassP L u)) →
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → Transcendental ℚ L.ω₁ := by
  intro h L hg₂ hg₃ hω
  have h2 : IsAlgebraic ℚ (2 : ℂ) := by
    simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (2 : ℚ)
  have hhalf : IsAlgebraic ℚ (L.ω₁ / 2) := by
    rw [div_eq_mul_inv]
    exact hω.mul h2.inv
  have hne : L.ω₁ / 2 ≠ 0 := fun h0 => L.ω₁_div_two_notMem_lattice (by rw [h0]; exact L.lattice.zero_mem)
  exact h L hg₂ hg₃ _ hhalf hne (isAlgebraic_weierstrassP_half_omega1 L hg₂ hg₃)

/-- The theorem on `℘` gives the transcendence of the point when the value is algebraic. -/
theorem transcendental_of_isAlgebraic_weierstrassP :
    (∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ →
      ∀ u : ℂ, IsAlgebraic ℚ u → u ≠ 0 → Transcendental ℚ (PeriodPair.weierstrassP L u)) →
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → ∀ u : ℂ, u ≠ 0 →
      IsAlgebraic ℚ (PeriodPair.weierstrassP L u) → Transcendental ℚ u :=
  fun h L h2 h3 u hu hp halg => h L h2 h3 u halg hu hp

/-- Membership of `℘ (m α)` and `℘' (m α)` in a field that contains the data at `α`
(form with all the data in the field). -/
theorem weierstrassP_nat_mul_mem_field :
    ∀ (L : PeriodPair) (K : IntermediateField ℚ ℂ) (α : ℂ), L.g₂ ∈ K → L.g₃ ∈ K → α ∈ K → PeriodPair.weierstrassP L α ∈ K → PeriodPair.derivWeierstrassP L α ∈ K → (∀ m : ℕ, 1 ≤ m → (m : ℂ) * α ∉ L.lattice) → ∀ m : ℕ, 1 ≤ m → PeriodPair.weierstrassP L ((m : ℂ) * α) ∈ K ∧ PeriodPair.derivWeierstrassP L ((m : ℂ) * α) ∈ K :=
  fun L K α h2 _ _ hp hq hnot m hm => weierstrassP_nat_mul_mem L K α h2 hp hq hnot m hm

/-- A torsion point of a lattice with algebraic invariants is transcendental. -/
theorem elliptic_torsion_transcendental :
    ∀ (L : PeriodPair), IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → ∀ (α : ℂ) (m : ℕ), α ≠ 0 → 1 ≤ m → (m : ℂ) * α ∈ L.lattice → Transcendental ℚ α :=
  fun L h2 h3 α m hα hm hmem halg => nat_mul_notMem_lattice_of_isAlgebraic L h2 h3 α halg hα m hm hmem

/-- O3 control: the point must be algebraic. At the half period the value of `℘` is algebraic. -/
theorem o3_weierstrassP_half_omega1_alg_of_transcendental_arg :
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ → L.ω₁ / 2 ∉ L.lattice ∧ Transcendental ℚ (L.ω₁ / 2) ∧ IsAlgebraic ℚ (PeriodPair.weierstrassP L (L.ω₁ / 2)) := by
  intro L h2 h3
  refine ⟨L.ω₁_div_two_notMem_lattice, ?_, isAlgebraic_weierstrassP_half_omega1 L h2 h3⟩
  intro halg
  have h2' : IsAlgebraic ℚ (2 : ℂ) := by
    simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (2 : ℚ)
  have : IsAlgebraic ℚ L.ω₁ := by
    have h := halg.mul h2'
    rwa [div_mul_cancel₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)] at h
  exact schneider_period_omega1_transcendental L h2 h3 this

/-- O3 control: algebraic independence is needed. For the dependent pair `(z, z ^ 2)` every natural
number is a point with both values rational. -/
theorem o3_schneider_lang_requires_alg_indep :
    ∀ S : ℕ, ∃ w : Fin S → ℂ, Function.Injective w ∧ ∀ r : Fin S, (w r : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) ∧ ((w r : ℂ) ^ 2) ∈ (⊥ : IntermediateField ℚ ℂ) := by
  intro S
  refine ⟨fun r => (r.val : ℂ), fun a b hab => ?_, fun r => ?_⟩
  · have h : (a.val : ℂ) = (b.val : ℂ) := hab
    exact Fin.ext (by exact_mod_cast h)
  have h : ((r.val : ℕ) : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) := natCast_mem _ _
  exact ⟨h, pow_mem h 2⟩

/-- O3 control: with one point the schedule cannot close. -/
theorem o3_schneider_lang_schedule_fails_at_S_eq_one :
    ¬ ∀ (t₀ : ℕ), 1 ≤ t₀ → ∃ R : ℝ, 2 ≤ R ∧ 4 * (1 : ℝ) ≤ R ∧ (t₀.factorial : ℝ) * tauE0 1 1 1 * (1 : ℝ) ^ 1 * Real.exp ((1 : ℝ) * (1 : ℝ) * R ^ 1) * (3 * (1 : ℝ) / R) ^ (t₀ * (1 - 1)) * tauE1 1 1 1 t₀ ^ 1 < 1 := by
  intro h
  obtain ⟨R, hR2, -, hlt⟩ := h 1 le_rfl
  have hE := o3_tauE0_and_tauE1_ge_one 1 1 1 1 le_rfl
  have hexpR : 1 ≤ Real.exp R := Real.one_le_exp (by linarith)
  have h1 : (1 : ℝ) ≤ ((1 : ℕ).factorial : ℝ) * tauE0 1 1 1 * (1 : ℝ) ^ 1 * Real.exp ((1 : ℝ) * (1 : ℝ) * R ^ 1) * (3 * (1 : ℝ) / R) ^ (1 * (1 - 1)) * tauE1 1 1 1 1 ^ 1 := by
    simp only [Nat.factorial_one, Nat.cast_one, one_mul, Nat.sub_self, mul_zero, pow_zero, mul_one, pow_one]
    have h12 : (1 : ℝ) ≤ tauE0 1 1 1 * Real.exp R := one_le_mul_of_one_le_of_one_le hE.1 hexpR
    exact one_le_mul_of_one_le_of_one_le h12 hE.2
  linarith

/-- O3 control: `exp 0` is algebraic, so the point must be nonzero. -/
theorem o3_exp_zero_isAlgebraic : IsAlgebraic ℚ (Complex.exp 0) := by
  rw [Complex.exp_zero]
  exact isAlgebraic_one

/-- Asymptotic schedule inequality for the general one-variable Schneider-Lang theorem. -/
theorem schneider_lang_schedule_bound :
    ∀ (d ρ S : ℕ) (C A w_max : ℝ),
      1 ≤ d → 1 ≤ ρ → (4 * d + 6) * ρ + 2 ≤ S → 1 ≤ C → 1 ≤ A → 0 < w_max →
      ∃ n M : ℕ, 1 ≤ M ∧ 2 * S * M ≤ (n + 1) * (n + 1) ∧
        ∀ t₀ : ℕ, M ≤ t₀ →
          ∃ R : ℝ, 2 ≤ R ∧ 4 * w_max ≤ R ∧
            (t₀.factorial : ℝ) * tauE0 C n M * A ^ n * Real.exp (A * (n : ℝ) * R ^ ρ) *
            (3 * w_max / R) ^ (t₀ * (S - 1)) * tauE1 C n M t₀ ^ d < 1 := by
  intro d ρ S C A w_max hd hρ hS_ge hC hA hw
  have hS1 : 1 ≤ S := by omega
  let E₀ : ℕ := (2 * d + 3) * (2 * ρ)
  have hE₀_eq : E₀ = (4 * d + 6) * ρ := by
    dsimp [E₀]
    ring
  have hE₀_le : E₀ ≤ S - 1 := by omega
  let R₀ : ℝ := max 2 (4 * w_max)
  have hR₀_ge2 : 2 ≤ R₀ := le_max_left 2 (4 * w_max)
  have hR₀_ge4w : 4 * w_max ≤ R₀ := le_max_right 2 (4 * w_max)
  have hR₀_pos : 0 < R₀ := by linarith
  let K_tot : ℝ := (2 * C ^ 2) * A * Real.exp (2 * (S : ℝ) * A) * (3 * w_max) ^ E₀ * (4 * C ^ 4) ^ d
  have hK_tot_pos : 0 < K_tot := by
    dsimp [K_tot]
    positivity
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max ((5 * S : ℕ) : ℝ) (max (R₀ ^ (2 * ρ)) K_tot))
  have hM_5S_real : ((5 * S : ℕ) : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_gt
  have hM_5S : 5 * S ≤ M := by
    have : 5 * S < M := by exact_mod_cast hM_5S_real
    omega
  have hM_ge5 : 5 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hM_R₀ : R₀ ^ (2 * ρ) ≤ (M : ℝ) :=
    (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hM_gt).le
  have hK_tot_lt_M : K_tot < (M : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hM_gt
  let s : ℕ := Nat.sqrt (2 * S * M)
  let n : ℕ := s + 1
  have hs_ge3 : 3 ≤ s := by
    refine Nat.le_sqrt.mpr ?_
    have h1 : 2 * 1 * 5 ≤ 2 * S * M := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hS1) hM_ge5
    omega
  have hs_sq : s * s ≤ 2 * S * M := by simpa [sq] using Nat.sqrt_le' (2 * S * M)
  have h2SM_lt_nsq : 2 * S * M < n * n := by
    simpa [sq, n, s, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' (2 * S * M)
  have hnM_grid : 2 * S * M ≤ (n + 1) * (n + 1) := by
    have h1 : n * n ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ n)
    omega
  have hnsq_le_4SM : n * n ≤ 4 * S * M := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hs_ge3
    have h2s1 : 2 * (3 + m) + 1 ≤ (3 + m) * (3 + m) := by
      have h : 2 * (3 + m) + 1 + (m * m + 4 * m + 2) = (3 + m) * (3 + m) := by ring
      omega
    have hn_eq : n * n = (3 + m) * (3 + m) + (2 * (3 + m) + 1) := by
      dsimp [n]
      rw [hm]
      ring
    rw [← hm] at hn_eq h2s1
    nlinarith
  have hn_le_M : n ≤ M := by
    have h4SM_le_MM : 4 * S * M ≤ M * M := Nat.mul_le_mul_right M (by omega)
    have hsq : n ^ 2 ≤ M ^ 2 := by
      calc n ^ 2 = n * n := by ring
        _ ≤ 4 * S * M := hnsq_le_4SM
        _ ≤ M * M := h4SM_le_MM
        _ = M ^ 2 := by ring
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq
  refine ⟨n, M, hM1, hnM_grid, ?_⟩
  intro t₀ ht₀
  have ht₀_ge5 : 5 ≤ t₀ := le_trans hM_ge5 ht₀
  have ht₀_ne : t₀ ≠ 0 := by omega
  have ht₀_pos_nat : 0 < t₀ := by omega
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := by exact_mod_cast ht₀_pos_nat
  have ht₀_ne_real : (t₀ : ℝ) ≠ 0 := ht₀_pos.ne'
  have hn_le_t₀ : n ≤ t₀ := le_trans hn_le_M ht₀
  have h2ρ_pos : (0 : ℝ) < 2 * (ρ : ℝ) := by positivity
  have h2ρ_ne : (2 * (ρ : ℝ)) ≠ 0 := h2ρ_pos.ne'
  let R : ℝ := (t₀ : ℝ) ^ ((1 : ℝ) / (2 * (ρ : ℝ)))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos ht₀_pos _
  have hR_2ρ : R ^ (2 * ρ) = (t₀ : ℝ) := by
    calc R ^ (2 * ρ)
        = ((t₀ : ℝ) ^ ((1 : ℝ) / (2 * (ρ : ℝ)))) ^ ((2 * ρ : ℕ) : ℝ) := (Real.rpow_natCast R (2 * ρ)).symm
      _ = (t₀ : ℝ) ^ (((1 : ℝ) / (2 * (ρ : ℝ))) * ((2 * ρ : ℕ) : ℝ)) := (Real.rpow_mul ht₀_pos.le _ _).symm
      _ = (t₀ : ℝ) ^ (1 : ℝ) := by
          congr 1
          push_cast
          field_simp [h2ρ_ne]
      _ = (t₀ : ℝ) := Real.rpow_one _
  have hR₀_le_R : R₀ ≤ R := by
    have hpow : R₀ ^ (2 * ρ) ≤ R ^ (2 * ρ) := by
      calc R₀ ^ (2 * ρ) ≤ (M : ℝ) := hM_R₀
        _ ≤ (t₀ : ℝ) := by exact_mod_cast ht₀
        _ = R ^ (2 * ρ) := hR_2ρ.symm
    exact le_of_pow_le_pow_left₀ (by positivity : 2 * ρ ≠ 0) hR_pos.le hpow
  have hR_ge2 : 2 ≤ R := le_trans hR₀_ge2 hR₀_le_R
  have hR_ge4w : 4 * w_max ≤ R := le_trans hR₀_ge4w hR₀_le_R
  refine ⟨R, hR_ge2, hR_ge4w, ?_⟩
  have hb1 : (t₀.factorial : ℝ) ≤ (t₀ : ℝ) ^ t₀ := by exact_mod_cast Nat.factorial_le_pow t₀
  have hb2 : tauE0 C n M ≤ (2 * C ^ 2) ^ t₀ * (t₀ : ℝ) ^ t₀ :=
    tauE0_schedule_bound hC hM1 hn_le_M ht₀
  have hb3 : A ^ n ≤ A ^ t₀ := pow_le_pow_right₀ hA hn_le_t₀
  have hb4 : Real.exp (A * (n : ℝ) * R ^ ρ) ≤ (Real.exp (2 * (S : ℝ) * A)) ^ t₀ := by
    have hnsq_real : (n : ℝ) ^ 2 ≤ 4 * (S : ℝ) * (t₀ : ℝ) := by
      have h1 : n * n ≤ 4 * S * t₀ := le_trans hnsq_le_4SM (Nat.mul_le_mul_left (4 * S) ht₀)
      have h2 : (n : ℝ) ^ 2 = ((n * n : ℕ) : ℝ) := by push_cast; ring
      rw [h2]
      exact_mod_cast h1
    have hS_real : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS1
    have hS_le_sq : (S : ℝ) ≤ (S : ℝ) ^ 2 := by nlinarith
    have hnR_sq : ((n : ℝ) * R ^ ρ) ^ 2 ≤ (2 * (S : ℝ) * (t₀ : ℝ)) ^ 2 := by
      have hR_sq : (R ^ ρ) ^ 2 = R ^ (2 * ρ) := by
        rw [← pow_mul, mul_comm ρ 2]
      calc ((n : ℝ) * R ^ ρ) ^ 2
          = (n : ℝ) ^ 2 * (R ^ ρ) ^ 2 := by ring
        _ = (n : ℝ) ^ 2 * (t₀ : ℝ) := by rw [hR_sq, hR_2ρ]
        _ ≤ (4 * (S : ℝ) * (t₀ : ℝ)) * (t₀ : ℝ) := by gcongr
        _ = 4 * (S : ℝ) * (t₀ : ℝ) ^ 2 := by ring
        _ ≤ 4 * (S : ℝ) ^ 2 * (t₀ : ℝ) ^ 2 := by gcongr
        _ = (2 * (S : ℝ) * (t₀ : ℝ)) ^ 2 := by ring
    have hnR_le : (n : ℝ) * R ^ ρ ≤ 2 * (S : ℝ) * (t₀ : ℝ) :=
      le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hnR_sq
    have hA_nn : 0 ≤ A := by linarith
    have hexp_arg : A * (n : ℝ) * R ^ ρ ≤ (t₀ : ℝ) * (2 * (S : ℝ) * A) := by
      calc A * (n : ℝ) * R ^ ρ
          = A * ((n : ℝ) * R ^ ρ) := by ring
        _ ≤ A * (2 * (S : ℝ) * (t₀ : ℝ)) := by gcongr
        _ = (t₀ : ℝ) * (2 * (S : ℝ) * A) := by ring
    calc Real.exp (A * (n : ℝ) * R ^ ρ)
        ≤ Real.exp ((t₀ : ℝ) * (2 * (S : ℝ) * A)) := Real.exp_le_exp.mpr hexp_arg
      _ = (Real.exp (2 * (S : ℝ) * A)) ^ t₀ := Real.exp_nat_mul (2 * (S : ℝ) * A) t₀
  have hb5 : (3 * w_max / R) ^ (t₀ * (S - 1)) ≤
      ((3 * w_max) ^ E₀) ^ t₀ * (1 / (t₀ : ℝ)) ^ ((2 * d + 3) * t₀) := by
    have hrat_nn : 0 ≤ 3 * w_max / R := by positivity
    have hrat_le1 : 3 * w_max / R ≤ 1 := by
      rw [div_le_one hR_pos]
      linarith
    have hpow_le : (3 * w_max / R) ^ (t₀ * (S - 1)) ≤ (3 * w_max / R) ^ (E₀ * t₀) :=
      pow_le_pow_of_le_one hrat_nn hrat_le1 (by rw [mul_comm E₀ t₀]; exact Nat.mul_le_mul_left t₀ hE₀_le)
    have hR_E₀ : R ^ E₀ = (t₀ : ℝ) ^ (2 * d + 3) := by
      have h1 : E₀ = (2 * ρ) * (2 * d + 3) := by dsimp [E₀]; ring
      rw [h1, pow_mul, hR_2ρ]
    calc (3 * w_max / R) ^ (t₀ * (S - 1))
        ≤ (3 * w_max / R) ^ (E₀ * t₀) := hpow_le
      _ = (3 * w_max) ^ (E₀ * t₀) / R ^ (E₀ * t₀) := div_pow (3 * w_max) R (E₀ * t₀)
      _ = ((3 * w_max) ^ E₀) ^ t₀ / (R ^ E₀) ^ t₀ := by
          rw [pow_mul (3 * w_max) E₀ t₀, pow_mul R E₀ t₀]
      _ = ((3 * w_max) ^ E₀) ^ t₀ / ((t₀ : ℝ) ^ (2 * d + 3)) ^ t₀ := by rw [hR_E₀]
      _ = ((3 * w_max) ^ E₀) ^ t₀ * (1 / (t₀ : ℝ)) ^ ((2 * d + 3) * t₀) := by
          rw [← pow_mul (t₀ : ℝ) (2 * d + 3) t₀, div_eq_mul_one_div, one_div_pow]
  have hb6 : tauE1 C n M t₀ ^ d ≤ ((4 * C ^ 4) ^ d) ^ t₀ * (t₀ : ℝ) ^ (2 * d * t₀) := by
    have hj1 := tauE1_schedule_bound hC hM1 hn_le_M ht₀
    have hj1_nn : 0 ≤ tauE1 C n M t₀ := tauE1_nonneg (by linarith) n M t₀
    calc tauE1 C n M t₀ ^ d
        ≤ ((4 * C ^ 4) ^ t₀ * (t₀ : ℝ) ^ (2 * t₀)) ^ d := pow_le_pow_left₀ hj1_nn hj1 d
      _ = ((4 * C ^ 4) ^ t₀) ^ d * ((t₀ : ℝ) ^ (2 * t₀)) ^ d := mul_pow _ _ d
      _ = ((4 * C ^ 4) ^ d) ^ t₀ * (t₀ : ℝ) ^ (2 * d * t₀) := by
          rw [← pow_mul (4 * C ^ 4) t₀ d, mul_comm t₀ d, pow_mul (4 * C ^ 4) d t₀,
            ← pow_mul (t₀ : ℝ) (2 * t₀) d, show 2 * t₀ * d = 2 * d * t₀ by ring]
  have hE0_nn : 0 ≤ tauE0 C n M := tauE0_nonneg (by linarith) n M
  have hE1_pow_nn : 0 ≤ tauE1 C n M t₀ ^ d := pow_nonneg (tauE1_nonneg (by linarith) n M t₀) d
  have hrat_nn : 0 ≤ 3 * w_max / R := by positivity
  have hprod_le :
      (t₀.factorial : ℝ) * tauE0 C n M * A ^ n * Real.exp (A * (n : ℝ) * R ^ ρ) *
        (3 * w_max / R) ^ (t₀ * (S - 1)) * tauE1 C n M t₀ ^ d ≤
      K_tot ^ t₀ * ((t₀ : ℝ) ^ ((2 * d + 2) * t₀) * (1 / (t₀ : ℝ)) ^ ((2 * d + 3) * t₀)) := by
    calc (t₀.factorial : ℝ) * tauE0 C n M * A ^ n * Real.exp (A * (n : ℝ) * R ^ ρ) *
          (3 * w_max / R) ^ (t₀ * (S - 1)) * tauE1 C n M t₀ ^ d
        ≤ ((t₀ : ℝ) ^ t₀) * ((2 * C ^ 2) ^ t₀ * (t₀ : ℝ) ^ t₀) * (A ^ t₀) *
            ((Real.exp (2 * (S : ℝ) * A)) ^ t₀) *
            (((3 * w_max) ^ E₀) ^ t₀ * (1 / (t₀ : ℝ)) ^ ((2 * d + 3) * t₀)) *
            (((4 * C ^ 4) ^ d) ^ t₀ * (t₀ : ℝ) ^ (2 * d * t₀)) := by
          gcongr
      _ = ((2 * C ^ 2) ^ t₀ * A ^ t₀ * (Real.exp (2 * (S : ℝ) * A)) ^ t₀ *
            ((3 * w_max) ^ E₀) ^ t₀ * ((4 * C ^ 4) ^ d) ^ t₀) *
            (((t₀ : ℝ) ^ t₀ * (t₀ : ℝ) ^ t₀ * (t₀ : ℝ) ^ (2 * d * t₀)) *
              (1 / (t₀ : ℝ)) ^ ((2 * d + 3) * t₀)) := by ring
      _ = K_tot ^ t₀ * ((t₀ : ℝ) ^ ((2 * d + 2) * t₀) * (1 / (t₀ : ℝ)) ^ ((2 * d + 3) * t₀)) := by
          have hK : (2 * C ^ 2) ^ t₀ * A ^ t₀ * (Real.exp (2 * (S : ℝ) * A)) ^ t₀ *
              ((3 * w_max) ^ E₀) ^ t₀ * ((4 * C ^ 4) ^ d) ^ t₀ = K_tot ^ t₀ := by
            dsimp [K_tot]
            simp only [mul_pow]
          have hT : (t₀ : ℝ) ^ t₀ * (t₀ : ℝ) ^ t₀ * (t₀ : ℝ) ^ (2 * d * t₀) =
              (t₀ : ℝ) ^ ((2 * d + 2) * t₀) := by
            rw [← pow_add, ← pow_add]
            congr 1
            ring
          rw [hK, hT]
  have hpow_collapse :
      (t₀ : ℝ) ^ ((2 * d + 2) * t₀) * (1 / (t₀ : ℝ)) ^ ((2 * d + 3) * t₀) =
        (1 / (t₀ : ℝ)) ^ t₀ := by
    rw [show (2 * d + 3) * t₀ = (2 * d + 2) * t₀ + t₀ by ring, pow_add, ← mul_assoc,
      ← mul_pow, mul_one_div_cancel ht₀_ne_real, one_pow, one_mul]
  have hK_lt_t₀ : K_tot < (t₀ : ℝ) :=
    lt_of_lt_of_le hK_tot_lt_M (Nat.cast_le.mpr ht₀)
  have hfin : K_tot ^ t₀ * (1 / (t₀ : ℝ)) ^ t₀ < 1 := by
    rw [← mul_pow, mul_one_div]
    exact pow_lt_one₀ (div_nonneg hK_tot_pos.le ht₀_pos.le) ((div_lt_one ht₀_pos).mpr hK_lt_t₀)
      ht₀_ne
  calc (t₀.factorial : ℝ) * tauE0 C n M * A ^ n * Real.exp (A * (n : ℝ) * R ^ ρ) *
        (3 * w_max / R) ^ (t₀ * (S - 1)) * tauE1 C n M t₀ ^ d
      ≤ K_tot ^ t₀ * ((t₀ : ℝ) ^ ((2 * d + 2) * t₀) * (1 / (t₀ : ℝ)) ^ ((2 * d + 3) * t₀)) :=
        hprod_le
    _ = K_tot ^ t₀ * (1 / (t₀ : ℝ)) ^ t₀ := by rw [hpow_collapse]
    _ < 1 := hfin

/-- The cardinality bound directly from the jet-arithmetic and extrapolation interfaces. -/
theorem schneider_lang_card_bound_of_jet_and_extrapolation
    (hjet : ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (N S : ℕ), 1 ≤ S → ∀ (Q : Fin (N + 2) → MvPolynomial (Fin (N + 2)) ℤ) (f : Fin (N + 2) → ℂ → ℂ) (U : Set ℂ), IsOpen U → (∀ z ∈ U, ∀ i : Fin (N + 2), HasDerivAt (f i) (MvPolynomial.aeval (fun j : Fin (N + 2) => f j z) (Q i)) z) → ∀ w : Fin S → ℂ, (∀ r : Fin S, w r ∈ U) → (∀ (r : Fin S) (i : Fin (N + 2)), f i (w r) ∈ K) → ∃ C : ℝ, 1 ≤ C ∧ ∀ n M : ℕ, 1 ≤ M → 2 * S * M ≤ (n + 1) * (n + 1) → ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧ P.degreeOf 0 ≤ n ∧ P.degreeOf 1 ≤ n ∧ (∑ a ∈ P.support, ‖P.coeff a‖) ≤ tauE0 C n M ∧ (∀ r : Fin S, ∀ t < M, iteratedDeriv t (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P) (w r) = 0) ∧ ∀ (r : Fin S) (t : ℕ), iteratedDeriv t (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P) (w r) = 0 ∨ 1 ≤ ‖iteratedDeriv t (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P) (w r)‖ * tauE1 C n M t ^ (Module.finrank ℚ K))
    (hext : ∀ (ρ S : ℕ), 1 ≤ ρ → 1 ≤ S → ∀ (f₀ f₁ Θ Ψ₀ Ψ₁ : ℂ → ℂ) (U : Set ℂ), IsOpen U → Differentiable ℂ Θ → Differentiable ℂ Ψ₀ → Differentiable ℂ Ψ₁ → (∃ z : ℂ, Θ z ≠ 0) → (∀ z ∈ U, AnalyticAt ℂ f₀ z ∧ AnalyticAt ℂ f₁ z ∧ Ψ₀ z = Θ z * f₀ z ∧ Ψ₁ z = Θ z * f₁ z) → (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ z : ℂ, ‖Θ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ ρ) ∧ ‖Ψ₀ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ ρ) ∧ ‖Ψ₁ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ ρ)) → ∀ w : Fin S → ℂ, Function.Injective w → (∀ r : Fin S, w r ∈ U) → ∃ A w_max : ℝ, 1 ≤ A ∧ 0 < w_max ∧ ∀ (n t₀ : ℕ) (r₀ : Fin S) (P : MvPolynomial (Fin 2) ℂ), P.degreeOf 0 ≤ n → P.degreeOf 1 ≤ n → (∀ r : Fin S, ∀ t < t₀, iteratedDeriv t (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f₀ z else f₁ z) P) (w r) = 0) → ∀ R : ℝ, 2 ≤ R → 4 * w_max ≤ R → ‖iteratedDeriv t₀ (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f₀ z else f₁ z) P) (w r₀)‖ ≤ (t₀.factorial : ℝ) * (∑ a ∈ P.support, ‖P.coeff a‖) * A ^ n * Real.exp (A * (n : ℝ) * R ^ ρ) * (3 * w_max / R) ^ (t₀ * (S - 1))) :
    SchneiderLangCardBound :=
  schneider_lang_card_bound_of_interfaces hjet hext schneider_lang_schedule_bound

/-- Schneider's theorem on `℘ u` at a nonzero algebraic point, directly from jet arithmetic and extrapolation. -/
theorem schneider_weierstrassP_transcendental_of_jet_and_extrapolation
    (hjet : ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (N S : ℕ), 1 ≤ S → ∀ (Q : Fin (N + 2) → MvPolynomial (Fin (N + 2)) ℤ) (f : Fin (N + 2) → ℂ → ℂ) (U : Set ℂ), IsOpen U → (∀ z ∈ U, ∀ i : Fin (N + 2), HasDerivAt (f i) (MvPolynomial.aeval (fun j : Fin (N + 2) => f j z) (Q i)) z) → ∀ w : Fin S → ℂ, (∀ r : Fin S, w r ∈ U) → (∀ (r : Fin S) (i : Fin (N + 2)), f i (w r) ∈ K) → ∃ C : ℝ, 1 ≤ C ∧ ∀ n M : ℕ, 1 ≤ M → 2 * S * M ≤ (n + 1) * (n + 1) → ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧ P.degreeOf 0 ≤ n ∧ P.degreeOf 1 ≤ n ∧ (∑ a ∈ P.support, ‖P.coeff a‖) ≤ tauE0 C n M ∧ (∀ r : Fin S, ∀ t < M, iteratedDeriv t (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P) (w r) = 0) ∧ ∀ (r : Fin S) (t : ℕ), iteratedDeriv t (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P) (w r) = 0 ∨ 1 ≤ ‖iteratedDeriv t (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P) (w r)‖ * tauE1 C n M t ^ (Module.finrank ℚ K))
    (hext : ∀ (ρ S : ℕ), 1 ≤ ρ → 1 ≤ S → ∀ (f₀ f₁ Θ Ψ₀ Ψ₁ : ℂ → ℂ) (U : Set ℂ), IsOpen U → Differentiable ℂ Θ → Differentiable ℂ Ψ₀ → Differentiable ℂ Ψ₁ → (∃ z : ℂ, Θ z ≠ 0) → (∀ z ∈ U, AnalyticAt ℂ f₀ z ∧ AnalyticAt ℂ f₁ z ∧ Ψ₀ z = Θ z * f₀ z ∧ Ψ₁ z = Θ z * f₁ z) → (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ z : ℂ, ‖Θ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ ρ) ∧ ‖Ψ₀ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ ρ) ∧ ‖Ψ₁ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ ρ)) → ∀ w : Fin S → ℂ, Function.Injective w → (∀ r : Fin S, w r ∈ U) → ∃ A w_max : ℝ, 1 ≤ A ∧ 0 < w_max ∧ ∀ (n t₀ : ℕ) (r₀ : Fin S) (P : MvPolynomial (Fin 2) ℂ), P.degreeOf 0 ≤ n → P.degreeOf 1 ≤ n → (∀ r : Fin S, ∀ t < t₀, iteratedDeriv t (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f₀ z else f₁ z) P) (w r) = 0) → ∀ R : ℝ, 2 ≤ R → 4 * w_max ≤ R → ‖iteratedDeriv t₀ (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f₀ z else f₁ z) P) (w r₀)‖ ≤ (t₀.factorial : ℝ) * (∑ a ∈ P.support, ‖P.coeff a‖) * A ^ n * Real.exp (A * (n : ℝ) * R ^ ρ) * (3 * w_max / R) ^ (t₀ * (S - 1))) :
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ →
      ∀ u : ℂ, IsAlgebraic ℚ u → u ≠ 0 → Transcendental ℚ (PeriodPair.weierstrassP L u) :=
  schneider_weierstrassP_transcendental_of_card_bound
    (schneider_lang_card_bound_of_jet_and_extrapolation hjet hext)

/-- The Hermite-Lindemann theorem, directly from jet arithmetic and extrapolation. -/
theorem hermite_lindemann_of_jet_and_extrapolation
    (hjet : ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (N S : ℕ), 1 ≤ S → ∀ (Q : Fin (N + 2) → MvPolynomial (Fin (N + 2)) ℤ) (f : Fin (N + 2) → ℂ → ℂ) (U : Set ℂ), IsOpen U → (∀ z ∈ U, ∀ i : Fin (N + 2), HasDerivAt (f i) (MvPolynomial.aeval (fun j : Fin (N + 2) => f j z) (Q i)) z) → ∀ w : Fin S → ℂ, (∀ r : Fin S, w r ∈ U) → (∀ (r : Fin S) (i : Fin (N + 2)), f i (w r) ∈ K) → ∃ C : ℝ, 1 ≤ C ∧ ∀ n M : ℕ, 1 ≤ M → 2 * S * M ≤ (n + 1) * (n + 1) → ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧ P.degreeOf 0 ≤ n ∧ P.degreeOf 1 ≤ n ∧ (∑ a ∈ P.support, ‖P.coeff a‖) ≤ tauE0 C n M ∧ (∀ r : Fin S, ∀ t < M, iteratedDeriv t (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P) (w r) = 0) ∧ ∀ (r : Fin S) (t : ℕ), iteratedDeriv t (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P) (w r) = 0 ∨ 1 ≤ ‖iteratedDeriv t (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f 0 z else f 1 z) P) (w r)‖ * tauE1 C n M t ^ (Module.finrank ℚ K))
    (hext : ∀ (ρ S : ℕ), 1 ≤ ρ → 1 ≤ S → ∀ (f₀ f₁ Θ Ψ₀ Ψ₁ : ℂ → ℂ) (U : Set ℂ), IsOpen U → Differentiable ℂ Θ → Differentiable ℂ Ψ₀ → Differentiable ℂ Ψ₁ → (∃ z : ℂ, Θ z ≠ 0) → (∀ z ∈ U, AnalyticAt ℂ f₀ z ∧ AnalyticAt ℂ f₁ z ∧ Ψ₀ z = Θ z * f₀ z ∧ Ψ₁ z = Θ z * f₁ z) → (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ z : ℂ, ‖Θ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ ρ) ∧ ‖Ψ₀ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ ρ) ∧ ‖Ψ₁ z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖ ^ ρ)) → ∀ w : Fin S → ℂ, Function.Injective w → (∀ r : Fin S, w r ∈ U) → ∃ A w_max : ℝ, 1 ≤ A ∧ 0 < w_max ∧ ∀ (n t₀ : ℕ) (r₀ : Fin S) (P : MvPolynomial (Fin 2) ℂ), P.degreeOf 0 ≤ n → P.degreeOf 1 ≤ n → (∀ r : Fin S, ∀ t < t₀, iteratedDeriv t (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f₀ z else f₁ z) P) (w r) = 0) → ∀ R : ℝ, 2 ≤ R → 4 * w_max ≤ R → ‖iteratedDeriv t₀ (fun z => MvPolynomial.eval (fun j : Fin 2 => if j = 0 then f₀ z else f₁ z) P) (w r₀)‖ ≤ (t₀.factorial : ℝ) * (∑ a ∈ P.support, ‖P.coeff a‖) * A ^ n * Real.exp (A * (n : ℝ) * R ^ ρ) * (3 * w_max / R) ^ (t₀ * (S - 1))) :
    ∀ α : ℂ, α ≠ 0 → IsAlgebraic ℚ α → Transcendental ℚ (Complex.exp α) :=
  hermite_lindemann_of_schneider_lang
    (schneider_lang_card_bound_of_jet_and_extrapolation hjet hext)

/-- `℘' u` is transcendental at every nonzero algebraic `u` when `g₂`, `g₃` are algebraic. -/
theorem transcendental_derivWeierstrassP_of_statement :
    (∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ →
      ∀ u : ℂ, IsAlgebraic ℚ u → u ≠ 0 → Transcendental ℚ (PeriodPair.weierstrassP L u)) →
    ∀ L : PeriodPair, IsAlgebraic ℚ L.g₂ → IsAlgebraic ℚ L.g₃ →
      ∀ u : ℂ, IsAlgebraic ℚ u → u ≠ 0 → Transcendental ℚ (PeriodPair.derivWeierstrassP L u) := by
  intro hwp L hg₂ hg₃ u hu hu0 hderiv_alg
  have hu_not : u ∉ L.lattice := by
    simpa using nat_mul_notMem_lattice_of_isAlgebraic L hg₂ hg₃ u hu hu0 1 le_rfl
  let G : Set ℂ := {L.g₂, L.g₃, PeriodPair.derivWeierstrassP L u}
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ G
  have hfin : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin fun x hx => by
      simp only [G, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      exacts [hg₂.isIntegral, hg₃.isIntegral, hderiv_alg.isIntegral]
  have : FiniteDimensional ℚ K := hfin
  have hg₂K : L.g₂ ∈ K := IntermediateField.subset_adjoin ℚ G (by simp [G])
  have hg₃K : L.g₃ ∈ K := IntermediateField.subset_adjoin ℚ G (by simp [G])
  have hdK : PeriodPair.derivWeierstrassP L u ∈ K := IntermediateField.subset_adjoin ℚ G (by simp [G])
  let a : K := ⟨L.g₂ / 4, K.div_mem hg₂K (by simp)⟩
  let b : K := ⟨(L.g₃ + PeriodPair.derivWeierstrassP L u ^ 2) / 4,
    K.div_mem (K.add_mem hg₃K (K.pow_mem hdK 2)) (by simp)⟩
  let P : K[X] := Polynomial.X ^ 3 - Polynomial.C a * Polynomial.X - Polynomial.C b
  have hP_monic : P.Monic := by
    dsimp [P]
    rw [sub_sub]
    refine Polynomial.monic_X_pow_sub ?_
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le a) (by norm_num)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
  have hP_eval : Polynomial.aeval (PeriodPair.weierstrassP L u) P = 0 := by
    have hsq := L.derivWeierstrassP_sq u hu_not
    dsimp [P]
    simp only [map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    change PeriodPair.weierstrassP L u ^ 3 - (L.g₂ / 4) * PeriodPair.weierstrassP L u -
      (L.g₃ + PeriodPair.derivWeierstrassP L u ^ 2) / 4 = 0
    linear_combination -hsq / 4
  have hint_K : IsIntegral K (PeriodPair.weierstrassP L u) := ⟨P, hP_monic, hP_eval⟩
  have hint_Q : IsIntegral ℚ (PeriodPair.weierstrassP L u) := isIntegral_trans _ hint_K
  exact hwp L hg₂ hg₃ u hu hu0 hint_Q.isAlgebraic

end PiTower.Staging.W22A3SchneiderLangCardBound
