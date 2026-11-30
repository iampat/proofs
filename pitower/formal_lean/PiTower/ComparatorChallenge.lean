import PiTower.Verified.Defs
import PiTower.Verified.MinimalHypotheses
import PiTower.Verified.FrozenRound3
import PiTower.Verified.FrozenRound4
import PiTower.Verified.FrozenRound5

/-!
# Lake Comparator Challenge Module (`PiTower.ComparatorChallenge`)

Lives deliberately OUTSIDE `PiTower/Verified/` so `lake comparator` in Linux CI can independently
replay kernel proof terms of `PiTower` against challenge theorem statements inside a `bwrap`
sandbox while restricting axioms to `[propext, Quot.sound, Classical.choice]`.
-/

namespace PiTower

theorem tet2_pi_not_int : ¬ ∃ N : ℤ, tetration Real.pi 2 = (N : ℝ) := sorry

theorem tet3_pi_not_int : ¬ ∃ N : ℤ, tetration Real.pi 3 = (N : ℝ) := sorry

theorem gelfond_schneider_real : GelfondSchneiderProp := sorry

end PiTower

namespace PiTower.FrozenRound3

theorem frozen_T1_1a : T_T1_1a := sorry

theorem frozen_T1_1b : T_T1_1b := sorry

theorem frozen_T1_1c : T_T1_1c := sorry

theorem frozen_T1_2 : T_T1_2 := sorry

theorem frozen_T1_3 : T_T1_3 := sorry

theorem frozen_T1_4a : T_T1_4a := sorry

theorem frozen_T1_4b : T_T1_4b := sorry

theorem frozen_T2_1a_i : T_T2_1a_i := sorry

theorem frozen_T2_1a_ii : T_T2_1a_ii := sorry

theorem frozen_T2_1a_iii : T_T2_1a_iii := sorry

theorem frozen_T2_2 : T_T2_2 := sorry

theorem frozen_T4_2 : T_T4_2 := sorry

end PiTower.FrozenRound3

namespace PiTower.FrozenRound4

theorem frozen_R4_1a : T_R4_1a := sorry

theorem frozen_R4_1b : T_R4_1b := sorry

theorem frozen_R4_1c : T_R4_1c := sorry

theorem frozen_R4_3a : T_R4_3a := sorry

theorem frozen_R4_3b : T_R4_3b := sorry

end PiTower.FrozenRound4

namespace PiTower.FrozenRound5

theorem frozen_R5_1b : T_R5_1b := sorry

theorem frozen_R5_3a : T_R5_3a := sorry

theorem frozen_R5_szzb_86 : T_R5_szzb_86 := sorry

theorem frozen_R5_pi_trdeg2_six : T_R5_pi_trdeg2_six := sorry

theorem frozen_R5_coupled_trdeg2 : T_R5_coupled_trdeg2 := sorry

theorem frozen_R5_euler_gs_family : T_R5_euler_gs_family := sorry

theorem frozen_R5_koebe_mu : T_R5_koebe_mu := sorry

theorem frozen_R5_pi_trdeg2_five : T_R5_pi_trdeg2_five := sorry

theorem frozen_R5_euler_geometric_trdeg2 : T_R5_euler_geometric_trdeg2 := sorry

theorem frozen_R5_gelfond_quartic : T_R5_gelfond_quartic := sorry

theorem frozen_R5_pnt_free_pi_lt_107_div_10 : T_R5_pnt_free_pi_lt_107_div_10 := sorry

theorem frozen_R5_pi_mu_lt_8 : T_R5_pi_mu_lt_8 := sorry

theorem frozen_R5_pi_mu_lt_711_div_100 : T_R5_pi_mu_lt_711_div_100 := sorry

end PiTower.FrozenRound5

namespace PiTower.ChebyshevSubThreeLcm

theorem pi_rank2_margin_pos_149_div_50 :
    ((149 : ℝ) / 50) ^ (3 : ℕ) < (4 + 2 * Real.sqrt 2) ^ (2 : ℕ) := sorry

theorem zeta2_beukers_margin_pos_149_div_50 :
    ((149 : ℝ) / 50) ^ (2 : ℕ) < ((1 + Real.sqrt 5) / 2) ^ (5 : ℕ) := sorry

theorem zeta3_apery_margin_pos_149_div_50 :
    ((149 : ℝ) / 50) ^ (3 : ℕ) < (1 + Real.sqrt 2) ^ (4 : ℕ) := sorry

end PiTower.ChebyshevSubThreeLcm

namespace PiTower.BeukersZetaTwoIrrationality

theorem irrational_pi_sq_beukers : Irrational (Real.pi ^ 2) := sorry

theorem irrational_pi_beukers : Irrational Real.pi := sorry

theorem beukers_pi_sq_irrationality_measure_lt_22 :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |Real.pi ^ 2 - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-(22 : ℝ)) → (b : ℝ) ≤ B := sorry

end PiTower.BeukersZetaTwoIrrationality

namespace PiTower.BeukersZetaThreeIrrationality

theorem beukers_zeta3_kernel_ratio_bound (n : ℕ) {x y z : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hden : 0 < 1 - (1 - x * y) * z) :
    (x * (1 - x) * y * (1 - y) * z * (1 - z)) ^ n / (1 - (1 - x * y) * z) ^ (n + 1) ≤
      ((Real.sqrt 2 - 1) ^ (4 : ℕ)) ^ n * (1 / (1 - (1 - x * y) * z)) := sorry

theorem beukers_zeta3_decay_ratio_lt_one :
    ((149 : ℝ) / 50) ^ (3 : ℕ) * (Real.sqrt 2 - 1) ^ (4 : ℕ) < 1 := sorry

end PiTower.BeukersZetaThreeIrrationality

namespace PiTower.PiHankelHolonomyIrrationality

theorem holonomy_hankel_not_rat_pi : Irrational Real.pi := sorry

theorem o3_pi_enclosure : (160 : ℝ) / 51 < Real.pi ∧ Real.pi < 1744 / 555 := sorry

end PiTower.PiHankelHolonomyIrrationality

namespace PiTower.EffectivePiAndLogTwoMeasures

theorem beukers_pi_irrationality_measure_lt_434_div_10 :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |Real.pi - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-((434 : ℝ) / 10)) → (b : ℝ) ≤ B := sorry

theorem beukers_pi_irrationality_measure_lt_44 :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |Real.pi - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-(44 : ℝ)) → (b : ℝ) ≤ B := sorry

theorem beukers_irrational_log_two : Irrational (Real.log 2) := sorry

theorem beukers_log_two_irrationality_measure_lt_53_div_10 :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |Real.log 2 - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-((53 : ℝ) / 10)) → (b : ℝ) ≤ B := sorry

end PiTower.EffectivePiAndLogTwoMeasures

namespace PiTower.RiemannZetaThreeAndDstepMeasure

open Filter

theorem dstep_noncollinear_det_ne_zero {d : ℕ} (θ : ℝ) (p q : ℕ → ℤ)
    (c : ℕ → Fin (d + 1) → ℝ)
    (hc_lead : ∀ n, c n (Fin.last d) ≠ 0)
    (hp : ∀ n, ∑ j : Fin (d + 1), c n j * (p (n + j) : ℝ) = 0)
    (hq : ∀ n, ∑ j : Fin (d + 1), c n j * (q (n + j) : ℝ) = 0)
    (hne : ∀ N : ℕ, ∃ m ≥ N, (q m : ℝ) * θ - (p m : ℝ) ≠ 0)
    (hlim : Tendsto (fun m => |(q m : ℝ) * θ - (p m : ℝ)|) atTop (nhds 0))
    (n : ℕ) :
    ∃ i j : Fin d, i < j ∧ p (n + i) * q (n + j) - q (n + i) * p (n + j) ≠ 0 := sorry

theorem dstep_irrationality_measure_le {d : ℕ} (θ : ℝ) (p q : ℕ → ℤ)
    (c : ℕ → Fin (d + 1) → ℝ) (σ τ C_q C_r : ℝ)
    (hσ : 0 < σ) (hτ : 0 < τ) (hCq : 1 ≤ C_q) (hCr : 0 < C_r)
    (hc_lead : ∀ n, c n (Fin.last d) ≠ 0)
    (hp : ∀ n, ∑ j : Fin (d + 1), c n j * (p (n + j) : ℝ) = 0)
    (hq : ∀ n, ∑ j : Fin (d + 1), c n j * (q (n + j) : ℝ) = 0)
    (hne : ∀ N : ℕ, ∃ m ≥ N, (q m : ℝ) * θ - (p m : ℝ) ≠ 0)
    (hden : ∀ n, |(q n : ℝ)| ≤ C_q * Real.exp (σ * n))
    (hrem : ∀ n, |(q n : ℝ) * θ - (p n : ℝ)| ≤ C_r * Real.exp (-τ * n))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |θ - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-(1 + σ / τ + ε)) → (b : ℝ) ≤ B := sorry

end PiTower.RiemannZetaThreeAndDstepMeasure

namespace PiTower.ZudilinNonInjectiveAndLogThree

theorem irrational_of_moment_forms_nonconst {θ : ℝ} {w u : ℝ → ℝ} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hw : ContinuousOn w (Set.Icc a b))
    (hpos : ∀ t ∈ Set.Icc a b, 0 < w t) (hu : ContinuousOn u (Set.Icc a b))
    (hnc : ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b, u s ≠ u t)
    (hmaps : Set.MapsTo u (Set.Icc a b) (Set.Icc c d))
    {α : ℝ} (hα : α ≠ 0) (γ δ : ℕ → ℝ)
    (hg : ∀ k, ∫ t in a..b, w t * u t ^ k = α * (θ * γ k - δ k))
    (Den : ℕ → ℕ) (hDpos : ∀ k, 0 < Den k) (hDdvd : ∀ k l, k ≤ l → Den k ∣ Den l)
    (hγ : ∀ k, ∃ z : ℤ, (Den k : ℝ) * γ k = z) (hδ : ∀ k, ∃ z : ℤ, (Den k : ℝ) * δ k = z)
    {K B : ℝ} (hB : 0 ≤ B) (hDle : ∀ k, (Den k : ℝ) ≤ K * B ^ k)
    (hmargin : B ^ 3 * ((d - c) / 4) ^ 2 < 1) : Irrational θ := sorry

theorem hankel_not_rat_log_three : Irrational (Real.log 3) := sorry

end PiTower.ZudilinNonInjectiveAndLogThree

namespace PiTower.TijdemanZeroEstimate

open scoped Polynomial

theorem tijdeman_fintype_simple_zero_count_bound {ι : Type*} [Fintype ι]
    (P : ι → ℂ[X]) (ω : ι → ℂ) (d : ι → ℕ) (hd : ∀ i : ι, (P i).natDegree ≤ d i)
    (hne : ∃ z : ℂ, (∑ i : ι, (P i).eval z * Complex.exp (ω i * z)) ≠ 0)
    {Ω r : ℝ} (hr : 0 ≤ r) (hω : ∀ i : ι, ‖ω i‖ ≤ Ω)
    (S : Finset ℂ) (hS : ∀ c ∈ S, ‖c‖ ≤ r)
    (hzero : ∀ c ∈ S, (∑ i : ι, (P i).eval c * Complex.exp (ω i * c)) = 0) :
    (S.card : ℝ) ≤
      (Real.log 5 / Real.log 2) * ((∑ i : ι, (d i + 1) : ℕ) : ℝ) +
        (6 / Real.log 2) * r * Ω := sorry

theorem tijdeman_fintype_mult_zero_count_bound {ι : Type*} [Fintype ι]
    (P : ι → ℂ[X]) (ω : ι → ℂ) (d : ι → ℕ) (hd : ∀ i : ι, (P i).natDegree ≤ d i)
    (hne : ∃ z : ℂ, (∑ i : ι, (P i).eval z * Complex.exp (ω i * z)) ≠ 0)
    {Ω r : ℝ} (hr : 0 ≤ r) (hω : ∀ i : ι, ‖ω i‖ ≤ Ω)
    (Z : Finset ℂ) (mult : ℂ → ℕ)
    (hZ : ∀ c ∈ Z, ‖c‖ ≤ r)
    (hzero : ∀ c ∈ Z, ∀ j < mult c,
      iteratedDeriv j (fun z => ∑ i : ι, (P i).eval z * Complex.exp (ω i * z)) c = 0) :
    ((∑ c ∈ Z, mult c : ℕ) : ℝ) ≤
      (Real.log 5 / Real.log 2) * ((∑ i : ι, (d i + 1) : ℕ) : ℝ) +
        (6 / Real.log 2) * r * Ω := sorry

theorem tijdeman_pure_exp_sum_zero_count_bound {k : ℕ} {c ω : Fin k → ℂ}
    (hne : ∃ z : ℂ, (∑ j : Fin k, c j * Complex.exp (ω j * z)) ≠ 0)
    {Ω r : ℝ} (hr : 0 ≤ r) (hω : ∀ j : Fin k, ‖ω j‖ ≤ Ω)
    (S : Finset ℂ) (hS : ∀ z ∈ S, ‖z‖ ≤ r)
    (hzero : ∀ z ∈ S, (∑ j : Fin k, c j * Complex.exp (ω j * z)) = 0) :
    (S.card : ℝ) ≤ (5 / 2 : ℝ) * (k : ℝ) + 9 * r * Ω := sorry

end PiTower.TijdemanZeroEstimate

namespace PiTower.MatsuokaFourierFreeBasel

theorem hasSum_zeta_two_matsuoka :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := sorry

theorem matsuoka_beukers_irrational_pi_sq : Irrational (Real.pi ^ 2) := sorry

theorem irrational_pi_mul_sqrt_pos_rat (q : ℚ) (hq : 0 < q) :
    Irrational (Real.pi * Real.sqrt (q : ℝ)) := sorry

end PiTower.MatsuokaFourierFreeBasel

namespace PiTower.BarrierModelsSatisfyAil

open PiTower.FrozenRound4

variable {K : Type} [Field K] [CharZero K]

theorem satisfiesAIL_of_predim_avoiding_subspace (E : K → Kˣ) (h0 : E 0 = 1)
    (hadd : ∀ a b : K, E (a + b) = E a * E b) (D₀ : Submodule ℚ K)
    (hanchor : ∃ d₀ ∈ D₀, Transcendental ℚ ((E d₀ : Kˣ) : K))
    (hpredim : ∀ V : Submodule ℚ K, FiniteDimensional ℚ V → ¬ D₀ ≤ V →
      ZilberPredimNonnegOverQBar (D := ⊤) (fun x => E x.1) V le_top) :
    SatisfiesAIL K E := sorry

end PiTower.BarrierModelsSatisfyAil

namespace PiTower.SzzbPiMeasurePntFree

theorem szzb_irrational_pi : Irrational Real.pi := sorry

theorem szzb_pi_enclosure_from_n2 :
    (6283 : ℝ) / 2000 < Real.pi ∧ Real.pi < 31417 / 10000 := sorry

end PiTower.SzzbPiMeasurePntFree

namespace PiTower.WeakPntClassicalMeasures

theorem logTwo_measure_le (δ : ℝ) (hδ : 0 < δ)
    (hw : 1 * (1 + δ) < 2 * Real.log (1 + Real.sqrt 2)) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (a : ℤ) (b : ℕ), 0 < b →
      |Real.log 2 - (a : ℝ) / (b : ℝ)| <
        (b : ℝ) ^ (-(1 + (2 * Real.log (1 + Real.sqrt 2) + 1 * (1 + δ)) /
          (2 * Real.log (1 + Real.sqrt 2) - 1 * (1 + δ)) + ε)) →
        (b : ℝ) ≤ B := sorry

end PiTower.WeakPntClassicalMeasures

namespace PiTower.WeakPntSzzbAndPrimeWindow

open Filter Topology

theorem tendsto_log_prime_prod_window_div (α β : ℝ) (h0 : 0 ≤ α) (hαβ : α < β) :
    Tendsto (fun n : ℕ =>
      Real.log (∏ p ∈ (Finset.Ioc ⌊α * (n : ℝ)⌋₊ ⌊β * (n : ℝ)⌋₊).filter Nat.Prime, (p : ℝ)) / (n : ℝ))
      atTop (𝓝 (β - α)) := sorry

end PiTower.WeakPntSzzbAndPrimeWindow

namespace PiTower.UniformAlladiRobinsonRatLogs

theorem alladi_robinson_irrational_log_succ_div (a : ℕ) (ha : 1 ≤ a) :
    Irrational (Real.log (((a : ℝ) + 1) / a)) := sorry

theorem alladi_robinson_irrational_log_succ_div_iff (a : ℕ) :
    Irrational (Real.log (((a : ℝ) + 1) / a)) ↔ 1 ≤ a := sorry

end PiTower.UniformAlladiRobinsonRatLogs

namespace PiTower.PiTowerTrdegTwo

open IntermediateField

theorem pi_tower_exists_transcendental_over_pi :
    ∃ k ∈ Finset.Icc 1 6,
      Transcendental ℚ⟮(Real.pi : ℂ)⟯ ((Real.pi ^ (Real.pi ^ k) : ℝ) : ℂ) := sorry

theorem pi_tower_exists_algebraicIndependent :
    ∃ k ∈ Finset.Icc 1 6, AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ (Real.pi ^ k)] := sorry

theorem pi_tower_algebraicIndependent_disjunction :
    AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ Real.pi] ∨
    AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ (Real.pi ^ 2)] ∨
    AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ (Real.pi ^ 3)] ∨
    AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ (Real.pi ^ 4)] ∨
    AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ (Real.pi ^ 5)] ∨
    AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ (Real.pi ^ 6)] := sorry

end PiTower.PiTowerTrdegTwo

namespace PiTower.AsymmetricGelfondAndBarrierLw

open scoped Polynomial
open Polynomial Filter

theorem isAlgebraic_of_aeval_int_eq_zero {ω : ℂ} {Q : ℤ[X]} (hQ : Q ≠ 0)
    (heval : aeval ω Q = 0) : IsAlgebraic ℚ ω := sorry

theorem asymmetric_threshold_eventually_weaker {K K' : ℝ} (hK' : 0 < K') :
    ∀ᶠ N : ℕ in atTop,
      Real.exp (-K' * (((N : ℝ) + 1) ^ 2) ^ 2) < Real.exp (-K * ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ 2) := sorry

end PiTower.AsymmetricGelfondAndBarrierLw

namespace PiTower.BarrierSchanuelDefectAndEulerGs

theorem transcendental_exp_pi_mul {β : ℂ} (hβ : IsAlgebraic ℚ β)
    (hβI : ¬ ∃ q : ℚ, β = (q : ℂ) * Complex.I) :
    Transcendental ℚ (Complex.exp ((Real.pi : ℂ) * β)) := sorry

theorem transcendental_exp_pi_mul_sqrt_two :
    Transcendental ℚ (Real.exp (Real.pi * Real.sqrt 2)) := sorry

end PiTower.BarrierSchanuelDefectAndEulerGs

namespace PiTower.CoupledPiTowerTrdegTwo

theorem coupled_pi_tower_exists_algebraicIndependent :
    ∃ u ∈ ({Real.log Real.pi, Real.pi ^ Real.pi, Real.pi ^ (Real.pi ^ 2),
        Real.pi ^ (Real.pi ^ 3)} : Finset ℝ),
      AlgebraicIndependent ℚ ![Real.pi, u] := sorry

theorem coupled_pi_tower_algebraicIndependent_disjunction :
    AlgebraicIndependent ℚ ![Real.pi, Real.log Real.pi] ∨
    AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ Real.pi] ∨
    AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ (Real.pi ^ 2)] ∨
    AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ (Real.pi ^ 3)] := sorry

theorem coupled_pi_tower_exists_transcendental :
    ∃ u ∈ ({Real.log Real.pi, Real.pi ^ Real.pi, Real.pi ^ (Real.pi ^ 2),
        Real.pi ^ (Real.pi ^ 3)} : Finset ℝ), Transcendental ℚ u := sorry

theorem cbrt_two_tower_exists_algebraicIndependent :
    ∃ u ∈ ({(2 : ℝ) ^ ((2 : ℝ) ^ ((1 : ℝ) / 3)), (2 : ℝ) ^ ((4 : ℝ) ^ ((1 : ℝ) / 3))} :
        Finset ℝ),
      AlgebraicIndependent ℚ ![Real.log 2, u] := sorry

theorem cbrt_pi_tower_exists_algebraicIndependent :
    ∃ u ∈ ({Real.log Real.pi, Real.pi ^ ((2 : ℝ) ^ ((1 : ℝ) / 3)),
        Real.pi ^ ((4 : ℝ) ^ ((1 : ℝ) / 3))} : Finset ℝ),
      AlgebraicIndependent ℚ ![Real.pi, u] := sorry

end PiTower.CoupledPiTowerTrdegTwo

namespace PiTower.HeightUniformBarrierAndNivenExp

theorem niven_irrational_exp_one : Irrational (Real.exp 1) := sorry

theorem niven_irrational_exp_rat {q : ℚ} (hq : q ≠ 0) : Irrational (Real.exp q) := sorry

theorem niven_irrational_log_pos_nat {m : ℕ} (hm : 2 ≤ m) : Irrational (Real.log m) := sorry

theorem niven_irrational_log_rat {q : ℚ} (hq : 0 < q) (hq1 : q ≠ 1) :
    Irrational (Real.log q) := sorry

end PiTower.HeightUniformBarrierAndNivenExp

namespace PiTower.ZudilinZzTwoTwoThreeIntegrality

theorem rat_den_dvd_of_exists_int_mul {q : ℚ} {D : ℕ} (h : ∃ A : ℤ, (A : ℚ) = (D : ℚ) * q) :
    q.den ∣ D := sorry

theorem zzWindowSet_floor_eq_real (k n : ℕ) :
    ⌊((3 : ℝ) / ((3 * k + 2 : ℕ) : ℝ)) * (n : ℝ)⌋₊ = (3 * n) / (3 * k + 2) ∧
    ⌊((2 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) * (n : ℝ)⌋₊ = (2 * n) / (2 * k + 1) := sorry

end PiTower.ZudilinZzTwoTwoThreeIntegrality

namespace PiTower.OrderedTheoremBLemma51AndClaim1

theorem quadratic_coeffs_eq_zero {c₂ c₁ c₀ t₁ t₂ t₃ : ℝ} (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃)
    (h23 : t₂ ≠ t₃) (e₁ : c₂ * t₁ ^ 2 + c₁ * t₁ + c₀ = 0) (e₂ : c₂ * t₂ ^ 2 + c₁ * t₂ + c₀ = 0)
    (e₃ : c₂ * t₃ ^ 2 + c₁ * t₃ + c₀ = 0) : c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := sorry

end PiTower.OrderedTheoremBLemma51AndClaim1

namespace PiTower.SzzbAndHansonPntFreeSharp

theorem szzb_pntFree_not_liouvilleWith_32_div_3_pi :
    ¬ LiouvilleWith ((32 : ℝ) / 3) Real.pi := sorry

theorem szzb_pntFree_not_liouvilleWith_105_div_10_pi :
    ¬ LiouvilleWith ((105 : ℝ) / 10) Real.pi := sorry

end PiTower.SzzbAndHansonPntFreeSharp

namespace PiTower.ZudilinZzTwoTwoThreeMeasure

theorem zz_not_liouvilleWith_15_div_2_pi :
    ¬ LiouvilleWith ((15 : ℝ) / 2) Real.pi := sorry

theorem zz_not_liouvilleWith_1421_div_200_pi :
    ¬ LiouvilleWith ((1421 : ℝ) / 200) Real.pi := sorry

theorem zz_not_liouville_pi : ¬ Liouville Real.pi := sorry

end PiTower.ZudilinZzTwoTwoThreeMeasure

namespace PiTower.GeometricGridGelfondQuartic

theorem pi_tower_algebraicIndependent_disjunction_five :
    AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ Real.pi] ∨
    AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ (Real.pi ^ 2)] ∨
    AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ (Real.pi ^ 3)] ∨
    AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ (Real.pi ^ 4)] ∨
    AlgebraicIndependent ℚ ![Real.pi, Real.pi ^ (Real.pi ^ 5)] := sorry

theorem exp_tower_exists_algebraicIndependent :
    ∃ s ∈ Finset.Icc 1 5,
      AlgebraicIndependent ℚ ![Real.exp 1, Real.exp (Real.exp 1 ^ s)] := sorry

end PiTower.GeometricGridGelfondQuartic

namespace PiTower.EulerGeometricCubicGrid

theorem log_alg_exists_algIndep_pow (w : ℂ) (hw0 : w ≠ 0)
    (hα : IsAlgebraic ℚ (Complex.exp w)) :
    ∃ k ∈ Finset.Icc 2 4, AlgebraicIndependent ℚ ![w, Complex.exp (w ^ k)] := sorry

theorem euler_geometric_exists_algIndep_Icc_two_four :
    ∃ k ∈ Finset.Icc 2 4,
      AlgebraicIndependent ℚ ![(Real.pi : ℂ), Complex.exp (Complex.I * (Real.pi : ℂ) ^ k)] := sorry

theorem alternating_real_imag_pi_exists_algIndep :
    AlgebraicIndependent ℚ ![(Real.pi : ℂ), Complex.exp ((Real.pi : ℂ) ^ 2)] ∨
    AlgebraicIndependent ℚ ![(Real.pi : ℂ), Complex.exp (Complex.I * (Real.pi : ℂ) ^ 3)] ∨
    AlgebraicIndependent ℚ ![(Real.pi : ℂ), Complex.exp ((Real.pi : ℂ) ^ 4)] := sorry

theorem log_two_exists_algIndep_rpow :
    ∃ k ∈ Finset.Icc 2 4,
      AlgebraicIndependent ℚ ![Real.log 2, (2 : ℝ) ^ ((Real.log 2) ^ (k - 1))] := sorry

end PiTower.EulerGeometricCubicGrid

namespace PiTower.CdtKoebeRankTwoHankel

theorem complex_log_one_sub_one_sub_I :
    Complex.log (1 - (1 - Complex.I)) = Complex.I * (Real.pi : ℂ) / 2 := sorry

theorem complex_log_one_sub_one_sub_I_re_im :
    (Complex.log (1 - (1 - Complex.I))).re = 0 ∧
    (Complex.log (1 - (1 - Complex.I))).im = Real.pi / 2 := sorry

theorem o3_complex_log_one_sub_I_re :
    (Complex.log (1 - Complex.I)).re = Real.log 2 / 2 ∧
    (Complex.log (1 - Complex.I)).re ≠ 0 := sorry

end PiTower.CdtKoebeRankTwoHankel

namespace PiTower.IteratedExpGrowthWallClosure

theorem prod_abs_sub_fin_eq_factorial (d : ℕ) (i : Fin (d + 1)) :
    ∏ j ∈ Finset.univ.erase i, |(i.1 : ℝ) - (j.1 : ℝ)| =
      (i.1.factorial : ℝ) * ((d - i.1).factorial : ℝ) := sorry

theorem sum_inv_factorial_mul_sub_factorial (d : ℕ) :
    ∑ i : Fin (d + 1), ((i.1.factorial : ℝ) * ((d - i.1).factorial : ℝ))⁻¹ =
      (2 : ℝ) ^ d / (d.factorial : ℝ) := sorry

theorem exists_eval_norm_ge_lagrange (P : Polynomial ℂ) {a b : ℝ} (hab : a < b) :
    ∃ x : ℝ, a ≤ x ∧ x ≤ b ∧
      ‖P.leadingCoeff‖ * ((P.natDegree.factorial : ℝ) / (2 : ℝ) ^ P.natDegree) *
        ((b - a) / (max P.natDegree 1 : ℕ)) ^ P.natDegree ≤ ‖P.eval (x : ℂ)‖ := sorry

end PiTower.IteratedExpGrowthWallClosure

namespace PiTower.RukhadzeHataLogTwoMeasure

theorem not_liouvilleWith_41_div_10_log_two :
    ¬ LiouvilleWith ((41 : ℝ) / 10) (Real.log 2) := sorry

theorem not_liouvilleWith_81_div_20_log_two :
    ¬ LiouvilleWith ((81 : ℝ) / 20) (Real.log 2) := sorry

theorem o3_log_three_scheme_diverges (Λ : ℝ) (hΛ : 3 ≤ Λ) :
    1 < (2 : ℝ) ^ 6 * Real.exp Λ *
      ((2 : ℝ) ^ 4 * (393 / 1000 : ℝ) ^ 5 * (607 / 1000 : ℝ) ^ 5 / (1 + 2 * (393 / 1000 : ℝ)) ^ 4) := sorry

end PiTower.RukhadzeHataLogTwoMeasure

namespace PiTower.RamanujanDarbouxUniqueness

theorem ode_at_one_forces_zero :
    ∀ (n : ℕ) (g : Polynomial ℚ) (α β : ℚ),
      g ≠ 0 → g.natDegree ≤ n →
      (Polynomial.X - 1) * (Polynomial.C α * g - (Polynomial.X - 1) * g.derivative) =
        Polynomial.C β * Polynomial.X * g →
      β = 0 ∧ ∃ r ≤ g.natDegree, α = (r : ℚ) := sorry

end PiTower.RamanujanDarbouxUniqueness

namespace PiTower.FiveExpReductionAndObstruction

theorem transcendental_exp_of_dependent {Y₁ Y₂ γ : ℂ}
    (hY : LinearIndependent ℚ ![Y₁, Y₂]) (hγ : IsAlgebraic ℚ γ) (hγ0 : γ ≠ 0)
    (hdep : ¬ LinearIndependent ℚ ![Y₁, Y₂, γ]) :
    Transcendental ℚ (Complex.exp Y₁) ∨ Transcendental ℚ (Complex.exp Y₂) := sorry

theorem fiveExp_dependent_case {x₁ x₂ y₁ y₂ γ : ℂ}
    (hx : LinearIndependent ℚ ![x₁, x₂]) (hy : LinearIndependent ℚ ![y₁, y₂])
    (hγ : IsAlgebraic ℚ γ) (hγ0 : γ ≠ 0)
    (hdep : ¬ LinearIndependent ℚ ![y₁, y₂, γ / x₁]) :
    Transcendental ℚ (Complex.exp (x₁ * y₁)) ∨ Transcendental ℚ (Complex.exp (x₁ * y₂)) := sorry

theorem o3_fiveExp_torsion_obstruction :
    (∀ k : ℤ, Complex.exp (Complex.I * ((Real.pi : ℂ) * k)) ^ 2 = 1) ∧
      Complex.exp (Complex.I * (Real.pi : ℂ)) ≠ 1 := sorry

end PiTower.FiveExpReductionAndObstruction

namespace PiTower.CdtKoebeArcsineAndPadeNormality

theorem dotProduct_mulVec_eq_sum_sq_of_gram {R : Type*} [CommRing R] {L : ℕ}
    (M : Matrix (Fin L) (Fin L) R) (V : Fin L → Fin L → R) (d : Fin L → R)
    (hM : ∀ i j : Fin L, M i j = ∑ k : Fin L, d k * V i k * V j k) (v : Fin L → R) :
    dotProduct v (Matrix.mulVec M v) = ∑ k : Fin L, d k * (∑ i : Fin L, V i k * v i) ^ 2 := sorry

end PiTower.CdtKoebeArcsineAndPadeNormality

namespace PiTower.HataZetaTwoPrimeWindowMeasure

theorem beukers_pntFree_not_liouvilleWith_41_div_2_pi_sq :
    ¬ LiouvilleWith ((41 : ℝ) / 2) (Real.pi ^ 2) := sorry

theorem beukers_pntFree_not_liouvilleWith_41_pi :
    ¬ LiouvilleWith (41 : ℝ) Real.pi := sorry

theorem rv_not_liouvilleWith_28_div_5_pi_sq :
    ¬ LiouvilleWith ((28 : ℝ) / 5) (Real.pi ^ 2) := sorry

theorem rv_not_liouvilleWith_56_div_5_pi :
    ¬ LiouvilleWith ((56 : ℝ) / 5) Real.pi := sorry

end PiTower.HataZetaTwoPrimeWindowMeasure

namespace PiTower.ZeroEstimateGaGm3TwoVar

theorem linearIndependent_triple_of_isAlgebraic_exp {a b γ : ℂ}
    (hab : LinearIndependent ℚ ![a, b]) (ha : IsAlgebraic ℚ (Complex.exp a))
    (hb : IsAlgebraic ℚ (Complex.exp b)) (hγ : IsAlgebraic ℚ γ) (hγ0 : γ ≠ 0) :
    LinearIndependent ℚ ![a, b, γ] := sorry

theorem lattice_sum_ne_zero {τ : ℂ} (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ)) {k₁ k₂ : ℤ}
    (hk : k₁ ≠ 0 ∨ k₂ ≠ 0) : (k₁ : ℂ) + (k₂ : ℂ) * τ ≠ 0 := sorry

theorem lattice_rank_two_mod_subtorus {a b γ τ : ℂ} (h3 : LinearIndependent ℚ ![a, b, γ])
    (hτ0 : τ ≠ 0) {n n' : Fin 3 → ℤ} (hnn' : ∀ r r' : ℤ, r • n = r' • n' → r = 0 ∧ r' = 0)
    {k₂ : ℤ} (hk₂ : k₂ ≠ 0) :
    ¬ (Complex.exp ((k₂ : ℂ) * τ * ((n 0 : ℂ) * a + (n 1 : ℂ) * b + (n 2 : ℂ) * γ)) = 1 ∧
      Complex.exp ((k₂ : ℂ) * τ * ((n' 0 : ℂ) * a + (n' 1 : ℂ) * b + (n' 2 : ℂ) * γ)) = 1) := sorry

end PiTower.ZeroEstimateGaGm3TwoVar

namespace PiTower.RukhadzeZudilinLogTwoSharpMeasure

theorem rz_pntFree_not_liouvilleWith_52_div_7_log_two :
    ¬ LiouvilleWith ((52 : ℝ) / 7) (Real.log 2) := sorry

theorem not_liouvilleWith_39_div_10_log_two :
    ¬ LiouvilleWith ((39 : ℝ) / 10) (Real.log 2) := sorry

theorem not_liouvilleWith_74_div_19_log_two :
    ¬ LiouvilleWith ((74 : ℝ) / 19) (Real.log 2) := sorry

end PiTower.RukhadzeZudilinLogTwoSharpMeasure

namespace PiTower.OrderedExpBarrierTheoremB

open Filter Topology

theorem tendsto_exp_neg_mul_eval (r : Polynomial ℝ) :
    Tendsto (fun u => Real.exp (-u) * r.eval u) atTop (𝓝 0) := sorry

end PiTower.OrderedExpBarrierTheoremB

namespace PiTower.RamanujanHomogeneousInvariantPrimes

theorem exists_C_leadingCoeff_pow_mul_eq_add
    {A : Type*} [CommRing A] (f : Polynomial A) :
    ∀ (n : ℕ) (g : Polynomial A), g.natDegree ≤ n →
      ∃ (k : ℕ) (q r : Polynomial A),
        Polynomial.C (f.leadingCoeff ^ k) * g = q * f + r ∧
          (r = 0 ∨ r.natDegree < f.natDegree) := sorry

end PiTower.RamanujanHomogeneousInvariantPrimes

namespace PiTower.GaGm3TorusAndSubgroupZeroEstimate

theorem freq_injective {a b : ℂ} (hab : LinearIndependent ℚ ![a, b]) {l m l' m' : ℕ}
    (h : a * (l : ℂ) + b * (m : ℂ) = a * (l' : ℂ) + b * (m' : ℂ)) : l = l' ∧ m = m' := sorry

theorem latticePoint_injective {τ : ℂ} (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ)) {k₁ k₂ k₁' k₂' : ℕ}
    (h : (k₁ : ℂ) + (k₂ : ℂ) * τ = (k₁' : ℂ) + (k₂' : ℂ) * τ) : k₁ = k₁' ∧ k₂ = k₂' := sorry

end PiTower.GaGm3TorusAndSubgroupZeroEstimate

namespace PiTower.MoonshotFourExpAndTowerReductions

theorem transcendental_two_rpow_sqrt_two :
    Transcendental ℚ ((2 : ℝ) ^ Real.sqrt 2) := sorry

theorem transcendental_two_rpow_sqrt_two_C :
    Transcendental ℚ (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) := sorry

theorem qbar_linIndep_one_pair_of_transcendental {z : ℂ} (hz : Transcendental ℚ z) :
    LinearIndependent ↥(algebraicClosure ℚ ℂ) ![(1 : ℂ), z] := sorry

end PiTower.MoonshotFourExpAndTowerReductions

namespace PiTower.MoonshotZeroDefectAnalyticRigidity

theorem kronecker_stall (T S L : ℕ) (hT : T ≤ 7) (hS : 1 ≤ S) (hL : 1 ≤ L) {ρ : ℝ}
    (hρ : 0 < ρ) (hsieg : T * S ^ 2 ≤ L ^ 2) :
    (T : ℝ) * S ^ 2 * Real.log ρ < (L : ℝ) * S * ρ := sorry

theorem fourExp_no_derivative_stall (S L : ℕ) (hS : 1 ≤ S) (hL : 1 ≤ L) {ρ : ℝ} (hρ : 0 < ρ)
    (hsieg : S ^ 2 ≤ L ^ 2) :
    (S : ℝ) ^ 2 * Real.log ρ < (L : ℝ) * S * ρ := sorry

theorem kronecker_escape_of_eight_le (T : ℕ) (hT : 8 ≤ T) :
    ∃ S L : ℕ, 1 ≤ S ∧ T * S ^ 2 < L ^ 2 ∧
      (L : ℝ) * S * Real.exp 1 < (T : ℝ) * S ^ 2 * Real.log (Real.exp 1) := sorry

end PiTower.MoonshotZeroDefectAnalyticRigidity

namespace PiTower.MoonshotSuperRootDichotomyAndBounds

theorem tetration_four_not_int_of_Ioc_1446 {r : ℚ} (hr1 : 1 < r) (hrhi : r ≤ 1446 / 1000) :
    ¬ ∃ N : ℤ, PiTower.tetration (r : ℝ) 4 = (N : ℝ) := sorry

theorem tetration_four_not_int_of_Icc_1447_three_half {r : ℚ} (hrlo : 1447 / 1000 ≤ r)
    (hrhi : r ≤ 3 / 2) :
    ¬ ∃ N : ℤ, PiTower.tetration (r : ℝ) 4 = (N : ℝ) := sorry

theorem tetration_five_div_four_four_not_int :
    ¬ ∃ N : ℤ, PiTower.tetration (5 / 4 : ℝ) 4 = (N : ℝ) := sorry

theorem tetration_four_div_three_four_not_int :
    ¬ ∃ N : ℤ, PiTower.tetration (4 / 3 : ℝ) 4 = (N : ℝ) := sorry

theorem tetration_three_div_two_four_not_int :
    ¬ ∃ N : ℤ, PiTower.tetration (3 / 2 : ℝ) 4 = (N : ℝ) := sorry

end PiTower.MoonshotSuperRootDichotomyAndBounds

namespace PiTower.MoonshotGaloisEquivariantBarrier

theorem beta_pow_eq_rat_pow_of_exp {K : Type*} [Field K] [CharZero K] {E : K → Kˣ}
    (h0 : E 0 = 1) (hadd : ∀ x y : K, E (x + y) = E x * E y)
    {p a : ℕ} (hp : p ≠ 0) {lam β : K}
    (hElam : ((E lam : Kˣ) : K) = (((a : ℚ) / (p : ℚ) : ℚ) : K))
    (hErlam : ((E ((((a : ℚ) / (p : ℚ) : ℚ) : K) * lam) : Kˣ) : K) = β) :
    β ^ p = (((a : ℚ) / (p : ℚ) : ℚ) : K) ^ a := sorry

theorem exists_prime_log {K : Type*} [Field K] [CharZero K] {E : K → Kˣ}
    (hsurj : Function.Surjective E) (q : ℕ) (hq : Nat.Prime q) :
    ∃ ℓ_q : K, ((E ℓ_q : Kˣ) : K) = (q : K) := sorry

end PiTower.MoonshotGaloisEquivariantBarrier

namespace PiTower.MoonshotDerivativeObstructionAndKroneckerDrop

theorem gelfond_schneider_pair_of_isAlgebraic_div {x₁ x₂ : ℂ}
    (hli : LinearIndependent ℚ ![x₁, x₂]) (hβ : IsAlgebraic ℚ (x₂ / x₁)) {y : ℂ}
    (hy : y ≠ 0) :
    Transcendental ℚ (Complex.exp (x₁ * y)) ∨ Transcendental ℚ (Complex.exp (x₂ * y)) := sorry

theorem transcendental_div_of_exp_pair_algebraic {x₁ x₂ : ℂ}
    (hli : LinearIndependent ℚ ![x₁, x₂]) {y : ℂ} (hy : y ≠ 0)
    (h₁ : IsAlgebraic ℚ (Complex.exp (x₁ * y))) (h₂ : IsAlgebraic ℚ (Complex.exp (x₂ * y))) :
    Transcendental ℚ (x₂ / x₁) := sorry

theorem lock4b_gm2_no_algebraic_tangent_derivation {x₁ x₂ : ℂ}
    (hli : LinearIndependent ℚ ![x₁, x₂]) {y : ℂ} (hy : y ≠ 0)
    (h₁ : IsAlgebraic ℚ (Complex.exp (x₁ * y))) (h₂ : IsAlgebraic ℚ (Complex.exp (x₂ * y))) :
    (∀ γ₁ γ₂ : ℂ, IsAlgebraic ℚ γ₁ → IsAlgebraic ℚ γ₂ → γ₁ * x₂ = γ₂ * x₁ →
      γ₁ = 0 ∧ γ₂ = 0) ∧
    (∀ γ : ℂ, γ ≠ 0 → ∀ t : ℕ, 1 ≤ t →
      Transcendental ℚ ((γ * x₁) ^ t) ∨ Transcendental ℚ ((γ * x₂) ^ t)) := sorry

theorem lock4b_ga_gm2_no_algebraic_point_and_tangent {x₁ x₂ : ℂ}
    (hli : LinearIndependent ℚ ![x₁, x₂]) :
    ¬ ∃ y : ℂ, y ≠ 0 ∧ (IsAlgebraic ℚ x₁ ∨ IsAlgebraic ℚ x₂) ∧ IsAlgebraic ℚ y ∧
      IsAlgebraic ℚ (Complex.exp (x₁ * y)) ∧ IsAlgebraic ℚ (Complex.exp (x₂ * y)) := sorry

end PiTower.MoonshotDerivativeObstructionAndKroneckerDrop

namespace PiTower.MoonshotFareySuperRootAndRationalExclusion

theorem farey_open_interval_den_ge {p₁ q₁ p₂ q₂ : ℕ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hdet : (p₂ : ℤ) * (q₁ : ℤ) - (p₁ : ℤ) * (q₂ : ℤ) = 1)
    {r : ℚ} (hlo : (p₁ : ℚ) / (q₁ : ℚ) < r) (hhi : r < (p₂ : ℚ) / (q₂ : ℚ)) :
    q₁ + q₂ ≤ r.den := sorry

theorem tetration_four_not_int_on_Ioc_three_half_den_le_19110 (r : ℚ)
    (hr1 : 1 < r) (hrhi : r ≤ 3 / 2) (hden : r.den ≤ 19110) :
    ¬ ∃ N : ℤ, PiTower.tetration (r : ℝ) 4 = (N : ℝ) := sorry

theorem tetration_seven_div_four_four_not_int :
    ¬ ∃ N : ℤ, PiTower.tetration (7 / 4 : ℝ) 4 = (N : ℝ) := sorry

theorem tetration_nine_div_five_four_not_int :
    ¬ ∃ N : ℤ, PiTower.tetration (9 / 5 : ℝ) 4 = (N : ℝ) := sorry

theorem pi_rpow_pi_ne_rat_den_le_556647443347 (q : ℚ) (hq : q.den ≤ 556647443347) :
    Real.pi ^ Real.pi ≠ (q : ℝ) := sorry

theorem two_tower_sqrt2_ne_rat_den_le_10932 (q : ℚ) (hq : q.den ≤ 10932) :
    (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) ≠ (q : ℝ) := sorry

end PiTower.MoonshotFareySuperRootAndRationalExclusion

namespace PiTower.MoonshotRationalTowerGaloisAndBounds

theorem rat_tetration_four_not_int_of_lt_one (r : ℚ) (hr0 : 0 < r) (hr1 : r < 1) :
    ¬ ∃ N : ℤ, PiTower.FrozenRound5.tetration (r : ℝ) 4 = (N : ℝ) := sorry

theorem rational_tower_bounded_height (r : ℚ) (hr : 0 < r) (h2 : r ≤ 11 / 6)
    (hden : r.den ≤ 20000)
    (hN : ∃ N : ℤ, PiTower.FrozenRound5.tetration (r : ℝ) 4 = (N : ℝ)) :
    ∃ m : ℤ, r = (m : ℚ) := sorry

theorem rat_tetration_four_not_int_of_den_le (r : ℚ) (h1 : 1 < r) (h2 : r ≤ 11 / 6)
    (hden : r.den ≤ 20000) :
    ¬ ∃ N : ℤ, PiTower.FrozenRound5.tetration (r : ℝ) 4 = (N : ℝ) := sorry

theorem tetration_201_div_100_four_not_int :
    ¬ ∃ N : ℤ, PiTower.FrozenRound5.tetration ((201 : ℝ) / 100) 4 = (N : ℝ) := sorry

theorem tetration_41_div_20_four_not_int :
    ¬ ∃ N : ℤ, PiTower.FrozenRound5.tetration ((41 : ℝ) / 20) 4 = (N : ℝ) := sorry

theorem finrank_adjoin_tetration_two_div_prime {p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hcop : Nat.Coprime a p) :
    Module.finrank ℚ
      ↥(IntermediateField.adjoin ℚ {PiTower.FrozenRound5.tetration ((a : ℝ) / p) 2}) = p := sorry

end PiTower.MoonshotRationalTowerGaloisAndBounds

namespace PiTower.MoonshotStructuralRankAndUniversalLock4c

theorem det_submatrix_map_eq_zero_iff {R S : Type*} [CommRing R] [CommRing S] {d l s : ℕ}
    (f : R →+* S) (hf : Function.Injective f) (P : Matrix (Fin d) (Fin l) R)
    (row : Fin s → Fin d) (col : Fin s → Fin l) :
    ((P.map f).submatrix row col).det = 0 ↔ (P.submatrix row col).det = 0 := sorry

theorem exists_left_inverse_of_injective_mulVec {k : Type*} [Field k] {d m : ℕ}
    (A : Matrix (Fin d) (Fin m) k) (hA : Function.Injective A.mulVec) :
    ∃ L : Matrix (Fin m) (Fin d) k, L * A = 1 := sorry

theorem not_int_22_div_7 : ¬ ∃ m : ℤ, ((22 : ℚ) / 7) = (m : ℚ) := sorry

end PiTower.MoonshotStructuralRankAndUniversalLock4c

namespace PiTower.MoonshotTrillionDenomAndSuperExpRationals

theorem tetration_four_not_int_on_Ioc_three_half_den_le_2406306770199 :
    ∀ r : ℚ, 1 < r → r ≤ 3 / 2 → r.den ≤ 2406306770199 →
      ¬ ∃ N : ℤ, PiTower.tetration (r : ℝ) 4 = (N : ℝ) := sorry

theorem two_tower_sqrt2_ne_rat_den_le_519851026750 :
    ∀ q : ℚ, q.den ≤ 519851026750 → (2 : ℝ) ^ ((2 : ℝ) ^ Real.sqrt 2) ≠ (q : ℝ) := sorry

theorem tetration_twentyone_div_ten_four_not_int :
    ¬ ∃ N : ℤ, PiTower.tetration (21 / 10 : ℝ) 4 = (N : ℝ) := sorry

theorem tetration_eleven_div_five_four_not_int :
    ¬ ∃ N : ℤ, PiTower.tetration (11 / 5 : ℝ) 4 = (N : ℝ) := sorry

theorem tetration_nine_div_four_four_not_int :
    ¬ ∃ N : ℤ, PiTower.tetration (9 / 4 : ℝ) 4 = (N : ℝ) := sorry

theorem anisotropic_one_point_jet_violates_laurent_rank
    {d₀ d₁ d₂ d₃ t s₁ s₂ α : ℝ}
    (hjet : d₀ + d₃ ≤ t)
    (htorus : d₁ + d₂ < s₁ + s₂)
    (hu : t < α)
    (hzeta : (d₁ + d₂ + s₁ + s₂) / 2 ≤ α) :
    d₀ + d₁ + d₂ + d₃ < 2 * α := sorry

end PiTower.MoonshotTrillionDenomAndSuperExpRationals

namespace PiTower.MoonshotFiveHalvesTowerNonIntegrality

theorem tetration_sixteen_div_seven_four_not_int :
    ¬ ∃ k : ℤ, PiTower.tetration (16 / 7 : ℝ) 4 = (k : ℝ) := sorry

theorem tetration_seven_div_three_four_not_int :
    ¬ ∃ k : ℤ, PiTower.tetration (7 / 3 : ℝ) 4 = (k : ℝ) := sorry

-- Not enrolled (2026-11-29): `tetration_twelve_div_five_four_not_int`,
-- `tetration_five_div_two_four_not_int` and `frozen_tetration_five_div_two_four_not_int`.
-- The comparator's export step does not terminate in practical time on their proof terms
-- (488-digit and 3,407-digit towers), which hung Gate 5b in CI. They stay kernel-replayed by
-- Gates 3 and 5a. See `curriculum_memory/ROUND6_DISCOVERY_REPORT.md` §2 item 4.

theorem o3_tetration_three_four_is_int :
    PiTower.tetration (3 : ℝ) 4 = ((3 ^ (3 ^ 27) : ℕ) : ℝ) ∧
      ∃ k : ℤ, PiTower.tetration (3 : ℝ) 4 = (k : ℝ) := sorry

end PiTower.MoonshotFiveHalvesTowerNonIntegrality

namespace PiTower.GaGm3IrreducibleWeightedReduction

theorem multiset_sum_map_le_sum_map {α : Type*} (s : Multiset α) {f g : α → ℕ}
    (h : ∀ x ∈ s, g x ≤ f x) : (s.map g).sum ≤ (s.map f).sum := sorry

theorem exists_lt_of_multiset_sum_lt {α : Type*} {s : Multiset α} {f g : α → ℕ}
    (h : (s.map f).sum < (s.map g).sum) : ∃ x ∈ s, f x < g x := sorry

theorem scale_T_quarter_bound {N : ℕ} (hN : 2 ≤ N) : 4 * (N ^ 7 + 1) ≤ N ^ 18 := sorry

end PiTower.GaGm3IrreducibleWeightedReduction

namespace PiTower.GaGm3TranslationAndStabilizer

theorem torus12_injective_on_int_grid {a b τ : ℂ} (hab : LinearIndependent ℚ ![a, b])
    (hτ : ¬ ∃ q : ℚ, τ = (q : ℂ)) :
    Function.Injective (fun k : ℤ × ℤ =>
      (Complex.exp (a * ((k.1 : ℂ) + (k.2 : ℂ) * τ)),
       Complex.exp (b * ((k.1 : ℂ) + (k.2 : ℂ) * τ)))) := sorry

theorem o3_torus12_tau_rational (a b : ℂ) :
    ¬ Function.Injective (fun k : ℤ × ℤ =>
      (Complex.exp (a * ((k.1 : ℂ) + (k.2 : ℂ) * 1)),
       Complex.exp (b * ((k.1 : ℂ) + (k.2 : ℂ) * 1)))) := sorry

theorem o3_torus12_ab_dependent (τ : ℂ) :
    ¬ Function.Injective (fun k : ℤ × ℤ =>
      (Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) + (k.2 : ℂ) * τ)),
        Complex.exp (4 * Real.pi * Complex.I * ((k.1 : ℂ) + (k.2 : ℂ) * τ)))) := sorry

end PiTower.GaGm3TranslationAndStabilizer

namespace PiTower.GaGm3BigradedHilbertAndDescent

theorem sum_choose_succ_mul {M : Type*} [CommSemiring M] (a b : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), n.choose k • (a (n - k + 1) * b k) +
        ∑ k ∈ Finset.range (n + 1), n.choose k • (a (n - k) * b (k + 1)) =
      ∑ k ∈ Finset.range (n + 1 + 1), (n + 1).choose k • (a (n + 1 - k) * b k) := sorry

theorem two_var_bound_superadditive (S q₀ q₃ a₀ a₃ : ℕ) :
    (2 * q₀ * q₃ + q₀ + S * q₃) + (2 * a₀ * a₃ + a₀ + S * a₃) ≤
      2 * (q₀ + a₀) * (q₃ + a₃) + (q₀ + a₀) + S * (q₃ + a₃) := sorry

theorem x0x3_scale_arith {N : ℕ} (hN : 2 ≤ N) :
    2 * N ^ 18 * N ^ 7 + N ^ 18 + N ^ 11 * N ^ 7 < N ^ 11 * N ^ 18 := sorry

theorem scale_rank_gt {N : ℕ} (hN : 2 ≤ N) :
    (N ^ 18 + 1) * (N ^ 7 + 1) ^ 2 < 2 * ((N ^ 18 + N ^ 19) * N ^ 19) := sorry

end PiTower.GaGm3BigradedHilbertAndDescent

namespace PiTower.GaGm3MultiHomogeneousChowAndElimination

theorem scale_eliminant_bound_exceeds_grid {N : ℕ} (hN : 1 ≤ N) :
    (N ^ 11) ^ 2 < (5 / 2 : ℝ) * ((2 * N ^ 25 : ℕ) + 1 : ℝ) ^ 2 := sorry

end PiTower.GaGm3MultiHomogeneousChowAndElimination

namespace PiTower.GaGm3RankOneStabilizerClosure

theorem exists_primitive_int_dir {w : Fin 3 → ℤ} (hw : w ≠ 0) :
    ∃ (g : ℕ) (v : Fin 3 → ℤ), 0 < g ∧ v ≠ 0 ∧
      w = (g : ℤ) • v ∧
      (∀ d : ℕ, d ∣ (v 0).natAbs → d ∣ (v 1).natAbs → d ∣ (v 2).natAbs → d = 1) := sorry

theorem exists_int_smul_of_primitive {v u : Fin 3 → ℤ}
    (hprim : ∀ d : ℕ, d ∣ (v 0).natAbs → d ∣ (v 1).natAbs → d ∣ (v 2).natAbs → d = 1)
    {r r' : ℤ} (hr : r ≠ 0) (heq : r • u = r' • v) :
    ∃ c : ℤ, u = c • v := sorry

end PiTower.GaGm3RankOneStabilizerClosure
