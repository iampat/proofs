import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Connected.Clopen
import PiTower.Verified.ChebyshevLcmBound

/-!
# Unconditional Monodromy Discharge of `ℂ[w]`-Linear Independence (`hindep`)
(`PiTower.Verified.HolonomyMonodromyIndependence`)

Clean-room Lean 4 formalization discharging the polynomial linear-independence hypothesis `hindep`
(`1, H, ..., H^(m-1)` linearly independent over `ℂ[w]` on an open domain `U ∋ 0`) unconditionally
for arbitrary rank `m : ℕ` via periodic entire uniformization and the complex identity theorem:

1. **General Periodic Uniformization Monodromy Engine:**
   - `infinite_range_of_continuous_of_ne` & `infinite_range_of_deriv_ne_zero`: any non-constant
     continuous map `u : ℂ → ℂ` (in particular any entire `u` with `deriv u z₀ ≠ 0`) has infinite
     range (`Set.Infinite (Set.range u)`).
   - `poly_indep_of_periodic_uniformization_div`: if entire `u, q : ℂ → ℂ` are `ω`-periodic
     (`ω ≠ 0`), `q` is not identically zero, `Set.Infinite (Set.range u)`, and locally near `0`
     we have `u z ∈ U` and `q z * H (u z) = a * z + b` (`a ≠ 0`), then for every `m : ℕ`,
     `1, H, ..., H^(m-1)` are `ℂ[w]`-linearly independent on `U`.
   - `poly_indep_of_periodic_uniformization` & `poly_indep_of_periodic_uniformization_deriv`:
     holomorphic-pullback (`q = 1`) and nonzero-derivative specializations.
2. **Unconditional `ℂ[w]`-Linear Independence for `log (1 ± w)` (Arbitrary Rank `m : ℕ`):**
   - `complex_log_one_add_poly_indep_of_mem_nhds`, `complex_log_one_add_poly_indep`
     (via `u z = exp z - 1`, `ω = 2πi`).
   - `complex_log_one_sub_poly_indep_of_mem_nhds`, `complex_log_one_sub_poly_indep`
     (via `u z = 1 - exp (-z)`, `ω = 2πi`).
3. **Principal Complex Arcsine (`complexArcsin`) & Unconditional Independence of `arcsin(w)` and `arcsin(2w)`:**
   - `complexArcsin (w : ℂ) := -I * log (I * w + (1 - w ^ 2) ^ (1 / 2))`, shown to agree with
     `Real.arcsin` on `[-1, 1]` (`complexArcsin_ofReal`), invert `Complex.sin` on `ball 0 1`
     (`sin_complexArcsin`) and near `0` (`complexArcsin_sin_eventually`), and be analytic on
     `Metric.ball (0 : ℂ) 1` (`complexArcsin_analyticOnNhd`).
   - `complex_arcsin_poly_indep_of_mem_nhds`, `complex_arcsin_poly_indep`,
     `complex_arcsin_two_mul_poly_indep_of_mem_nhds`, `complex_arcsin_two_mul_poly_indep`
     (via `u z = sin z` and `u z = sin z / 2`, `ω = 2π`).
4. **CDT's Complex Apéry-Limit Function `cdtComplexH` & Direct Plug-In to `ChebyshevLcmBound`:**
   - `cdtComplexH (c w : ℂ) := -(2 * complexArcsin (2 * w) + c) / (1 - 4 * w ^ 2) ^ (1 / 2)`,
     proved analytic on `Metric.ball (0 : ℂ) (1 / 2)` (`cdtComplexH_analyticOnNhd`), matching
     `-(2 * z + c) / cos z` along `sin z / 2` and `CalegariDimitrovTangPi.pullbackHPsi` along
     `CalegariDimitrovTangPi.psiPi` near `0`.
   - `cdtComplexH_poly_indep_of_mem_nhds` & `cdtComplexH_poly_indep`: unconditional `ℂ[w]`-linear
     independence of `1, H_c, ..., H_c^(m-1)` on `Metric.ball (0 : ℂ) (1 / 2)` for every `c : ℂ`
     and every rank `m : ℕ`.
   - `cdt_pi_holonomy_contradiction_only_haux_general_weight` &
     `cdt_pi_holonomy_contradiction_only_haux` (tagged `restatement (conditional)`): plugs
     `cdtComplexH_analyticOnNhd` and `cdtComplexH_poly_indep` directly into
     `ChebyshevLcmBound.cdt_pi_holonomy_contradiction_chebyshev`, discharging both PNT and `hindep`
     unconditionally and leaving `haux` as the sole explicit `Prop` parameter.
5. **O3 Hypothesis-Necessity Witnesses:**
   - `o3_algebraic_function_fails_poly_indep` & `o3_algebraic_function_not_poly_indep`: dropping
     `arcsin` yields the algebraic function `(1 - 4 w^2)^(-1/2)`, which satisfies the nontrivial
     rank-3 relation `(1 - 4 w^2) * H(w)^2 - 1 = 0` on `ball 0 (1 / 2)`.
   - `o3_nonempty_open_needed_for_poly_indep` & `o3_singleton_domain_fails_poly_indep`: `hindep`
     fails on `U = ∅` and even on the nonempty singleton `U = {0}`.
-/

namespace PiTower.HolonomyMonodromyIndependence

open Complex Metric Finset Filter Set
open scoped Polynomial Topology

/-! ## Section 1: Range Infinity & General Periodic Uniformization Monodromy Engine -/

/-- Any continuous map `u : ℂ → ℂ` attaining two distinct values has infinite range. -/
theorem infinite_range_of_continuous_of_ne {u : ℂ → ℂ} (hu : Continuous u)
    {z₁ z₂ : ℂ} (hne : u z₁ ≠ u z₂) : Set.Infinite (Set.range u) := by
  intro hfin
  let A : Set ℂ := u ⁻¹' {u z₁}
  let B : Set ℂ := u ⁻¹' (Set.range u \ {u z₁})
  have hA : IsClosed A := isClosed_singleton.preimage hu
  have hB : IsClosed B := (hfin.subset Set.sdiff_subset).isClosed.preimage hu
  have hcov : (Set.univ : Set ℂ) ⊆ A ∪ B := by
    intro z _
    by_cases hz : u z = u z₁
    · exact Or.inl hz
    · exact Or.inr ⟨⟨z, rfl⟩, hz⟩
  have hdisj : Set.univ ∩ (A ∩ B) = ∅ := by
    ext z
    simp [A, B]
  have hconn := isPreconnected_iff_subset_of_disjoint_closed.mp
    (isPreconnected_univ : IsPreconnected (Set.univ : Set ℂ)) A B hA hB hcov hdisj
  rcases hconn with hsubA | hsubB
  · have hz₂ : z₂ ∈ A := hsubA (Set.mem_univ z₂)
    exact hne hz₂.symm
  · have hz₁ : z₁ ∈ B := hsubB (Set.mem_univ z₁)
    exact hz₁.2 rfl

/-- Any continuous map `u : ℂ → ℂ` with nonzero derivative at some point has infinite range. -/
theorem infinite_range_of_deriv_ne_zero {u : ℂ → ℂ} (hu : Continuous u)
    {z₀ : ℂ} (hdu : deriv u z₀ ≠ 0) : Set.Infinite (Set.range u) := by
  have hne : ∃ z₁, u z₀ ≠ u z₁ := by
    by_contra hconst
    push Not at hconst
    have heq : u = fun _ => u z₀ := funext fun z => (hconst z).symm
    rw [heq, deriv_const] at hdu
    exact hdu rfl
  obtain ⟨z₁, hz₁⟩ := hne
  exact infinite_range_of_continuous_of_ne hu hz₁

/-- Evaluation of any complex polynomial is entire on `ℂ`. -/
theorem polynomial_eval_analyticOnNhd (p : ℂ[X]) :
    AnalyticOnNhd ℂ (fun w : ℂ => p.eval w) Set.univ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hfun : (fun w : ℂ => (p + q).eval w) = fun w => p.eval w + q.eval w := by
      ext w; exact Polynomial.eval_add
    rw [hfun]
    exact hp.add hq
  | monomial n a =>
    have hfun : (fun w : ℂ => (Polynomial.monomial n a).eval w) = fun w => a * w ^ n := by
      ext w; exact Polynomial.eval_monomial
    rw [hfun]
    exact analyticOnNhd_const.mul (analyticOnNhd_id.pow n)

/-- Iterated `ℕ`-shift invariance of an `ω`-periodic function `ℂ → ℂ`. -/
theorem periodic_add_nat_mul {f : ℂ → ℂ} {ω : ℂ} (hf : ∀ z : ℂ, f (z + ω) = f z)
    (z : ℂ) : ∀ k : ℕ, f (z + (k : ℂ) * ω) = f z
  | 0 => by simp
  | k + 1 => by
    have hstep : z + ((k + 1 : ℕ) : ℂ) * ω = (z + (k : ℂ) * ω) + ω := by
      push_cast
      ring
    rw [hstep, hf, periodic_add_nat_mul hf z k]

/-- **General Periodic Uniformization Monodromy Engine (Meromorphic-Pullback Form):**
If `u, q : ℂ → ℂ` are entire and `ω`-periodic (`ω ≠ 0`), `q` is not identically zero,
`u` has infinite range, and locally near `0` we have `u z ∈ U` and `q z * H (u z) = a * z + b`
with `a ≠ 0`, then for arbitrary rank `m : ℕ`, the powers `1, H, ..., H ^ (m - 1)` are
`ℂ[w]`-linearly independent on `U`. -/
theorem poly_indep_of_periodic_uniformization_div {m : ℕ} {U : Set ℂ} {u q H : ℂ → ℂ}
    {ω a b : ℂ}
    (hu : AnalyticOnNhd ℂ u Set.univ) (hq : AnalyticOnNhd ℂ q Set.univ)
    (hω : ω ≠ 0) (ha : a ≠ 0)
    (hu_per : ∀ z : ℂ, u (z + ω) = u z)
    (hq_per : ∀ z : ℂ, q (z + ω) = q z)
    (hq_ne : ∃ z₀ : ℂ, q z₀ ≠ 0)
    (hu_inf : Set.Infinite (Set.range u))
    (hloc : ∀ᶠ z in nhds (0 : ℂ), u z ∈ U ∧ q z * H (u z) = a * z + b)
    (P : Fin m → ℂ[X])
    (hrel : ∀ w ∈ U, ∑ j : Fin m, (P j).eval w * H w ^ (j : ℕ) = 0) :
    ∀ j : Fin m, P j = 0 := by
  let E : ℂ → ℂ := fun z =>
    ∑ j : Fin m, (P j).eval (u z) * q z ^ (m - 1 - (j : ℕ)) * (a * z + b) ^ (j : ℕ)
  have hE_an : AnalyticOnNhd ℂ E Set.univ := by
    refine Finset.analyticOnNhd_fun_sum Finset.univ fun j _ => ?_
    have hPj_u : AnalyticOnNhd ℂ (fun z => (P j).eval (u z)) Set.univ :=
      (polynomial_eval_analyticOnNhd (P j)).comp hu (Set.mapsTo_univ _ _)
    have hq_pow : AnalyticOnNhd ℂ (fun z => q z ^ (m - 1 - (j : ℕ))) Set.univ :=
      hq.pow (m - 1 - (j : ℕ))
    have hlin_pow : AnalyticOnNhd ℂ (fun z => (a * z + b) ^ (j : ℕ)) Set.univ :=
      ((analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const).pow (j : ℕ)
    exact (hPj_u.mul hq_pow).mul hlin_pow
  have hE_ev : E =ᶠ[nhds (0 : ℂ)] 0 := by
    filter_upwards [hloc] with z hz
    rcases hz with ⟨huU, hqH⟩
    have hterm : ∀ j : Fin m,
        (P j).eval (u z) * q z ^ (m - 1 - (j : ℕ)) * (a * z + b) ^ (j : ℕ) =
          q z ^ (m - 1) * ((P j).eval (u z) * H (u z) ^ (j : ℕ)) := by
      intro j
      have hexp : m - 1 - (j : ℕ) + (j : ℕ) = m - 1 := by omega
      rw [← hqH, mul_pow]
      calc (P j).eval (u z) * q z ^ (m - 1 - (j : ℕ)) * (q z ^ (j : ℕ) * H (u z) ^ (j : ℕ))
          = (q z ^ (m - 1 - (j : ℕ)) * q z ^ (j : ℕ)) * ((P j).eval (u z) * H (u z) ^ (j : ℕ)) := by
              ring
        _ = q z ^ (m - 1) * ((P j).eval (u z) * H (u z) ^ (j : ℕ)) := by
              rw [← pow_add, hexp]
    change E z = 0
    dsimp only [E]
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum, hrel (u z) huU, mul_zero]
  have hE_zero : ∀ z : ℂ, E z = 0 := by
    intro z
    exact hE_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ (0 : ℂ)) hE_ev (Set.mem_univ z)
  have hcoeff_zero : ∀ (z : ℂ) (j : Fin m),
      (P j).eval (u z) * q z ^ (m - 1 - (j : ℕ)) = 0 := by
    intro z
    let Q : ℂ[X] :=
      ∑ j : Fin m, Polynomial.C ((P j).eval (u z) * q z ^ (m - 1 - (j : ℕ))) *
        Polynomial.X ^ (j : ℕ)
    have hQ_root : ∀ k : ℕ, Q.IsRoot (a * (z + (k : ℂ) * ω) + b) := by
      intro k
      rw [Polynomial.IsRoot.def]
      dsimp only [Q]
      change (Polynomial.evalRingHom (a * (z + (k : ℂ) * ω) + b))
        (∑ j : Fin m, Polynomial.C ((P j).eval (u z) * q z ^ (m - 1 - (j : ℕ))) *
          Polynomial.X ^ (j : ℕ)) = 0
      rw [map_sum]
      have hsum : ∑ j : Fin m,
          (Polynomial.evalRingHom (a * (z + (k : ℂ) * ω) + b))
            (Polynomial.C ((P j).eval (u z) * q z ^ (m - 1 - (j : ℕ))) *
              Polynomial.X ^ (j : ℕ)) =
          E (z + (k : ℂ) * ω) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        change (Polynomial.C ((P j).eval (u z) * q z ^ (m - 1 - (j : ℕ))) *
          Polynomial.X ^ (j : ℕ)).eval (a * (z + (k : ℂ) * ω) + b) = _
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [periodic_add_nat_mul hu_per z k, periodic_add_nat_mul hq_per z k]
      rw [hsum, hE_zero]
    have hinj : Function.Injective (fun k : ℕ => a * (z + (k : ℂ) * ω) + b) := by
      intro k₁ k₂ hk
      have h1 : a * (z + (k₁ : ℂ) * ω) = a * (z + (k₂ : ℂ) * ω) := add_right_cancel hk
      have h2 : z + (k₁ : ℂ) * ω = z + (k₂ : ℂ) * ω := mul_left_cancel₀ ha h1
      have h3 : (k₁ : ℂ) * ω = (k₂ : ℂ) * ω := add_left_cancel h2
      have h4 : (k₁ : ℂ) = (k₂ : ℂ) := mul_right_cancel₀ hω h3
      exact Nat.cast_injective h4
    have hinf_roots : Set.Infinite { x : ℂ | Q.IsRoot x } :=
      (Set.infinite_range_of_injective hinj).mono <| by
        rintro _ ⟨k, rfl⟩
        exact hQ_root k
    have hQ0 : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q hinf_roots
    intro j
    have hcj : Q.coeff (j : ℕ) = 0 := by rw [hQ0, Polynomial.coeff_zero]
    have hcj_eq : Q.coeff (j : ℕ) = (P j).eval (u z) * q z ^ (m - 1 - (j : ℕ)) := by
      dsimp only [Q]
      change (Polynomial.lcoeff ℂ (j : ℕ))
        (∑ i : Fin m, Polynomial.C ((P i).eval (u z) * q z ^ (m - 1 - (i : ℕ))) *
          Polynomial.X ^ (i : ℕ)) = _
      rw [map_sum]
      have hterm : ∀ i : Fin m,
          (Polynomial.lcoeff ℂ (j : ℕ))
            (Polynomial.C ((P i).eval (u z) * q z ^ (m - 1 - (i : ℕ))) *
              Polynomial.X ^ (i : ℕ)) =
            if i = j then (P i).eval (u z) * q z ^ (m - 1 - (i : ℕ)) else 0 := by
        intro i
        change (Polynomial.C ((P i).eval (u z) * q z ^ (m - 1 - (i : ℕ))) *
          Polynomial.X ^ (i : ℕ)).coeff (j : ℕ) = _
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hij : i = j
        · subst hij; simp
        · have hval : (j : ℕ) ≠ (i : ℕ) := fun h => hij (Fin.ext h.symm)
          simp [hij, hval]
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      simp
    exact hcj_eq ▸ hcj
  obtain ⟨z₀, hz₀⟩ := hq_ne
  intro j
  have hPj_u_an : AnalyticOnNhd ℂ (fun z => (P j).eval (u z)) Set.univ :=
    (polynomial_eval_analyticOnNhd (P j)).comp hu (Set.mapsTo_univ _ _)
  have hq_cont : ContinuousAt q z₀ := (hq z₀ (Set.mem_univ z₀)).continuousAt
  have hPj_ev : (fun z => (P j).eval (u z)) =ᶠ[nhds z₀] 0 := by
    filter_upwards [hq_cont.eventually_ne hz₀] with z hqz
    have hmul := hcoeff_zero z j
    exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero _ hqz)
  have hPj_zero_all : ∀ z : ℂ, (P j).eval (u z) = 0 := by
    intro z
    exact hPj_u_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ z₀) hPj_ev (Set.mem_univ z)
  have hinf_Pj : Set.Infinite { w : ℂ | (P j).IsRoot w } :=
    hu_inf.mono <| by
      rintro _ ⟨z, rfl⟩
      exact hPj_zero_all z
  exact Polynomial.eq_zero_of_infinite_isRoot (P j) hinf_Pj

/-- **General Periodic Uniformization Monodromy Engine (Holomorphic-Pullback Form, `q = 1`):**
If `u : ℂ → ℂ` is entire and `ω`-periodic (`ω ≠ 0`) with infinite range, and locally near `0`
we have `u z ∈ U` and `H (u z) = a * z + b` (`a ≠ 0`), then for every `m : ℕ`,
`1, H, ..., H ^ (m - 1)` are `ℂ[w]`-linearly independent on `U`. -/
theorem poly_indep_of_periodic_uniformization {m : ℕ} {U : Set ℂ} {u H : ℂ → ℂ}
    {ω a b : ℂ}
    (hu : AnalyticOnNhd ℂ u Set.univ)
    (hω : ω ≠ 0) (ha : a ≠ 0)
    (hu_per : ∀ z : ℂ, u (z + ω) = u z)
    (hu_inf : Set.Infinite (Set.range u))
    (hloc : ∀ᶠ z in nhds (0 : ℂ), u z ∈ U ∧ H (u z) = a * z + b)
    (P : Fin m → ℂ[X])
    (hrel : ∀ w ∈ U, ∑ j : Fin m, (P j).eval w * H w ^ (j : ℕ) = 0) :
    ∀ j : Fin m, P j = 0 :=
  poly_indep_of_periodic_uniformization_div hu analyticOnNhd_const hω ha hu_per
    (fun _ => rfl) ⟨0, one_ne_zero⟩ hu_inf
    (hloc.mono fun _ hz => ⟨hz.1, by rw [one_mul]; exact hz.2⟩) P hrel

/-- Derivative-based form of the periodic uniformization monodromy engine (meromorphic pullback):
replaces `Set.Infinite (Set.range u)` and `u z ∈ U` with `u 0 = 0`, `deriv u 0 ≠ 0`, and
`U ∈ nhds 0`. -/
theorem poly_indep_of_periodic_uniformization_div_deriv {m : ℕ} {U : Set ℂ} {u q H : ℂ → ℂ}
    {ω a b : ℂ}
    (hu : AnalyticOnNhd ℂ u Set.univ) (hq : AnalyticOnNhd ℂ q Set.univ)
    (hω : ω ≠ 0) (ha : a ≠ 0)
    (hu_per : ∀ z : ℂ, u (z + ω) = u z)
    (hq_per : ∀ z : ℂ, q (z + ω) = q z)
    (hq_ne : ∃ z₀ : ℂ, q z₀ ≠ 0)
    (hu0 : u 0 = 0) (hdu0 : deriv u 0 ≠ 0)
    (hU : U ∈ nhds (0 : ℂ))
    (hloc : ∀ᶠ z in nhds (0 : ℂ), q z * H (u z) = a * z + b)
    (P : Fin m → ℂ[X])
    (hrel : ∀ w ∈ U, ∑ j : Fin m, (P j).eval w * H w ^ (j : ℕ) = 0) :
    ∀ j : Fin m, P j = 0 := by
  have hu_cont : Continuous u := continuousOn_univ.mp hu.continuousOn
  have hu_inf : Set.Infinite (Set.range u) := infinite_range_of_deriv_ne_zero hu_cont hdu0
  have huU : ∀ᶠ z in nhds (0 : ℂ), u z ∈ U := by
    have h0 : ContinuousAt u 0 := hu_cont.continuousAt
    rw [ContinuousAt, hu0] at h0
    exact h0.eventually hU
  exact poly_indep_of_periodic_uniformization_div hu hq hω ha hu_per hq_per hq_ne hu_inf
    (huU.and hloc) P hrel

/-- Derivative-based form of the periodic uniformization monodromy engine:
replaces `Set.Infinite (Set.range u)` and `u z ∈ U` with `u 0 = 0`, `deriv u 0 ≠ 0`, and
`U ∈ nhds 0`. -/
theorem poly_indep_of_periodic_uniformization_deriv {m : ℕ} {U : Set ℂ} {u H : ℂ → ℂ}
    {ω a b : ℂ}
    (hu : AnalyticOnNhd ℂ u Set.univ)
    (hω : ω ≠ 0) (ha : a ≠ 0)
    (hu_per : ∀ z : ℂ, u (z + ω) = u z)
    (hu0 : u 0 = 0) (hdu0 : deriv u 0 ≠ 0)
    (hU : U ∈ nhds (0 : ℂ))
    (hloc : ∀ᶠ z in nhds (0 : ℂ), H (u z) = a * z + b)
    (P : Fin m → ℂ[X])
    (hrel : ∀ w ∈ U, ∑ j : Fin m, (P j).eval w * H w ^ (j : ℕ) = 0) :
    ∀ j : Fin m, P j = 0 :=
  poly_indep_of_periodic_uniformization_div_deriv hu analyticOnNhd_const hω ha hu_per
    (fun _ => rfl) ⟨0, one_ne_zero⟩ hu0 hdu0 hU
    (hloc.mono fun _ hz => by rw [one_mul]; exact hz) P hrel

/-! ## Section 2: Unconditional `ℂ[w]`-Linear Independence of `Complex.log (1 ± w)` -/

/-- `w ↦ Complex.log (1 + w)` is analytic on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem complex_log_one_add_analyticOnNhd :
    AnalyticOnNhd ℂ (fun w : ℂ => Complex.log (1 + w)) (Metric.ball (0 : ℂ) 1) := by
  refine (analyticOnNhd_const.add analyticOnNhd_id).clog fun w hw => ?_
  have hnorm : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have hre : |w.re| < 1 := (Complex.abs_re_le_norm w).trans_lt hnorm
  have hpos : 0 < (1 + w).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith [(abs_lt.mp hre).1]
  exact Complex.mem_slitPlane_iff.mpr (Or.inl hpos)

/-- `w ↦ Complex.log (1 - w)` is analytic on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem complex_log_one_sub_analyticOnNhd :
    AnalyticOnNhd ℂ (fun w : ℂ => Complex.log (1 - w)) (Metric.ball (0 : ℂ) 1) := by
  refine (analyticOnNhd_const.sub analyticOnNhd_id).clog fun w hw => ?_
  have hnorm : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have hre : w.re < 1 := (Complex.re_le_norm w).trans_lt hnorm
  have hpos : 0 < (1 - w).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  exact Complex.mem_slitPlane_iff.mpr (Or.inl hpos)

/-- The period `2 * π * I` is nonzero in `ℂ`. -/
theorem two_mul_pi_mul_I_ne_zero : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
  exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

/-- The period `2 * π` is nonzero in `ℂ`. -/
theorem two_mul_pi_ne_zero : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := by
  exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

/-- Unconditional `ℂ[w]`-linear independence of `1, log(1+w), ..., log(1+w)^(m-1)` on any
neighborhood `U ∈ nhds (0 : ℂ)` for arbitrary rank `m : ℕ`, via `u z = exp z - 1` and
`2πi`-monodromy. -/
theorem complex_log_one_add_poly_indep_of_mem_nhds {m : ℕ} {U : Set ℂ} (hU : U ∈ nhds (0 : ℂ))
    (P : Fin m → ℂ[X])
    (hrel : ∀ w ∈ U, ∑ j : Fin m, (P j).eval w * Complex.log (1 + w) ^ (j : ℕ) = 0) :
    ∀ j : Fin m, P j = 0 := by
  let u : ℂ → ℂ := fun z => Complex.exp z - 1
  have hu : AnalyticOnNhd ℂ u Set.univ := analyticOnNhd_cexp.sub analyticOnNhd_const
  have hu_per : ∀ z : ℂ, u (z + 2 * (Real.pi : ℂ) * Complex.I) = u z := by
    intro z
    simp only [u, Complex.exp_periodic z]
  have hu_inf : Set.Infinite (Set.range u) := by
    refine infinite_range_of_continuous_of_ne (continuousOn_univ.mp hu.continuousOn)
      (z₁ := 0) (z₂ := (Real.pi : ℂ) * Complex.I) ?_
    simp only [u, Complex.exp_zero, sub_self, Complex.exp_pi_mul_I]
    norm_num
  have huU : ∀ᶠ z in nhds (0 : ℂ), u z ∈ U := by
    have hcont : ContinuousAt u 0 := (hu 0 (Set.mem_univ 0)).continuousAt
    have hu0 : u 0 = 0 := by simp [u]
    rw [ContinuousAt, hu0] at hcont
    exact hcont.eventually hU
  have hlog : ∀ᶠ z in nhds (0 : ℂ), Complex.log (1 + u z) = 1 * z + 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) Real.pi_pos] with z hz
    have hnorm : ‖z‖ < Real.pi := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have him : |z.im| < Real.pi := (Complex.abs_im_le_norm z).trans_lt hnorm
    have hbounds := abs_lt.mp him
    have hsimp : (1 : ℂ) + u z = Complex.exp z := by simp [u]
    rw [hsimp, Complex.log_exp hbounds.1 hbounds.2.le]
    ring
  exact poly_indep_of_periodic_uniformization hu two_mul_pi_mul_I_ne_zero one_ne_zero
    hu_per hu_inf (huU.and hlog) P hrel

/-- Unconditional `ℂ[w]`-linear independence of powers of `Complex.log (1 + w)` on
`Metric.ball (0 : ℂ) 1` for arbitrary rank `m : ℕ`. -/
theorem complex_log_one_add_poly_indep {m : ℕ} (P : Fin m → ℂ[X])
    (hrel : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      ∑ j : Fin m, (P j).eval w * Complex.log (1 + w) ^ (j : ℕ) = 0) :
    ∀ j : Fin m, P j = 0 :=
  complex_log_one_add_poly_indep_of_mem_nhds (Metric.ball_mem_nhds 0 one_pos) P hrel

/-- Unconditional `ℂ[w]`-linear independence of powers of `Complex.log (1 + w)` on any open set
`U` containing `0`. -/
theorem complex_log_one_add_poly_indep_of_isOpen {m : ℕ} {U : Set ℂ}
    (hUopen : IsOpen U) (h0U : (0 : ℂ) ∈ U) (P : Fin m → ℂ[X])
    (hrel : ∀ w ∈ U, ∑ j : Fin m, (P j).eval w * Complex.log (1 + w) ^ (j : ℕ) = 0) :
    ∀ j : Fin m, P j = 0 :=
  complex_log_one_add_poly_indep_of_mem_nhds (hUopen.mem_nhds h0U) P hrel

/-- Unconditional `ℂ[w]`-linear independence of `1, log(1-w), ..., log(1-w)^(m-1)` on any
neighborhood `U ∈ nhds (0 : ℂ)` for arbitrary rank `m : ℕ`, via `u z = 1 - exp (-z)` and
`2πi`-monodromy. -/
theorem complex_log_one_sub_poly_indep_of_mem_nhds {m : ℕ} {U : Set ℂ} (hU : U ∈ nhds (0 : ℂ))
    (P : Fin m → ℂ[X])
    (hrel : ∀ w ∈ U, ∑ j : Fin m, (P j).eval w * Complex.log (1 - w) ^ (j : ℕ) = 0) :
    ∀ j : Fin m, P j = 0 := by
  let u : ℂ → ℂ := fun z => 1 - Complex.exp (-z)
  have hu : AnalyticOnNhd ℂ u Set.univ :=
    analyticOnNhd_const.sub analyticOnNhd_id.neg.cexp
  have hu_per : ∀ z : ℂ, u (z + 2 * (Real.pi : ℂ) * Complex.I) = u z := by
    intro z
    dsimp only [u]
    have hexp : Complex.exp (-(z + 2 * (Real.pi : ℂ) * Complex.I)) = Complex.exp (-z) := by
      have h1 : -z = -(z + 2 * (Real.pi : ℂ) * Complex.I) + 2 * (Real.pi : ℂ) * Complex.I := by
        ring
      conv_rhs => rw [h1, Complex.exp_periodic]
    rw [hexp]
  have hu_inf : Set.Infinite (Set.range u) := by
    refine infinite_range_of_continuous_of_ne (continuousOn_univ.mp hu.continuousOn)
      (z₁ := 0) (z₂ := (Real.pi : ℂ) * Complex.I) ?_
    have hneg : Complex.exp (-((Real.pi : ℂ) * Complex.I)) = -1 := by
      rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    simp only [u, neg_zero, Complex.exp_zero, sub_self, hneg]
    norm_num
  have huU : ∀ᶠ z in nhds (0 : ℂ), u z ∈ U := by
    have hcont : ContinuousAt u 0 := (hu 0 (Set.mem_univ 0)).continuousAt
    have hu0 : u 0 = 0 := by simp [u]
    rw [ContinuousAt, hu0] at hcont
    exact hcont.eventually hU
  have hlog : ∀ᶠ z in nhds (0 : ℂ), Complex.log (1 - u z) = (-1 : ℂ) * z + 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) Real.pi_pos] with z hz
    have hnorm : ‖z‖ < Real.pi := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have him : |(-z).im| < Real.pi := by
      rw [Complex.neg_im, abs_neg]
      exact (Complex.abs_im_le_norm z).trans_lt hnorm
    have hbounds := abs_lt.mp him
    have hsimp : (1 : ℂ) - u z = Complex.exp (-z) := by simp [u]
    rw [hsimp, Complex.log_exp hbounds.1 hbounds.2.le]
    ring
  exact poly_indep_of_periodic_uniformization hu two_mul_pi_mul_I_ne_zero (by norm_num)
    hu_per hu_inf (huU.and hlog) P hrel

/-- Unconditional `ℂ[w]`-linear independence of powers of `Complex.log (1 - w)` on
`Metric.ball (0 : ℂ) 1` for arbitrary rank `m : ℕ`. -/
theorem complex_log_one_sub_poly_indep {m : ℕ} (P : Fin m → ℂ[X])
    (hrel : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      ∑ j : Fin m, (P j).eval w * Complex.log (1 - w) ^ (j : ℕ) = 0) :
    ∀ j : Fin m, P j = 0 :=
  complex_log_one_sub_poly_indep_of_mem_nhds (Metric.ball_mem_nhds 0 one_pos) P hrel

/-- Unconditional `ℂ[w]`-linear independence of powers of `Complex.log (1 - w)` on any open set
`U` containing `0`. -/
theorem complex_log_one_sub_poly_indep_of_isOpen {m : ℕ} {U : Set ℂ}
    (hUopen : IsOpen U) (h0U : (0 : ℂ) ∈ U) (P : Fin m → ℂ[X])
    (hrel : ∀ w ∈ U, ∑ j : Fin m, (P j).eval w * Complex.log (1 - w) ^ (j : ℕ) = 0) :
    ∀ j : Fin m, P j = 0 :=
  complex_log_one_sub_poly_indep_of_mem_nhds (hUopen.mem_nhds h0U) P hrel

/-! ## Section 3: Principal Complex Arcsine & Unconditional Independence of `arcsin(w)`, `arcsin(2w)` -/

/-- Principal complex arcsine branch:
`complexArcsin w = -i * log (i * w + (1 - w^2)^(1/2))`. -/
noncomputable def complexArcsin (w : ℂ) : ℂ :=
  -Complex.I * Complex.log (Complex.I * w + (1 - w ^ 2) ^ ((1 : ℂ) / 2))

/-- For nonzero `u : ℂ`, the principal square root satisfies `(u ^ (1 / 2)) ^ 2 = u`. -/
theorem cpow_half_sq_of_ne_zero {u : ℂ} (hu : u ≠ 0) :
    (u ^ ((1 : ℂ) / 2)) ^ 2 = u := by
  rw [Complex.cpow_def_of_ne_zero hu, sq, ← Complex.exp_add]
  have hhalf : Complex.log u * ((1 : ℂ) / 2) + Complex.log u * ((1 : ℂ) / 2) = Complex.log u := by
    ring
  rw [hhalf, Complex.exp_log hu]

/-- If `0 < u.re`, then the principal square root `u ^ (1 / 2)` also has positive real part. -/
theorem cpow_half_re_pos_of_re_pos {u : ℂ} (hre : 0 < u.re) :
    0 < (u ^ ((1 : ℂ) / 2)).re := by
  have hu : u ≠ 0 := fun h => by simp [h] at hre
  rw [Complex.cpow_def_of_ne_zero hu, Complex.exp_re]
  have him : (Complex.log u * ((1 : ℂ) / 2)).im = u.arg / 2 := by
    rw [Complex.mul_im]
    simp [Complex.log_im]
    ring
  rw [him]
  have harg : |u.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have harg_half : u.arg / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have hbounds := abs_lt.mp harg
    constructor <;> linarith [Real.pi_pos]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo harg_half)

/-- If `0 < u.re`, then `(u ^ 2) ^ (1 / 2) = u`. -/
theorem cpow_half_sq_eq_self_of_re_pos {u : ℂ} (hre : 0 < u.re) :
    (u ^ 2) ^ ((1 : ℂ) / 2) = u := by
  have hu : u ≠ 0 := fun h => by simp [h] at hre
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  rw [Complex.cpow_def_of_ne_zero hu2]
  have hexp : u ^ 2 = Complex.exp (2 * Complex.log u) := by
    rw [sq, show 2 * Complex.log u = Complex.log u + Complex.log u by ring, Complex.exp_add,
      Complex.exp_log hu]
  have harg : |u.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have him : (2 * Complex.log u).im = 2 * u.arg := by
    simp [Complex.log_im]
  have hbounds := abs_lt.mp harg
  have hlog : Complex.log (u ^ 2) = 2 * Complex.log u := by
    rw [hexp]
    exact Complex.log_exp (by linarith) (by linarith)
  rw [hlog]
  have hcancel : 2 * Complex.log u * ((1 : ℂ) / 2) = Complex.log u := by ring
  rw [hcancel, Complex.exp_log hu]

/-- For `‖w‖ < 1`, `1 - w ^ 2` has strictly positive real part. -/
theorem one_sub_sq_re_pos_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    0 < (1 - w ^ 2).re := by
  have hw2 : ‖w ^ 2‖ < 1 := by
    rw [norm_pow]
    have hnn : 0 ≤ ‖w‖ := norm_nonneg w
    nlinarith
  have hre : (w ^ 2).re < 1 := (Complex.re_le_norm (w ^ 2)).trans_lt hw2
  simp only [Complex.sub_re, Complex.one_re]
  linarith

/-- For `‖w‖ < 1`, `1 - w ^ 2` lies in `Complex.slitPlane`. -/
theorem one_sub_sq_mem_slitPlane_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    1 - w ^ 2 ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (one_sub_sq_re_pos_of_norm_lt_one hw))

/-- For `‖w‖ < 1`, the logarithmic argument `I * w + (1 - w^2)^(1/2)` of `complexArcsin`
lies in `Complex.slitPlane`. -/
theorem arcsinArg_mem_slitPlane {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.I * w + (1 - w ^ 2) ^ ((1 : ℂ) / 2) ∈ Complex.slitPlane := by
  set s : ℂ := (1 - w ^ 2) ^ ((1 : ℂ) / 2)
  set v : ℂ := Complex.I * w + s
  have hu_re : 0 < (1 - w ^ 2).re := one_sub_sq_re_pos_of_norm_lt_one hw
  have hu_ne : 1 - w ^ 2 ≠ 0 := fun h => by simp [h] at hu_re
  have hs_re : 0 < s.re := cpow_half_re_pos_of_re_pos hu_re
  have hs_sq : s ^ 2 = 1 - w ^ 2 := cpow_half_sq_of_ne_zero hu_ne
  have hprod : v * (s - Complex.I * w) = 1 := by
    have h1 : v * (s - Complex.I * w) = s ^ 2 - (Complex.I * w) ^ 2 := by
      dsimp only [v]
      ring
    rw [h1, hs_sq, mul_pow, Complex.I_sq]
    ring
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hv_re, hv_im⟩
  have hv_ne : v ≠ 0 := fun h => by rw [h, zero_mul] at hprod; exact zero_ne_one hprod
  have hv_eq : v = (v.re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [hv_im]
  have hv_re_ne : v.re ≠ 0 := fun h => hv_ne (by rw [hv_eq, h, Complex.ofReal_zero])
  have hv_re_neg : v.re < 0 := lt_of_le_of_ne hv_re hv_re_ne
  have hother : s - Complex.I * w = ((v.re⁻¹ : ℝ) : ℂ) := by
    apply mul_left_cancel₀ hv_ne
    calc v * (s - Complex.I * w) = 1 := hprod
      _ = ((v.re * v.re⁻¹ : ℝ) : ℂ) := by rw [mul_inv_cancel₀ hv_re_ne, Complex.ofReal_one]
      _ = v * ((v.re⁻¹ : ℝ) : ℂ) := by rw [Complex.ofReal_mul, ← hv_eq]
  have hsum_re : (v + (s - Complex.I * w)).re = 2 * s.re := by
    have hsum : v + (s - Complex.I * w) = 2 * s := by
      dsimp only [v]
      ring
    rw [hsum]
    simp [two_mul]
  have hsum_re' : (v + (s - Complex.I * w)).re = v.re + v.re⁻¹ := by
    rw [Complex.add_re, hother, Complex.ofReal_re]
  have hinv_neg : (v.re)⁻¹ < 0 := inv_lt_zero.mpr hv_re_neg
  linarith

/-- Basepoint value `complexArcsin 0 = 0`. -/
theorem complexArcsin_zero : complexArcsin 0 = 0 := by
  simp [complexArcsin]

/-- `complexArcsin` agrees identically with Mathlib's `Real.arcsin` on `[-1, 1]`. -/
theorem complexArcsin_ofReal {x : ℝ} (hx₁ : -1 ≤ x) (hx₂ : x ≤ 1) :
    complexArcsin (x : ℂ) = (Real.arcsin x : ℂ) := by
  set y : ℝ := Real.arcsin x
  have hsin : Real.sin y = x := Real.sin_arcsin hx₁ hx₂
  have hcos : Real.cos y = Real.sqrt (1 - x ^ 2) := Real.cos_arcsin x
  have hnn : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hrad : (1 - (x : ℂ) ^ 2) ^ ((1 : ℂ) / 2) = (Real.cos y : ℂ) := by
    have hcast : (1 - (x : ℂ) ^ 2) = ((1 - x ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    have hhalf : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hcast, hhalf, ← Complex.ofReal_cpow hnn, ← Real.sqrt_eq_rpow, ← hcos]
  have harg : Complex.I * (x : ℂ) + (1 - (x : ℂ) ^ 2) ^ ((1 : ℂ) / 2) =
      Complex.exp ((y : ℂ) * Complex.I) := by
    rw [hrad, ← hsin, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have him_eq : ((y : ℂ) * Complex.I).im = y := by simp
  have hy_lo : -Real.pi < ((y : ℂ) * Complex.I).im := by
    rw [him_eq]
    linarith [Real.neg_pi_div_two_le_arcsin x, Real.pi_pos]
  have hy_hi : ((y : ℂ) * Complex.I).im ≤ Real.pi := by
    rw [him_eq]
    linarith [Real.arcsin_le_pi_div_two x, Real.pi_pos]
  dsimp only [complexArcsin]
  rw [harg, Complex.log_exp hy_lo hy_hi]
  calc -Complex.I * ((y : ℂ) * Complex.I) = -(Complex.I ^ 2) * (y : ℂ) := by ring
    _ = (y : ℂ) := by rw [Complex.I_sq]; ring

/-- Right-inverse identity `sin (complexArcsin w) = w` on `Metric.ball (0 : ℂ) 1`. -/
theorem sin_complexArcsin {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.sin (complexArcsin w) = w := by
  set s : ℂ := (1 - w ^ 2) ^ ((1 : ℂ) / 2)
  set v : ℂ := Complex.I * w + s
  have hu_re : 0 < (1 - w ^ 2).re := one_sub_sq_re_pos_of_norm_lt_one hw
  have hu_ne : 1 - w ^ 2 ≠ 0 := fun h => by simp [h] at hu_re
  have hs_sq : s ^ 2 = 1 - w ^ 2 := cpow_half_sq_of_ne_zero hu_ne
  have hv_slit : v ∈ Complex.slitPlane := arcsinArg_mem_slitPlane hw
  have hv_ne : v ≠ 0 := Complex.slitPlane_ne_zero hv_slit
  have hprod : v * (s - Complex.I * w) = 1 := by
    have h1 : v * (s - Complex.I * w) = s ^ 2 - (Complex.I * w) ^ 2 := by
      dsimp only [v]
      ring
    rw [h1, hs_sq, mul_pow, Complex.I_sq]
    ring
  have hexp1 : Complex.exp (complexArcsin w * Complex.I) = v := by
    dsimp only [complexArcsin]
    have hmul : -Complex.I * Complex.log v * Complex.I = Complex.log v := by
      calc -Complex.I * Complex.log v * Complex.I = -(Complex.I ^ 2) * Complex.log v := by ring
        _ = Complex.log v := by rw [Complex.I_sq]; ring
    rw [hmul, Complex.exp_log hv_ne]
  have hexp2 : Complex.exp (-complexArcsin w * Complex.I) = s - Complex.I * w := by
    rw [neg_mul, Complex.exp_neg, hexp1]
    apply mul_left_cancel₀ hv_ne
    rw [mul_inv_cancel₀ hv_ne, hprod]
  rw [Complex.sin, hexp1, hexp2]
  have hsub : (s - Complex.I * w) - v = -2 * Complex.I * w := by
    dsimp only [v]
    ring
  rw [hsub]
  calc -2 * Complex.I * w * Complex.I / 2 = -(Complex.I ^ 2) * w := by ring
    _ = w := by rw [Complex.I_sq]; ring

/-- `complexArcsin` is analytic on the entire open unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem complexArcsin_analyticOnNhd :
    AnalyticOnNhd ℂ complexArcsin (Metric.ball (0 : ℂ) 1) := by
  have hinner : AnalyticOnNhd ℂ (fun w : ℂ => 1 - w ^ 2) (Metric.ball (0 : ℂ) 1) :=
    analyticOnNhd_const.sub (analyticOnNhd_id.pow 2)
  have hrad : AnalyticOnNhd ℂ (fun w : ℂ => (1 - w ^ 2) ^ ((1 : ℂ) / 2)) (Metric.ball (0 : ℂ) 1) :=
    hinner.cpow analyticOnNhd_const fun w hw =>
      one_sub_sq_mem_slitPlane_of_norm_lt_one (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  have harg : AnalyticOnNhd ℂ (fun w : ℂ => Complex.I * w + (1 - w ^ 2) ^ ((1 : ℂ) / 2))
      (Metric.ball (0 : ℂ) 1) :=
    (analyticOnNhd_const.mul analyticOnNhd_id).add hrad
  have hlog : AnalyticOnNhd ℂ
      (fun w : ℂ => Complex.log (Complex.I * w + (1 - w ^ 2) ^ ((1 : ℂ) / 2)))
      (Metric.ball (0 : ℂ) 1) :=
    harg.clog fun w hw =>
      arcsinArg_mem_slitPlane (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  exact analyticOnNhd_const.mul hlog

/-- Pointwise left-inverse identity `complexArcsin (sin z) = z` whenever `0 < (cos z).re` and
`-π < z.re ≤ π`. -/
theorem complexArcsin_sin_of_re_cos_pos {z : ℂ} (hcos : 0 < (Complex.cos z).re)
    (hre₁ : -Real.pi < z.re) (hre₂ : z.re ≤ Real.pi) :
    complexArcsin (Complex.sin z) = z := by
  dsimp only [complexArcsin]
  have hsq : 1 - Complex.sin z ^ 2 = Complex.cos z ^ 2 := by
    have hsc := Complex.sin_sq_add_cos_sq z
    linear_combination -hsc
  rw [hsq, cpow_half_sq_eq_self_of_re_pos hcos]
  have hexp : Complex.I * Complex.sin z + Complex.cos z = Complex.exp (z * Complex.I) := by
    rw [Complex.exp_mul_I]
    ring
  rw [hexp]
  have him : (z * Complex.I).im = z.re := by simp
  rw [Complex.log_exp (by rwa [him]) (by rwa [him])]
  calc -Complex.I * (z * Complex.I) = -(Complex.I ^ 2) * z := by ring
    _ = z := by rw [Complex.I_sq]; ring

/-- Local left-inverse identity `complexArcsin (sin z) = z` on a neighborhood of `0 : ℂ`. -/
theorem complexArcsin_sin_eventually :
    ∀ᶠ z in nhds (0 : ℂ), complexArcsin (Complex.sin z) = z := by
  have hcos_pos : ∀ᶠ z in nhds (0 : ℂ), 0 < (Complex.cos z).re := by
    have hcont : ContinuousAt (fun z : ℂ => (Complex.cos z).re) 0 :=
      (Complex.continuous_re.comp Complex.continuous_cos).continuousAt
    have h0 : 0 < (Complex.cos 0).re := by simp
    exact hcont.eventually (isOpen_Ioi.mem_nhds h0)
  filter_upwards [hcos_pos, Metric.ball_mem_nhds (0 : ℂ) Real.pi_pos] with z hcos hz
  have hnorm : ‖z‖ < Real.pi := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hre : |z.re| < Real.pi := (Complex.abs_re_le_norm z).trans_lt hnorm
  have hbounds := abs_lt.mp hre
  exact complexArcsin_sin_of_re_cos_pos hcos hbounds.1 hbounds.2.le

/-- Unconditional `ℂ[w]`-linear independence of `1, arcsin(w), ..., arcsin(w)^(m-1)` on any
neighborhood `U ∈ nhds (0 : ℂ)` for arbitrary rank `m : ℕ`, via `u z = sin z` and `2π`-monodromy. -/
theorem complex_arcsin_poly_indep_of_mem_nhds {m : ℕ} {U : Set ℂ} (hU : U ∈ nhds (0 : ℂ))
    (P : Fin m → ℂ[X])
    (hrel : ∀ w ∈ U, ∑ j : Fin m, (P j).eval w * complexArcsin w ^ (j : ℕ) = 0) :
    ∀ j : Fin m, P j = 0 := by
  have hu_inf : Set.Infinite (Set.range Complex.sin) := by
    refine infinite_range_of_continuous_of_ne Complex.continuous_sin
      (z₁ := 0) (z₂ := (Real.pi : ℂ) / 2) ?_
    simp [Complex.sin_zero, Complex.sin_pi_div_two]
  have huU : ∀ᶠ z in nhds (0 : ℂ), Complex.sin z ∈ U := by
    have hcont : ContinuousAt Complex.sin 0 := Complex.continuous_sin.continuousAt
    rw [ContinuousAt, Complex.sin_zero] at hcont
    exact hcont.eventually hU
  have hloc : ∀ᶠ z in nhds (0 : ℂ), complexArcsin (Complex.sin z) = 1 * z + 0 := by
    filter_upwards [complexArcsin_sin_eventually] with z hz
    rw [hz]; ring
  exact poly_indep_of_periodic_uniformization Complex.analyticOnNhd_sin two_mul_pi_ne_zero
    one_ne_zero (fun z => Complex.sin_periodic z) hu_inf (huU.and hloc) P hrel

/-- Unconditional `ℂ[w]`-linear independence of powers of `complexArcsin w` on
`Metric.ball (0 : ℂ) 1` for arbitrary rank `m : ℕ`. -/
theorem complex_arcsin_poly_indep {m : ℕ} (P : Fin m → ℂ[X])
    (hrel : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      ∑ j : Fin m, (P j).eval w * complexArcsin w ^ (j : ℕ) = 0) :
    ∀ j : Fin m, P j = 0 :=
  complex_arcsin_poly_indep_of_mem_nhds (Metric.ball_mem_nhds 0 one_pos) P hrel

/-- Unconditional `ℂ[w]`-linear independence of `1, arcsin(2w), ..., arcsin(2w)^(m-1)` on any
neighborhood `U ∈ nhds (0 : ℂ)` for arbitrary rank `m : ℕ`, via `u z = sin z / 2` and
`2π`-monodromy. -/
theorem complex_arcsin_two_mul_poly_indep_of_mem_nhds {m : ℕ} {U : Set ℂ} (hU : U ∈ nhds (0 : ℂ))
    (P : Fin m → ℂ[X])
    (hrel : ∀ w ∈ U, ∑ j : Fin m, (P j).eval w * complexArcsin (2 * w) ^ (j : ℕ) = 0) :
    ∀ j : Fin m, P j = 0 := by
  let u : ℂ → ℂ := fun z => Complex.sin z / 2
  have hu : AnalyticOnNhd ℂ u Set.univ :=
    Complex.analyticOnNhd_sin.div analyticOnNhd_const (fun _ _ => two_ne_zero)
  have hu_per : ∀ z : ℂ, u (z + 2 * (Real.pi : ℂ)) = u z := by
    intro z
    simp only [u, Complex.sin_periodic z]
  have hu_inf : Set.Infinite (Set.range u) := by
    refine infinite_range_of_continuous_of_ne (continuousOn_univ.mp hu.continuousOn)
      (z₁ := 0) (z₂ := (Real.pi : ℂ) / 2) ?_
    simp only [u, Complex.sin_zero, zero_div, Complex.sin_pi_div_two]
    norm_num
  have huU : ∀ᶠ z in nhds (0 : ℂ), u z ∈ U := by
    have hcont : ContinuousAt u 0 := (hu 0 (Set.mem_univ 0)).continuousAt
    have hu0 : u 0 = 0 := by simp [u]
    rw [ContinuousAt, hu0] at hcont
    exact hcont.eventually hU
  have hloc : ∀ᶠ z in nhds (0 : ℂ), complexArcsin (2 * u z) = 1 * z + 0 := by
    filter_upwards [complexArcsin_sin_eventually] with z hz
    have h2u : 2 * u z = Complex.sin z := by dsimp only [u]; ring
    rw [h2u, hz]
    ring
  exact poly_indep_of_periodic_uniformization hu two_mul_pi_ne_zero one_ne_zero
    hu_per hu_inf (huU.and hloc) P hrel

/-- Unconditional `ℂ[w]`-linear independence of powers of `complexArcsin (2 * w)` on
`Metric.ball (0 : ℂ) (1 / 2)` for arbitrary rank `m : ℕ`. -/
theorem complex_arcsin_two_mul_poly_indep {m : ℕ} (P : Fin m → ℂ[X])
    (hrel : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2),
      ∑ j : Fin m, (P j).eval w * complexArcsin (2 * w) ^ (j : ℕ) = 0) :
    ∀ j : Fin m, P j = 0 :=
  complex_arcsin_two_mul_poly_indep_of_mem_nhds
    (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)) P hrel

/-! ## Section 4: CDT's Complex Apéry-Limit Function `cdtComplexH` & Direct Plug-In -/

/-- Calegari–Dimitrov–Tang (`arXiv:2510.04156` §3.3 Eq. 3.13) complex Apéry-limit function
`H_c(w) = B(w) - c A(w) = -(2 * arcsin(2w) + c) / (1 - 4 w^2)^(1/2)`. -/
noncomputable def cdtComplexH (c : ℂ) (w : ℂ) : ℂ :=
  -(2 * complexArcsin (2 * w) + c) / (1 - 4 * w ^ 2) ^ ((1 : ℂ) / 2)

/-- Basepoint evaluation `cdtComplexH c 0 = -c`. -/
theorem cdtComplexH_zero (c : ℂ) : cdtComplexH c 0 = -c := by
  simp [cdtComplexH, complexArcsin_zero]

/-- For `w ∈ Metric.ball (0 : ℂ) (1 / 2)`, `1 - 4 * w ^ 2` has strictly positive real part
(hence lies in `Complex.slitPlane` and is nonzero). -/
theorem one_sub_four_sq_re_pos_of_mem_ball_half {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (1 / 2)) :
    0 < (1 - 4 * w ^ 2).re := by
  have h2w : ‖2 * w‖ < 1 := by
    have hnorm : ‖w‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith
  have h := one_sub_sq_re_pos_of_norm_lt_one h2w
  have heq : 1 - (2 * w) ^ 2 = 1 - 4 * w ^ 2 := by ring
  rwa [heq] at h

/-- `cdtComplexH c` is analytic on the entire open disc `Metric.ball (0 : ℂ) (1 / 2)`. -/
theorem cdtComplexH_analyticOnNhd (c : ℂ) :
    AnalyticOnNhd ℂ (cdtComplexH c) (Metric.ball (0 : ℂ) (1 / 2)) := by
  have hmaps : Set.MapsTo (fun w : ℂ => 2 * w) (Metric.ball (0 : ℂ) (1 / 2))
      (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    simp only [Metric.mem_ball, dist_zero_right] at hw ⊢
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith
  have hasin : AnalyticOnNhd ℂ (fun w : ℂ => complexArcsin (2 * w))
      (Metric.ball (0 : ℂ) (1 / 2)) :=
    complexArcsin_analyticOnNhd.comp (analyticOnNhd_const.mul analyticOnNhd_id) hmaps
  have hnum : AnalyticOnNhd ℂ (fun w : ℂ => -(2 * complexArcsin (2 * w) + c))
      (Metric.ball (0 : ℂ) (1 / 2)) :=
    ((analyticOnNhd_const.mul hasin).add analyticOnNhd_const).neg
  have hinner : AnalyticOnNhd ℂ (fun w : ℂ => 1 - 4 * w ^ 2) (Metric.ball (0 : ℂ) (1 / 2)) :=
    analyticOnNhd_const.sub (analyticOnNhd_const.mul (analyticOnNhd_id.pow 2))
  have hden : AnalyticOnNhd ℂ (fun w : ℂ => (1 - 4 * w ^ 2) ^ ((1 : ℂ) / 2))
      (Metric.ball (0 : ℂ) (1 / 2)) :=
    hinner.cpow analyticOnNhd_const fun w hw =>
      Complex.mem_slitPlane_iff.mpr (Or.inl (one_sub_four_sq_re_pos_of_mem_ball_half hw))
  refine hnum.div hden fun w hw => ?_
  have hre := one_sub_four_sq_re_pos_of_mem_ball_half hw
  have hne : 1 - 4 * w ^ 2 ≠ 0 := fun h => by simp [h] at hre
  rw [Complex.cpow_def_of_ne_zero hne]
  exact Complex.exp_ne_zero _

/-- Pullback of `cdtComplexH c` along `z ↦ sin z / 2` near `0 : ℂ`:
`cdtComplexH c (sin z / 2) = -(2 * z + c) / cos z`. -/
theorem cdtComplexH_comp_sin_div_two_eventually (c : ℂ) :
    ∀ᶠ z in nhds (0 : ℂ),
      cdtComplexH c (Complex.sin z / 2) = -(2 * z + c) / Complex.cos z := by
  have hcos_pos : ∀ᶠ z in nhds (0 : ℂ), 0 < (Complex.cos z).re := by
    have hcont : ContinuousAt (fun z : ℂ => (Complex.cos z).re) 0 :=
      (Complex.continuous_re.comp Complex.continuous_cos).continuousAt
    have h0 : 0 < (Complex.cos 0).re := by simp
    exact hcont.eventually (isOpen_Ioi.mem_nhds h0)
  filter_upwards [complexArcsin_sin_eventually, hcos_pos] with z hasin hcos
  dsimp only [cdtComplexH]
  have h2u : 2 * (Complex.sin z / 2) = Complex.sin z := by ring
  have hrad_in : 1 - 4 * (Complex.sin z / 2) ^ 2 = Complex.cos z ^ 2 := by
    have hsc := Complex.sin_sq_add_cos_sq z
    linear_combination -hsc
  rw [h2u, hasin, hrad_in, cpow_half_sq_eq_self_of_re_pos hcos]

/-- Pole-cleared pullback identity near `0 : ℂ`:
`cos z * cdtComplexH c (sin z / 2) = (-2) * z + (-c)`. -/
theorem cos_mul_cdtComplexH_comp_sin_div_two_eventually (c : ℂ) :
    ∀ᶠ z in nhds (0 : ℂ),
      Complex.cos z * cdtComplexH c (Complex.sin z / 2) = (-2 : ℂ) * z + (-c) := by
  have hcos_ne : ∀ᶠ z in nhds (0 : ℂ), Complex.cos z ≠ 0 := by
    have hcont : ContinuousAt Complex.cos 0 := Complex.continuous_cos.continuousAt
    exact hcont.eventually_ne (by simp)
  filter_upwards [cdtComplexH_comp_sin_div_two_eventually c, hcos_ne] with z hH hcos
  rw [hH, mul_div_cancel₀ _ hcos]
  ring

/-- Consistency with `CalegariDimitrovTangPi`: near `0 : ℂ`,
`cdtComplexH π (psiPi z) = pullbackHPsi z`. -/
theorem cdtComplexH_comp_psiPi_eventually :
    ∀ᶠ z in nhds (0 : ℂ),
      cdtComplexH (Real.pi : ℂ) (PiTower.CalegariDimitrovTangPi.psiPi z) =
        PiTower.CalegariDimitrovTangPi.pullbackHPsi z := by
  have hscale : ContinuousAt (fun z : ℂ => 2 * z) 0 :=
    (continuous_const.mul continuous_id).continuousAt
  have h0 : (2 : ℂ) * 0 = 0 := by ring
  rw [ContinuousAt, h0] at hscale
  filter_upwards [hscale.eventually (cdtComplexH_comp_sin_div_two_eventually (Real.pi : ℂ))]
    with z hz
  change cdtComplexH (Real.pi : ℂ) (Complex.sin (2 * z) / 2) =
    -(4 * z + (Real.pi : ℂ)) / Complex.cos (2 * z)
  rw [hz]
  ring

/-- **Unconditional `ℂ[w]`-Linear Independence of CDT's Apéry-Limit Function `cdtComplexH c`:**
For EVERY complex constant `c : ℂ`, EVERY neighborhood `U ∈ nhds (0 : ℂ)`, and EVERY rank `m : ℕ`,
`1, H_c, ..., H_c^(m-1)` are `ℂ[w]`-linearly independent on `U`. -/
theorem cdtComplexH_poly_indep_of_mem_nhds (c : ℂ) {m : ℕ} {U : Set ℂ} (hU : U ∈ nhds (0 : ℂ))
    (P : Fin m → ℂ[X])
    (hrel : ∀ w ∈ U, ∑ j : Fin m, (P j).eval w * cdtComplexH c w ^ (j : ℕ) = 0) :
    ∀ j : Fin m, P j = 0 := by
  let u : ℂ → ℂ := fun z => Complex.sin z / 2
  have hu : AnalyticOnNhd ℂ u Set.univ :=
    Complex.analyticOnNhd_sin.div analyticOnNhd_const (fun _ _ => two_ne_zero)
  have hu_per : ∀ z : ℂ, u (z + 2 * (Real.pi : ℂ)) = u z := by
    intro z
    simp only [u, Complex.sin_periodic z]
  have hu_inf : Set.Infinite (Set.range u) := by
    refine infinite_range_of_continuous_of_ne (continuousOn_univ.mp hu.continuousOn)
      (z₁ := 0) (z₂ := (Real.pi : ℂ) / 2) ?_
    simp only [u, Complex.sin_zero, zero_div, Complex.sin_pi_div_two]
    norm_num
  have huU : ∀ᶠ z in nhds (0 : ℂ), u z ∈ U := by
    have hcont : ContinuousAt u 0 := (hu 0 (Set.mem_univ 0)).continuousAt
    have hu0 : u 0 = 0 := by simp [u]
    rw [ContinuousAt, hu0] at hcont
    exact hcont.eventually hU
  exact poly_indep_of_periodic_uniformization_div hu Complex.analyticOnNhd_cos
    two_mul_pi_ne_zero (by norm_num : (-2 : ℂ) ≠ 0)
    hu_per (fun z => Complex.cos_periodic z) ⟨0, by simp⟩ hu_inf
    (huU.and (cos_mul_cdtComplexH_comp_sin_div_two_eventually c)) P hrel

/-- **Unconditional `ℂ[w]`-Linear Independence of `cdtComplexH c` on `Metric.ball (0 : ℂ) (1 / 2)`:**
For every `c : ℂ` and arbitrary rank `m : ℕ`, `1, H_c, ..., H_c^(m-1)` are `ℂ[w]`-linearly
independent on `Metric.ball (0 : ℂ) (1 / 2)`. -/
theorem cdtComplexH_poly_indep (c : ℂ) {m : ℕ} (P : Fin m → ℂ[X])
    (hrel : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2),
      ∑ j : Fin m, (P j).eval w * cdtComplexH c w ^ (j : ℕ) = 0) :
    ∀ j : Fin m, P j = 0 :=
  cdtComplexH_poly_indep_of_mem_nhds c
    (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)) P hrel

/-- **PNT-Free and `hindep`-Free CDT §3.3 Conditional Holonomy Bridge (General Local Weight `Φ`,
`restatement (conditional)`):**
Combines `ChebyshevLcmBound.cdt_pi_holonomy_contradiction_chebyshev` (unconditional Erdős–Chebyshev
denominator bound `cdtRank7Denom n ≤ 32 ^ n < 49 ^ n`), `cdtComplexH_analyticOnNhd`, and
`cdtComplexH_poly_indep (c := Real.pi) (m := 7)`. Both PNT and `hindep` are completely discharged
unconditionally; only the local pole-clearing weight `Φ` and auxiliary construction `haux` remain
(tag: `restatement (conditional)`, zero unconditional tier credit; parameters `(R = 49, D = 32)`
carry the same CDT Thm 2.1 caveat noted in `HolonomyCauchyAndVandermonde`). -/
theorem cdt_pi_holonomy_contradiction_only_haux_general_weight {Φ : ℂ → ℂ}
    (hΦ : AnalyticAt ℂ Φ 0) (hΦ0 : Φ 0 ≠ 0)
    (haux : ∀ q : ℕ, 0 < q →
      ∃ (P : Fin 7 → ℂ[X]) (G : ℂ → ℂ) (M : ℝ) (K₀ : ℕ),
        (∃ j, P j ≠ 0) ∧ 0 < M ∧
        PiTower.BorelDworkRationality.denomCutoff ((7 : ℝ) ^ (2 : ℕ)) 32 1 (M / ‖Φ 0‖) 0 ≤ K₀ ∧
        G =ᶠ[nhds (0 : ℂ)]
          (fun z : ℂ => Φ z * ∑ j : Fin 7,
            (P j).eval (PiTower.CalegariDimitrovTangPi.psiPi z) *
              cdtComplexH (Real.pi : ℂ) (PiTower.CalegariDimitrovTangPi.psiPi z) ^ (j : ℕ)) ∧
        DiffContOnCl ℂ G (Metric.ball (0 : ℂ) ((7 : ℝ) ^ (2 : ℕ))) ∧
        (∀ z ∈ Metric.sphere (0 : ℂ) ((7 : ℝ) ^ (2 : ℕ)), ‖G z‖ ≤ M) ∧
        (∀ n : ℕ, n < K₀ → iteratedDeriv n
            (fun w : ℂ => ∑ j : Fin 7, (P j).eval w *
              cdtComplexH (Real.pi : ℂ) w ^ (j : ℕ)) 0 = 0) ∧
        (∀ p : ℤ, Real.pi = (p : ℝ) / (q : ℝ) → ∀ n : ℕ, ∃ a : ℤ,
          (PiTower.HolonomyCauchyAndVandermonde.cdtRank7Denom n : ℂ) * (iteratedDeriv n
            (fun w : ℂ => ∑ j : Fin 7, (P j).eval w *
              cdtComplexH (Real.pi : ℂ) w ^ (j : ℕ)) 0 /
                (n.factorial : ℂ)) = (a : ℂ))) :
    Irrational Real.pi :=
  PiTower.ChebyshevLcmBound.cdt_pi_holonomy_contradiction_chebyshev
    (U := Metric.ball (0 : ℂ) (1 / 2))
    (H := cdtComplexH (Real.pi : ℂ))
    (cdtComplexH_analyticOnNhd (Real.pi : ℂ))
    (convex_ball (0 : ℂ) (1 / 2)).isPreconnected
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
    hΦ hΦ0
    (cdtComplexH_poly_indep (Real.pi : ℂ))
    haux

/-- **Single-Hypothesis CDT §3.3 Conditional Holonomy Bridge (`restatement (conditional)`):**
Combines `ChebyshevLcmBound.cdt_pi_holonomy_contradiction_chebyshev`, `cdtComplexH_analyticOnNhd`,
`cdtComplexH_poly_indep (c := Real.pi) (m := 7)`, and the concrete pole-clearing multiplier
`Φ z := Complex.cos (2 * z) ^ 6` (`Φ 0 = 1`, `‖Φ 0‖ = 1`), completely discharging PNT, analyticity
of `H_π`, `hindep`, and `Φ`, and leaving `haux` as the sole explicit `Prop` parameter (tag:
`restatement (conditional)`, zero unconditional tier credit; note the CDT Thm 2.1 parameter caveat
in `HolonomyCauchyAndVandermonde`). -/
theorem cdt_pi_holonomy_contradiction_only_haux
    (haux : ∀ q : ℕ, 0 < q →
      ∃ (P : Fin 7 → ℂ[X]) (G : ℂ → ℂ) (M : ℝ) (K₀ : ℕ),
        (∃ j, P j ≠ 0) ∧ 0 < M ∧
        PiTower.BorelDworkRationality.denomCutoff ((7 : ℝ) ^ (2 : ℕ)) 32 1 M 0 ≤ K₀ ∧
        G =ᶠ[nhds (0 : ℂ)]
          (fun z : ℂ => Complex.cos (2 * z) ^ 6 * ∑ j : Fin 7,
            (P j).eval (PiTower.CalegariDimitrovTangPi.psiPi z) *
              cdtComplexH (Real.pi : ℂ) (PiTower.CalegariDimitrovTangPi.psiPi z) ^ (j : ℕ)) ∧
        DiffContOnCl ℂ G (Metric.ball (0 : ℂ) ((7 : ℝ) ^ (2 : ℕ))) ∧
        (∀ z ∈ Metric.sphere (0 : ℂ) ((7 : ℝ) ^ (2 : ℕ)), ‖G z‖ ≤ M) ∧
        (∀ n : ℕ, n < K₀ → iteratedDeriv n
            (fun w : ℂ => ∑ j : Fin 7, (P j).eval w *
              cdtComplexH (Real.pi : ℂ) w ^ (j : ℕ)) 0 = 0) ∧
        (∀ p : ℤ, Real.pi = (p : ℝ) / (q : ℝ) → ∀ n : ℕ, ∃ a : ℤ,
          (PiTower.HolonomyCauchyAndVandermonde.cdtRank7Denom n : ℂ) * (iteratedDeriv n
            (fun w : ℂ => ∑ j : Fin 7, (P j).eval w *
              cdtComplexH (Real.pi : ℂ) w ^ (j : ℕ)) 0 /
                (n.factorial : ℂ)) = (a : ℂ))) :
    Irrational Real.pi := by
  let Φ : ℂ → ℂ := fun z => Complex.cos (2 * z) ^ 6
  have hΦ : AnalyticAt ℂ Φ 0 :=
    ((Complex.analyticOnNhd_cos.comp (analyticOnNhd_const.mul analyticOnNhd_id)
      (Set.mapsTo_univ _ _)).pow 6) 0 (Set.mem_univ 0)
  have hΦ0 : Φ 0 = 1 := by simp [Φ]
  refine cdt_pi_holonomy_contradiction_only_haux_general_weight (Φ := Φ) hΦ
    (by rw [hΦ0]; exact one_ne_zero) ?_
  intro q hq
  obtain ⟨P, G, M, K₀, hPne, hM, hK₀, hrest⟩ := haux q hq
  refine ⟨P, G, M, K₀, hPne, hM, ?_, hrest⟩
  simpa [hΦ0] using hK₀

/-! ## Section 5: O3 Hypothesis-Necessity Witnesses -/

/-- **O3 Witness (Transcendental Monodromy Term Strictly Necessary):**
Dropping the `arcsin` term from `cdtComplexH` leaves the algebraic function
`H_alg w = (1 - 4 * w ^ 2) ^ (-(1 : ℂ) / 2)`, which satisfies the nontrivial rank-3
`ℂ[w]`-linear relation `-1 + (1 - 4 * w ^ 2) * H_alg(w)^2 = 0` on `Metric.ball (0 : ℂ) (1 / 2)`. -/
theorem o3_algebraic_function_fails_poly_indep :
    ∃ P : Fin 3 → ℂ[X], (∃ j : Fin 3, P j ≠ 0) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2),
        ∑ j : Fin 3, (P j).eval w * ((1 - 4 * w ^ 2) ^ (-(1 : ℂ) / 2)) ^ (j : ℕ) = 0 := by
  let P : Fin 3 → ℂ[X] := fun j =>
    if j.val = 0 then -1 else if j.val = 2 then 1 - 4 * Polynomial.X ^ 2 else 0
  refine ⟨P, ⟨0, by simp [P]⟩, fun w hw => ?_⟩
  have hre : 0 < (1 - 4 * w ^ 2).re := one_sub_four_sq_re_pos_of_mem_ball_half hw
  have hne : 1 - 4 * w ^ 2 ≠ 0 := fun h => by simp [h] at hre
  have hsq : ((1 - 4 * w ^ 2) ^ (-(1 : ℂ) / 2)) ^ 2 = (1 - 4 * w ^ 2)⁻¹ := by
    rw [Complex.cpow_def_of_ne_zero hne, sq, ← Complex.exp_add]
    have hadd : Complex.log (1 - 4 * w ^ 2) * (-(1 : ℂ) / 2) +
        Complex.log (1 - 4 * w ^ 2) * (-(1 : ℂ) / 2) = -Complex.log (1 - 4 * w ^ 2) := by
      ring
    rw [hadd, Complex.exp_neg, Complex.exp_log hne]
  rw [Fin.sum_univ_three]
  simp only [P, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
    show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 0 by decide,
    pow_zero, pow_one, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_zero,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
    Polynomial.eval_X, zero_mul, add_zero, mul_one]
  rw [hsq, mul_inv_cancel₀ hne]
  ring

/-- Negated-`hindep` corollary of `o3_algebraic_function_fails_poly_indep`. -/
theorem o3_algebraic_function_not_poly_indep :
    ¬ (∀ P : Fin 3 → ℂ[X],
      (∀ w ∈ Metric.ball (0 : ℂ) (1 / 2),
        ∑ j : Fin 3, (P j).eval w * ((1 - 4 * w ^ 2) ^ (-(1 : ℂ) / 2)) ^ (j : ℕ) = 0) →
      ∀ j : Fin 3, P j = 0) := by
  intro hindep
  obtain ⟨P, ⟨j, hj⟩, hrel⟩ := o3_algebraic_function_fails_poly_indep
  exact hj (hindep P hrel j)

/-- **O3 Witness (Nonempty Open Domain Required):**
On the empty set `U = ∅`, `hindep` fails for every rank `m ≥ 1` and every function `H : ℂ → ℂ`. -/
theorem o3_nonempty_open_needed_for_poly_indep {m : ℕ} (hm : 1 ≤ m) (H : ℂ → ℂ) :
    ¬ (∀ P : Fin m → ℂ[X],
      (∀ w ∈ (∅ : Set ℂ), ∑ j : Fin m, (P j).eval w * H w ^ (j : ℕ) = 0) →
      ∀ j : Fin m, P j = 0) := by
  intro hindep
  have h0 : (1 : ℂ[X]) = 0 := hindep (fun _ => 1) (fun _ hw => False.elim hw) ⟨0, hm⟩
  exact one_ne_zero h0

/-- **O3 Witness (Nonempty Singleton Domain Still Fails `hindep`):**
Even when `U = {0}` is nonempty and `H = cdtComplexH c`, `hindep` fails for every rank `m ≥ 1`
because `P 0 = Polynomial.X` vanishes at `0` while `Polynomial.X ≠ 0`. -/
theorem o3_singleton_domain_fails_poly_indep {m : ℕ} (hm : 1 ≤ m) (H : ℂ → ℂ) :
    ¬ (∀ P : Fin m → ℂ[X],
      (∀ w ∈ ({(0 : ℂ)} : Set ℂ), ∑ j : Fin m, (P j).eval w * H w ^ (j : ℕ) = 0) →
      ∀ j : Fin m, P j = 0) := by
  intro hindep
  let P : Fin m → ℂ[X] := fun j => if j.val = 0 then Polynomial.X else 0
  have hrel : ∀ w ∈ ({(0 : ℂ)} : Set ℂ), ∑ j : Fin m, (P j).eval w * H w ^ (j : ℕ) = 0 := by
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    subst hw
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j.val = 0
    · simp [P, hj]
    · simp [P, hj]
  have hX0 : Polynomial.X = (0 : ℂ[X]) := by
    simpa [P] using hindep P hrel ⟨0, hm⟩
  exact Polynomial.X_ne_zero hX0

end PiTower.HolonomyMonodromyIndependence
